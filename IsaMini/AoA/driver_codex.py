from typing import Any
import asyncio
import contextlib
import contextvars
import json
import os
import shutil
import shlex
import signal
import sys
import tempfile
import tomllib
from time import time

import platformdirs

from .model import *
from .language_model_driver import LMDriver, _TransientError, _QuotaError, PRICING, pricing_for, _parse_effort_suffix, Usage

from .mcp_http_server import (
    ProofMCPHTTPServer, _flatten_edit_schema, _merge_edit_operations_schema, with_refresh_status)


# PreToolUse guard hook source (ALLOWLIST). With the OS sandbox disabled
# (`-s danger-full-access`), this hook is the SOLE capability barrier, so it is a
# default-DENY allowlist rather than a denylist: it permits ONLY (a) our proof MCP
# tools — codex flattens them to `mcp__proof__<tool>`, matched by prefix — and
# (b) a small fixed set of benign native tools with no host/file access; EVERY
# other tool is denied. This blocks `apply_patch` (file write), `view_image`
# (file read), and crucially ANY unknown or future native tool — including a
# hypothetical file-read tool — without having to name it (a denylist could not).
# The hook reads the PreToolUse event JSON on stdin and either stays silent (exit
# 0 = allow) or prints the schema-exact deny envelope. It receives the flattened
# name for MCP tools and the bare name for native tools (verified, codex 0.141.0).
# `__ALLOW_PREFIX__` is substituted with the real MCP prefix at write time so it
# can never drift from the configured server name.
_GUARD_HOOK_SOURCE = '''\
import json, sys
ALLOW_PREFIX = "__ALLOW_PREFIX__"
ALLOW_EXACT = {"update_plan", "request_user_input", "list_mcp_resources", "multi_tool_use.parallel"}
try:
    ev = json.loads(sys.stdin.read() or "{}")
except Exception:
    sys.exit(0)
tool = ev.get("tool_name") or ""
if tool.startswith(ALLOW_PREFIX) or tool in ALLOW_EXACT:
    sys.exit(0)
print(json.dumps({"hookSpecificOutput": {
    "hookEventName": "PreToolUse",
    "permissionDecision": "deny",
    "permissionDecisionReason": str(tool) + " is disabled in this session.",
}}))
'''


# Codex exposes every tool from an external MCP server to the model under a single
# flattened name `mcp__<server>__<tool>` (double-underscore delimiter; the `mcp__`
# prefix is present unless `non_prefixed_mcp_tool_names` is set, which we never do).
# All AoA proof tools are served by one MCP server registered under this name, so
# the agent-facing name of abstract tool id `t` is `mcp__proof__<t>`. Verified
# against codex 0.141.0: the model tool-spec `name`, the PreToolUse hook
# `tool_name`, and approval matchers all use this flattened form; the ONLY place
# codex reports a bare name is the `exec --json` event, which splits it into
# separate `server`/`tool` fields (reassembled in `_run_codex_exec`).
_MCP_SERVER_NAME = "proof"
_MCP_TOOL_PREFIX = f"mcp__{_MCP_SERVER_NAME}__"


@agent_driver("Codex")
class Codex_Driver(LMDriver):
    # The bare model, which goes to `-m` and drives pricing (so it must be a key
    # in `PRICING`), and the effort whenever none is given (a driver string without
    # an effort suffix, a configuration without `model_reasoning_effort`). The model
    # applies when neither the driver string nor the Codex configuration names one
    # (`_configured_model`).
    DEFAULT_MODEL = "gpt-5.5"
    DEFAULT_EFFORT = "high"
    # Max attempts for an interaction fork to call its answer tool before giving up.
    _FORK_ANSWER_MAX_ATTEMPTS = 4
    # Heads the results of the fork's own searches, resent on a later attempt.
    _FORK_SEARCHES_HEADER = "Results of the searches you ran before this retry:"

    # Agent-facing tool-name table. Every AoA proof tool is served by the `proof`
    # MCP server, which codex flattens to `mcp__proof__<id>` (see _MCP_TOOL_PREFIX).
    # Built from ALL_PROOF_TOOLS so it can never drift from the tool set. Note there
    # is NO `recall`->`Read` special case (unlike ClaudeCode): codex has no built-in
    # Read — the native shell is disabled — so `recall` is the MCP tool
    # `mcp__proof__recall`.
    _TOOL_NAME_MAP = {t: _MCP_TOOL_PREFIX + t for t in ALL_PROOF_TOOLS}


    working_dir: str
    _fork_counter: int
    _fork_name: str

    def __init__(self, *args, parent: 'Codex_Driver | None' = None,
                 model: str | None = None, argument: str | None = None, **kwargs):
        super().__init__(*args, parent=parent, **kwargs)
        self.runtime.api_counts_known = False  # CLI exposes aggregate usage only.
        if parent is not None and model is None:
            # Forks inherit the parent's already-parsed model + effort.
            self._model = parent._model
            self._reasoning_effort = parent._reasoning_effort
        else:
            self._model, self._reasoning_effort = (
                _parse_effort_suffix(model or argument, self.DEFAULT_MODEL,
                                     default_effort=self.DEFAULT_EFFORT)
                if model or argument else self._configured_model())
        if parent is not None:
            self.working_dir = parent.working_dir
            self.YAML_path = parent.YAML_path
            self.root = parent.root
            self._http_server = parent._http_server
            # An interaction fork's own thread is ephemeral, so its forks are forked
            # from the thread its parent forks from; a worker starts its own thread
            # in `_codex_loop`. An interaction fork keeps the inherited thread id and
            # usage total: it writes neither. That usage total lags the turn in
            # progress of the major or worker whose thread it forks
            # (docs/COST_ACCOUNTING.md, section 3).
            self._codex_session_id = parent._codex_session_id
            self._codex_total_usage = parent._codex_total_usage
            self._codex_home_dir = parent._codex_home_dir
            # An interaction fork builds its own commands, so it runs under its
            # parent's instructions file. A worker writes its own in initialize.
            self._model_instructions_path = parent._model_instructions_path
            parent._fork_counter += 1
            self._fork_name = f"{parent._fork_name}.fork_{parent._fork_counter}"
        else:
            self.working_dir = tempfile.mkdtemp(prefix="agent_AoA_codex_")
            if not os.access(self.working_dir, os.R_OK | os.W_OK):
                raise InternalError(
                    f"The working directory {self.working_dir} is not readable and writable.")
            self.YAML_path = os.path.join(self.working_dir, "proof.yaml")
            self._http_server: ProofMCPHTTPServer | None = None
            self._fork_name = "main"
            # The Codex thread from which this session's interaction forks are
            # forked: this session's current thread, recorded at `thread.started`.
            self._codex_session_id: str | None = None
            # That thread's usage as its last `turn.completed` reported it: a total
            # since the thread started, so an exec's own usage is the growth.
            self._codex_total_usage: dict[str, Any] = {}
            self._model_instructions_path: str | None = None
            # Per-proof isolated CODEX_HOME (shared by this proof's forks/workers),
            # kept separate from the agent's cwd (working_dir) so the copied
            # credential does not sit in a directory the agent can read.
            self._codex_home_dir = tempfile.mkdtemp(prefix="agent_AoA_codex_home_")
            src_auth = os.path.join(Codex_Driver._codex_home(), "auth.json")
            if not os.path.exists(src_auth):
                raise InternalError(
                    f"Codex credential not found at {src_auth}; run `codex login` first.")
            shutil.copy2(src_auth, os.path.join(self._codex_home_dir, "auth.json"))

        self._model_time_start: float | None = None
        self._session_id: str | None = None
        self._mcp_url: str | None = None
        self._fork_counter = 0
        self._exec_process: asyncio.subprocess.Process | None = None

    def __str__(self) -> str:
        # Always with the model: the default comes from the machine's Codex
        # configuration, so the log must say which model ran.
        return f"{self._driver_name}({self._model}-{self._reasoning_effort})"

    def tool_name(self, t: tool) -> str:
        # Translate an abstract tool id to the flattened codex MCP name the model
        # actually sees (e.g. `recall` -> `mcp__proof__recall`). Falls back to the
        # id unchanged for anything outside the proof-tool set.
        return self._TOOL_NAME_MAP.get(t, t)

    def transform_tool_schema(self, name: str, schema: dict) -> dict:
        # codex-cli's MCP->model schema sanitizer empties every `$ref` AND every
        # `anyOf`/`oneOf` branch to `{}` (wire-verified, 0.141.0), so the raw/flat
        # `edit` discriminated operation union reaches the model with no
        # `operation` discriminator and no field names — it can only guess. Serve
        # the union-MERGED variant: one object with `operation` as an enum and all
        # op field names merged, which survives the sanitizer intact. `edit` is the
        # only proof tool with such a union.
        return (_merge_edit_operations_schema(_flatten_edit_schema(schema))
                if name == TOOL_EDIT else schema)

    @classmethod
    def _make_fork(cls, parent: 'LMDriver', role=None) -> 'Codex_Driver':
        from .model import _session_var
        try:
            current = _session_var.get()
        except LookupError:
            current = None
        if current is not None:
            raise InternalError(
                "_make_fork must be called in a fresh context "
                "(use loop.create_task with context=contextvars.copy_context())")
        if not isinstance(parent, Codex_Driver):
            raise InternalError("Codex_Driver._make_fork got non-Codex parent")
        return cls(parent=parent, role=role)

    # ------------------------------------------------------------------
    # Lifecycle
    # ------------------------------------------------------------------

    async def initialize(self, root: Root):
        await super().initialize(root)
        if self._http_server is None:
            self._http_server = await ProofMCPHTTPServer.get_or_create()
        self._session_id = self._http_server.allocate_session_id()
        self._mcp_url = await self._http_server.register_session(
            self._session_id, self)
        if self.is_major:
            self._write_codex_config()
        # Seed proof.yaml. `refresh_YAML` -> `print_proof_scope`, which renders
        # the full `root` for a major (non-worker) and the scoped view for a
        # worker — so a single call covers both. Interaction forks are neither
        # and intentionally write no YAML.
        if self.is_major or self.is_worker:
            self._write_model_instructions(await self.system_prompt())
            self.refresh_YAML()

    def _write_codex_config(self):
        # config.toml must be at the TOP level of CODEX_HOME to be read. Drop the
        # PreToolUse guard-hook script beside it and wire it in: `features.hooks`
        # must be true (hooks are silent otherwise) and the hook is registered as
        # a single `[[hooks.PreToolUse]]` matcher group (no matcher = matches all
        # tools; the script itself applies the allowlist). The real MCP prefix is
        # substituted in so the allowlist tracks the configured server name.
        hook_path = os.path.join(self._codex_home_dir, "guard_hook.py")
        with open(hook_path, "w", encoding="utf-8") as f:
            f.write(_GUARD_HOOK_SOURCE.replace("__ALLOW_PREFIX__", _MCP_TOOL_PREFIX))
        hook_cmd = f"{shlex.quote(sys.executable)} {shlex.quote(hook_path)}"
        with open(os.path.join(self._codex_home_dir, "config.toml"), "w") as f:
            f.write(
                f"[mcp_servers.{_MCP_SERVER_NAME}]\nurl = {json.dumps(self._mcp_url)}\n\n"
                "[features]\nhooks = true\n\n"
                "[[hooks.PreToolUse]]\n"
                "[[hooks.PreToolUse.hooks]]\n"
                'type = "command"\n'
                f"command = {json.dumps(hook_cmd)}\n")

    def _write_model_instructions(self, system_prompt: str | None):
        # Replace Codex's built-in base prompt with the role-aware AoA system
        # prompt, passed via `-c model_instructions_file=`. The native shell is
        # disabled (no file reads), so steer the agent to the `recall` tool.
        text = (system_prompt or "") + (
            "\n\nYou cannot read files from disk. Ignore any instruction to read "
            f"or open `proof.yaml`; obtain the current proof state ONLY by calling "
            f"the `{self.tool_name(TOOL_READ)}` tool.\n")
        path = os.path.join(
            self._codex_home_dir, f"model_instructions_{self._session_id}.md")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        self._model_instructions_path = path

    async def close(self):
        await super().close()
        if self._http_server is not None and self._session_id is not None:
            await self._http_server.unregister_session(self._session_id)
            self._session_id = None
        if self.is_major:
            # Only the major owns these; forks/workers share them. The rollout
            # jsonl lives under _codex_home_dir, so it goes with the rmtree.
            for d in (getattr(self, 'working_dir', None),
                      getattr(self, '_codex_home_dir', None)):
                if d and os.path.exists(d):
                    try:
                        shutil.rmtree(d)
                        self.debug_info(f"[CLEANUP] Removed temporary directory: {d}")
                    except Exception as e:
                        self.debug_info(f"[CLEANUP] Failed to remove temporary directory {d}: {e}")

    async def interrupt(self):
        proc = self._exec_process
        if proc is not None:
            # Kill the whole process group (set up via start_new_session) so
            # codex AND its child processes are reaped, not just the leader.
            try:
                os.killpg(os.getpgid(proc.pid), signal.SIGTERM)
            except ProcessLookupError:
                pass

    def refresh_YAML(self):
        with open(self.YAML_path, 'w', encoding="utf-8") as f:
            self.print_proof_scope(0, MyIO(f), update_line=True, show_warnings=True)

    # ------------------------------------------------------------------
    # CODEX_HOME
    # ------------------------------------------------------------------

    @staticmethod
    def _codex_home() -> str:
        env = os.environ.get("CODEX_HOME")
        if env:
            return env
        candidate = os.path.join(os.path.expanduser("~"), ".codex")
        if os.path.isdir(candidate):
            return candidate
        return platformdirs.user_config_dir("codex", appauthor=False)

    @classmethod
    def _configured_model(cls) -> tuple[str, str]:
        # The model and reasoning effort when the driver string names none: those
        # of the Codex configuration next to the credential (`model` and
        # `model_reasoning_effort` in config.toml), each key falling back to the
        # class constant on its own, as Codex reads the file. Codex itself runs
        # under the per-proof CODEX_HOME, which has no such entries, so the choice
        # is passed explicitly (`-m`, `model_reasoning_effort=`).
        try:
            with open(os.path.join(cls._codex_home(), "config.toml"), "rb") as f:
                config = tomllib.load(f)
        except (OSError, ValueError):     # unreadable, not UTF-8, or not TOML
            config = {}
        model = config.get("model")
        effort = config.get("model_reasoning_effort")
        if not isinstance(model, str) or not model:
            model = cls.DEFAULT_MODEL
        if not isinstance(effort, str) or not effort:
            effort = cls.DEFAULT_EFFORT
        return model, effort

    # ------------------------------------------------------------------
    # Main Agent Loop
    # ------------------------------------------------------------------

    async def _run_agent_loop(self):
        await self._with_retry(self._codex_loop)

    async def _codex_loop(self):
        # Guarded: _budget_start_time lives on the shared Runtime, so an
        # unconditional write re-granted the full time budget on every worker
        # spawn and every quota/transient retry (same guard as
        # driver_api._api_loop).
        if self._budget_start_time is None:
            self._budget_start_time = time()
        prompt: str = await self.initial_prompt()

        while True:  # outer restart loop
            # Each pass starts a new thread: on entry (a worker does not continue the
            # thread it inherited; a retry after a quota or transient error discards
            # the chat), after a Refresh and after a Restart.
            self._codex_session_id = None
            self._codex_total_usage = {}
            if self._refresh_summary is not None:
                prompt = ((await self.initial_prompt())
                          + "\n\nAgent's briefing:\n"
                          + self._refresh_summary)
                self._refresh_summary = None
            while True:
                if self._codex_session_id is None:
                    cmd = self._build_exec_cmd()
                else:
                    cmd = self._build_resume_cmd(self._codex_session_id)

                await self._run_codex_exec(cmd, with_refresh_status(self, prompt))

                if self.check_budget():
                    break
                unfinished = self.proof_scope_unfinished_nodes()
                if unfinished and self.quit_info is None:
                    self._retry_count += 1
                    if self.check_budget():
                        break
                    prompt = self.retry_prompt(unfinished)
                    self.log_retry(unfinished, prompt)
                else:
                    break

            if not isinstance(self.quit_info, (Restart, Refresh)):
                break

            if isinstance(self.quit_info, Refresh):
                self._refresh_summary = self.quit_info.briefing
                self.quit_info = None
                self._reset_view_state()
                self.runtime.age += 1
                self.refresh_YAML()
                self._total_calls_at_last_refresh = self.total_tool_calls
                self.log_AoA_opr("Context refreshed")
                self._log_meta("REFRESH", briefing=self._refresh_summary)
                continue

            self.quit_info = None
            self.refresh_YAML()
            prompt = await self.initial_prompt()
            self.log_AoA_opr("Context restarted")
            self._log_meta("CONTEXT_RESTART")

        self._compute_cost()
        self.log_proof()

    def _codex_common_args(self) -> list[str]:
        url = self._mcp_url
        if url is None:
            raise InternalError("Codex MCP URL is not initialized")
        # Capability lockdown, verified end-to-end against codex-cli 0.141.0.
        #
        # The OS sandbox is DISABLED (`-s danger-full-access`); control is done
        # with a PreToolUse HOOK instead (written by `_write_codex_config`). The
        # hook is an ALLOWLIST: it default-DENIES every tool except our proof MCP
        # tools and a few benign natives, so `apply_patch` (file write),
        # `view_image` (file read), and any unknown/future host-or-file tool are
        # all blocked without being named (the hook firing + a deny were verified
        # in `codex exec`: "Command blocked by PreToolUse hook"). The feature-flag
        # `--disable`s below are kept as a second layer (they remove tools from the
        # offered set entirely). `-s danger-full-access` is used rather than
        # `--dangerously-bypass-approvals-and-sandbox` because the bypass flag
        # may also drop hook enforcement, whereas danger-full-access keeps the
        # hook layer active. `--dangerously-bypass-hook-trust` lets the hook run
        # unattended (a fresh CODEX_HOME has no persisted trust, else the hook is
        # silently skipped). `approval_policy="never"` stops prompts from blocking.
        #
        # MCP note: with approvals active, codex AUTO-CANCELS every MCP tool call
        # unless the server is trusted, so the proof server is auto-approved via
        # `default_tools_approval_mode="approve"` (its only effective value;
        # `auto`/`prompt` still cancel). One server name "proof" covers
        # major/worker/fork (all reuse it).
        #
        # The rest of the surface is stripped via feature flags: shell
        # (`shell_tool`+`unified_exec`), web search (`web_search="disabled"` —
        # the bool `tools.web_search=false` loads but does NOT remove `web.run`),
        # image generation, the codex "apps" site-deploy MCP, goals,
        # browser/computer-use, multi-agent and plugins. Hooks must stay ENABLED
        # (features.hooks=true in config.toml) for the deny-hook to run, so hooks
        # are NOT in the --disable list. Native `update_plan`/`request_user_input`
        # are benign (no host access). `--strict-config` makes a future codex that
        # renames any key fail loudly instead of silently re-enabling it.
        args = [
            "--json",
            "--skip-git-repo-check",
            "-s", "danger-full-access",
            "-m", self._model,
            "-c", 'approval_policy="never"',
            "--dangerously-bypass-hook-trust",
            "-c", f"mcp_servers.{_MCP_SERVER_NAME}.url={json.dumps(url)}",
            "-c", f'mcp_servers.{_MCP_SERVER_NAME}.default_tools_approval_mode="approve"',
            "-c", f"model_reasoning_effort={json.dumps(self._reasoning_effort)}",
            "-c", 'web_search="disabled"',
            "--disable", "shell_tool",
            "--disable", "unified_exec",
            "--disable", "apps",
            "--disable", "image_generation",
            "--disable", "goals",
            "--disable", "multi_agent",
            "--disable", "browser_use",
            "--disable", "browser_use_external",
            "--disable", "computer_use",
            "--disable", "in_app_browser",
            "--disable", "plugins",
            "--disable", "plugin_sharing",
            "--strict-config",
        ]
        if self._model_instructions_path is not None:
            args += ["-c",
                     f"model_instructions_file={json.dumps(self._model_instructions_path)}"]
        if self.is_interaction:
            # An interaction fork's thread is never written to disk: the thread it
            # forks stays untouched, and its requests keep that thread's prompt
            # cache key.
            args.append("--ephemeral")
        return args

    def _codex_exec_cmd(self, *tail: str) -> list[str]:
        # Every option precedes any subcommand: `resume` and `fork` refuse `-s`
        # after them (codex-cli 0.163.0). The trailing `-` is the prompt: codex reads
        # it from stdin, which `_run_codex_exec` writes, so no command-line length
        # limit bounds it.
        return ["codex", "exec", *self._codex_common_args(), *tail, "-"]

    def _build_exec_cmd(self) -> list[str]:
        return self._codex_exec_cmd("-C", self.working_dir)

    def _build_resume_cmd(self, session_id: str) -> list[str]:
        return self._codex_exec_cmd("resume", session_id)

    def _build_fork_cmd(self, session_id: str) -> list[str]:
        return self._codex_exec_cmd("fork", session_id)

    # ------------------------------------------------------------------
    # Subprocess execution
    # ------------------------------------------------------------------

    def _raise_codex_failure(self, message: str):
        lower = message.lower()
        if "rate limit" in lower or "429" in lower:
            raise _TransientError(message)
        if ("insufficient_quota" in lower or "quota" in lower
                or "billing" in lower or "402" in lower):
            raise _QuotaError(message)
        if any(marker in lower for marker in (
                "temporarily unavailable", "timeout", "timed out",
                "connection reset", "connection refused", "network error",
                "502", "503", "504")):
            raise _TransientError(message)
        raise InternalError(f"Codex CLI failed: {message}")

    async def _run_codex_exec(self, cmd: list[str], prompt: str) -> None:
        # One exec is one turn: run it with the prompt on its stdin, keep the
        # model-time clock (stopped while a tool call runs) and record the turn's
        # usage.
        self._model_time_start = time()
        try:
            proc = await asyncio.create_subprocess_exec(
                *cmd,
                cwd=self.working_dir,
                env={**os.environ, "CODEX_HOME": self._codex_home_dir},
                # The prompt's pipe: codex reads stdin to EOF under the command's
                # trailing `-`, and feed_prompt below writes the prompt and closes the
                # pipe, so the EOF always comes and the AoA server process's own stdin
                # is never inherited.
                stdin=asyncio.subprocess.PIPE,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE,
                limit=16 * 1024 * 1024,
                start_new_session=True,
            )
        except FileNotFoundError as e:
            raise InternalError("Codex CLI executable `codex` was not found") from e
        self._exec_process = proc

        total: dict[str, Any] = {}
        stderr_lines: list[str] = []
        turn_failure: str | None = None

        async def feed_prompt():
            # Beside the reading of stdout: a prompt longer than the pipe's buffer
            # drains only while codex runs; codex exiting before it has read it all
            # closes the pipe, and its exit status is read below.
            assert proc.stdin is not None
            try:
                proc.stdin.write(prompt.encode("utf-8"))
                await proc.stdin.drain()
            except (BrokenPipeError, ConnectionResetError):
                pass
            finally:
                proc.stdin.close()

        async def drain_stderr():
            assert proc.stderr is not None
            async for line in proc.stderr:
                text = line.decode("utf-8", errors="replace").rstrip()
                if text:
                    stderr_lines.append(text)
                    del stderr_lines[:-50]

        stdin_task = asyncio.create_task(feed_prompt())
        stderr_task = asyncio.create_task(drain_stderr())
        audits = PendingToolAudits()
        try:
            assert proc.stdout is not None
            async for line in proc.stdout:
                text = line.decode("utf-8", errors="replace").strip()
                if not text:
                    continue
                try:
                    obj = json.loads(text)
                except json.JSONDecodeError:
                    continue
                match obj.get("type"):
                    case "thread.started":
                        # Printed before the turn starts, so before any tool call can
                        # launch a fork. An interaction fork's own thread is
                        # ephemeral, so it keeps the thread it inherited.
                        if not self.is_interaction:
                            self._codex_session_id = obj.get("thread_id")
                    case "turn.completed":
                        total = obj.get("usage", {})
                    case "item.started":
                        item = obj.get("item", {})
                        if item.get("type") == "mcp_tool_call":
                            # The --json event splits an MCP call into bare
                            # `server`/`tool` fields; codex's canonical name (what
                            # `tool_name`/`is_proof_tool` operate on) is the
                            # flattened mcp__<server>__<tool>, so reassemble it.
                            server = item.get("server", "")
                            bare_tool = item.get("tool", "")
                            qualified = (f"mcp__{server}__{bare_tool}"
                                         if server else bare_tool)
                            audit = ToolAudit(self, "codex", qualified, item.get("id"))
                            self.total_tool_calls += 1
                            audit.counted()
                            audits.track(audit)
                            if self._model_time_start is not None:
                                self.total_model_time += time() - self._model_time_start
                                self._model_time_start = None
                            tool_args = item.get("arguments", {})
                            if not self.is_proof_tool(qualified):
                                self.log_tool_call(qualified, tool_args)
                    case "item.completed":
                        item = obj.get("item", {})
                        if item.get("type") == "mcp_tool_call":
                            self._model_time_start = time()
                            match item.get("status"):
                                case "completed":
                                    status = "completed"
                                case "failed":
                                    status = "error"
                                case "cancelled" | "canceled":
                                    status = "cancelled"
                                case _:
                                    status = "unknown"
                            audits.finish(item.get("id"), status, "item_completed")
                        elif item.get("type") == "agent_message":
                            msg = item.get("text", "")
                            if msg:
                                self.log_model_output(msg)
                    case "error":
                        self.warn_AoA_opr(
                            f"Codex error: {obj.get('message', '')}")
                    case "turn.failed":
                        err = obj.get("error", {}).get("message", "")
                        turn_failure = err or "turn.failed"
                        self.warn_AoA_opr(f"Turn failed: {turn_failure}")
            returncode = await proc.wait()
            await stderr_task
            await stdin_task
        except asyncio.CancelledError:
            audits.close(cancelled=True)
            raise
        finally:
            audits.close()
            # On cancellation (e.g. Isabelle interrupt) proc.wait() never
            # returned: kill the whole process group so codex and its children
            # are reaped rather than orphaned (and keep burning the API).
            if proc.returncode is None:
                try:
                    os.killpg(os.getpgid(proc.pid), signal.SIGTERM)
                except ProcessLookupError:
                    pass
            self._exec_process = None
            for task in (stdin_task, stderr_task):
                if not task.done():
                    task.cancel()
                    with contextlib.suppress(asyncio.CancelledError):
                        await task

        if turn_failure is not None:
            self._raise_codex_failure(turn_failure)
        if returncode != 0:
            detail = "\n".join(stderr_lines[-20:]).strip()
            if not detail:
                detail = f"process exited with status {returncode}"
            self._raise_codex_failure(detail)

        if self._model_time_start is not None:
            self.total_model_time += time() - self._model_time_start
            self._model_time_start = None
        # `turn.completed` reports the thread's total; this exec's usage is the
        # growth since the thread's last `turn.completed`. An exec that ends
        # without one (AoA's own interrupt) records nothing and keeps the total.
        # An interaction fork keeps the total it inherited, as it keeps the thread
        # id: each attempt forks that thread afresh.
        if total:
            usage = {k: v - self._codex_total_usage.get(k, 0)
                     for k, v in total.items() if isinstance(v, int)}
            if not self.is_interaction:
                self._codex_total_usage = total
            self.log_cost(
                f"input={usage.get('input_tokens', 0)} "
                f"cached={usage.get('cached_input_tokens', 0)} "
                f"output={usage.get('output_tokens', 0)}")
            self._record_codex_usage(usage)

    # ------------------------------------------------------------------
    # Cost tracking
    # ------------------------------------------------------------------

    def _record_codex_usage(self, usage: dict):
        # Codex reports input_tokens INCLUSIVE of the cached and the cache-written
        # input → normalize.
        self._accumulate_usage(Usage.from_inclusive(
            prompt_tokens=usage.get("input_tokens", 0),
            output_tokens=usage.get("output_tokens", 0),
            cached=usage.get("cached_input_tokens", 0),
            cache_creation=usage.get("cache_write_input_tokens", 0)))

    def _pricing(self) -> dict:
        return pricing_for(self._model, PRICING["gpt-4.1"])

    # ------------------------------------------------------------------
    # Forking
    # ------------------------------------------------------------------

    async def _do_fork(self, interaction: Interaction,
                       prompt_text: str) -> Any:
        loop = asyncio.get_running_loop()
        ctx = contextvars.copy_context()
        task = loop.create_task(
            self._run_fork(interaction, prompt_text), context=ctx)
        return await task

    async def _run_fork(self, interaction: Interaction, prompt_text: str) -> Any:
        from .model import _session_var, Fork_Pending, Role_Interaction
        _session_var.set(None)  # type: ignore
        fork = Codex_Driver._make_fork(self, role=Role_Interaction(
            pending=Fork_Pending(interaction, asyncio.get_running_loop().create_future()),
            prompt=prompt_text,
            resume_id=None,
            mode=interaction.forking,
        ))
        await fork.initialize(self.root)

        tag = f"[{fork._fork_name}]"
        fork.log_interaction("fork", f"{tag} prompt:\n{prompt_text}")

        try:
          while True:
            try:
                await fork._run_fork_attempts(tag)
                break
            except _QuotaError as e:
                self.warn_AoA_opr(f"{tag} Quota exhausted, waiting 20min to retry"
                                  + (f" ({e})" if str(e) else ""), to_isabelle=True)
                await self._quota_pause()
            except _TransientError as e:
                self.warn_AoA_opr(f"{tag} Transient API error, retrying in 2s: {e}")
                await asyncio.sleep(2)
        finally:
            if self._http_server is not None and fork._session_id is not None:
                await self._http_server.unregister_session(fork._session_id)
                fork._session_id = None
            self._accumulate_sub_session_costs(fork)
            await fork.close()

        # See driver_api's counterpart: a fork either answered, or got a terminal
        # quit_info whose setter settled the slot with a SessionQuit that
        # `.result()` re-raises. Failing here is a real contract violation.
        assert fork.fork_pending is not None and fork.fork_pending.answer.done(), (
            f"fork {tag} left the loop with no answer and no terminal quit_info: "
            f"quit_info={fork.quit_info!r}")
        return fork.fork_pending.answer.result()

    def _fork_prompt(self, interaction: Interaction, text: str) -> str:
        prompt = "Let's consider a sub-task forked from the context:\n" + text
        answer_tool = self.tool_name(interaction.answer_tool_name)
        if answer_tool not in text:
            prompt += f"\nAnswer the question above by calling the `{answer_tool}` tool."
        return prompt

    async def _run_fork_attempts(self, tag: str) -> None:
        # Run by the interaction fork. Each attempt forks the inherited thread
        # afresh (an ephemeral thread cannot be resumed), so every attempt sends what
        # the role holds -- the question the fork was last shown, then the results of
        # its own searches --, a later attempt with the reminder after them, as the
        # other drivers' model sees them in its conversation. A re-entry after a
        # transient or quota error (`_run_fork`) starts again at the first attempt:
        # the question and the searches, no reminder.
        role = self.role
        assert isinstance(role, Role_Interaction)
        for attempt in range(self._FORK_ANSWER_MAX_ATTEMPTS):
            pending = role.pending
            prompt = self._fork_prompt(pending.interaction, role.prompt)
            if role.searches:
                prompt += "\n\n" + self._FORK_SEARCHES_HEADER + "\n" + "\n\n".join(role.searches)
            if attempt > 0:
                prompt += ("\n\nYou haven't submitted your answer. Call the "
                           f"`{self.tool_name(pending.interaction.answer_tool_name)}` "
                           "tool to submit it.")
            cmd = (self._build_exec_cmd() if self._codex_session_id is None
                   else self._build_fork_cmd(self._codex_session_id))
            await self._run_codex_exec(cmd, prompt)
            if pending.answer.done():
                return
            self.log_interaction(
                "fork", f"{tag} answer not received "
                f"(attempt {attempt + 1}/{self._FORK_ANSWER_MAX_ATTEMPTS})")
        raise InternalError(
            f"{tag} fork did not submit an answer after "
            f"{self._FORK_ANSWER_MAX_ATTEMPTS} attempts")
