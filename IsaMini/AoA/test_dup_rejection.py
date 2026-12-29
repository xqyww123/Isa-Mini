"""write_memory's refusal as a possible duplicate (_render_dup_rejection): the
declared mark, the three forms of the overwriting line and the multi-line layout
(docs/EXPERIENCE_MEMORY.md §9.3), compared as whole texts."""
from Isabelle_RPC_Host.universal_key import EntityKind
from Isabelle_Semantic_Embedding.semantics import SemanticRecord

from IsaMini.AoA import mcp_http_server as mcp
from IsaMini.AoA.test_session_quit import make_session


def rec(name, experience="Use `simp`.", patterns=("f ?x",), declared=False):
    return SemanticRecord(EntityKind.EXPERIENCE, name, None, "Simplifying `f`.",
                          experience=experience, goal_patterns=list(patterns),
                          declared=declared or None)


def refusal(*recs):
    return mcp._render_dup_rejection(make_session(), "mine", [(b"k", r) for r in recs])


HEAD = "**The memory was NOT written.** {} may overlap with yours (semantic relevance > 0.7):\n\n"
NEW = ("- If you are confident yours is genuinely **new** (not covered above), call "
       "`write_memory` again with the same name (`mine`) to save it.\n")
LAST = "- Otherwise, don't save this one."


def entry(name, mark=""):
    return (f"- experience `{name}`{mark}:\n"
            "    - When to use: Simplifying `f`.\n"
            "    - Goal patterns:\n"
            "        - f ?x\n"
            "    - Experience: Use `simp`.\n\n")


DECLARED = " (declared in a theory; it cannot be overwritten)"


def test_no_declared_experience_shown():
    assert refusal(rec("a")) == (
        HEAD.format("1 existing experience") + entry("a") + NEW
        + "- If one of the above **is** the right memory but is not comprehensive enough, call "
          "`write_memory` again using **that memory's exact `name`** to overwrite and improve it.\n"
        + LAST)


def test_some_shown_experiences_are_declared():
    assert refusal(rec("d", declared=True), rec("a")) == (
        HEAD.format("2 existing experiences") + entry("d", DECLARED) + entry("a") + NEW
        + "- If one of the above that can be overwritten **is** the right memory but is not "
          "comprehensive enough, call `write_memory` again using **that memory's exact `name`** "
          "to overwrite and improve it.\n"
        + LAST)


def test_only_declared_experiences_shown_and_multi_line_texts():
    text = "The quotient keeps the element type.\nSo its zero is `𝔯 0`, not `0`.\n"
    pattern = "f (\\<lambda>x. g x\n        (h x))"
    assert refusal(rec("q", experience=text, patterns=[pattern], declared=True)) == (
        HEAD.format("1 existing experience")
        + f"- experience `q`{DECLARED}:\n"
          "    - When to use: Simplifying `f`.\n"
          "    - Goal patterns:\n"
          "        - f (λx. g x\n"
          "          (h x))\n"
          "    - Experience:\n"
          "        The quotient keeps the element type.\n"
          "        So its zero is `𝔯 0`, not `0`.\n\n"
        + NEW + LAST)
