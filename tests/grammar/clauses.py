"""Which clauses of chapter 1 the function in lean/Grammar states, and whether it groups the examples of 1.5 as the text says.

    python tests/grammar/clauses.py

A definition names its clauses as `[1.2.3b]`. `ELSEWHERE` says of each clause without one why. A row of the second table of 1.5 has
a source and the same with parentheses: both have to give the same tree but for these.
"""

import re
import sys

import reader

sys.path.insert(0, str(reader.ROOT / "tests" / "cases"))
import index

EXAMPLE = "an example, held to the table by this script"
NAMES = "decided by what a name is, which the tree leaves open"
ELSEWHERE = {
    "1.1.3": "a heading", "1.2.2": "a heading", "1.2.3": "a heading", "1.3.1c": "a heading", "1.4.1.1": "a heading",
    "1.4.1.2": "a heading", "1.4.1.3": "a heading", "1.4.1.5": "a heading", "1.4.2f": "a heading",
    "1.4.1.4a": "what a type without a result means; the tree says that none is written",
    "1.4.1.5c": "type arguments of a base are those of any path; that a file with type parameters needs them, 2.7.2 says",
    "1.4.2f5a": NAMES, "1.4.2f5b": NAMES, "1.4.2f5c": NAMES, "1.4.2f5d": NAMES, "1.4.2f5e": NAMES,
    "1.6.4": "which values are constant, 3.6.3 says",
    **{f"1.5{row}": EXAMPLE for row in ("s", "t", "u", "v", "w", "x", "y", "z", "za", "zb")},
}


def bare(shown):
    """A tree as text without its nodes for parentheses."""
    while found := re.search(r"\(paren 0:", shown):
        depth, at = 0, found.end()
        while depth or shown[at] != ")" or at == found.end():
            depth += {"(": 1, ")": -1}.get(shown[at], 0)
            at += 1
            if depth == 0 and shown[at] == ")":
                break
        shown = shown[: found.start()] + shown[found.end() : at] + shown[at + 1 :]
    return shown


def flat(shown):
    """The same without the borders between links, which parentheses divide."""
    while found := re.search(r"\(postfixChain \(postfixChain ", shown):
        depth, at = 0, found.start() + len("(postfixChain ")
        first = at
        while True:
            depth += {"(": 1, ")": -1}.get(shown[at], 0)
            at += 1
            if depth == 0:
                break
        shown = shown[:first] + shown[first + len("(postfixChain ") : at - 1] + shown[at:]
    return shown


def main():
    wrong, rules = 0, [a for a in index.rules() if a.startswith("1.")]
    stated = {a for path in sorted((reader.ROOT / "lean" / "Grammar").glob("*.lean")) for a in re.findall(r"\[(1\.[0-9a-z.]+)\]", path.read_text(encoding="utf-8"))}
    for a in sorted(stated - set(rules)):
        wrong += 1
        print(f"the spec has no {a}")
    for a in rules:
        if (a in stated) == (a in ELSEWHERE) and not (a in stated and "example" in ELSEWHERE.get(a, "")):
            wrong += 1
            print(f"{a} is " + ("stated, and ELSEWHERE says why not" if a in stated else "not stated, and ELSEWHERE does not say why"))
    print(f"{len(rules)} addresses, {len(stated & set(rules))} stated by a definition")
    text = (reader.ROOT / "docs" / "spec" / "01-lexical-and-syntax.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([^`]+)` \| `([^`]+)` \|", text[text.index("关键分组对照表") : text.index("## 1.6")], re.M)
    trees = [flat(bare(t)) for t in reader.lines([f"var v = {source}" for row in rows for source in row])]
    for (source, grouped), one, other in zip(rows, trees[::2], trees[1::2]):
        if one != other or one.startswith("!"):
            wrong += 1
            print(f"`{source}` is not `{grouped}`:\n  {one}\n  {other}")
    print(f"{len(rows)} examples of 1.5")
    return bool(wrong)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
