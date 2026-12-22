"""Checks tests/front/questions.txt, which says what each rule of chapters 2 to 7
of the spec makes the front end ask: that every numbered rule has a line, that
every question named is one of lean/Front/Decls.lean, and that every question
there is asked by some rule.

    python tests/front/coverage.py
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
GROUPS = {
    "lookup": "named alias base global hostMember hostEnum".split(),
    "hier": "decl members cls iface params type const counts hostClass hostNames hostMember hostEnum".split(),
}


def rules():
    """The number of every numbered item, and of every section without items or subsections."""
    found = []
    for path in sorted((ROOT / "docs" / "spec").glob("0[2-7]-*.md")):
        section, fenced = None, False
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("```"):
                fenced = not fenced
            heading = re.match(r"#{2,4} (\d+(?:\.\d+)+)\s", line)
            item = re.match(r"(\d+)\. ", line)
            if fenced:
                continue
            if heading:
                section = heading[1]
                found.append(section)
            elif item and section:
                found.append(f"{section}.{item[1]}")
    return [r for r in found if not any(o.startswith(r + ".") for o in found)]


def questions():
    text = (ROOT / "lean" / "Front" / "Decls.lean").read_text(encoding="utf-8")
    found = []
    for name in ("Fact", "Item"):
        body = re.search(rf"^inductive {name} where\n(.*?)^  deriving", text, re.M | re.S)[1]
        found += re.findall(r"^  \| (\w+)", re.sub(r"/--.*?-/", "", body, flags=re.S), re.M)
    return found


def main():
    errors, listed, asked = [], set(), set()
    known = set(questions())
    for line in (pathlib.Path(__file__).parent / "questions.txt").read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        cells = [c.strip() for c in line.split("|")]
        if len(cells) != 3:
            errors.append(f"not three cells: {line}")
            continue
        rule, _, names = cells
        listed.add(rule)
        for name in [] if names in ("-", "outside") else names.split(", "):
            for question in GROUPS.get(name, [name]):
                asked.add(question)
                if question not in known:
                    errors.append(f"{rule}: no question {question}")
    spec = rules()
    errors += [f"{r}: no line" for r in spec if r not in listed]
    errors += [f"{r}: no such rule" for r in sorted(listed - set(spec))]
    errors += [f"no rule asks {q}" for q in sorted(known - asked)]
    print(f"{len(spec)} rules, {len(known)} questions")
    print("\n".join(errors) or "no errors")
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
