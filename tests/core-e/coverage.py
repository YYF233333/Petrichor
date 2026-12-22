"""Checks tests/core-e/pending/coverage.txt, which says what each rule of
chapters 2 to 7 of the spec becomes in Core-E: that every numbered rule has a
line, that the rows it names are in library.e, that its programs exist, and
that every form of Core-E's text is used by a program. Prints the totals.

    python tests/core-e/coverage.py
"""

import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
PENDING = ROOT / "tests" / "core-e" / "pending"
STATES = ("static", "runs", "row", "form", "outside")
# What a ROWS column may name beside rows of library.e: types, and tables and marks of Σ.
WORDS = re.compile(r"TyNode|catalogue\.py|record|enum|interface|sum|field|make|type|value|view|borrow|inst|impl|units|pres|wpres|bounds|baseArgs|typeParams|version|class|contract|implements|Answer|Reason|CancelReason|&A|Type\[|Unowned\[")
# An operation's text in a program, for each new form.
FORMS = {name: re.compile(rf"op\[{text}") for name, text in {
    "make": "make ", "field": "field ", "borrow": "borrow]", "type": "type ", "dispatch": "dispatch ", "value": "value]",
    "view": "view ", "a call at type arguments": r"direct [\w.]+\[", "a listed primitive": r"(?!make |field |value\]|borrow\])[\w.]+(?:\[\w[^]]*\])?\]",
}.items()}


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


def main():
    errors = []
    library = set(re.findall(r"^(?:prim|storage|request|contract) ([\w.]+)", (PENDING / "library.e").read_text(encoding="utf-8"), re.M))
    lines = [[c.strip() for c in l.split("|")] for l in (PENDING / "coverage.txt").read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")]
    states, named, used = collections.Counter(), set(), set()
    for cells in lines:
        if len(cells) != 6:
            errors.append(f"not six cells: {cells}")
            continue
        rule, what, _, rows, state, program = cells
        states[state] += 1
        if state not in STATES:
            errors.append(f"{rule} {what}: no state {state}")
        for row in re.split(r",\s*(?![^\[]*\])", rows) if rows != "-" else []:
            row = row.strip()
            if row in library:
                named.add(row)
            elif not WORDS.match(row) and row not in ("...", "A1", "sum of A0"):
                errors.append(f"{rule} {what}: library.e has no {row}")
        if program != "-":
            used.add(program)
            if not any((d / program).exists() for d in (PENDING, PENDING.parent)):
                errors.append(f"{rule} {what}: no program {program}")
    spec, listed = rules(), {c[0] for c in lines}
    errors += [f"{r}: no line" for r in spec if r not in listed]
    errors += [f"{r}: no such rule" for r in sorted(listed - set(spec))]
    text = "".join(p.read_text(encoding="utf-8") for p in PENDING.glob("*.e"))
    errors += [f"no program uses {name}" for name, form in FORMS.items() if not form.search(text)]
    errors += [f"{p.name}: no line names it" for p in PENDING.glob("*.e") if p.name not in used]
    print(f"{len(spec)} rules, {len(lines)} lines: " + ", ".join(f"{states[s]} {s}" for s in STATES))
    print("rows of library.e that no line names: " + ", ".join(sorted(library - named)))
    print("\n".join(errors) or "no errors")
    return bool(errors)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
