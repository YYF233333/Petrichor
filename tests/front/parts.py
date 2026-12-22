"""Checks tests/front/parts.txt: every rule of the three tables that the checker
answers for is in one part.

    python tests/front/parts.py [part]     (with a part, lists its rules)
"""

import collections
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).parent
LEAN = HERE.parents[1] / "lean" / "Front"


def rows(path, cells):
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            found = [c.strip() for c in line.split(" | ")]
            if len(found) == cells:
                yield found


def lines():
    """(table, rule, text) of every line that the checker answers for."""
    text = (HERE / "diagnostics.txt").read_text(encoding="utf-8")
    codes, rest = text.split("## Rules")
    finder = {c[0]: c[2] for c in (l.split(" | ") for l in codes.splitlines() if l.count(" | ") == 5)}
    for line in rest.split("## No diagnostic")[0].splitlines()[1:]:
        cells = [c.strip() for c in line.split(" | ")]
        if len(cells) == 4 and not line.startswith("#") and any(finder[c] != "parser" for c in cells[2].split(", ")):
            yield "d", cells[0], line
    for rule, what, asks in rows(HERE / "questions.txt", 3):
        if asks != "outside":
            yield "q", rule, f"{rule} | {what} | {asks}"
    for cells in rows(HERE.parent / "core-e" / "pending" / "methods.txt", 4):
        yield "m", cells[0], " | ".join(cells)


def main(only=None):
    parts = {c[0]: c for c in rows(HERE / "parts.txt", 3) if c[1] not in ("d", "q", "m")}
    rules, errors, used = [], [], collections.Counter()
    for part, table, names in rows(HERE / "parts.txt", 3):
        if table in ("d", "q", "m"):
            if part not in parts:
                errors.append(f"no part {part}")
            for name in names.split(", "):
                number, _, words = name.partition(" ")
                rules.append((part, table, number, words))
    count = collections.Counter()
    for table, rule, text in lines():
        fit = [r for r in rules if r[1] == table and (rule + ".").startswith(r[2] + ".") and r[3] in text]
        best = max(((bool(r[3]), len(r[2])) for r in fit), default=None)
        chosen = {r for r in fit if (bool(r[3]), len(r[2])) == best}
        used.update(chosen)
        owners = sorted({r[0] for r in chosen})
        if len(owners) != 1:
            errors.append(f"{' and '.join(owners) or 'no part'}: {table} {text}")
        else:
            count[owners[0], table] += 1
            if only == owners[0]:
                print(table, text)
    errors += [f"fits no line: {' '.join(r)}" for r in rules if r not in used]
    errors += [f"stands twice: {' '.join(r)}" for r, n in collections.Counter(rules).items() if n > 1]
    if not only:
        for part, (_, module, _) in parts.items():
            there = "" if (LEAN / f"{module}.lean").exists() else "  (no module yet)"
            print(f"{part:13}" + "".join(f"{count[part, t]:4} {t}" for t in "dqm") + there)
    print("\n".join(errors) or "no errors")
    return bool(errors)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(*sys.argv[1:]))
