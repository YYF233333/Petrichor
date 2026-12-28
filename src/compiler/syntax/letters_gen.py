"""Writes the characters that a name can have (spec 01 §1.3.1) for the lexer, from the tables of
lean/Grammar/Letters.lean, which tests/grammar/letters.py holds to those of Godot.
"""

import pathlib
import re


def generate(letters_path, out_path):
    lines = []
    for name, rows in re.findall(r"def (\w+) : [^\n]*:= #\[(.*?)\]\n", pathlib.Path(letters_path).read_text(encoding="utf-8"), re.S):
        ranges = [(int(first, 16), int(last, 16)) for first, last in re.findall(r"\(0x(\w+), 0x(\w+)\)", rows)]
        if any(b[0] <= a[1] for a, b in zip(ranges, ranges[1:])):
            raise SystemExit(f"letters_gen.py: the ranges of {name} are not in order")
        lines += [f"constexpr CharacterRange {name.upper()}[] = {{", *(f"\t{{ {a:#x}, {b:#x} }}," for a, b in ranges), "};"]
    if [line.split()[2] for line in lines if line.startswith("constexpr")] != ["STARTS[]", "CONTINUES[]"]:
        raise SystemExit(f"letters_gen.py: {letters_path} has not the two tables")
    out = pathlib.Path(out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
