"""The numbered rules of docs/spec chapters 2 to 7, for the tables that have a
line for each."""

import pathlib
import re

SPEC = pathlib.Path(__file__).resolve().parents[1] / "docs" / "spec"


def rules():
    """The number of every numbered item, and of every section without items or subsections."""
    found = []
    for path in sorted(SPEC.glob("0[2-7]-*.md")):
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
