"""Holds the letters of lean/Grammar/Letters.lean to those of Godot, and writes them.

    python tests/grammar/letters.py GODOT [--write]

Asks Godot's `String.is_valid_unicode_identifier()` for each character that is not of ASCII whether a name can begin with it
and go on with it (spec 01 §1.3.1). Fails if the tables of the file say otherwise.
"""

import pathlib
import re
import sys
import tempfile

import reader

sys.path.insert(0, str(reader.ROOT / "tools"))
from ask_godot import ask

FILE = reader.ROOT / "lean" / "Grammar" / "Letters.lean"
SCRIPT = """static func f():
	var found := ""
	for before: String in ["", "a"]:
		var first := -1
		for n in range(128, 0x110001):
			var is_one := n < 0x110000 and (n < 0xD800 or n > 0xDFFF) and (before + char(n)).is_valid_unicode_identifier()
			if is_one and first < 0:
				first = n
			elif not is_one and first >= 0:
				found += "%x-%x " % [first, n - 1]
				first = -1
		found += "|"
	return found
"""
TEXT = """/-
The characters that a name can have and that are not of ASCII: spec 01 §1.3.1. From the first to the last of each pair they
have the property XID_Start or XID_Continue of Unicode 18.0. Written by tests/grammar/letters.py from what Godot 4.8 takes,
whose table has the same source (core/string/char_range.cpp).
-/

module

public section

namespace Grammar

/-- XID_Start -/
def starts : Array (UInt32 × UInt32) := #[
  {}]

/-- XID_Continue -/
def continues : Array (UInt32 × UInt32) := #[
  {}]

end Grammar
"""


def main(godot, write):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as folder:
        answer = ask(godot, [SCRIPT], pathlib.Path(folder))["answers"][SCRIPT][0]
    tables = [[tuple(int(end, 16) for end in pair.split("-")) for pair in table.split()] for table in answer.strip('"').split("|")[:2]]
    print("a name begins with {} characters in {} ranges, and goes on with {} in {}".format(*(n for t in tables for n in (sum(b - a + 1 for a, b in t), len(t)))))
    if write:
        rows = [",\n  ".join(", ".join(f"(0x{a:x}, 0x{b:x})" for a, b in t[n : n + 6]) for n in range(0, len(t), 6)) for t in tables]
        FILE.write_text(TEXT.replace("{}", rows[0], 1).replace("{}", rows[1], 1), encoding="utf-8", newline="\n")
    found = [[(int(a, 16), int(b, 16)) for a, b in re.findall(r"\(0x(\w+), 0x(\w+)\)", part)] for part in FILE.read_text(encoding="utf-8").split("def ")[1:]]
    print("the tables say the same" if found == tables else "the tables say otherwise")
    return found != tables


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], "--write" in sys.argv))
