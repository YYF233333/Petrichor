"""Holds chapter 1 in Lean to the marks of tests/cases.

    python tests/grammar/cases.py

A program with a mark of a code in `CODES`, those of tests/front/diagnostics.txt that are about syntax, is refused,
and any other is read, but for `OTHER`. Where a
program is refused at another place than its mark, that is listed and no failure: the marks stand at what has to
change, and a refusal at the first word up to which no source can begin.
"""

import pathlib
import re
import sys

import reader

sys.path.insert(0, str(reader.ROOT / "tests" / "cases"))
import index

CODES = {"encoding", "character", "string_open", "escape", "number", "bracket", "indent", "nesting", "expected", "misplaced", "param_order",
         "dict_style", "rest_place", "dangling_else", "super_value", "twice"}
# Marks of these codes, and of `annotation` at `@abstract`, that are no matter of chapter 1.
OTHER = {"ch1/refused.pet:63": "two accessors for one direction, 2.2.4a", "ch2/parts.pet:1": "parameters of `_static_init`, 2.2",
         "ch2/forms.pet:1": "`@abstract` in a struct, 2.5"}
MARK = re.compile(r"  #! (\w+) at `([^`]*)`")


def programs():
    """[name, bytes, [(first byte, last byte, code)]] of each program."""
    for path in index.files():
        for n, (_, text) in enumerate(index.parts(path), 1):
            encoding, end, bom = "utf-8", "\n", b""
            if "#> written in Latin-1" in text:
                encoding = "latin-1"
            if "#> written with CR LF" in text:
                end, bom = "\r\n", b"\xef\xbb\xbf"
            plain, marks = b"", []
            for line in text.split("\n"):
                code = MARK.sub("", line)
                for kind, piece in MARK.findall(line):
                    at = len(bom) + len(plain) + len(code[: code.index(piece)].encode(encoding))
                    marks.append((at, at + len(piece.encode(encoding)), kind))
                plain += (code + end).encode(encoding)
            yield f"{path.relative_to(index.HERE).as_posix()}:{n}", bom + plain[: -len(end)], marks


def main():
    found = list(programs())
    results = reader.sources([source for _, source, _ in found])
    count, wrong = {}, False
    for (name, source, marks), result in zip(found, results):
        ours, theirs = reader.refused(result), [m for m in marks if m[2] in CODES or m[2] == "annotation" and source[m[0] : m[1]] == b"abstract"]
        if ours and theirs:
            inside = any(a <= ours[0] <= b for a, b, _ in theirs)
            kind = "refused where marked" if inside else "refused elsewhere"
        else:
            kind = "refused without a mark" if ours else "read with a mark" if theirs else "read"
        chapter = name[:3]
        count[chapter, kind] = count.get((chapter, kind), 0) + 1
        wrong |= kind == "refused without a mark" or kind == "read with a mark" and name not in OTHER
        if kind not in ("read", "refused where marked"):
            print(f"{name}: {kind}: {result[:150] if ours else ''} {[(c, source[a:b].decode('utf-8', 'replace')[:40]) for a, b, c in theirs]}")
    for (chapter, kind), n in sorted(count.items()):
        print(f"{chapter} {kind}: {n}")
    return wrong


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
