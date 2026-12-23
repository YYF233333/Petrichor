"""Holds chapter 1 in Lean to the marks of tests/cases.

    python tests/grammar/cases.py

A program with a mark of a code that the parser reports (tests/front/diagnostics.txt, "found by")
is refused, any other is read. The mark that the first refusal has to lie in is compared, too: which
error is the first follows from the text only where a program has one. Lists each difference.
"""

import pathlib
import re
import sys

import reader

sys.path.insert(0, str(reader.ROOT / "tests" / "cases"))
import index

CODES = {l.split(" | ")[0] for l in (reader.ROOT / "tests/front/diagnostics.txt").read_text(encoding="utf-8").splitlines()
         if re.match(r"\w+ \| \w+ \| [^|]*parser", l)}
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
    count = {}
    for (name, source, marks), result in zip(found, results):
        ours, theirs = reader.refused(result), [m for m in marks if m[2] in CODES]
        if ours and theirs:
            inside = any(a <= ours[0] <= b for a, b, _ in theirs)
            kind = "refused where marked" if inside else "refused elsewhere"
        else:
            kind = "refused without a mark" if ours else "read with a mark" if theirs else "read"
        chapter = name[:3]
        count[chapter, kind] = count.get((chapter, kind), 0) + 1
        if kind not in ("read", "refused where marked"):
            print(f"{name}: {kind}: {result[:150] if ours else ''} {[(c, source[a:b].decode('utf-8', 'replace')[:40]) for a, b, c in theirs]}")
    for (chapter, kind), n in sorted(count.items()):
        print(f"{chapter} {kind}: {n}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
