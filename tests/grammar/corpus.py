"""Reads whole projects by chapter 1 in Lean, and lists what is refused.

    python tests/grammar/corpus.py [FOLDER ...]

Without a folder it reads the .pet files of tests/compiler/syntax-inputs, which are translations of
real GDScript projects. In another folder it reads .pet and .gd files. For GDScript a refusal is no
mistake by itself: the clauses it is counted under are where the languages differ, or where the
chapter is wrong.
"""

import collections
import pathlib
import sys

import reader


def main(folders):
    files = [f for folder in folders for ending in ("*.pet", "*.gd") for f in sorted(pathlib.Path(folder).rglob(ending))]
    clauses = collections.defaultdict(list)
    for file, result in zip(files, reader.paths(files)):
        if refusal := reader.refused(result):
            clauses[refusal[1]].append((file, result))
    print(f"{len(files)} files, {sum(map(len, clauses.values()))} refused")
    for clause, found in sorted(clauses.items(), key=lambda c: -len(c[1])):
        print(f"{clause}: {len(found)}")
        for file, result in found[:12]:
            _, _, place, _, why = result.split(" ", 4)
            line = file.read_text(encoding="utf-8", errors="replace").split("\n")[int(place.split(":")[0]) - 1]
            print(f"  {file.as_posix()}:{place} {why}: {line.strip()[:110]}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(sys.argv[1:] or [reader.ROOT / "tests" / "compiler" / "syntax-inputs"])
