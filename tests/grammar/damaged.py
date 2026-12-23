"""Compares chapter 1 in Lean with Godot's own parser on damaged GDScript.

    python tests/grammar/damaged.py GODOT FOLDER [SEED [COUNT]]

Takes the .gd files below FOLDER, damages COUNT copies (6000) in one place each, a word dropped, doubled,
swapped with the next, replaced by one of another file, or put on a line of its own, and asks for each whether it is
syntax: `grammar trees` and Godot. Godot tells a syntax error and a later one apart by a class that is
appended: only where its parser was content does the analyzer miss the base of that class.

What only the languages differ in is left out by the messages of `OTHER`, and counted. What is left is listed
by Godot's message or by the clause.

What it cannot notice: forms that GDScript does not have, a tree that differs where both read the source,
and an error behind one that is no matter of syntax, since Godot names only the first.
"""

import collections
import pathlib
import random
import re
import sys
import tempfile

import changes
import reader

sys.path.insert(0, str(reader.ROOT / "tools"))
import ask_godot

PROBE = "\nclass ZzProbe extends ZzMissing: pass\n"
CONTENT = re.compile(r"Could not (find|resolve) (base|super) class|Could not find class|Could not resolve class")
# Said by Godot's parser, but no matter of chapter 1: names, annotations by their meaning, and where a statement may stand.
OTHER = re.compile(
    r"has the same name as|There is already a|[Aa]nnotation \"|annotation \"|outside of a loop|outside a loop|Constructor cannot|cannot be accessed|"
    r"is visually similar|cannot be overridden|only be used|Cannot use a variable bind|already|can only have one|Expected a loop|"
    r"must be (a|the)|\"class_name\" isn't allowed|Rest pattern|Unreachable|Pattern .* unused|Cannot call the parent|\"yield\"")


def damage(source, others, rng):
    """The source with one change of a word, and where."""
    words = changes.words(source)
    n = rng.randrange(len(words) - 1)
    (a, b), (c, d) = words[n], words[n + 1]
    way = rng.randrange(5)
    if way == 0:
        return source[:a] + source[b:], a
    if way == 1:
        return source[:b] + b" " + source[a:b] + source[b:], a
    if way == 2:
        return source[:a] + source[c:d] + source[b:c] + source[a:b] + source[d:], a
    if way == 3:
        other = rng.choice(others)
        first, last = rng.choice(changes.words(other))
        return source[:a] + other[first:last] + source[b:], a
    line = source.rfind(b"\n", 0, a) + 1
    blanks = re.match(rb"[ \t]*", source[line:])[0]
    return source[:b] + b"\n" + blanks + source[b:].lstrip(b" \t"), a


def ask(godot, sources):
    """For each whether Godot takes its syntax, or None where it does not say, and its first message."""
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as work:
        answers = ask_godot.ask(godot, [s + PROBE for s in sources], pathlib.Path(work))["answers"]
    for source in sources:
        said = answers[source + PROBE][1]
        first = said.split(" | ")[0].removeprefix("Parse Error: ")
        yield (True if CONTENT.search(said) else None if OTHER.search(first) else False), first


def main(godot, folder, seed=1, count=6000):
    rng = random.Random(int(seed))
    files = [f.read_bytes().replace(b"\r\n", b"\n") for f in sorted(pathlib.Path(folder).rglob("*.gd"))]
    files = [f for f, r in zip(files, reader.sources(files)) if len(f) > 40 and not reader.refused(r)]
    small = [f for f in files if len(f) < 4000]
    damaged, lines = [], []
    while len(damaged) < int(count):
        new, at = damage(rng.choice(small), files, rng)
        try:
            damaged.append(new.decode())
            lines.append(" / ".join(new[new.rfind(b"\n", 0, at) + 1 :].decode().split("\n")[:2]))
        except UnicodeDecodeError:
            pass
    ours = reader.sources(damaged)
    counted, listed = collections.Counter(), collections.defaultdict(list)
    for source, line, mine, (theirs, said) in zip(damaged, lines, ours, ask(godot, damaged)):
        read = not reader.refused(mine)
        kind = "no answer" if theirs is None else "the same" if theirs == read else "only Godot reads" if theirs else "only we read"
        counted[kind] += 1
        if kind.startswith("only"):
            why = said if read else " ".join(mine.split(" ")[3:])
            listed[kind, re.sub(r'"[^"]*"', '"…"', why)].append(line.strip())
    print(f"{len(files)} files, {len(damaged)} damaged: " + ", ".join(f"{k} {n}" for k, n in counted.most_common()))
    for (kind, why), found in sorted(listed.items(), key=lambda l: (l[0][0], -len(l[1]))):
        print(f"{kind}, {len(found)}: {why}")
        for line in found[:3]:
            print("    " + line[:140])


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(*sys.argv[1:])
