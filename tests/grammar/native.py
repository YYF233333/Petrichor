"""Compares the parser in C++, which the editor asks first, with chapter 1 in Lean: whether each takes a source.

    python tests/grammar/native.py [COUNT [SEED [PROGRAM]]]

PROGRAM is `case_reports` (`scons case_reports`), of which only the parser speaks here. The sources are

- the programs of tests/cases, and COUNT (6000) copies of these and of tests/compiler/syntax-inputs, each damaged in one
  place as damaged.py does;
- what can stand at the head of a file, three lines of it in any order, and two statements or members behind one another, in a
  line and in two, in each kind of body;
- the trees of back.py with up to 3 nodes: expressions, types, patterns, simple statements and members;
- the same as many levels deep as levels.py says that a source can be, and one level more.

What only one of the two refuses is listed by the message or by the clause, and fails the run, but for `OTHER`.

What it cannot notice: a tree or a place that differs where both agree, and a mistake that both make.
"""

import collections
import itertools
import pathlib
import random
import re
import subprocess
import sys
import tempfile

import back
import cases
import damaged
import levels
import reader

PROGRAM = reader.ROOT / "tests" / "compiler" / "bin" / ("case_reports.exe" if sys.platform == "win32" else "case_reports")
# Of other chapters: which annotations there are and where they stand (2.5), two accessors for one direction (2.2.4a), an
# accessor that is `async` (2.2.4), `super(...)` outside of a method (2.6.3.3a). A group in a struct or an interface is an
# annotation there, on what does not take it.
OTHER = re.compile(r"annotation\b|undeclared\b|twice: The property already has|misplaced: \"[sg]et\" cannot be async|misplaced: \"super\(\)\" calls|"
                   r"misplaced: @export_\w+ can only stand in a class")


def native(program, sources):
    """The errors of each source, `CODE: MESSAGE`."""
    with tempfile.TemporaryDirectory() as folder:
        projects = pathlib.Path(folder, "projects")
        projects.write_bytes(b"".join(b"project %d\nfile %d a.pet\n%s\n" % (n, len(source), source) for n, source in enumerate(sources)))
        said = subprocess.run([program, projects], capture_output=True, check=True, cwd=reader.ROOT).stdout.decode(errors="replace")
    found, done = [[] for _ in sources], 0
    for line in said.split("\n"):
        kind, *fields = line.split("\t")
        done += kind == "done"
        if kind == "report":
            found[int(fields[0])].append(f"{fields[5]}: {fields[6]}")
    assert done == len(sources), (done, len(sources))
    return found


IGNORE, REGION, GROUP = '@warning_ignore("x")', '@warning_ignore_start("x")', '@export_group("g")'
HEAD = ["class_name A", "extends A", '"doc"', "@tool", "@abstract", "@export", "pass", IGNORE, REGION, GROUP]
BEHIND = ["", "func f()\n", "func f(): pass\n", "class C: pass\n", "var a\n", "implements I\n"]
STATEMENTS = ["pass", "if a: pass", '"doc"', "x = func(): pass", "match a:\n\t\t1: pass", "func(): pass", ";", "var a", IGNORE, REGION]
BODIES = ["func f():\n\t{}\n", "func f(): {}\n", "var f = func():\n\t{}\n", "var f = func(): {}\n", "var f:\n\tget: {}\n", "func f():\n\tif q: {}\n",
          "func f():\n\tmatch q:\n\t\t{}\n"]
MEMBERS = ["pass", '"doc"', "var a", "var a: int = 1", "var a: get = f", "var a:\n\t\tget = f", "var a:\n\t\tget: return 1", "pub var a", "static var a", "@readonly var a: int", "@export var a",
           "func f()", "func f(): pass", "func f\n(): pass", "async func f(): pass", "static func f(): pass", "@abstract func f()", "signal s", "const A = 1", "enum E {}", "enum E\n{}", "class C: pass",
           "struct D: var q", "interface I: func f()", "extends B", "implements I", "class_name Q", IGNORE + " var a", IGNORE + " func f()", REGION, GROUP]


def lines():
    for n in range(1, 4):
        for head, tail in itertools.product(itertools.product(HEAD, repeat=n), BEHIND):
            yield "\n".join(head) + "\n" + tail
    for body, a, b, between in itertools.product(BODIES, STATEMENTS, STATEMENTS, ("; ", ";; ", " ", "\n\t")):
        yield body.format(a + between + b)
    for kind, a, b in itertools.product(("class", "struct", "interface"), MEMBERS, ["", *MEMBERS]):
        for form in "{} X: {}; {}\n", "{} X:\n\t{}; {}\n", "{} X:\n\t{}\n\t{}\n", "{} X: {}\n\t{}\n", "{} X: {}\n{}\n":
            yield form.format(kind, a, b)


def written(count, seed):
    """(where it comes from, source)"""
    rng = random.Random(seed)
    programs = [(name, source) for name, source, _ in cases.programs()]
    yield from programs
    files = [source for _, source in programs] + [f.read_bytes() for f in sorted((reader.ROOT / "tests" / "compiler" / "syntax-inputs").rglob("*.pet"))]
    files = [f for f, read in zip(files, reader.sources(files)) if not reader.refused(read)]
    small = [f for f in files if 40 < len(f) < 4000]
    for n in range(count):
        source, at = damaged.damage(rng.choice(small), files, rng)
        line = source[source.rfind(b"\n", 0, at) + 1 :].split(b"\n")
        yield " / ".join(part.decode(errors="replace").strip() for part in line[:2]), source
    yield from ((repr(source), source.encode()) for source in lines())
    for make, (place, _) in back.PLACES.items():
        for size in 1, 2, 3:
            for text, _ in make(size):
                yield text, place.replace("{}", text).encode()
    for make, lower in levels.LOWER.items():
        shown = [text for size in (1, 2, 3) for text, _ in make(size)]
        shown = rng.sample(shown, min(len(shown), 400))
        for text, got in zip(shown, reader.lines([lower(text, 1) + "\n" for text in shown])):
            if not got.startswith("!"):
                own = levels.below(back.nested(got)) - 1
                for more in 0, 1:
                    yield f"{text}, {levels.LIMIT + more} levels", (lower(text, levels.LIMIT - own + more) + "\n").encode()


def main(count=6000, seed=1, program=PROGRAM):
    found = []
    for name, source in written(int(count), int(seed)):
        try:
            found.append((name, source.decode()))
        except UnicodeDecodeError:
            continue
    ours = reader.lines([source for _, source in found])
    listed = collections.defaultdict(list)
    for (name, _), lean, theirs in zip(found, ours, native(program, [source.encode() for _, source in found])):
        clause, syntax = reader.refused(lean), [error for error in theirs if not OTHER.match(error)]
        if clause and not theirs:
            listed["only Lean refuses", " ".join(lean.split(" ")[3:])].append(name)
        elif syntax and not clause:
            listed["only C++ refuses", re.sub(r'"[^"]*"', '"…"', syntax[0])].append(name)
    print(f"{len(found)} sources, {sum(map(len, listed.values()))} that only one of the two refuses")
    for (which, why), names in sorted(listed.items(), key=lambda l: (l[0][0], -len(l[1]))):
        print(f"{which}, {len(names)}: {why}")
        for name in names[:4]:
            print("    " + name[:150])
    return bool(listed)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(*sys.argv[1:]))
