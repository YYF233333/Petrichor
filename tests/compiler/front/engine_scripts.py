"""Compares the members of GDScript classes that the tests read from the text
(gdscript_members.cpp) with those that the engine tells of the compiled scripts
(engine_scripts.gd). To be run in a copy of the project, as the engine imports into it:

    godot --headless --path <copy> --import
    godot --headless --path <copy> --script tests/compiler/front/engine_scripts.gd -- <engine.txt>
    PETRICHOR_FRONT_SCRIPTS=<copy> tests/compiler/bin/compiler_tests
    python tests/compiler/front/engine_scripts.py <engine.txt> build/tests/scripts/<name>.txt

Of a script that the text does not tell in full, the members that it tells have to be the
engine's. Exits with 1 if there is a difference.

A script that the engine does not compile is not compared, and the last lines name the
folders of those. With Godot 4.8 and the submodules of 2026-12-23 that is 84 of 328, all in
Ring: 83 of the add-on shaderV, whose functions 4.8 refuses with "Not all code paths return a
value", and main.gd, which preloads a C# file and so needs the .NET edition. For these files
nobody has checked what the text tells.
"""

import collections
import pathlib
import sys


def scripts(path):
    found = {}
    for line in pathlib.Path(path).read_text(encoding="utf-8").splitlines():
        if line.startswith("script "):
            lines = found[line[7:]] = []
        elif line:
            lines.append(line)
    return found


def main():
    engine, text = map(scripts, sys.argv[1:3])
    counts, refused, different = collections.Counter(), collections.Counter(), False
    for name in sorted(engine.keys() | text.keys()):
        theirs, ours = engine.get(name, ["not there"]), text.get(name, ["not there"])
        if theirs == ["not compiled"]:
            refused[name.rpartition("/")[0]] += 1
            continue
        partial = "partial" in ours
        ours = [line for line in ours if line != "partial"]
        counts["scripts in part" if partial else "scripts in full"] += 1
        counts["members"] += len(theirs)
        counts["of them told by the text"] += len(ours)
        missing, wrong = sorted(set(theirs) - set(ours)), sorted(set(ours) - set(theirs))
        if wrong or missing and not partial:
            different = True
            print(name)
            for line in missing:
                print("  engine:", line)
            for line in wrong:
                print("  text:  ", line)
    print(", ".join(f"{count} {what}" for what, count in counts.items()))
    if refused:
        print(f"{sum(refused.values())} not compared, since the engine does not compile them:")
        for folder, count in sorted(refused.items()):
            print(f"  {count} in {folder}")
    return different


sys.exit(main())
