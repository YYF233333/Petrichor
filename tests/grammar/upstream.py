"""Reads Godot's own tests of GDScript by chapter 1 in Lean.

    python tests/grammar/upstream.py FOLDER

FOLDER holds modules/gdscript/tests/scripts of a Godot source. Beside each script there is a file with what its run gives, so
it is known which of them Godot's parser takes. Lists by clause those that it takes and the function refuses, and those
that it refuses for their syntax and the function reads.
"""

import collections
import pathlib
import sys

import reader


def main(folder):
    scripts = [p for p in sorted(pathlib.Path(folder).rglob("*.gd")) if p.with_suffix(".out").exists()]
    groups, count = collections.defaultdict(list), collections.Counter()
    for path, result in zip(scripts, reader.paths(scripts)):
        out = path.with_suffix(".out").read_text(encoding="utf-8").split("\n")
        theirs, ours = out[0] == "GDTEST_PARSER_ERROR", reader.refused(result)
        count[theirs, bool(ours)] += 1
        name = path.relative_to(folder).as_posix()
        if ours and not theirs:
            line = int(result.split(" ")[2].split(":")[0])
            code = path.read_text(encoding="utf-8").split("\n")[line - 1].strip()
            groups[f"{ours[1]} refuses what Godot takes"].append(f"{name}:{line}: {' '.join(result.split(' ')[4:])}: {code[:90]}")
        elif theirs and not ours:
            groups["Godot refuses what is read here"].append(f"{name}: {out[1][:110]}")
    print(f"{len(scripts)} scripts: both take {count[False, False]}, both refuse {count[True, True]}, "
          f"only Godot takes {count[False, True]}, only the function {count[True, False]}")
    for what, found in sorted(groups.items()):
        print(f"{what}: {len(found)}")
        for line in found:
            print("  " + line)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(sys.argv[1])
