"""Holds chapter 1 in Lean to what Godot answered about words, lines and forms.

    python tests/grammar/engine.py [--write]

Reads each script of lean/Basis/EngineLexical.lean and EngineRanks.lean, whose answers stand in lean/Basis/godot-4.8.json, by `Grammar.read`.
engine.txt lists each one that only one of the two takes, with the clause of spec 01 that says so, or `other`: Godot refuses it
for something that is no matter of syntax. A script that is not on the list, or is there and no longer differs, fails the run.
`--write` adds what is missing with `?` in place of the clause.
"""

import json
import os
import pathlib
import subprocess
import sys
import tempfile

import reader

LEAN = reader.ROOT / "lean"
LIST = pathlib.Path(__file__).with_name("engine.txt")


def scripts():
    with tempfile.TemporaryDirectory() as folder:
        asked = pathlib.Path(folder) / "asked.txt"
        for name in ("EngineLexical", "EngineRanks"):
            subprocess.run(["lake", "env", "lean", str(LEAN / "Basis" / f"{name}.lean")], cwd=LEAN, env={**os.environ, "BASIS_ASK": str(asked)}, check=True)
        return list(dict.fromkeys(json.loads(line) for line in asked.read_text(encoding="utf-8").splitlines()))


def main(write):
    answers = json.loads((LEAN / "Basis" / "godot-4.8.json").read_text(encoding="utf-8"))["answers"]
    # A script that writes a file asks about that file.
    codes = [code for code in scripts() if "FileAccess" not in code]
    listed = {}
    for line in LIST.read_text(encoding="utf-8").splitlines() if LIST.exists() else []:
        if line and line[0] != "#":
            clause, _, code = line.partition(" ")
            listed[json.loads(code)] = clause
    wrong, differ = 0, []
    for code, mine in zip(codes, reader.sources(codes)):
        said, *printed = answers[code]
        why = " | ".join(filter(None, printed))
        if (said == "refused") != bool(reader.refused(mine)):
            differ.append(code)
            if code not in listed:
                wrong += 1
                print(f"{'only we refuse' if said != 'refused' else 'only Godot refuses'}: {code!r}\n  " + (why.split(" | ")[0] if said == "refused" else mine))
                listed[code] = "?"
    gone = [code for code in listed if code not in differ]
    for code in gone:
        print(f"no longer different: {code!r}")
    print(f"{len(codes)} scripts, {len(differ)} that one of the two refuses, {wrong} not listed, {len(gone)} gone")
    if write:
        head = LIST.read_text(encoding="utf-8").split("\n\n")[0] + "\n\n" if LIST.exists() else ""
        LIST.write_text(head + "".join(f"{clause} {json.dumps(code, ensure_ascii=False)}\n" for code, clause in listed.items() if code in differ), encoding="utf-8", newline="\n")
    return bool(wrong or gone)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main("--write" in sys.argv))
