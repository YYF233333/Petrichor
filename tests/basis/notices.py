"""Shows that the build notices what changes around lean/Basis.

    python tests/basis/notices.py

Lake builds a module again only for inputs that it knows, so an answer of Godot
or a clause of the spec could change and the build still say success. Each trial
here changes one thing, builds, expects the refusal that is named, and puts the
file back. Builds twelve times, a few minutes in all; not a part of the build.
What the commands of Basis/Form.lean refuse by themselves is tried in
lean/Basis/Refuses.lean with every build.
"""

import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
BASIS = ROOT / "lean" / "Basis"
ANSWERS, RULES, PRINCIPLES = BASIS / "godot-4.8.json", ROOT / "tests" / "cases" / "rules.txt", ROOT / "docs" / "principles.md"
CONVERT, BEHAVIORS = BASIS / "Convert.lean", BASIS / "Behaviors.lean"
STRAY, TOP = BASIS / "Stray.lean", ROOT / "lean" / "Basis.lean"
QUESTION = json.dumps("static func g(a: bool):\n\tvar b: int = a\n\treturn b\n")


def build():
    done = subprocess.run(["lake", "build", "Basis"], cwd=ROOT / "lean", capture_output=True, encoding="utf-8", errors="replace",
                          creationflags=0x4000 if os.name == "nt" else 0)
    return done.returncode, done.stdout + done.stderr


def swap(old, new):
    def change(text):
        assert text.count(old) == 1, f"{old!r} stands {text.count(old)} times"
        return text.replace(old, new)
    return change


def trials():
    """What changes, in which files, and what the build has to say."""
    clause = next(line for line in RULES.read_text(encoding="utf-8").splitlines() if line.startswith("2.6.1a "))
    print_ = clause.split()[1]
    yield "an answer of Godot is another one", {ANSWERS: swap(QUESTION + ': ["compiles"', QUESTION + ': ["refused"')}, 'Godot gives "refused" and not "compiles"'
    yield "an answer of Godot is gone", {ANSWERS: swap(QUESTION, '"another question"')}, "Godot has not been asked this"
    yield "the text of a clause has changed", {RULES: swap(clause, clause.replace(print_, "0" * 12))}, "2.6.1a reads differently"
    yield "a clause is new", {RULES: swap(clause, clause + "\n2.6.1zz 000000000000 new")}, "2.6.1zz has no reasons"
    yield "a clause is gone", {RULES: swap(clause + "\n", "")}, "the spec has no 2.6.1a"
    yield "a principle is gone", {PRINCIPLES: swap("- 4.22 ", "- 4.29 ")}, "docs/principles.md has no 4.22"
    yield "a choice names no rule", {CONVERT: swap("bears := [`Basis.nullableRule]", "bears := []")}, "Basis.layer_stays names no rule that it bears on"
    yield "a choice bears on one more rule", {CONVERT: swap("bears := [`Basis.nullableRule]", "bears := [`Basis.nullableRule, `Basis.tableRule]")}, "Basis.table_determined does not list it"
    yield "an answer stands for no rule", {BEHAVIORS: swap("shown by WeakRefs", "shown by IntWraps")}, "no behavior says what Basis.Godot.WeakRefs stands for"
    yield "a module that nothing imports", {STRAY: lambda _: "axiom stray : False\n"}, "Basis.lean does not import Basis.Stray"
    yield "an axiom written by hand", {STRAY: lambda _: "axiom stray : False\n", TOP: swap("import Basis.Audit\n", "import Basis.Audit\nimport Basis.Stray\n")}, "stray is an axiom"


def counts():
    """tools/claims.py goes on where #audit does not ask for a section yet."""
    before = TOP.read_bytes()
    try:
        TOP.write_text(re.sub(r'(^#audit .*) "[^"]+"', r"\1", before.decode("utf-8"), flags=re.M), encoding="utf-8", newline="\n")
        done = subprocess.run([sys.executable, ROOT / "tools" / "claims.py"], capture_output=True, encoding="utf-8", check=False)
    finally:
        TOP.write_bytes(before)
    if done.returncode == 0 and "\npartly: " in done.stdout:
        print("counted: a section that is not whole")
        return 0
    print("NOT COUNTED: a section that is not whole\n" + (done.stdout + done.stderr)[-1500:])
    return 1


def main():
    code, said = build()
    if code:
        print("the build fails before anything has changed:\n" + said[-2000:])
        return 1
    failed = counts()
    for what, changes, expected in trials():
        before = {path: path.read_bytes() if path.exists() else None for path in changes}
        try:
            for path, change in changes.items():
                path.write_text(change(before[path].decode("utf-8") if before[path] is not None else ""), encoding="utf-8", newline="\n")
            code, said = build()
        finally:
            for path, data in before.items():
                path.unlink() if data is None else path.write_bytes(data)
        noticed = code != 0 and expected in said
        failed += not noticed
        print(f"{'refused' if noticed else 'NOT NOTICED'}: {what}", flush=True)
        if not noticed:
            print(f"  expected `{expected}`, exit {code}:\n{said[-1500:]}")
    code, said = build()
    print("and builds again with everything back" if code == 0 else "does not build again:\n" + said[-2000:])
    return bool(failed or code)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
