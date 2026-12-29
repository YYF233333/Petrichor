"""Runs cases in Godot as GDScript and compares what they print.

    python tests/cases/godot.py GODOT [WORK [NAME...]]

GODOT is the executable of the engine, WORK a directory for a project of its own,
which is made if it is not there. Without one it is in build/ and goes at the
end. NAME is the name of a file without `.pet`. Without names all of these run:

- `scripts/NAME.pet`, by the GDScript text in `scripts/gdscript/NAME.gd`.
- `*/tables*.pet`, whose own text is GDScript once each `@reflect` is taken out.
- the cases of `ch*/NAME.pet` that `NAME.gd` beside it has too. There each is a program
  behind the first line of the case.

Every case has to print what it shows, up to its first program error. What
Godot does at an error is another matter. Exits with 1 if something differs
or nothing runs.
"""

import pathlib
import re
import subprocess
import sys
import tempfile

import index

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.append(str(ROOT / "tests" / "exec"))  # Behind this folder, as both have a run.py.
from project_jobs import without_console

MARK = "--- step "


def programs():
    """The name of the file, that of the program, its GDScript text and its .pet text, for each."""
    for path in sorted(HERE.glob("scripts/*.pet")):
        yield path.stem, path.stem, (HERE / "scripts" / "gdscript" / f"{path.stem}.gd").read_text(encoding="utf-8"), path.read_text(encoding="utf-8")
    for path in sorted(HERE.glob("*/tables*.pet")):
        text = path.read_text(encoding="utf-8")
        yield path.stem, path.stem, re.sub(r"^@reflect ", "", text, flags=re.M), text
    for path in sorted(HERE.glob("ch*/*.gd")):
        cases = {part.partition("\n")[0]: part for _, part in index.parts(path.with_suffix(".pet"))}
        for part in re.split(r"^(?=#> )", path.read_text(encoding="utf-8"), flags=re.M)[1:]:
            title = part.partition("\n")[0]
            if title not in cases:
                sys.exit(f"{path.stem}.pet has no case `{title}`")
            yield path.stem, f"{path.stem} | {title[3:]}", part, cases[title]


def shown(text):
    """[[(step, [line])]]: the steps of each case with what they show."""
    cases = []
    for line in text.splitlines():
        if line.startswith("#>   "):
            cases[-1][-1][1].append(line[5:])
        elif line.startswith("#> call "):
            cases[-1].append((line[8:], []))
        elif re.match(rf"#> (?:\d|{index.GODOT})", line):
            cases.append([])
    return cases


def printed(godot, work, text, cases):
    """What each step prints, in the order of the steps; None for what never began."""
    named = re.search(r"^class_name (\w+)", text, re.M)
    base = re.search(r"^extends (\w+)", text, re.M)
    # Godot finds a class by its name only if this list has it.
    entry = ('{{"base": &"{}", "class": &"{}", "icon": "", "is_abstract": false, "is_tool": false, '
             '"language": &"GDScript", "path": "res://script.gd"}}').format(base[1] if base else "RefCounted", named[1]) if named else ""
    (work / ".godot").mkdir(parents=True, exist_ok=True)
    (work / ".godot" / "global_script_class_cache.cfg").write_text(f"list=[{entry}]\n", encoding="utf-8")
    (work / "project.godot").write_text("config_version=5\n", encoding="utf-8")
    (work / "script.gd").write_text(text, encoding="utf-8", newline="\n")
    new = 'S.new(1.0)' if re.search(r"^func _init\((\w+): float\)", text, re.M) else "S.new()"
    go, n = ["extends SceneTree", 'const S = preload("res://script.gd")', "var o", "", "func _init() -> void:"], 0
    funcs = []
    for case in cases:
        for i, (step, _) in enumerate(case):
            # Each step in a function of its own, since an error ends only the function that it is in.
            go.append(f"\tstep{n}()")
            made = f"\to = {new}\n" if i == 0 else ""
            freed = "\tif o is Node:\n\t\to.free()\n" if i == len(case) - 1 else ""
            funcs.append(f'func step{n}() -> void:\n{made}\tprint("{MARK}{n}")\n\to.{step}\n{freed}')
            n += 1
    go += [f'\tprint("{MARK}end")', "\tquit()", ""]
    (work / "go.gd").write_text("\n".join(go) + "\n" + "\n".join(funcs), encoding="utf-8", newline="\n")
    run = subprocess.run([godot, "--headless", "--path", str(work), "--script", "res://go.gd", "--quit-after", "3"],
                         capture_output=True, timeout=60)
    out = run.stdout.decode("utf-8", "replace").replace("\r\n", "\n")
    parts = dict(re.findall(rf"^{MARK}(\w+)\n(.*?)(?=^{MARK}|\Z)", out, re.S | re.M))
    problem = "\n".join(l for l in run.stderr.decode("utf-8", "replace").splitlines() if "Parse Error" in l or "Compile Error" in l)
    if run.returncode or "end" not in parts:
        problem = f"Godot exited with {run.returncode}, end marker {'present' if 'end' in parts else 'missing'}\n{problem}".rstrip()
    return [parts[str(i)].splitlines() if str(i) in parts else None for i in range(n)], problem


def main(godot, work, names):
    failed = ran = 0
    for file, name, text, pet in programs():
        if names and file not in names:
            continue
        ran += 1
        cases = shown(pet)
        got, problem = printed(godot, pathlib.Path(work), text, cases)
        wrong, steps = [], [s for case in cases for s in case]
        for (step, want), lines in zip(steps, got):
            error = next((i for i, l in enumerate(want) if l.startswith("! ")), None)
            seen = lines if error is None or lines is None else lines[:error]
            if seen != want[:error]:
                wrong.append((step, want[:error], seen))
        failed += bool(wrong or problem)
        summary = f"{len(wrong)} DIFFER" if wrong else "as shown"
        print(f"{name}: {len(steps)} steps", "incomplete" if problem else summary)
        if problem:
            print(problem)
        for step, want, seen in wrong:
            print(f"  {step}")
            for i in range(max(len(want), len(seen or []))):
                a, b = (x[i] if x and i < len(x) else None for x in (want, seen))
                if a != b:
                    print(f"    shown   {a!r}\n    printed {b!r}")
    print(f"{ran} programs, {failed} differ")
    return int(failed > 0 or ran == 0)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if len(sys.argv) < 2:
        sys.exit("python tests/cases/godot.py GODOT [WORK [NAME...]]")
    godot, *rest = sys.argv[1:]
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as own:
        sys.exit(main(without_console(godot), *(rest[:1] or [own]), rest[1:]))
