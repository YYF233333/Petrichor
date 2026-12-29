"""Holds the types that the compiler gives to `$path` and `%Name` to what the engine finds there.

    python tests/cases/scenes.py GODOT [--seeds N] [--scenes N]

The scenes come from tests/compiler/front/random_scenes.py: they inherit each other, have
instances of each other, and change, move and add nodes in them. Every scene has scripts of
its own. The engine opens each scene and says for each script what each path leads to from
each of its nodes (scenes.gd). In the compiler's copy of the project the script asks for the
same paths where an `int` is wanted, so the error says the type: the nearest class that all
of these nodes have, and whether one of the scenes has no such node (spec 06 §6.6.2 point 2).

What the compiler has to leave open is counted and not compared: a path that leaves the
scene, and a unique name that the root of a scene asks for.
"""

import argparse
import collections
import json
import pathlib
import re
import subprocess
import sys
import tempfile

import index
import run

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "compiler" / "front"))
import random_scenes
sys.path.append(str(ROOT / "tests" / "exec"))  # Behind this folder, as both have a run.py.
from project_jobs import without_console

SHOWN = 20


def of_its_own(folder):
    """Every scene gets scripts of its own instead of the few that the random scenes share. Their connections
    do not fit, as tests/editor/run.py wants to see how they are read."""
    for scene in sorted(folder.glob("s*.tscn")):
        text = re.sub(r"(?m)^\[connection .*\n", "", scene.read_text(encoding="utf-8"))
        for name, base in random_scenes.SCRIPTS.items():
            if f"res://{name}.gd" in text:
                text = text.replace(f"res://{name}.gd", f"res://{name}_{scene.stem}.gd")
                (folder / f"{name}_{scene.stem}.gd").write_text(f"extends {base}\n", encoding="utf-8", newline="\n")
        scene.write_text(text, encoding="utf-8", newline="\n")


def class_of(script):
    return "".join(part.capitalize() for part in pathlib.PurePosixPath(script).stem.split("_"))


def wanted(path, said):
    """What the compiler has to say of a path: that a scene lacks it, and the class of the nodes that it leads to."""
    lacks = ["no_node"] if said["lacks"] else []
    if path == "..":
        return [*lacks, "Node"]  # Without @parent nobody knows more of it (§6.6.2 point 3).
    if not said["hits"]:
        return lacks
    first, *others = said["hits"]
    common = next(name for name in first if all(name in other for other in others))
    return [*lacks, class_of(common) if common.startswith("res://") else common]


def compiled(folder, engine):
    """The same project with scripts of this language, and the path that each line of them asks for."""
    asks, files = {}, []
    for file in sorted(folder.iterdir()):
        if file.suffix == ".gd":
            lines = [f"class_name {class_of(file.name)}", *file.read_text(encoding="utf-8").splitlines()]
            for path in engine.get(f"res://{file.name}", {}):
                lines += [f"func ask{len(lines)}() -> void:", f"\tvar x: int = " + (path if path[0] == "%" else f'$"{path}"')]
                asks[f"{file.stem}.pet", len(lines)] = f"res://{file.name}", path
            files.append((f"{file.stem}.pet", "\n".join(lines) + "\n"))
        elif file.suffix in (".tscn", ".godot"):
            files.append((file.name, re.sub(r'(path="res://\w+)\.gd"', r'\1.pet"', file.read_text(encoding="utf-8"))))
    return asks, run.Project("scenes", [run.File(path, text.encode(), 1, path) for path, text in files], [])


def check(godot, seed, scenes, count):
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as made:
        folder, out = pathlib.Path(made, "project"), pathlib.Path(made, "engine.json")
        random_scenes.main(folder, seed, scenes)
        of_its_own(folder)
        opened = subprocess.run([godot, "--headless", "--path", folder, "--script", ROOT / "tests" / "cases" / "scenes.gd", "--", out],
                                capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=120)
        if opened.returncode or not out.is_file():
            sys.exit(f"the engine did not open the scenes of seed {seed}:\n{opened.stdout}{opened.stderr}")
        engine = json.loads(out.read_text(encoding="utf-8"))
        asks, project = compiled(folder, engine)
        ended = []
        reports, _ = run.reports_of([project], [run.PROGRAM.resolve(), run.LIBRARY.resolve()], ended)
        if ended:
            sys.exit(f"the compiler ended with seed {seed}: {ended[0][1]}")
    said = collections.defaultdict(list)
    for r in reports["scenes"]:
        found = re.fullmatch(r'Expected "int", found "(\w+)".*', r.text)
        if r.severity == "error":
            said[r.path, r.line].append(found[1] if found else r.code or r.text)
    wrong = [f"{path}:{line}: {'; '.join(what)}" for (path, line), what in said.items() if (path, line) not in asks]
    for at, (script, path) in asks.items():
        if engine[script][path]["open"]:
            count["open"] += 1
            continue
        want = wanted(path, engine[script][path])
        count["not in every scene" if "no_node" in want else "a type from several nodes" if len(engine[script][path]["hits"]) > 1 else "a type from one node"] += 1
        if said[at] != want:
            wrong.append(f"{path} in {script}: the engine has {'; '.join(want)}, the compiler says {'; '.join(said[at]) or 'nothing'}")
    return [f"seed {seed}: {line}" for line in wrong]


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("godot")
    options.add_argument("--seeds", type=int, default=6)
    options.add_argument("--scenes", type=int, default=40)
    given = options.parse_args()
    godot = without_console(given.godot)
    run.index = index
    count, wrong = collections.Counter(), []
    for seed in range(1, given.seeds + 1):
        wrong += check(godot, seed, given.scenes, count)
    print(*wrong[:SHOWN], sep="\n")
    if len(wrong) > SHOWN:
        print(f"and {len(wrong) - SHOWN} more")
    print(f"{sum(count.values())} paths: " + ", ".join(f"{n} {what}" for what, n in sorted(count.items())) + f"; {len(wrong)} differ")
    return int(bool(wrong) or not count["a type from several nodes"] or not count["not in every scene"])


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
