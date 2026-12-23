"""Runs tests/exec/project in Godot: the executor inside the engine.

    python tests/exec/run.py [godot] [--script res://<file>.gd] [-- <user args>]

Copies the project to build/exec-project with the libraries that `scons
library` built, the artifacts that the compiler tests' build encoded and the
Core-E they were lowered from (build/gen/exec/fixtures), the Core-E that Lean
rejects (tests/core-e/reject), tests/exec/runs.txt and the front end's sample
counter.pet, has the checker write the Core-E of the scripts in tests/exec/pet
(`scons case_reports`), lists the extension for the engine, has the editor build the
project's scripts, and runs the script (main.gd by default) headless at
below-normal priority. Exits with Godot's exit code.
"""

import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64_console.exe"


def run(args, timeout):
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
    code = subprocess.run(args, timeout=timeout, creationflags=flags).returncode
    if code != 0:
        print(f"Godot exited with {code}")
    return code


def programs(project):
    """Writes the program of each script in tests/exec/pet, from its source, as Core-E, as the
    artifact that Lean admits, and the lines of the source: pet/<name>.e, .petk, .petk.lines."""
    folder = os.path.join(ROOT, "tests", "exec", "pet")
    program = os.path.join(ROOT, "tests", "compiler", "bin", "case_reports" + (".exe" if sys.platform == "win32" else ""))
    binaries = os.path.join(ROOT, "tests", "exec", "project", "bin")
    library = next(os.path.join(binaries, n) for n in sorted(os.listdir(binaries)) if "petrichor_admit" in n)
    names = [n for n in sorted(os.listdir(folder)) if n.endswith(".pet")]
    listed = os.path.join(project, "pet.projects")
    with open(listed, "wb") as out:
        for name in names:
            with open(os.path.join(folder, name), "rb") as file:
                source = file.read()
            stem = os.path.splitext(name)[0]
            out.write(b"project %s\nfile %d %s\n%s\n" % (stem.encode(), len(source), name.encode(), source))
    out = os.path.join(project, "pet")
    os.makedirs(out)
    # It reads the engine's classes by a path from the root.
    said = subprocess.run([program, listed, library, out], cwd=ROOT, timeout=300, capture_output=True, encoding="utf-8")
    for name in names:
        stem = os.path.splitext(name)[0]
        made = os.path.join(out, stem, stem + ".petk")
        if said.returncode != 0 or not os.path.exists(made):
            print(f"There is no program of tests/exec/pet/{name} (exit {said.returncode}):\n{said.stdout}{said.stderr}")
            return False
        os.replace(made, os.path.join(out, stem + ".petk"))
        os.replace(made + ".lines", os.path.join(out, stem + ".petk.lines"))
        os.replace(os.path.join(out, stem, name + ".e"), os.path.join(out, stem + ".e"))
    return True


def main(argv):
    godot = GODOT
    script = "res://main.gd"
    user = []
    if "--" in argv:
        user = argv[argv.index("--") :]
        argv = argv[: argv.index("--")]
    if "--script" in argv:
        script = argv[argv.index("--script") + 1]
        del argv[argv.index("--script") : argv.index("--script") + 2]
    if argv:
        godot = argv[0]
    source = os.path.join(ROOT, "tests", "exec", "project")
    project = os.path.join(ROOT, "build", "exec-project")
    shutil.rmtree(project, ignore_errors=True)
    shutil.copytree(source, project, ignore=shutil.ignore_patterns(".godot", "k"))
    os.makedirs(os.path.join(project, "k"))
    fixtures = os.path.join(ROOT, "build", "gen", "exec", "fixtures")
    for name in os.listdir(fixtures):
        if name.endswith((".petk", ".e")):
            shutil.copy(os.path.join(fixtures, name), os.path.join(project, "k"))
    shutil.copytree(os.path.join(ROOT, "tests", "core-e", "reject"), os.path.join(project, "reject"))
    shutil.copy(os.path.join(ROOT, "tests", "exec", "runs.txt"), project)
    shutil.copy(os.path.join(ROOT, "tests", "compiler", "body", "inputs", "counter.pet"), project)
    if not programs(project):
        return 1
    # The engine loads at startup the extensions that this file lists
    # (core/register_core_types.cpp:404, core/extension/gdextension_manager.cpp:329-341;
    # 6b1d992), as the editor writes it when it finds them. The project has
    # nothing else to import.
    os.makedirs(os.path.join(project, ".godot"))
    with open(os.path.join(project, ".godot", "extension_list.cfg"), "w", encoding="utf-8", newline="\n") as out:
        out.write("res://petrichor.gdextension\n")
    # --build-solutions has the editor build as it does before it runs the
    # project (main/main.cpp:5231-5243, editor/editor_node.cpp:7858-7873;
    # 6b1d992), which writes each .pet's artifact for the game (src/adapter/build.h).
    code = run([godot, "--headless", "--build-solutions", "--path", project, "--quit"], 600)
    if code != 0:
        return code
    return run([godot, "--headless", "--path", project, "--script", script, *user], 600)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
