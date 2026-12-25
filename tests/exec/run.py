"""Run the executor in Godot on the Core-E and Core-K fixtures.

    python tests/exec/run.py [godot] [--script res://<file>.gd] [-- <user args>]

Uses the libraries from `scons library` and the fixtures from `scons compiler_tests`.
The editor build, source comparisons and exports have their own entry in source.py.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64_console.exe"
FLAGS = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
# What no game of these tests may say, though each check that it came to holds. An error in a
# GDScript ends the function it is in, so the checks below are not made and nothing counts them. A
# ProgramError has its place in a .pet script or none, and a test may want one. Objects that nothing
# has freed are told when Godot ends (core/object/object.cpp:2609; 6b1d992).
AMISS = re.compile(r"SCRIPT ERROR: .*\n\s*at: .*\(res://.*\.gd:\d+\)|ObjectDB instances? .*leaked at exit")


def amiss(said):
    """Each place where a game says something that is AMISS."""
    return [" ".join(found.split()) for found in AMISS.findall(said)]


def run(args, timeout):
    code = subprocess.run(args, timeout=timeout, creationflags=FLAGS).returncode
    if code != 0:
        print(f"Godot exited with {code}")
    return code


def play(args, timeout):
    """Runs a game and passes on what it says. Gives the code that it ends with, or 1 if that is 0
    and something is AMISS."""
    # Not through a pipe: the game that the program with the console starts on Windows outlives it
    # after a timeout, and would keep the pipe open.
    with tempfile.TemporaryFile() as out:
        try:
            code = subprocess.run(args, stdout=out, stderr=out, timeout=timeout, creationflags=FLAGS).returncode
        finally:
            out.seek(0)
            said = out.read()
            sys.stdout.flush()
            sys.stdout.buffer.write(said)
            sys.stdout.buffer.flush()
    found = amiss(said.decode("utf-8", "replace").replace("\r\n", "\n"))
    for text in found:
        print(f"FAIL the game says: {text}")
    if code != 0:
        print(f"Godot exited with {code}")
    return code or int(bool(found))


def new_project(project, *, prelist=True):
    """A project with the libraries alone, in the place of what an earlier run left there."""
    if os.path.exists(project):
        shutil.rmtree(project)
    source = os.path.join(ROOT, "tests", "exec", "project")
    shutil.copytree(os.path.join(source, "bin"), os.path.join(project, "bin"))
    shutil.copy(os.path.join(source, "petrichor.gdextension"), project)
    if not prelist:
        return
    # The engine loads at startup the extensions that this file lists
    # (core/register_core_types.cpp:404, core/extension/gdextension_manager.cpp:329-341;
    # 6b1d992), as the editor writes it when it finds them. The project has
    # nothing else to import.
    os.makedirs(os.path.join(project, ".godot"))
    with open(os.path.join(project, ".godot", "extension_list.cfg"), "w", encoding="utf-8", newline="\n") as out:
        out.write("res://petrichor.gdextension\n")


def copy_project(project):
    new_project(project)
    source = os.path.join(ROOT, "tests", "exec", "project")
    shutil.copytree(source, project, ignore=shutil.ignore_patterns(".godot", "k", "bin"), dirs_exist_ok=True)


def scene(*scripts):
    """The text of a scene with a node for each of these .pet scripts of the project."""
    text = f"[gd_scene load_steps={len(scripts) + 1} format=3]\n\n"
    text += "".join(f'[ext_resource type="Script" path="res://{name}.pet" id="{name}"]\n' for name in scripts)
    text += '\n[node name="Main" type="Node"]\n'
    return text + "".join(f'\n[node name="{name}" type="Node" parent="."]\nscript = ExtResource("{name}")\n' for name in scripts)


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
    project = os.path.join(ROOT, "build", "exec-project")
    copy_project(project)
    os.makedirs(os.path.join(project, "k"))
    fixtures = os.path.join(ROOT, "build", "gen", "exec", "fixtures")
    for name in os.listdir(fixtures):
        if name.endswith((".petk", ".e")):
            shutil.copy(os.path.join(fixtures, name), os.path.join(project, "k"))
    shutil.copytree(os.path.join(ROOT, "tests", "core-e", "reject"), os.path.join(project, "reject"))
    shutil.copy(os.path.join(ROOT, "tests", "exec", "runs.txt"), project)
    return play([godot, "--headless", "--path", project, "--script", script, *user], 600)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
