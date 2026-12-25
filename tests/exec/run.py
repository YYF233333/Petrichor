"""Run the executor in Godot on the Core-E and Core-K fixtures.

    python tests/exec/run.py [godot] [--script res://<file>.gd] [-- <user args>]

Uses the libraries from `scons library` and the fixtures from `scons compiler_tests`.
The editor build, source comparisons and exports have their own entry in source.py.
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


def new_project(project):
    """A project with the libraries alone, in the place of what an earlier run left there."""
    if os.path.exists(project):
        shutil.rmtree(project)
    source = os.path.join(ROOT, "tests", "exec", "project")
    shutil.copytree(os.path.join(source, "bin"), os.path.join(project, "bin"))
    shutil.copy(os.path.join(source, "petrichor.gdextension"), project)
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
    return run([godot, "--headless", "--path", project, "--script", script, *user], 600)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
