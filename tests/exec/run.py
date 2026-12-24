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


def copy_project(project):
    source = os.path.join(ROOT, "tests", "exec", "project")
    shutil.copytree(source, project, ignore=shutil.ignore_patterns(".godot", "k"))
    # The engine loads at startup the extensions that this file lists
    # (core/register_core_types.cpp:404, core/extension/gdextension_manager.cpp:329-341;
    # 6b1d992), as the editor writes it when it finds them. The project has
    # nothing else to import.
    os.makedirs(os.path.join(project, ".godot"))
    with open(os.path.join(project, ".godot", "extension_list.cfg"), "w", encoding="utf-8", newline="\n") as out:
        out.write("res://petrichor.gdextension\n")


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
    shutil.rmtree(project, ignore_errors=True)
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
