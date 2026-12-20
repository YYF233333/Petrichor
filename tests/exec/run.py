"""Runs tests/exec/project in Godot: the executor inside the engine.

    python tests/exec/run.py [godot] [--script res://<file>.gd] [-- <user args>]

Copies the project to build/exec-project with the library that `scons
library` built, the artifacts that the compiler tests' build encoded
(build/gen/exec/fixtures) and tests/exec/runs.txt, imports it once so that the
engine lists the extension, and runs the script (main.gd by default) headless
at below-normal priority. Exits with Godot's exit code.
"""

import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64_console.exe"


def run(args, timeout):
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
    return subprocess.run(args, timeout=timeout, creationflags=flags).returncode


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
        if name.endswith(".petk"):
            shutil.copy(os.path.join(fixtures, name), os.path.join(project, "k"))
    shutil.copy(os.path.join(ROOT, "tests", "exec", "runs.txt"), project)
    if run([godot, "--headless", "--path", project, "--import"], 300) != 0:
        print("the import failed")
        return 1
    return run([godot, "--headless", "--path", project, "--script", script, *user], 600)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
