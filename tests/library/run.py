"""Runs tests/library/project in Godot: each row of src/library on values of the test's own.

    python tests/library/run.py [godot]

Copies the project to build/library-project with the libraries that `scons library` built, and
writes three Core-E programs with a method for each row: rows.e for src/ops/library.e (rows.py),
calls.e for the engine's classes (calls.py), and engine.e for the engine's own types, with
engine.gd beside it that has the same in GDScript (engine_rows.py). The run time has Lean lower and admit them, loads them, and main.gd calls the
methods. Exits with Godot's exit code, the number of answers that are wrong.
"""

import pathlib
import shutil
import subprocess
import sys

import calls
import engine_rows
import rows

ROOT = pathlib.Path(__file__).resolve().parents[2]
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64_console.exe"


def main(argv):
    project = ROOT / "build" / "library-project"
    shutil.copytree(ROOT / "tests" / "library" / "project", project, dirs_exist_ok=True)
    (project / "bin").mkdir(exist_ok=True)
    for library in (ROOT / "tests" / "exec" / "project" / "bin").iterdir():
        if library.suffix in (".dll", ".so", ".dylib"):
            shutil.copy(library, project / "bin")
    (project / "rows.e").write_text(rows.program(), encoding="utf-8", newline="\n")
    api = ROOT / "thirdparty" / "godot-cpp" / "gdextension" / "extension_api-4-8.json"
    (project / "calls.e").write_text(calls.generate(api)[0], encoding="utf-8", newline="\n")
    program, script = engine_rows.generate(api)
    (project / "engine.e").write_text(program, encoding="utf-8", newline="\n")
    (project / "engine.gd").write_text(script, encoding="utf-8", newline="\n")
    (project / ".godot").mkdir(exist_ok=True)
    (project / ".godot" / "extension_list.cfg").write_text("res://petrichor.gdextension\n", encoding="utf-8", newline="\n")
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
    return subprocess.run([*(argv or [GODOT]), "--headless", "--path", project, "--script", "res://main.gd"], timeout=300, creationflags=flags).returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
