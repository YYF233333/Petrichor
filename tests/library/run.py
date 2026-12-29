"""Runs tests/library/project in Godot: each row of src/library on values of the test's own.

    python tests/library/run.py [godot]

Copies the project to build/library-project with the libraries that `scons library` built, and
writes three Core-E programs with a method for each row: rows.e for src/ops/library.e (rows.py),
calls.e for the engine's classes (calls.py), and engine.e for the engine's own types, with
engine.gd beside it that has the same in GDScript (engine_rows.py). The run time has Lean lower and admit them, loads them, and main.gd calls the
methods. Exits with Godot's exit code, the number of answers that are wrong.
"""

import collections
import pathlib
import shutil
import subprocess
import sys

import calls
import engine_rows
import rows

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.append(str(ROOT / "tests" / "exec"))  # Behind this folder, as both have a run.py.
from project_jobs import FLAGS, GODOT, without_console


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
    program, script, left = engine_rows.generate(api)
    (project / "engine.e").write_text(program, encoding="utf-8", newline="\n")
    (project / "engine.gd").write_text(script, encoding="utf-8", newline="\n")
    (project / ".godot").mkdir(exist_ok=True)
    (project / ".godot" / "extension_list.cfg").write_text("res://petrichor.gdextension\n", encoding="utf-8", newline="\n")
    godot, *rest = argv or [GODOT]
    sys.stdout.flush()
    wrong = subprocess.run([without_console(godot), *rest, "--headless", "--path", project, "--script", "res://main.gd"],
                           stdout=sys.stdout, stderr=subprocess.STDOUT, timeout=300, creationflags=FLAGS).returncode
    # Beside the numbers that Godot has printed: what they stand for, and what they leave out.
    print("""the rows of library.e are asked on values of main.gd, whose answers were worked out from the spec by hand.
the calls on the engine's types are rows times kinds of arguments, one set of values for each kind. GDScript works out what
each has to give, by the same function of the engine: that shows whether a value goes in and out as it is, not whether the
engine is right. These rows are not compared:""")
    for why, n in collections.Counter(left.values()).most_common():
        print(f"  {n:4}  {why}")
    print("not tried: other platforms, a build with 64-bit vectors, two threads at once.")
    return wrong


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
