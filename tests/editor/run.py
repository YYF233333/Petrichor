"""Runs a project in Godot's editor.

    python tests/editor/run.py [godot]

runs tests/editor/project: what somebody sees who writes .pet scripts there
(addons/checks/plugin.gd). Exits with 1 if a check failed.

    python tests/editor/run.py [godot] --reports

has the editor report on the projects of tests/front/real, whose files are in
tests/compiler/syntax-inputs, and holds that to what the compiler tests report there. So the
editor gives the front end what the tests read from the files. Those projects are kept without
some of their scenes and pictures: the tests take a file that a script names to be there, and
the editor rightly reports it as missing.

Each project is copied to build/editor with the libraries that `scons library
target=editor` built, and the editor runs headless at below-normal priority.
"""

import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64_console.exe"
PLUGIN = 'enabled=PackedStringArray("res://addons/checks/plugin.cfg")'
REAL = {"deck": "deck", "fps": "fps", "breakout": "ring/breakout", "project": "project"}


def run(godot, source, name, argument):
    """The exit code of the editor, and the folder of the copy."""
    project = os.path.join(ROOT, "build", "editor", name)
    shutil.rmtree(project, ignore_errors=True)
    shutil.copytree(source, project)
    checks = os.path.join(ROOT, "tests", "editor", "project")
    if source != checks:
        shutil.copytree(os.path.join(checks, "addons"), os.path.join(project, "addons"))
        with open(os.path.join(project, "project.godot"), "a", encoding="utf-8", newline="\n") as settings:
            settings.write(f"\n[editor_plugins]\n\n{PLUGIN}\n")
    libraries = os.path.join(ROOT, "tests", "exec", "project")
    shutil.copy(os.path.join(libraries, "petrichor.gdextension"), project)
    shutil.copytree(os.path.join(libraries, "bin"), os.path.join(project, "bin"))
    # The engine loads at startup the extensions that this file lists
    # (core/register_core_types.cpp:404, core/extension/gdextension_manager.cpp:329-341;
    # 6b1d992), as the editor writes it when it finds them.
    os.makedirs(os.path.join(project, ".godot"))
    with open(os.path.join(project, ".godot", "extension_list.cfg"), "w", encoding="utf-8", newline="\n") as out:
        out.write("res://petrichor.gdextension\n")
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
    return subprocess.run([godot, "--headless", "--editor", "--path", project, "--", argument], timeout=600, creationflags=flags).returncode, project


def missing(source, line):
    """Whether the line reports a file that is indeed not in the project."""
    named = re.search(r': no_file at `\("res://([^"]*)"\)`', line)
    return named and not os.path.exists(os.path.join(source, named.group(1)))


def reports(godot):
    different = 0
    for name, folder in REAL.items():
        source = os.path.join(ROOT, "tests", "compiler", "syntax-inputs", *folder.split("/"))
        code, project = run(godot, source, name, "--reports")
        with open(os.path.join(ROOT, "tests", "front", "real", name + ".txt"), encoding="utf-8") as file:
            expected = file.read().splitlines()[1:]
        with open(os.path.join(project, "reports.txt"), encoding="utf-8") as file:
            lines = file.read().splitlines()
        found = [line for line in lines if not missing(source, line)]
        for line in sorted(set(expected) - set(found)):
            print(f"{name}: only in the tests: {line}")
        for line in sorted(set(found) - set(expected)):
            print(f"{name}: only in the editor: {line}")
        print(f"{name}: exit {code}, {len(found)} reports, and {len(lines) - len(found)} of files that are not kept here")
        different += code != 0 or set(expected) != set(found)
    return int(different > 0)


def main(argv):
    godot = next((a for a in argv if not a.startswith("--")), GODOT)
    if "--reports" in argv:
        return reports(godot)
    return run(godot, os.path.join(ROOT, "tests", "editor", "project"), "checks", "--checks")[0]


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
