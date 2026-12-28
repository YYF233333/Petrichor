"""Runs a project in Godot's editor.

    python tests/editor/run.py [godot]

runs tests/editor/project: what somebody sees who writes .pet scripts there
(addons/checks/plugin.gd). Exits with 1 if a check failed.

    python tests/editor/run.py [godot] --build [--project deck|fps|ring]

Build the three converted games, or the one of --project, with their original resources
through the project compiler. Load every script that got a program, including those outside
the startup scene. Keep both logs in build/editor-projects. This does not exercise gameplay
or establish whether the compiler was right to refuse a script. The Ring game keeps its four PET autoloads
and omits the third-party dialogue plugin. An error in a GDScript, a script that does not run and a
leak are diagnostics (amiss in tests/exec/run.py). Any of them fails the load. Those of the
build are reported only, as what the editor leaks when it exits says nothing against the
programs that it wrote.

    python tests/editor/run.py [godot] --reports

has the editor report on the projects of tests/front/real, and holds that to what the compiler
tests report there. Both read the converted projects prepared by tests/compiler/real_projects.py.
The editor also reads every scene of theirs, and of a project of random scenes, by itself and
from the engine (src/adapter/editor/scene_compare.h), and no node or connection may differ.

Each project is copied to build/editor-projects with the libraries that `scons library
target=editor` built, and the editor runs headless. It has the priority of whoever starts this:
below that of a full machine's other programs, Windows gives it next to no time.
"""

import argparse
import collections
import os
import pathlib
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tests", "compiler"))
from real_projects import REAL, prepare
sys.path.insert(0, os.path.join(ROOT, "tests", "exec"))
from artifact import read_artifact
from project_jobs import projects
from run import GODOT, amiss

PLUGIN = 'enabled=PackedStringArray("res://addons/checks/plugin.cfg")'
GAMES = [name for name, original in REAL.items() if original]


def copy_to(name, folder):
    """The folder of a new copy of a project."""
    project = os.path.join(ROOT, "build", "editor-projects", name)
    shutil.rmtree(project, ignore_errors=True)
    shutil.copytree(folder, project)
    return project


def install(project):
    libraries = os.path.join(ROOT, "tests", "exec", "project")
    shutil.copy(os.path.join(libraries, "petrichor.gdextension"), project)
    shutil.copytree(os.path.join(libraries, "bin"), os.path.join(project, "bin"))
    # The engine loads at startup the extensions that this file lists
    # (core/register_core_types.cpp:404, core/extension/gdextension_manager.cpp:329-341;
    # 6b1d992), as the editor writes it when it finds them.
    os.makedirs(os.path.join(project, ".godot"))
    with open(os.path.join(project, ".godot", "extension_list.cfg"), "w", encoding="utf-8", newline="\n") as out:
        out.write("res://petrichor.gdextension\n")


def run(godot, project, argument):
    """The exit code of the editor."""
    checks = os.path.join(ROOT, "tests", "editor", "project", "addons", "checks")
    if not os.path.exists(os.path.join(project, "addons", "checks")):
        shutil.copytree(checks, os.path.join(project, "addons", "checks"))
        with open(os.path.join(project, "project.godot"), "a", encoding="utf-8", newline="\n") as settings:
            settings.write(f"\n[editor_plugins]\n\n{PLUGIN}\n")
    install(project)
    return subprocess.run([godot, "--headless", "--editor", "--path", project, "--", argument], timeout=600).returncode


def same_scenes(name, project):
    with open(os.path.join(project, "scenes.txt"), encoding="utf-8") as file:
        *lines, count = file.read().splitlines()
    nodes = [line for line in lines if ": node: " in line]
    for line in nodes:
        print(f"{name}: {line}")
    print(f"{name}: {count}")
    return not nodes


def load_programs(godot, root, name, programs):
    driver = pathlib.Path(__file__).with_name("load.gd").resolve()
    paths = ["res://" + path.as_posix() for path in programs]
    log = root.with_suffix(".load.log")
    with log.open("wb") as out:
        try:
            code = subprocess.run([godot, "--headless", "--path", root, "--log-file", root / ".godot/load.log",
                                   "--script", driver.as_posix(), "--", *paths],
                                  stdout=out, stderr=subprocess.STDOUT, timeout=600).returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    said = log.read_text(encoding="utf-8", errors="replace")
    loaded = [line.removeprefix("loaded ") for line in said.splitlines() if line.startswith("loaded ")]
    wrong = amiss(said)
    for text in wrong:
        print(f"{name}: load: {text}")
    for path in sorted(set(paths) - set(loaded)):
        print(f"{name}: did not load {path}")
    print(f"{name}: load: exit {code}, loaded {len(loaded)}/{len(paths)}, {len(wrong)} diagnostics, log {log}", flush=True)
    return code == 0 and loaded == paths and not wrong


def prepared(name, prefix=""):
    try:
        return prepare(name, "editor-projects", prefix)
    except (OSError, ValueError) as problem:
        print(f"{name}: {problem}", flush=True)
        return None


def builds(godot, names):
    print(f"projects: {', '.join(names)}; not run: {', '.join(name for name in GAMES if name not in names) or 'none'}", flush=True)
    failed = False
    for name in names:
        root = prepared(name, "build-")
        if not root:
            failed = True
            continue
        install(root)
        scripts = sorted(p.relative_to(root) for p in root.rglob("*.pet"))
        log = root.with_suffix(".log")
        with log.open("wb") as out:
            try:
                code = subprocess.run([godot, "--headless", "--build-solutions", "--quit", "--path", root],
                                      stdout=out, stderr=subprocess.STDOUT, timeout=600).returncode
            except subprocess.TimeoutExpired:
                code = "timeout"
        counts = collections.Counter()
        programs = []
        for path in scripts:
            state = read_artifact(root, path.with_suffix(".petk")).state
            counts[state] += 1
            if state == "done":
                programs.append(path)
            print(f"{name}/{path.as_posix()}: {state}")
        left = amiss(log.read_text(encoding="utf-8", errors="replace"))
        for text in left:
            print(f"{name}: build (reported only): {text}")
        print(f"{name}: build: exit {code}, {len(scripts)} scripts, {dict(counts)}, {len(left)} diagnostics (reported only), log {log}", flush=True)
        if programs:
            failed |= not load_programs(godot, root, name, programs)
        failed |= code != 0 or not scripts or counts["done"] != len(scripts)
    return int(failed)


def report(godot, name):
    sys.stdout.flush()
    if name == "random":
        scenes = os.path.join(ROOT, "build", "editor-projects", name)
        shutil.rmtree(scenes, ignore_errors=True)
        subprocess.run([sys.executable, os.path.join(ROOT, "tests", "compiler", "front", "random_scenes.py"), scenes, "1", "40"], check=True)
        code = run(godot, scenes, "--reports")
        print(f"{name}: exit {code}", flush=True)
        return same_scenes(name, scenes) and code == 0

    project = prepared(name)
    if not project:
        return False
    code = run(godot, project, "--reports")
    with open(os.path.join(ROOT, "tests", "front", "real", name + ".txt"), encoding="utf-8") as file:
        expected = file.read().splitlines()[1:]
    with open(os.path.join(project, "reports.txt"), encoding="utf-8") as file:
        found = file.read().splitlines()
    observed, wanted = set(found), set(expected)
    for line in sorted(wanted - observed):
        print(f"{name}: only in the tests: {line}")
    for line in sorted(observed - wanted):
        print(f"{name}: only in the editor: {line}")
    print(f"{name}: exit {code}, {len(found)} lines of reports")
    return same_scenes(name, project) and code == 0 and wanted == observed


def reports(godot):
    right = projects(__file__, godot, [*REAL, "random"], report)
    return int(not all(right.values()))


def main(argv):
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter, allow_abbrev=False)
    options.add_argument("godot", nargs="?", default=GODOT)
    entry = options.add_mutually_exclusive_group()
    entry.add_argument("--build", action="store_true")
    entry.add_argument("--reports", action="store_true")
    entry.add_argument("--job", choices=[*REAL, "random"], help=argparse.SUPPRESS)
    options.add_argument("--project", choices=GAMES, action="append")
    given = options.parse_args(argv)
    if not given.build and given.project:
        options.error("--project goes with --build")
    if given.project and len(given.project) > 1:
        options.error("--project takes one project. All of them run without it")
    if given.job:
        return int(not report(given.godot, given.job))
    if given.build:
        return builds(given.godot, given.project or GAMES)
    if given.reports:
        return reports(given.godot)
    return run(given.godot, copy_to("checks", os.path.join(ROOT, "tests", "editor", "project")), "--checks")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
