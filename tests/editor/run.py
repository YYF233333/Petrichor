"""Runs a project in Godot's editor.

    python tests/editor/run.py [godot]

runs tests/editor/project: what somebody sees who writes .pet scripts there
(addons/checks/plugin.gd). Exits with 1 if a check failed.

    python tests/editor/run.py [godot] --build [--project deck|fps|ring] [--without-dialogue]

Build the three converted games, or the one of --project, with their original resources
through the project compiler. Load every script that got a program, including those outside
the startup scene. Keep both logs in build/editor-projects. This does not exercise gameplay
or establish whether the compiler was right to refuse a script. With --without-dialogue
the Ring copy omits the unused function that awaits a third-party GDScript coroutine, and
the other copies stay as they are. An error in a GDScript, a script that does not run and a
leak are diagnostics (amiss in tests/exec/run.py). Any of them fails the load. Those of the
build are reported only, as what the editor leaks when it exits says nothing against the
programs that it wrote.

    python tests/editor/run.py [godot] --reports

has the editor report on the projects of tests/front/real, and holds that to what the compiler
tests report there. So the editor gives the front end what the tests read from the files. The
projects are put together as real_projects() in tests/compiler/front/project_files.cpp does it:
the converted scripts of tests/compiler/syntax-inputs, and of the original in thirdparty (or in
the folder that PETRICHOR_ORIGINALS names) everything but the scripts that were converted. The
tests take a file that a script names to be there; the editor rightly reports one that is
missing. It also reads every scene of theirs, and of a project of random scenes, by itself and
from the engine (src/adapter/editor/scene_compare.h), and no node or connection may differ.

Each project is copied to build/editor-projects with the libraries that `scons library
target=editor` built, and the editor runs headless. It has the priority of whoever starts this:
below that of a full machine's other programs, Windows gives it next to no time.
"""

import argparse
import collections
import os
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tests", "exec"))
from artifact import read_artifact
from project_jobs import projects
from run import GODOT, amiss

PLUGIN = 'enabled=PackedStringArray("res://addons/checks/plugin.cfg")'
REAL = {"deck": "deck_builder_tutorial", "fps": "starter-kit-fps", "ring": "ring", "project": None}
GAMES = [name for name, original in REAL.items() if original]


def copy_to(name, folder):
    """The folder of a new copy of a project."""
    project = os.path.join(ROOT, "build", "editor-projects", name)
    shutil.rmtree(project, ignore_errors=True)
    shutil.copytree(folder, project)
    return project


def add_original(project, original):
    """What the original has besides the scripts whose converted ones are there already."""
    scripts = set()
    for folder, _, files in os.walk(project):
        if "project.godot" in files:
            os.remove(os.path.join(folder, "project.godot"))  # The original has one, maybe further up.
        inside = os.path.relpath(folder, project).replace(os.sep, "/")
        scripts |= {(inside + "/" + file).removeprefix("./")[: -len(".pet")] for file in files if file.endswith(".pet")}

    def left_out(folder, names):
        inside = os.path.relpath(folder, original).replace(os.sep, "/")
        converted = {(inside + "/" + name).removeprefix("./"): name for name in names}
        return {".git", ".godot"} & set(names) | {name for path, name in converted.items() if path.removesuffix(".uid").removesuffix(".gd") in scripts}

    shutil.copytree(original, project, dirs_exist_ok=True, ignore=left_out)
    for folder, _, files in os.walk(project):
        for file in files:
            if file.endswith((".tscn", ".tres", ".godot")):
                path = os.path.join(folder, file)
                with open(path, "rb") as source:
                    text = source.read()
                for script in scripts:
                    text = text.replace(f'res://{script}.gd"'.encode(), f'res://{script}.pet"'.encode())
                with open(path, "wb") as out:
                    out.write(text)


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


def missing(project, line):
    """Whether the line reports a file that is indeed not in the project."""
    named = re.search(r': no_file at `\("res://([^"]*)"\)`', line)
    return named and not os.path.exists(os.path.join(project, named.group(1)))


def same_scenes(name, project):
    with open(os.path.join(project, "scenes.txt"), encoding="utf-8") as file:
        *lines, count = file.read().splitlines()
    nodes = [line for line in lines if ": node: " in line]
    for line in nodes:
        print(f"{name}: {line}")
    print(f"{name}: {count}")
    return not nodes


def prepared(name, original, prefix=""):
    project = copy_to(prefix + name, os.path.join(ROOT, "tests", "compiler", "syntax-inputs", name))
    if original:
        folder = os.path.join(os.environ.get("PETRICHOR_ORIGINALS", os.path.join(ROOT, "thirdparty")), original)
        if not os.path.exists(os.path.join(folder, "project.godot")):
            print(f"{name}: {folder} is empty (git submodule update --init)")
            return None
        add_original(project, folder)
    return project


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


def builds(godot, names, without_dialogue):
    print(f"projects: {', '.join(names)}; not run: {', '.join(name for name in GAMES if name not in names) or 'none'}; "
          f"changed: {'ring, without dialogue()' if without_dialogue and 'ring' in names else 'none'}", flush=True)
    failed = False
    for name in names:
        project = prepared(name, REAL[name], "load-" if without_dialogue else "build-")
        if not project:
            failed = True
            continue
        install(project)
        root = pathlib.Path(project)
        if without_dialogue and name == "ring":
            name = "ring-without-dialogue"
            source = root / "breakout/scenes/utility/utility.pet"
            text, count = re.subn(rb"(?m)^async func dialogue\(str: String\):\r?\n(?:[ \t].*\n?)+", b"", source.read_bytes())
            if count != 1:
                raise ValueError(f"{source}: expected one dialogue function")
            source.write_bytes(text)
        scripts = sorted(p.relative_to(root) for p in root.rglob("*.pet"))
        log = root.with_suffix(".log")
        with log.open("wb") as out:
            try:
                code = subprocess.run([godot, "--headless", "--build-solutions", "--quit", "--path", project],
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

    project = prepared(name, REAL[name])
    if not project:
        return False
    code = run(godot, project, "--reports")
    with open(os.path.join(ROOT, "tests", "front", "real", name + ".txt"), encoding="utf-8") as file:
        expected = file.read().splitlines()[1:]
    with open(os.path.join(project, "reports.txt"), encoding="utf-8") as file:
        lines = file.read().splitlines()
    found = [line for line in lines if not missing(project, line)]
    for line in sorted(set(expected) - set(found)):
        print(f"{name}: only in the tests: {line}")
    for line in sorted(set(found) - set(expected)):
        print(f"{name}: only in the editor: {line}")
    print(f"{name}: exit {code}, {len(found)} reports, and {len(lines) - len(found)} of missing files")
    return same_scenes(name, project) and code == 0 and set(expected) == set(found)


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
    options.add_argument("--without-dialogue", action="store_true")
    given = options.parse_args(argv)
    if not given.build and (given.project or given.without_dialogue):
        options.error("--project and --without-dialogue go with --build")
    if given.project and len(given.project) > 1:
        options.error("--project takes one project. All of them run without it")
    if given.job:
        return int(not report(given.godot, given.job))
    if given.build:
        return builds(given.godot, given.project or GAMES, given.without_dialogue)
    if given.reports:
        return reports(given.godot)
    return run(given.godot, copy_to("checks", os.path.join(ROOT, "tests", "editor", "project")), "--checks")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
