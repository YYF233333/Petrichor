"""Compile .pet scripts in the editor, and run and export games of them.

    python tests/exec/source.py [godot] [--only rebuild|access|scripts|export]

Four parts, each with a new project of its own and a result of its own:
rebuild   rebuild.py, the plainest scripts through several builds of one project
access    access.py, a game with objects of classes in other files
scripts   the five of tests/exec/pet in their scene, beside their GDScript twins
export    source-free packs of standalone scripts and of an attack scene with scripts that call one another

Requires an editor with the script compiler. run.py tests the executor independently.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys

import access
import project_build
import rebuild
from project_jobs import projects
from run import GODOT, ROOT, copy_project, new_project, play, run, scene

PET = os.path.join(ROOT, "tests", "exec", "pet")


def scripts(godot):
    """The five scripts, built with the scene that they stand in, which tells the type of $Arm and
    sets the speed of spin.pet."""
    project = os.path.join(ROOT, "build", "exec-source")
    copy_project(project)
    pet = os.path.join(project, "pet")
    shutil.copytree(PET, pet)
    # The host reads these members by their names (spec §6.3.1).
    for name, members in (("count.pet", ["hp"]), ("divide.pet", ["share", "rounds"])):
        with open(os.path.join(pet, name), "w", encoding="utf-8", newline="") as out:
            out.write(rebuild.marked(rebuild.read(PET, name), *members))
    # --build-solutions calls the editor's build callbacks and fails if one fails
    # (main/main.cpp:5231-5243, editor/editor_node.cpp:7858-7873; 6b1d992).
    code = run([godot, "--headless", "--build-solutions", "--path", project, "--quit"], 600)
    wanted = [f"pet/{name}{end}" for name in sorted(os.listdir(pet)) if name.endswith(".pet") for end in ("k", "k.lines")]
    missing = [name for name in wanted if not rebuild.built(project, name)]
    if code != 0 or missing:
        print(f"FAIL the editor does not build tests/exec/pet: it ends with {code} and leaves out {', '.join(missing) or 'nothing'}")
        return False
    log = os.path.join(project, ".godot", "game.log")
    return play([godot, "--headless", "--path", project, "--log-file", log, "--script", "res://source.gd"], 600) == 0


def export(godot):
    """An export of count.pet, divide.pet and messages.pet: a game that has their programs and no
    source, and that runs. A script without a program makes the export end with 1. The game
    says why that script does not run, and runs the others of the scene.

    The pack alone, since an export of a whole game needs the engine's templates. So the
    editor's own program runs it, beside the pack of the same name and the libraries, where the
    engine looks for them (core/config/project_settings.cpp:732-759,
    platform/windows/os_windows.cpp:478-482; 6b1d992)."""
    folder = os.path.join(ROOT, "build", "exec-export")
    if os.path.exists(folder):
        shutil.rmtree(folder)
    game, away = os.path.join(folder, "project"), os.path.join(folder, "run")
    new_project(game)
    # Where the engine looks for the libraries of an exported game, beside its program.
    shutil.copytree(os.path.join(game, "bin"), away)
    for name in ("count.pet", "divide.pet"):
        shutil.copy(os.path.join(PET, name), game)
    shutil.copy(os.path.join(ROOT, "tests", "exec", "export", "messages.pet"), game)

    def write(name, text):
        with open(os.path.join(game, name), "w", encoding="utf-8", newline="\n") as out:
            out.write(text)

    platform = {"win32": "Windows Desktop", "darwin": "macOS"}.get(sys.platform, "Linux")
    write("project.godot", 'config_version=5\n\n[application]\n\nconfig/name="Exported"\nrun/main_scene="res://main.tscn"\n')
    write("export_presets.cfg", f'[preset.0]\n\nname="Game"\nplatform="{platform}"\nrunnable=true\nexport_filter="all_resources"\ninclude_filter=""\nexclude_filter=""\nexport_path=""\n\n[preset.0.options]\n')
    write("main.tscn", scene("count", "divide", "messages"))

    def pack(*options):
        made = os.path.join(away, "game.pck")
        if os.path.exists(made):
            os.remove(made)  # An export that fails must not leave the one before it to be played.
        said = subprocess.run([godot, "--headless", "--path", game, *options, "--export-pack", "Game", made], timeout=600, capture_output=True, encoding="utf-8", errors="replace")
        text = said.stdout + said.stderr
        if not os.path.exists(made):
            return said.returncode, text + "\nIt wrote no pack.", b""
        with open(made, "rb") as file:
            return said.returncode, text, file.read()

    def play():
        if not os.path.exists(os.path.join(away, "game.pck")):
            return "There is no pack to play."
        said = subprocess.run([program, "--headless", "--quit-after", "8"], cwd=away, timeout=120, capture_output=True, encoding="utf-8", errors="replace")
        check(said.returncode == 0, f"the exported game ends with {said.returncode}", said.stdout + said.stderr)
        return said.stdout + said.stderr

    program = os.path.join(away, "game.exe" if sys.platform == "win32" else "game")
    shutil.copy(godot.replace("_console.exe", ".exe"), program)
    wrong = []

    def check(holds, what, text):
        if not holds:
            wrong.append(what + "\n" + text)

    division = rebuild.line_of(rebuild.read(PET, "divide.pet"), "/ parts")
    assertion = rebuild.line_of(rebuild.read(game, "messages.pet"), "assert(test(false)")
    for debug in (True, False):
        code, text, made = pack(*(["--export-debug", "Game"] if debug else []))
        what = "a debug export" if debug else "a release export"
        check(code == 0, f"{what} ends with {code}", text)
        check(b"count.petk" in made and b"divide.petk" in made, f"{what} has no programs", text)
        check(b"12 / parts" not in made and b"extends Node" not in made, f"{what} has the source", text)
        check((b".petk.lines" in made) == debug, f"{what} has the lines of its scripts, or not, against what it should", text)
        text = play()
        check("\n9\n8\n7\n" in text.replace("\r", ""), f"count.pet does not count in {what}", text)
        check(text.count("IntDivByZero") == 1, f"divide.pet does not divide by zero once in {what}", text)
        events = [line for line in text.splitlines() if line.startswith(("condition ", "message ", "value ", "continued"))]
        expected = ["message some", "value 5"] + (["condition true", "condition false", "message check"] if debug else ["message result"])
        check(events == expected, f"{what} evaluates the conditions and messages in the wrong order", text)
        fault = "AssertFailed" if debug else "ExpectFailed"
        detail = "failed check" if debug else "failed result"
        check(text.count(fault) == 1 and detail in text, f"{what} loses the {fault} message", text)
        # Whatever stands before a number as a place does, but for the engine's own sources.
        places = {(file, int(line)) for file, line in re.findall(r"([^\s()]*):(\d+)", text) if not file.endswith((".cpp", ".h"))}
        wanted = {("res://divide.pet", division), ("res://messages.pet", assertion)} if debug else set()
        check(places == wanted, f"{what} names the places {places} in its scripts, not {wanted}", text)
    # The export must put dependent scripts in the same program even when the engine loads
    # their .petk files by a remapped path. Play the pack away from the project (§6.6.3).
    attack = project_build.attack()
    for name, content in attack.files.items():
        write(name, content)
    code, text, made = pack()
    scripts = [name for name in attack.files if name.endswith(".pet")]
    check(code == 0 and all((name + "k").encode() in made for name in scripts), "the attack export lacks a program", text)
    check(b"target.hit(" not in made and b"class_name Enemy" not in made, "the attack export includes source", text)
    text = play()
    hits = [line for line in text.splitlines() if line.startswith(("FIRST ", "NEXT "))]
    check(hits == attack.prints and "ERROR:" not in text, "calling both enemies in the exported game", text)
    # A synchronous method cannot await a signal (spec §3.4.2).
    write("later.pet", "extends Node\n\nfunc _ready() -> void:\n\tawait get_tree().process_frame\n")
    write("main.tscn", scene("later", "count"))
    code, text, made = pack()
    check(code == 1 and "runs without the script res://later.pet, as it has no program: " in text, f"an export without a program for later.pet ends with {code}", text)
    text = play()
    check("res://later.pet does not run: " in text and "\n9\n8\n7\n" in text.replace("\r", ""), "count.pet does not run beside a script without a program", text)
    print("FAIL an export: " + "\n".join(wrong) if wrong else "ok   exported games run their scripts without the source, and a script without a program makes the export fail", flush=True)
    return not wrong


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parts = {"rebuild": lambda godot: rebuild.main(godot) == 0, "access": lambda godot: access.main(godot) == 0, "scripts": scripts, "export": export}
    options.add_argument("godot", nargs="?", default=GODOT)
    options.add_argument("--only", choices=parts)
    options.add_argument("--job", choices=parts, help=argparse.SUPPRESS)
    given = options.parse_args()

    def check(godot, name):
        print(f"== {name}", flush=True)
        try:
            return parts[name](godot)
        except subprocess.TimeoutExpired as late:
            print(f"FAIL {late}")
            return False

    if given.job:
        return int(not check(given.godot, given.job))
    right = projects(__file__, given.godot, [given.only] if given.only else parts, check)
    print("== " + ", ".join(f"{name}: {'ok' if held else 'not accepted'}" for name, held in right.items()))
    return int(not all(right.values()))


if __name__ == "__main__":
    sys.exit(main())
