"""Compile .pet scripts in the editor, and run and export games of them.

    python tests/exec/source.py [godot] [--only rebuild|scripts|export]

Three parts, each with a new project of its own and a result of its own:
rebuild   rebuild.py, the plainest scripts through several builds of one project
scripts   the five of tests/exec/pet in their scene, beside their GDScript twins
export    source-free packs of standalone scripts and of an attack scene with scripts that call one another,
          which the editor's own program plays with the editor's library

    python tests/exec/source.py [godot] --only export --linux-template debug|release FILE

exports the standalone scripts as a whole game instead, with this template of the engine and the
library that `scons library target=template_<debug|release>` makes, and plays that game.

Requires an editor with the script compiler. run.py tests the executor independently.
"""

import argparse
import filecmp
import os
import re
import shutil
import subprocess
import sys

import project_build
import rebuild
from project_jobs import projects, without_console
from run import GODOT, ROOT, amiss, copy_project, new_project, play, run, scene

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


def export(godot, template=None):
    """An export of count.pet, divide.pet and messages.pet: a game that has their programs and no
    source, and that runs. A script without a program makes the export end with 1, and so does an
    error in the settings. The game
    says why that script does not run, and runs the others of the scene.

    The pack alone, since an export of a whole game needs the engine's templates. So the
    editor's own program runs it, beside the pack of the same name and the libraries, where the
    engine looks for them (core/config/project_settings.cpp:732-759,
    platform/windows/os_windows.cpp:478-482; 6b1d992).

    With a `template`, "debug" or "release" and its file, the whole game of these three scripts
    alone. The export copies the template and the library for it to an empty folder
    (editor/export/editor_export_platform_pc.cpp:308-341, 365-408; 6b1d992). A library of the
    engine's own can come with them (platform/linuxbsd/export/export_plugin.cpp:80-81; 6b1d992).
    A program that needs another library of ours does not find it there, and runs no script."""
    tier, source = template or (None, None)
    folder = os.path.join(ROOT, "build", f"exec-export-{tier}" if template else "exec-export")
    if os.path.exists(folder):
        shutil.rmtree(folder)
    game, away = os.path.join(folder, "project"), os.path.join(folder, "run")
    new_project(game)
    if template:
        os.mkdir(away)
        program = os.path.join(away, "game.x86_64")
    else:
        # Where the engine looks for the libraries of an exported game, beside its program.
        shutil.copytree(os.path.join(game, "bin"), away)
        program = os.path.join(away, "game.exe" if sys.platform == "win32" else "game")
        shutil.copy(godot, program)
        if sys.platform == "darwin":
            # The signature holds only within Godot.app, and the system kills a program without one.
            subprocess.run(["codesign", "--force", "--sign", "-", program], check=True)
    pck = os.path.join(away, "game.pck")
    for name in ("count.pet", "divide.pet"):
        shutil.copy(os.path.join(PET, name), game)
    for name in ("messages.pet", "stock.pet"):
        shutil.copy(os.path.join(ROOT, "tests", "exec", "export", name), game)

    def write(name, text):
        with open(os.path.join(game, name), "w", encoding="utf-8", newline="\n") as out:
            out.write(text)

    platform = {"win32": "Windows Desktop", "darwin": "macOS"}.get(sys.platform, "Linux")
    preset = "binary_format/embed_pck=false\n"
    if template:
        preset += f'binary_format/architecture="x86_64"\ncustom_template/{tier}="{source}"\n'
    settings = 'config_version=5\n\n[application]\n\nconfig/name="Exported"\nrun/main_scene="res://main.tscn"\n'
    write("project.godot", settings)
    export_settings = f'[preset.0]\n\nname="Game"\nplatform="{platform}"\nrunnable=true\nexport_filter="all_resources"\ninclude_filter=""\nexclude_filter=""\nexport_path=""\n\n[preset.0.options]\n\n{preset}'
    write("export_presets.cfg", export_settings)
    write("stock.tres", '[gd_resource type="Resource" format=3]\n\n[ext_resource type="Script" path="res://stock.pet" id="1"]\n'
          '\n[resource]\nscript = ExtResource("1")\ncounts = Array[int]([2])\nby_name = Dictionary[String, int]({"a": 3})\n'
          'rows = Array[Array]([Array[int]([4])])\n')
    main = scene("count", "divide", "messages").replace('[node name="Main"', '[ext_resource type="Resource" path="res://stock.tres" id="stock"]\n\n[node name="Main"')
    write("main.tscn", main + 'keys = Array[int]([66, 99999])\nby_name = Dictionary[String, int]({"a": 1})\nstock = ExtResource("stock")\n')

    def ends(step, *command, **options):
        """How Godot ends and what it says, which stays in <step>.log."""
        said = subprocess.run(command, capture_output=True, encoding="utf-8", errors="replace", **options)
        text = said.stdout + said.stderr
        with open(os.path.join(folder, step + ".log"), "w", encoding="utf-8", newline="\n") as log:
            log.write(text)
        return said.returncode, text

    def pack(step, *options):
        if os.path.exists(pck):
            os.remove(pck)  # An export that fails must not leave the one before it to be played.
        way = ["--export-" + tier, "Game", program] if template else [*options, "--export-pack", "Game", pck]
        code, text = ends(step + "-export", godot, "--headless", "--path", game, *way, timeout=600)
        if not os.path.exists(pck):
            return code, text + "\nIt wrote no pack.", b""
        with open(pck, "rb") as file:
            return code, text, file.read()

    def play(step, refusal=None):
        if not os.path.exists(pck):
            return "There is no pack to play."
        log = os.path.join(folder, "game.log")
        code, text = ends(step + "-play", program, "--headless", "--log-file", log, "--quit-after", "8", cwd=away, timeout=120)
        found = amiss(text, refusal)
        check(code == 0 and not found, f"the {step} game ends with {code} and has the diagnostics {found}", text)
        return text

    def same(made, other):
        return os.path.isfile(made) and os.path.isfile(other) and filecmp.cmp(made, other, shallow=False)

    wrong = []

    def check(holds, what, text):
        if not holds:
            wrong.append(what + "\n" + text)

    def result(right):
        print("FAIL an export: " + "\n".join(wrong) if wrong else "ok   " + right)
        print(f"     logs in {folder}", flush=True)
        return not wrong

    division = rebuild.line_of(rebuild.read(PET, "divide.pet"), "/ parts")
    assertion = rebuild.line_of(rebuild.read(game, "messages.pet"), "assert(test(false)")
    for step in [tier] if template else ["debug", "release"]:
        debug = step == "debug"
        code, text, made = pack(step, *(["--export-debug", "Game"] if debug else []))
        what = f"a {step} export"
        check(code == 0, f"{what} ends with {code}", text)
        check(b"count.petk" in made and b"divide.petk" in made, f"{what} has no programs", text)
        check(b"12 / parts" not in made and b"extends Node" not in made, f"{what} has the source", text)
        check((b".petk.lines" in made) == debug, f"{what} has the lines of its scripts, or not, against what it should", text)
        if template:
            library = f"libpetrichor.linux.template_{tier}.x86_64.so"
            libraries = [name for name in os.listdir(away) if name.startswith("libpetrichor.") and name.endswith(".so")]
            check(same(program, source), f"{what} has another program than {source}", text)
            check(libraries == [library] and same(os.path.join(away, library), os.path.join(game, "bin", library)),
                  f"{what} has the libraries {libraries}, not {library} alone as `scons library target=template_{tier}` makes it", text)
            if wrong:
                return result("")
        text = play(step)
        if template:
            version = ends("version", godot, "--version", timeout=60)[1].strip()
            check(f"Godot Engine v{version} " in text, f"the template is not of the editor's version, {version}", text)
        check("\n9\n8\n7\n" in text.replace("\r", ""), f"count.pet does not count in {what}", text)
        check('containers Some([66, 99999]) Some({ "a": 1 })' in text, f"{what} loses the tags of the saved containers", text)
        check('stock Some([2]) Some({ "a": 3 }) [[4]]' in text, f"{what} loses containers of a saved resource", text)
        events = [line for line in text.splitlines() if line.startswith(("condition ", "message ", "value ", "continued"))]
        expected = ["message some", "value 5"] + (["condition true", "condition false", "message check"] if debug else ["message result"])
        check(events == expected, f"{what} evaluates the conditions and messages in the wrong order", text)
        fault = "AssertFailed" if debug else "ExpectFailed"
        detail = "failed check" if debug else "failed result"
        faults = re.findall(r"ProgramError: (\w+)", text)
        check(sorted(faults) == sorted([fault, "IntDivByZero"]), f"{what} has the errors {faults}, not {fault} of messages.pet and IntDivByZero of divide.pet once each", text)
        check(detail in text, f"{what} loses the {fault} message", text)
        # Whatever stands before a number as a place does, but for the engine's own sources.
        places = {(file, int(line)) for file, line in re.findall(r"([^\s()]*):(\d+)", text) if not file.endswith((".cpp", ".h"))}
        wanted = {("res://divide.pet", division), ("res://messages.pet", assertion)} if debug else set()
        check(places == wanted, f"{what} names the places {places} in its scripts, not {wanted}", text)
    if template:
        return result(f"a {tier} game exported with the template {source} and {library} runs its scripts without the source")
    # With only the main scene selected, the script brings its loader into the pack.
    write("export_presets.cfg", export_settings.replace('export_filter="all_resources"',
          'export_filter="scenes"\nexport_files=PackedStringArray("res://main.tscn")'))
    code, text, made = pack("selected")
    check(code == 0 and b"messages.petk" in made, "the selected scene was not exported", text)
    text = play("selected")
    check('stock Some([2]) Some({ "a": 3 }) [[4]]' in text, "the selected scene cannot load its scripts and resource", text)
    write("export_presets.cfg", export_settings)
    # The export must put dependent scripts in the same program even when the engine loads
    # their .petk files by a remapped path. Play the pack away from the project (§6.6.3).
    attack = project_build.attack()
    for name, content in attack.files.items():
        write(name, content)
    code, text, made = pack("attack")
    scripts = [name for name in attack.files if name.endswith(".pet")]
    check(code == 0 and all((name + "k").encode() in made for name in scripts), "the attack export lacks a program", text)
    check(b"target.hit(" not in made and b"class_name Enemy" not in made, "the attack export includes source", text)
    text = play("attack")
    hits = [line for line in text.splitlines() if line.startswith(("FIRST ", "NEXT "))]
    check(hits == attack.prints and "ERROR:" not in text, "calling both enemies in the exported game", text)
    # A synchronous method cannot await a signal (spec §3.4.2).
    later = "extends Node\n\nfunc _ready() -> void:\n\tawait get_tree().process_frame\n"
    write("later.pet", later)
    write("main.tscn", scene("later", "count"))
    code, text, made = pack("later")
    # The game has to give the reason that the export gave, which stands at the `await`.
    reasons = re.findall(r"runs without the script res://later\.pet, as it has no program: (.*)", text)
    why = reasons[0] if len(reasons) == 1 else ""
    check(code == 1 and why.startswith(f"res://later.pet:{rebuild.place_of(later, 'await')}: "), f"an export without a program for later.pet ends with {code}", text)
    text = play("later", f"res://later.pet does not run: {why}")
    check("\n9\n8\n7\n" in text.replace("\r", "") and "ProgramError" not in text, "count.pet does not run beside a script without a program", text)
    # Each script has its program now, and the main scene is not there (spec §7.1.2).
    os.remove(os.path.join(game, "later.pet"))
    write("main.tscn", scene("count"))
    write("project.godot", settings.replace("main.tscn", "gone.tscn"))
    code, text, made = pack("gone")
    check(code == 1 and 'There is no file "res://gone.tscn"' in text and "as it has no program" not in text, f"an export without its main scene ends with {code}", text)
    return result("packs played by the editor's program (no export template) run their scripts without the source, and a script without a program or an error in the settings makes the export fail")


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parts = {"rebuild": lambda godot: rebuild.main(godot) == 0, "scripts": scripts, "export": lambda godot: export(godot, template)}
    options.add_argument("godot", nargs="?", default=GODOT)
    which = options.add_mutually_exclusive_group()
    which.add_argument("--only", choices=parts)
    which.add_argument("--job", choices=parts, help=argparse.SUPPRESS)
    options.add_argument("--linux-template", nargs=2, action="append", metavar=("debug|release", "FILE"))
    given = options.parse_args()
    given.godot = without_console(given.godot)
    template = None
    if given.linux_template:
        [(tier, file), *more] = given.linux_template
        if given.only != "export" or sys.platform != "linux":
            options.error("--linux-template goes with --only export, on Linux")
        if more or tier not in ("debug", "release") or not os.path.isfile(file):
            options.error("--linux-template takes debug or release and the file of that template, once")
        template = tier, os.path.abspath(file)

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
