"""Runs tests/exec/project in Godot: the executor inside the engine.

    python tests/exec/run.py [godot] [--script res://<file>.gd] [-- <user args>]

Copies the project to build/exec-project with the libraries that `scons
library` built, the artifacts that the compiler tests' build encoded and the
Core-E they were lowered from (build/gen/exec/fixtures), the Core-E that Lean
rejects (tests/core-e/reject), tests/exec/runs.txt and the front end's sample
counter.pet, has the checker write the Core-E of the scripts in tests/exec/pet
(`scons case_reports`), lists the extension for the engine, has the editor build the
project's scripts, and runs the script (main.gd by default) headless at
below-normal priority. Exits with Godot's exit code.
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


def programs(project):
    """Writes the program of each script in tests/exec/pet, from its source, as Core-E, as the
    artifact that Lean admits, and the lines of the source: pet/<name>.e, .petk, .petk.lines."""
    folder = os.path.join(ROOT, "tests", "exec", "pet")
    program = os.path.join(ROOT, "tests", "compiler", "bin", "case_reports" + (".exe" if sys.platform == "win32" else ""))
    binaries = os.path.join(ROOT, "tests", "exec", "project", "bin")
    library = next(os.path.join(binaries, n) for n in sorted(os.listdir(binaries)) if "petrichor_admit" in n)
    names = [n for n in sorted(os.listdir(folder)) if n.endswith(".pet")]
    listed = os.path.join(project, "pet.projects")
    with open(listed, "wb") as out:
        for name in names:
            with open(os.path.join(folder, name), "rb") as file:
                source = file.read()
            stem = os.path.splitext(name)[0]
            out.write(b"project %s\nfile %d %s\n%s\n" % (stem.encode(), len(source), name.encode(), source))
    out = os.path.join(project, "pet")
    os.makedirs(out)
    # It reads the engine's classes by a path from the root.
    said = subprocess.run([program, listed, library, out], cwd=ROOT, timeout=300, capture_output=True, encoding="utf-8")
    for name in names:
        stem = os.path.splitext(name)[0]
        made = os.path.join(out, stem, stem + ".petk")
        if said.returncode != 0 or not os.path.exists(made):
            print(f"There is no program of tests/exec/pet/{name} (exit {said.returncode}):\n{said.stdout}{said.stderr}")
            return False
        os.replace(made, os.path.join(out, stem + ".petk"))
        os.replace(made + ".lines", os.path.join(out, stem + ".petk.lines"))
        os.replace(os.path.join(out, stem, name + ".e"), os.path.join(out, stem + ".e"))
    return True


def built_by_lean(godot, project):
    """The editor's build with the checker in Lean, of the same scripts and one that has no
    program yet: it writes what case_reports wrote, and says of the other why it has none."""
    lean = os.path.join(ROOT, "build", "exec-lean")
    shutil.rmtree(lean, ignore_errors=True)
    built = os.path.join(lean, ".godot", "petrichor")
    os.makedirs(built)
    shutil.copytree(os.path.join(project, "bin"), os.path.join(lean, "bin"))
    for name in ("petrichor.gdextension", "project.godot", os.path.join(".godot", "extension_list.cfg")):
        shutil.copy(os.path.join(project, name), os.path.join(lean, name))
    scripts = [n for n in sorted(os.listdir(os.path.join(ROOT, "tests", "exec", "pet"))) if n.endswith(".pet")]
    for name in scripts:
        shutil.copy(os.path.join(ROOT, "tests", "exec", "pet", name), lean)
    with open(os.path.join(lean, "later.pet"), "w", encoding="utf-8", newline="\n") as out:
        out.write("extends Node\n\nfunc _ready() -> void:\n\tawait get_tree().process_frame\n")
    with open(os.path.join(built, "later.petk"), "w", encoding="utf-8") as out:
        out.write("what an earlier build made of it")
    said = subprocess.run([godot, "--headless", "--build-solutions", "--path", lean, "--quit"], timeout=600, capture_output=True, encoding="utf-8", errors="replace", env={**os.environ, "PETRICHOR_FRONT": "lean"})
    text = said.stdout + said.stderr
    wrong = [] if said.returncode == 0 else [f"exit {said.returncode}"]
    for name in scripts:
        for made in (name + "k", name + "k.lines"):
            one, other = os.path.join(built, made), os.path.join(project, "pet", made)
            if not os.path.exists(one) or open(one, "rb").read() != open(other, "rb").read():
                wrong.append(made + " is not what case_reports wrote")
    if text.count("res://later.pet does not run yet: ") != 1:
        wrong.append("it does not say once why later.pet has no program")
    with open(os.path.join(built, "later.petk"), "rb") as file:
        if not file.read().startswith(b"none\n"):
            wrong.append("a game would run what an earlier build made of later.pet")
    print("FAIL the editor's build with PETRICHOR_FRONT=lean: " + "; ".join(wrong) + "\n" + text if wrong else f"ok   the editor builds {len(scripts)} scripts with PETRICHOR_FRONT=lean, and says why it has no program of another", flush=True)
    return not wrong


def exported(godot, project):
    """An export of the scripts count.pet and divide.pet: a game that has their programs and no
    source, and that runs. A script without a program makes the export end with 1. The game
    says why that script does not run, and runs the others of the scene.

    The pack alone, since an export of a whole game needs the engine's templates. So the
    editor's own program runs it, beside the pack of the same name and the libraries, where the
    engine looks for them (core/config/project_settings.cpp:732-759,
    platform/windows/os_windows.cpp:478-482; 6b1d992)."""
    folder = os.path.join(ROOT, "build", "exec-export")
    shutil.rmtree(folder, ignore_errors=True)
    game, run = os.path.join(folder, "project"), os.path.join(folder, "run")
    os.makedirs(os.path.join(game, ".godot"))
    os.makedirs(run)
    shutil.copytree(os.path.join(project, "bin"), os.path.join(game, "bin"))
    for name in ("petrichor.gdextension", os.path.join(".godot", "extension_list.cfg")):
        shutil.copy(os.path.join(project, name), os.path.join(game, name))
    for name in ("count.pet", "divide.pet"):
        shutil.copy(os.path.join(ROOT, "tests", "exec", "pet", name), game)

    def write(name, text):
        with open(os.path.join(game, name), "w", encoding="utf-8", newline="\n") as out:
            out.write(text)

    platform = {"win32": "Windows Desktop", "darwin": "macOS"}.get(sys.platform, "Linux")
    write("project.godot", 'config_version=5\n\n[application]\n\nconfig/name="Exported"\nrun/main_scene="res://main.tscn"\n')
    write("export_presets.cfg", f'[preset.0]\n\nname="Game"\nplatform="{platform}"\nrunnable=true\nexport_filter="all_resources"\ninclude_filter=""\nexclude_filter=""\nexport_path=""\n\n[preset.0.options]\n')

    def scene(*scripts):
        text = f"[gd_scene load_steps={len(scripts) + 1} format=3]\n\n"
        text += "".join(f'[ext_resource type="Script" path="res://{name}.pet" id="{name}"]\n' for name in scripts)
        text += '\n[node name="Main" type="Node"]\n'
        text += "".join(f'\n[node name="{name}" type="Node" parent="."]\nscript = ExtResource("{name}")\n' for name in scripts)
        write("main.tscn", text)

    scene("count", "divide")

    def export(*options):
        made = os.path.join(run, "game.pck")
        said = subprocess.run([godot, "--headless", "--path", game, *options, "--export-pack", "Game", made], timeout=600, capture_output=True, encoding="utf-8", errors="replace", env={**os.environ, "PETRICHOR_FRONT": "lean"})
        with open(made, "rb") as file:
            return said.returncode, said.stdout + said.stderr, file.read()

    def play():
        said = subprocess.run([program, "--headless", "--quit-after", "8"], cwd=run, timeout=120, capture_output=True, encoding="utf-8", errors="replace")
        return said.stdout + said.stderr

    program = os.path.join(run, "game.exe" if sys.platform == "win32" else "game")
    shutil.copy(godot.replace("_console.exe", ".exe"), program)
    for name in os.listdir(os.path.join(project, "bin")):
        shutil.copy(os.path.join(project, "bin", name), run)
    wrong = []

    def check(holds, what, text):
        if not holds:
            wrong.append(what + "\n" + text)

    for debug in (True, False):
        code, text, pack = export(*(["--export-debug", "Game"] if debug else []))
        what = "a debug export" if debug else "a release export"
        check(code == 0, f"{what} ends with {code}", text)
        check(b"count.petk" in pack and b"divide.petk" in pack, f"{what} has no programs", text)
        check(b"12 / parts" not in pack and b"extends Node" not in pack, f"{what} has the source", text)
        text = play()
        check("\n9\n8\n7\n" in text.replace("\r", ""), f"count.pet does not count in {what}", text)
        check("IntDivByZero" in text and ("(res://divide.pet:10)" in text) == debug, f"{what} names the line of an error, or not, against what it should", text)
    write("later.pet", "extends Node\n\nfunc _ready() -> void:\n\tawait get_tree().process_frame\n")
    scene("later", "count")
    code, text, pack = export()
    check(code == 1 and "runs without the script res://later.pet, as it has no program: " in text, f"an export without a program for later.pet ends with {code}", text)
    text = play()
    check("res://later.pet does not run: " in text and "\n9\n8\n7\n" in text.replace("\r", ""), "count.pet does not run beside a script without a program", text)
    print("FAIL an export: " + "\n".join(wrong) if wrong else "ok   exported games run their scripts without the source, and a script without a program makes the export fail", flush=True)
    return not wrong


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
        if name.endswith((".petk", ".e")):
            shutil.copy(os.path.join(fixtures, name), os.path.join(project, "k"))
    shutil.copytree(os.path.join(ROOT, "tests", "core-e", "reject"), os.path.join(project, "reject"))
    shutil.copy(os.path.join(ROOT, "tests", "exec", "runs.txt"), project)
    shutil.copy(os.path.join(ROOT, "tests", "compiler", "body", "inputs", "counter.pet"), project)
    if not programs(project):
        return 1
    # The engine loads at startup the extensions that this file lists
    # (core/register_core_types.cpp:404, core/extension/gdextension_manager.cpp:329-341;
    # 6b1d992), as the editor writes it when it finds them. The project has
    # nothing else to import.
    os.makedirs(os.path.join(project, ".godot"))
    with open(os.path.join(project, ".godot", "extension_list.cfg"), "w", encoding="utf-8", newline="\n") as out:
        out.write("res://petrichor.gdextension\n")
    # --build-solutions has the editor build as it does before it runs the
    # project (main/main.cpp:5231-5243, editor/editor_node.cpp:7858-7873;
    # 6b1d992), which writes each .pet's artifact for the game (src/adapter/build.h).
    code = run([godot, "--headless", "--build-solutions", "--path", project, "--quit"], 600)
    if code != 0:
        return code
    if not built_by_lean(godot, project) or not exported(godot, project):
        return 1
    return run([godot, "--headless", "--path", project, "--script", script, *user], 600)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
