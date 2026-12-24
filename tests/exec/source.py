"""Build the scripts in tests/exec/pet, run them beside their GDScript twins and export a game.

    python tests/exec/source.py [godot]

Requires an editor with the script compiler. run.py tests the executor independently.
"""

import os
import shutil
import subprocess
import sys

from run import GODOT, ROOT, copy_project, run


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
        said = subprocess.run([godot, "--headless", "--path", game, *options, "--export-pack", "Game", made], timeout=600, capture_output=True, encoding="utf-8", errors="replace")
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
    # A synchronous method cannot await a signal (spec §3.4.2).
    write("later.pet", "extends Node\n\nfunc _ready() -> void:\n\tawait get_tree().process_frame\n")
    scene("later", "count")
    code, text, pack = export()
    check(code == 1 and "runs without the script res://later.pet, as it has no program: " in text, f"an export without a program for later.pet ends with {code}", text)
    text = play()
    check("res://later.pet does not run: " in text and "\n9\n8\n7\n" in text.replace("\r", ""), "count.pet does not run beside a script without a program", text)
    print("FAIL an export: " + "\n".join(wrong) if wrong else "ok   exported games run their scripts without the source, and a script without a program makes the export fail", flush=True)
    return not wrong


def main(godot):
    project = os.path.join(ROOT, "build", "exec-source")
    shutil.rmtree(project, ignore_errors=True)
    copy_project(project)
    scripts = os.path.join(project, "pet")
    shutil.copytree(os.path.join(ROOT, "tests", "exec", "pet"), scripts)
    # --build-solutions calls the editor's build callbacks and fails if one fails
    # (main/main.cpp:5231-5243, editor/editor_node.cpp:7858-7873; 6b1d992).
    code = run([godot, "--headless", "--build-solutions", "--path", project, "--quit"], 600)
    if code != 0:
        return code
    built = os.path.join(project, ".godot", "petrichor", "pet")
    for name in sorted(os.listdir(scripts)):
        if name.endswith(".pet"):
            for made in (name + "k", name + "k.lines"):
                if not os.path.isfile(os.path.join(built, made)):
                    print(f"FAIL the editor did not write {made}")
                    return 1
    if not exported(godot, project):
        return 1
    return run([godot, "--headless", "--path", project, "--script", "res://source.gd"], 600)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else GODOT))
