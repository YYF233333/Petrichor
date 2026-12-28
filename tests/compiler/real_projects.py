"""Assemble the real projects for the compiler and the editor with the same scripts and settings."""

import os
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[2]
REAL = {"deck": "deck_builder_tutorial", "fps": "starter-kit-fps", "ring": "ring", "project": None}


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


def prepare(name, folder, prefix=""):
    original = REAL[name]
    project = ROOT / "build" / folder / (prefix + name)
    shutil.rmtree(project, ignore_errors=True)
    shutil.copytree(ROOT / "tests/compiler/syntax-inputs" / name, project)
    if original:
        source = Path(os.environ.get("PETRICHOR_ORIGINALS", ROOT / "thirdparty")) / original
        if not (source / "project.godot").is_file():
            raise FileNotFoundError(f"{source}: fetch the project with git submodule update --init")
        add_original(project, source)
    if name == "ring":
        settings = project / "project.godot"
        omitted = {b'DialogueManager="*res://addons/dialogue_manager/dialogue_manager.gd"',
                   b'enabled=PackedStringArray("res://addons/dialogue_manager/plugin.cfg")'}
        lines = settings.read_bytes().splitlines(keepends=True)
        if not omitted.issubset(line.rstrip() for line in lines):
            raise ValueError(f"{settings}: check how Ring registers the dialogue plugin and autoload")
        settings.write_bytes(b"".join(line for line in lines if line.rstrip() not in omitted))
    return project


def compiler_projects():
    return ";".join(prepare(name, "compiler-projects").as_posix() for name in REAL)


if __name__ == "__main__":
    print(compiler_projects())
