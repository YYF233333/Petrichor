"""Copies what the scenes of a project need to open in the engine without the project's
assets and code, for engine_scenes.gd. Of a script it keeps the class, what it extends and
its signals.

    python tests/compiler/front/engine_scenes.py <project> <new folder>

Then `godot --headless --path <new folder> --import` lets the engine find the classes.
"""

import pathlib
import re
import sys

KEPT = re.compile(r"(@tool|class_name|extends|signal|@abstract)\b")


def script(text):
    lines = []
    for line in text.splitlines():
        if KEPT.match(line):
            line = line.split("#")[0].rstrip()
            # The types of a signal's parameters can be classes inside the script.
            lines.append(re.sub(r"\s*:\s*[\w.\[\], ]+?(?=[,)])", "", line) if line.startswith("signal") else line)
    return "\n".join(lines) + "\n"


def main(source, target):
    source, target = pathlib.Path(source), pathlib.Path(target)
    count = 0
    for path in sorted(source.rglob("*")):
        if path.suffix not in (".tscn", ".tres", ".gd", ".godot") or any(part.startswith(".") for part in path.relative_to(source).parts):
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        if path.suffix == ".gd":
            text = script(text)
        if path.name == "project.godot":
            # Autoloads and plugins would run code.
            text = re.sub(r"(?ms)^\[(autoload|editor_plugins)\].*?(?=^\[|\Z)", "", text)
        out = target / path.relative_to(source)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8", newline="\n")
        count += 1
    print(f"{count} files")


if __name__ == "__main__":
    main(*sys.argv[1:])
