"""Copies what the scenes of a project need to open in the engine without the project's
assets and code, for engine_scenes.gd. Of a script it keeps the class, what it extends, its
signals, and that it has the methods which a scene connects a signal to.

    python tests/compiler/front/engine_scenes.py <project> <new folder>

Then `godot --headless --path <new folder> --import` lets the engine find the classes. With
what engine_scenes.gd and test_scenes.cpp have written it says where they differ:

    python tests/compiler/front/engine_scenes.py --compare <engine.txt> <facts.txt>
"""

import collections
import pathlib
import re
import sys

KEPT = re.compile(r"(@tool|class_name|extends|signal|@abstract)\b")


def script(text, connected):
    lines = [f"func {name}(...args): pass" for name in re.findall(r"(?m)^func (\w+)", text) if name in connected]
    for line in text.splitlines():
        if KEPT.match(line):
            line = line.split("#")[0].rstrip()
            # The types of a signal's parameters can be classes inside the script.
            lines.append(re.sub(r"\s*:\s*[\w.\[\], ]+?(?=[,)])", "", line) if line.startswith("signal") else line)
    return "\n".join(sorted(lines, key=lambda line: line.startswith("func "))) + "\n"


def scenes(path):
    found = {}
    for line in pathlib.Path(path).read_text(encoding="utf-8").split("\n"):
        if line.startswith("scene "):
            lines = found[line[6:]] = []
        elif line:
            lines.append(line)
    return found


def fits(engine, facts):
    """`node` stands for the path to one, and `later` for what a file has that is not there."""
    # The facts also call a path open when something of the project could not be read.
    if engine == facts or engine + " ?" == facts and facts.startswith("path ") or facts.endswith(" unique?") and engine in (facts[:-1], facts[: -len(" unique?")]):
        return True
    pattern = re.escape(facts).replace("later", ".*")
    return re.fullmatch(re.sub(r"\bnode\b(?=[\\,\]}]|$)", r'(NodePath\\(".*?"\\)|null)', pattern), engine, re.S) is not None


def compare(engine_path, facts_path):
    engine, facts = scenes(engine_path), scenes(facts_path)
    same, differences = collections.Counter(), []
    for name in sorted(engine.keys() | facts.keys()):
        for kind in ("stored", "node", "connection", "path", "does"):
            ours = [line for line in facts.get(name, []) if line.startswith(kind + " ")]
            theirs = [line for line in engine.get(name, []) if line.startswith(kind + " ")]
            if len(ours) == len(theirs) and all(map(fits, theirs, ours)):
                same[kind] += len(ours)
                continue
            left, extra = list(theirs), []
            for line in ours:
                match = next((other for other in left if fits(other, line)), None)
                if match is None:
                    extra.append("facts:  " + line)
                else:
                    left.remove(match)
                    same[kind] += 1
            wrong = extra + ["engine: " + line for line in left]
            differences.append((name, kind, wrong or ["the same lines in another order"]))
    print(f"{len(engine)} scenes in the engine, {len(facts)} in the facts; the same: " + ", ".join(f"{count} {kind}" for kind, count in same.items()))
    for name, kind, lines in differences:
        print(f"\n{name}, {kind}: {len(lines)}")
        for line in lines[:12]:
            print("  " + line[:300])
    return 1 if differences else 0


def main(source, target):
    source, target = pathlib.Path(source), pathlib.Path(target)
    count = 0
    connected = {name for path in source.rglob("*.tscn") for name in re.findall(r'(?m)^\[connection .*method="(\w+)"', path.read_text(encoding="utf-8", errors="replace"))}
    for path in sorted(source.rglob("*")):
        if path.suffix not in (".tscn", ".tres", ".gd", ".godot") or any(part.startswith(".") for part in path.relative_to(source).parts):
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        if path.suffix == ".gd":
            text = script(text, connected)
        if path.name == "project.godot":
            # Autoloads and plugins would run code.
            text = re.sub(r"(?ms)^\[(autoload|editor_plugins)\].*?(?=^\[|\Z)", "", text)
        out = target / path.relative_to(source)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8", newline="\n")
        count += 1
    print(f"{count} files")


if __name__ == "__main__":
    if sys.argv[1] == "--compare":
        sys.exit(compare(*sys.argv[2:]))
    main(*sys.argv[1:])
