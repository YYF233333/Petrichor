"""Writes a project of random scenes that inherit each other, have instances of each other,
and change, move and add nodes inside of them, for tests/editor/run.py: real projects have few
such scenes.

    python tests/compiler/front/random_scenes.py <new folder> <seed> <scenes>
"""

import pathlib
import random
import sys

TYPES = ["Node", "Node2D", "Control", "Label", "Timer", "Sprite2D"]
TEXTS = ["x", r"a \\\"b", "ä", "two\nlines"]
METHODS = ["queue_free", "get_index"]  # Of every node: with binds, the engine wants the method to be there.
SCRIPTS = {"a": "Node", "b": "Node2D", "c": "Control"}
BASES = {"Node": ["Node"], "Node2D": ["Node", "Node2D"], "Control": ["Node", "Control"], "Label": ["Node", "Control"], "Timer": ["Node"], "Sprite2D": ["Node", "Node2D"]}


class Item:
    """A node as the scene has it once it is open."""

    def __init__(self, name, type_, owner):
        self.name, self.type, self.owner, self.children = name, type_, owner, []

    def copy(self, owners):
        made = Item(self.name, self.type, None)
        owners[id(self)] = made
        made.owner = owners.get(id(self.owner))
        made.children = [child.copy(owners) for child in self.children]
        return made

    def walk(self, path="."):
        yield path, self
        for child in self.children:
            yield from child.walk(child.name if path == "." else f"{path}/{child.name}")


def values(rng):
    found = []
    if rng.random() < 0.4:
        found.append(f"process_priority = {rng.randrange(5)}")
    if rng.random() < 0.3:
        found.append('editor_description = "' + rng.choice(TEXTS) + '"')
    if rng.random() < 0.25:
        found.append(f"unique_name_in_owner = {rng.choice(['true', 'true', 'false'])}")
    if rng.random() < 0.2:
        found.append(f'metadata/m = [{rng.randrange(9)}, &"n", {{"k": Vector2(1, 2)}}]')
    return found


def scene(rng, number, before):
    externals, body, connections = [], [], []

    def external(kind, path):
        line = f'[ext_resource type="{kind}" path="res://{path}" id="{{}}"]'
        if line not in externals:
            externals.append(line)
        return f'ExtResource("{externals.index(line)}")'

    def section(header, type_=None):
        lines = values(rng)
        if number == 0 and not body:
            lines.append(r'"metadata/quoted_key" = "a\"b\\c\né\u0065\U000041😀"')
            lines.append('metadata/values = [-2.5, 1e3, true, null, inf, #ff0000, Dictionary[String, Array]({"k": []})]')
        fitting = [name for name, base in SCRIPTS.items() if type_ and base in BASES[type_]]
        if fitting and rng.random() < 0.3:
            lines.insert(0, f"script = {external('Script', rng.choice(fitting) + '.gd')}")
        elif type_ and rng.random() < 0.05:
            lines.insert(0, "script = null")
        body.append("\n".join([header] + lines) + "\n")

    if before and rng.random() < 0.45:
        path, inner = rng.choice(before)
        root = inner.copy({})
        root.name = f"S{number}"
        section(f'[node name="S{number}" instance={external("PackedScene", path)}]', root.type)
    else:
        root = Item(f"S{number}", rng.choice(TYPES), None)
        section(f'[node name="S{number}" type="{root.type}"]', root.type)
    count = 0
    changed = set()
    for _ in range(rng.randrange(1, 9)):
        path, parent = rng.choice(list(root.walk()))
        index = f' index="{rng.randrange(len(parent.children) + 1)}"' if rng.random() < 0.4 else ""
        kind = rng.random()
        if kind < 0.35 and path != "." and parent.owner is not root:
            # A node of an inner scene is changed where it stands, once.
            if id(parent) in changed:
                continue
            changed.add(id(parent))
            above, _, name = path.rpartition("/")
            section(f'[node name="{name}" parent="{above or "."}"]', parent.type)
            continue
        count += 1
        name = rng.choice([f"N{count}", f"N{count}", "Same"])
        if any(child.name == name for child in parent.children):
            continue
        if kind < 0.65 and before:
            other, inner = rng.choice(before)
            made = inner.copy({})
            section(f'[node name="{name}" parent="{path}"{index} instance={external("PackedScene", other)}]', made.type)
        else:
            made = Item(name, rng.choice(TYPES), root)
            section(f'[node name="{name}" type="{made.type}" parent="{path}"{index}]', made.type)
        made.name, made.owner = name, root
        parent.children.insert(int(index.split('"')[1]) if index else len(parent.children), made)
    nodes = [path for path, _ in root.walk()]
    for i in range(rng.randrange(3)):
        flags = rng.choice(["", " flags=3", " flags=18"])
        binds = rng.choice(["", " binds= [1, null]"])
        connections.append(f'[connection signal="{rng.choice(["ready", "tree_exited", "renamed"])}" from="{rng.choice(nodes)}" to="{rng.choice(nodes)}" method="{METHODS[i]}"{flags}{binds}]')
    header = ["[gd_scene format=3]\n"] + [line.format(i) for i, line in enumerate(externals)]
    # Ids are texts in the file.
    return "\n".join(header) + "\n\n" + "\n".join(body) + "\n" + "\n".join(connections) + "\n", root


def main(folder, seed, count):
    folder = pathlib.Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    rng = random.Random(int(seed))
    write = lambda name, text: (folder / name).write_text(text, encoding="utf-8", newline="\n")
    main_scene = f"s{rng.randrange(int(count)):03}.tscn"
    write("project.godot", f'config_version=5\n\n[application]\n\nconfig/name="random"\nrun/main_scene="res://{main_scene}"\n')
    for name, base in SCRIPTS.items():
        write(f"{name}.gd", f"extends {base}\n")
    before = []
    for number in range(int(count)):
        text, root = scene(rng, number, before)
        write(f"s{number:03}.tscn", text)
        if sum(1 for _ in root.walk()) < 60:
            before.append((f"s{number:03}.tscn", root))
    print(f"{count} scenes")


if __name__ == "__main__":
    main(*sys.argv[1:])
