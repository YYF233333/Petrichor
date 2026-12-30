"""A Core-E program with one method for each row of the library that C++ answers, at the types that
a test wants. `res://rows.e` of the test project is one.

    python tests/library/rows.py <out.e>

The method `array_push__int(a0, a1)` of its class asks `array.push[int]` and gives what the row
gives; a storage has a second one, `array_at__int__set(a0, a1, new)`, that writes. So GDScript
calls a single row with values of its own, through the checks, the lowering and the loader that
every program goes through.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/library"))
from gen_library import Row, split
from gen_rows import LIBRARY, lists, marked, replies

CLASS = "script.Rows"
MODE = f"{CLASS}.Mode"
# The types whose values carry a holding (src/exec/widths.txt), and the classes here.
HELD = set(re.findall(r"^engine (\w+) .* held$", (ROOT / "src/exec/widths.txt").read_text(encoding="utf-8"), re.M)) | {"RefCounted"}
PACKED = {"PackedByteArray": "int", "PackedInt32Array": "int", "PackedInt64Array": "int", "PackedFloat32Array": "float", "PackedFloat64Array": "float",
          "PackedStringArray": "String", "PackedVector2Array": "Vector2", "PackedVector3Array": "Vector3", "PackedVector4Array": "Vector4", "PackedColorArray": "Color"}
ITEMS = ["int", "float", "bool", "String", "StringName", "NodePath", "Vector2", "Vector2i", "Color", "Transform3D", "Variant", "Node?", "RefCounted", "Array[int]", "PackedInt32Array"]
KEYS = ["int", "float", "String", "StringName", "Vector2", "Node?"]
VALUES = ["int", "float", "String", "Variant", "RefCounted", "Array[int]"]
SCALARS = ["int", "float", "bool", "String", "StringName", "Variant", "Vector2", "int?", "String?", "Node?", "RefCounted", "RefCounted?", "Array[int]", "Array[float]", "Array[String]", "Array[Variant]", "Array[RefCounted]",
           "Array[Node?]", "Dictionary[String, int]", "PackedInt32Array", "PackedStringArray", "Transform3D"]


def types_of(name, letters):
    """The types at which a row is tested."""
    if not letters:
        return [()]
    if name.startswith("array."):
        return [(t,) for t in ITEMS]
    if name == "packed.from_array":
        return [(p, s) for p, item in PACKED.items() for s in (item, "Variant")]
    if name.startswith("packed."):
        return [(t,) for t in PACKED]
    if name.startswith("dict."):
        return [(k, v) for k in KEYS for v in (VALUES if k in ("int", "String") else ["int"])]
    if name == "value.eq_to":
        return [("int", "float"), ("float", "int"), ("String", "StringName"), ("Variant", "Variant"), ("int?", "int"), ("int?", "Variant"), ("Array[Node?]", "Array")]
    if name in ("value.freeze", "value.deep_copy", "value.deep_copy_resources"):
        return [("Array[int]",), ("Array[Variant]",), ("Variant",), ("PackedInt32Array",), ("Dictionary[Node?, int]",)]
    if name == "variant.of":
        return [(t,) for t in ITEMS if t != "Variant"]
    if name == "variant.construct":
        return [(t,) for t in ("int", "float", "bool", "String", "StringName", "NodePath", "Vector2", "Color", "Transform3D")]
    if name == "variant.as":
        return [(t,) for t in ITEMS if t not in ("Node?", "Variant")]
    if name == "value.encode_array":
        return [("Array[int]",)]
    if name == "value.encode_dict":
        return [("Dictionary[String, int]",)]
    if name == "container.bare":
        return [("Array[int]",), ("Array[RefCounted]",)]
    if name in ("value.less", "value.at_most"):
        return [("int",), ("float",), ("String",), ("int?",), ("Array[int]",), ("Array[float]",), ("Array",)]
    if name == "value.default":
        return [(t,) for t in SCALARS if t not in ("RefCounted", "Node?")] + [("Callable",), ("RID",)]
    if name == "value.copy":
        return [(t,) for t in [*SCALARS, "Array[Node]", "Array[Array[Node]]", "Dictionary[Node?, int]", f"Array[{MODE}]"]]
    if name == "value.eq":
        return [(t,) for t in [*SCALARS, "Dictionary[Node?, int]"]]
    if name.startswith("value."):
        return [(t,) for t in SCALARS]
    return []


def holds(t):
    """Whether a value of the type carries a holding."""
    return any(word in HELD for word in re.findall(r"\w+", t))


class Program:
    def __init__(self):
        self.lines, self.bodies, self.used = {}, [], set()

    def drop(self, t):
        if holds(t):
            self.lines[f"value.drop[{t}]"] = f"request value.drop[{t}]({t}) take [0] yields releases {{ done() }}"

    def fault(self, kind):
        self.lines[f"rt.fail.{kind}"] = f"request rt.fail.{kind}(Site) fails {kind} {{ failed(Fault) fault }}"

    def copy(self, t):
        refused = " failed(Fault) fault" if t.startswith("RefCounted") else ""
        self.lines[f"value.copy[{t}]"] = f"request value.copy[{t}]({t}) borrow [0] {{ done({t}){refused} }}"

    def row(self, row, types):
        """The row's line at the types, and what of it needs lines of its own."""
        letters = dict(zip(row.types, types))
        if "P" in letters:
            letters["T"] = PACKED[letters["P"]]
        if row.name == "container.bare":
            letters["B"] = "Array"
        put = lambda text: re.sub(r"[A-Za-z_][\w.]*", lambda m: letters.get(m[0], m[0]), text)
        params = [put(p) for p in row.params]

        def mark(m):
            kept = [i for i in split(m[2]) if holds(params[int(i)])]
            return f" {m[1]} [{', '.join(kept)}]" if kept else ""

        line = put(re.sub(r" (take|borrow) \[(.*?)\]", mark, row.line))
        head = f"{row.name}[{', '.join(types)}]" if types else row.name
        if row.name == "value.copy" and not types[0].startswith("RefCounted"):
            line = line.replace(" failed(Fault) fault", "")
        self.lines[head] = line
        for kind in re.findall(r" (?:else|empty) (\w+)", line):
            self.fault(kind)
        return head, line, params, put

    def method(self, name, params, result, body, need=()):
        for t in [*params, *([result] if result else []), *need]:
            self.drop(t)
        args = ", ".join(f"a{i}: {t}" for i, t in enumerate(params))
        head = f"{CLASS}.extends.{name}"
        self.lines["contract " + name] = f"contract {head}(Ctx, Unowned[{CLASS}]{''.join(', ' + t for t in params)}) -> ({result or ''}) ctx sync final {{ ok fault }}"
        self.bodies.append(f"{head}(ctx: Ctx, self: Unowned[{CLASS}]{', ' + args if args else ''}) -> ({result or ''}) {{\n    {body}\n}}\n")

    def add(self, row, families):
        for types in types_of(row.name, row.types):
            head, line, params, put = self.row(row, types)
            for family in re.findall(r"@([\w.]+)", line):
                self.row(families[family], types)
            name = "__".join([row.name.replace(".", "_"), *(re.sub(r"\W+", "_", t.replace("?", "_opt")).strip("_") for t in types)])
            # What the program gives beside the operands of the test.
            given = [p for p in params if p != "Site" and not p.startswith("Type[")]
            names = iter(f"a{i}" for i in range(len(given)))
            operands = ", ".join(f"op[type {p[5:-1]}]() @m#func_1" if p.startswith("Type[") else "m#func_1" if p == "Site" else next(names) for p in params)
            if row.kind == "prim":
                self.method(name, given, put(re.match(r" -> (.*?)(?= pre |$)", row.rest)[1]), f"op[{head}]({operands}) @m#func_1")
            elif row.kind == "request":
                normal = [a for a in replies(line[line.rindex("{") + 1:]) if not a[2]][0][1]
                self.method(name, given, normal[0] if normal else None, f"op[ask {head}]({operands}) @m#func_1")
            else:
                content = put(re.match(r": (.*?)(?= ro| shared| pre | write | empty |$)", row.rest)[1])
                read = f"op[load {head}]({operands}) @m#func_1"
                if holds(content):
                    self.copy(content)
                    read = f"op[ask value.copy[{content}]]({read}) @m#func_1"
                self.method(name, given, content, read)
                if " ro" not in row.rest:
                    new = f"a{len(given)}"
                    self.method(name + "__set", given + [content], None, f"scope s {{\n        let (old) = op[swapIn {head}]({operands}, {new}) @m#func_1 in\n        values()\n    }}")

    def text(self, types=("type Object = class", "type RefCounted = class extends Object", "type Node = class extends Object")):
        order = {"prim": 0, "storage": 1, "request": 2, "contract": 3}
        lines = sorted(self.lines.values(), key=lambda l: order[l.split()[0]])
        first = [l for l in lines if not l.startswith("contract")]
        head = [*types, "type Task[R] = class", "type Option[T] = { None(), Some(T) }", f"type {CLASS} = class extends RefCounted bound", f"type {MODE} = enum {{ ON = 1, OFF = 2 }}"]
        return "\n".join(head + first + [l for l in lines if l.startswith("contract")]) + "\n\n" + "\n".join(self.bodies)


def program(skip=(), kinds=()):
    rows = [Row(l) for l in LIBRARY.read_text(encoding="utf-8").splitlines() if re.match(r"(prim|storage|request) ", l)]
    named = lists()
    families = {r.name: r for r in rows}
    made = Program()
    for row in rows:
        foreign = row.params[:1] == ["Site"] or any(re.search(r"script\.|Object|Node\b|Script|Seg|Callable|WeakRef", p) for p in row.params)
        if row.kind in kinds or row.name in named["ELSEWHERE"] or row.name in named["LATER"] or foreign or row.name in skip or row.name == "value.drop":
            continue
        if row.kind == "storage" and " empty " not in row.rest:
            continue  # The lowering does not take a load of a slot that is never empty yet.
        made.add(row, families)
    return made.text()


if __name__ == "__main__":
    pathlib.Path(sys.argv[1]).write_text(program(), encoding="utf-8", newline="\n")
