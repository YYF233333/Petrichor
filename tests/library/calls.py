"""A Core-E program for the engine's classes: a line for each of their methods, worked out here from
the API of the build, which the run time compares with its own from ClassDB; and methods that call
some of them, for project/calls_test.gd.
"""

import json
import pathlib

import rows
from builtin_rows import FORWARDS

RANGES = {
    "int8": (-128, 127),
    "int16": (-32768, 32767),
    "int32": (-2147483648, 2147483647),
    "uint8": (0, 255),
    "uint16": (0, 65535),
    "uint32": (0, 4294967295),
    "char32": (0, 4294967295),
}
# Methods of the program, and what each calls.
CALLS = {
    "add_child": "Node.add_child",
    "child_count": "Node.get_child_count",
    "find_children": "Node.find_children",
    "priority": "Node.set_process_priority",
    "set_owner": "Node.set_owner",
    "parent": "Node.get_parent",
    "exists": "FileAccess.file_exists",
    "open": "FileAccess.open",
    "length": "FileAccess.get_length",
    "emit": "Object.emit_signal",
    "add_signal": "Object.add_user_signal",
    "create_item": "Tree.create_item",
}
TRIED = "Result[FileAccess, int]"


class Api:
    def __init__(self, path):
        self.classes = {c["name"]: c for c in json.loads(pathlib.Path(path).read_text(encoding="utf-8"))["classes"]}

    def counted(self, name):
        while name and name != "RefCounted":
            name = self.classes[name].get("inherits")
        return bool(name)

    def text(self, written):
        """The type as Core-E has it, or None for a pointer."""
        if "*" in written:
            return None
        kind, _, rest = written.partition("::")
        if kind in ("enum", "bitfield"):
            return "int"
        return f"Array[{rest}]" if kind == "typedarray" else written

    def held(self, text):
        return text == "Object" or self.counted(text) if text in self.classes else rows.holds(text)

    def line(self, cls, method):
        """The parameters, the result and the request, or None where a pointer is among them."""
        params, lent, checks = [], [], []
        receiver = [] if method["is_static"] else [{"type": cls}]
        for i, a in enumerate(receiver + method.get("arguments", [])):
            text = self.text(a["type"])
            if text is None:
                return None
            if self.held(text):
                lent.append(str(i))
            if a.get("meta") in RANGES:
                checks.append(" pre fitsInt(#{}, {}, {}) else NarrowInt".format(i, *RANGES[a["meta"]]))
            if text in self.classes:
                if a.get("default_value") == "null":
                    text += "?"
                else:
                    checks.append(f" pre @rt.object_alive(#{i}) else ObjectFreed")
            params.append(text)
        if method["is_vararg"]:
            lent.append(str(len(params)))
            params.append("Array")
        result = self.text(method["return_value"]["type"]) if "return_value" in method else ""
        if result is None:
            return None
        result += "?" if result in self.classes else ""
        borrow = f" borrow [{', '.join(lent)}]" if lent else ""
        failure = " failed(Fault) fault" if method["name"] in FORWARDS else ""
        return params, result, f"request engine.call.{cls}.{method['name']}({', '.join(params)}){borrow} yields{''.join(checks)} {{ ok({result}){failure} }}"


def generate(api_path):
    """The program, the number of methods in it and of those that have a pointer."""
    api, made = Api(api_path), rows.Program()
    made.fault("ObjectFreed")
    made.fault("NarrowInt")
    made.lines["fitsInt"] = "prim fitsInt(int, int, int) -> bool"
    made.lines["rt.object_alive"] = "storage rt.object_alive(Object): bool ro shared"
    # An Object can be RefCounted only in a program that releases one.
    made.lines["value.drop[Object]"] = "request value.drop[Object](Object) take [0] yields releases { done() }"
    count = pointers = 0
    for cls, c in api.classes.items():
        for m in c.get("methods", []):
            if not m["is_virtual"]:
                row = api.line(cls, m)
                count += row is not None
                pointers += row is None
                if row:
                    made.lines[f"engine.call.{cls}.{m['name']}"] = row[2]
    for name, method in CALLS.items():
        cls, called = method.split(".")
        params, result, _ = api.line(cls, next(m for m in api.classes[cls]["methods"] if m["name"] == called))
        operands = ", ".join(f"a{i}" for i in range(len(params)))
        made.method(name, params, result or None, f"op[ask engine.call.{method}]({operands}) @m#func_1")

    def one(name, params, result, line):
        asked = line.split(" ", 1)[1].split("(")[0]
        made.lines[asked] = line
        made.method(name, params, result, f"op[ask {asked}]({', '.join(f'a{i}' for i in range(len(params)))}) @m#func_1")

    for t in ("Node", "Resource"):
        one(f"new_{t}", [], t, f"request engine.new.{t}() yields {{ made({t}) failed(Fault) fault }}")
    one("free_it", ["Object"], None, "request engine.free(Object) borrow [0] yields { done() failed(Fault) fault }")
    one("the_engine", [], "Engine", "request engine.singleton.Engine() { ok(Engine) null(Fault) fault }")
    one("autoload", [], "Node", "request autoload.Main() { ok(Node) failed(Fault) fault }")
    made.lines["engine.try"] = f"request engine.try.FileAccess.open(String, int) borrow [0] yields {{ ok({TRIED}) failed(Fault) fault }}"
    made.lines["value.text"] = f"request value.text[{TRIED}]({TRIED}) borrow [0] yields {{ done(String) failed(Fault) fault }}"
    made.lines["value.drop"] = f"request value.drop[{TRIED}]({TRIED}) take [0] yields releases {{ done() }}"
    made.method("try_open", ["String", "int"], "String", f"let (t) = op[ask engine.try.FileAccess.open](a0, a1) @m#func_1 in\n    op[ask value.text[{TRIED}]](t) @m#func_1")
    types = [f"type {cls} = class" + (f" extends {c['inherits']}" if "inherits" in c else "") for cls, c in api.classes.items()]
    return made.text(["type Result[T, E] = { Ok(T), Err(E) }", *types]), count, pointers
