"""The rows of Σ for the functions of the engine's own types, by a rule from its API, and how
C++ calls each.

- Names. Method m of type T is `T.m`, its constructor from A and B `T.new.A.B`,
  its operator with B on the right `T.WORD.B` (WORDS), its member x `T.x` and
  `T.with_x`, which gives a T with another x, its items `T.axis` and
  `T.with_axis`, its constant K `T.K`. Global function f is `util.f`.
- Parameters. The receiver comes first. Each parameter of the API has a
  place, and the caller fills in the API's defaults. Those after the last,
  where the API takes any number, come as one Array.
- Kind. It is a primitive where no type in it carries a holding and its result
  depends on the operands alone. Else it is a request, which borrows each
  operand that carries a holding and gives a new one with its result.

`!=`, `>`, `>=` and `in` have no rows: src/ops/methods.txt makes them of the others.

    python src/library/builtin_rows.py <extension_api.json> <builtins.gen.inc> [builtins.e]
"""

import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import fresh

HELD = {"String", "StringName", "NodePath", "Array", "Dictionary", "Callable", "Signal", "Variant", "Object"}
# methods.txt supplies operations within this set. A scalar times a vector still uses the engine.
SPEC_TYPES = {"int", "float", "bool", "Nil", "Array", "Dictionary"}
WORDS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod", "**": "pow", "unary-": "neg", "~": "inv", "&": "and", "|": "or", "^": "xor", "<<": "shl", ">>": "shr", "==": "eq", "<": "lt", "<=": "le"}
# The numbers of the operators in GDExtensionVariantOperator.
OPERATORS = {"==": 0, "<": 2, "<=": 3, "+": 6, "-": 7, "*": 8, "/": 9, "unary-": 10, "%": 12, "**": 13, "<<": 14, ">>": 15, "&": 16, "|": 17, "^": 18, "~": 19}
ITEMS = {"Vector2": 2, "Vector2i": 2, "Vector3": 3, "Vector3i": 3, "Vector4": 4, "Vector4i": 4, "Quaternion": 4, "Color": 4, "Transform2D": 3, "Basis": 3, "Transform3D": 4, "Projection": 4}
# Functions whose result is not theirs alone: they read or change state of the engine.
STATEFUL = {"randomize", "randi", "randf", "randi_range", "randf_range", "randfn", "seed", "rid_allocate_id", "is_instance_id_valid"}
YIELDS = {"Callable.call", "Callable.callv", "Callable.rpc", "Callable.rpc_id", "Signal.emit"}
# What they hand on can be an object that is gone, for a parameter of the engine that has a class (spec §6.3.2 point 1).
FAILS = {"Callable.call_deferred", "Signal.emit"}
# These methods pass a name and arguments on, possibly to a signal. The compiler and
# loader give them a fault reply. Handed follows the same routes at run time.
FORWARDS = {
    "call": "CALL", "call_deferred": "CALL", "call_thread_safe": "CALL", "call_deferred_thread_group": "CALL",
    "callv": "CALLV", "emit_signal": "EMIT", "propagate_call": "PROPAGATE",
    "call_group": "GROUP", "call_group_flags": "GROUP_FLAGS", "call_recursive": "RECURSIVE",
    "rpc": "RPC", "rpc_id": "RPC_ID",
}
# The types by their numbers in GDExtensionVariantType.
TYPES = """Nil bool int float String Vector2 Vector2i Rect2 Rect2i Vector3 Vector3i Transform2D Vector4 Vector4i Plane Quaternion AABB
    Basis Transform3D Projection Color StringName NodePath RID Object Callable Signal Dictionary Array PackedByteArray PackedInt32Array
    PackedInt64Array PackedFloat32Array PackedFloat64Array PackedStringArray PackedVector2Array PackedVector3Array PackedColorArray
    PackedVector4Array""".split()


def held(t):
    return t.removesuffix("?") in HELD or t.startswith("Packed")


def plain(t):
    return "int" if t.startswith(("enum::", "bitfield::")) else "Array" if t.startswith("typedarray::") else t


def line_of(name, params, result, stateful=False, pres=""):
    if not stateful and not any(map(held, [*params, result or "int"])) and result:
        return f"prim {name}({', '.join(params)}) -> {result}{pres}"
    lent = [i for i, t in enumerate(params) if held(t)]
    out = f"request {name}({', '.join(params)})"
    out += f" borrow {lent}" if lent else ""
    out += " yields" if name in YIELDS else ""
    return out + pres + f" {{ done({result or ''}){' failed(Fault) fault' if name in FAILS else ''} }}"


def rows(api):
    """Every row that the rule gives, by name: its line, and how C++ finds its function: the
    kind, the type's number, a name, and a number: a hash, or which one of several."""
    out = {}

    def add(name, params, result, how, **more):
        params = [plain(p) for p in params]
        # Host facts expose an object returned by a built-in as nullable (§6.2).
        if result == "Object":
            result = "Object?"
        assert name not in out, name
        out[name] = (line_of(name, params, plain(result) if result else None, **more), how)

    for cls in api["builtin_classes"]:
        t = cls["name"]
        number = TYPES.index(t)
        for m in cls.get("methods", []):
            params = ([] if m["is_static"] else [t]) + [a["type"] for a in m.get("arguments", [])] + (["Array"] if m["is_vararg"] else [])
            kind = ("STATIC" if m["is_static"] else "METHOD") + ("_ANY" if m["is_vararg"] else "")
            add(f"{t}.{m['name']}", params, m.get("return_type"), (kind, number, m["name"], m["hash"]))
        for o in cls["operators"]:
            right = o.get("right_type")
            if o["name"] not in WORDS or right in ("Variant", "Object", "Nil") or (o["name"] == "%" and t in ("String", "StringName")):
                continue
            if t in SPEC_TYPES and (t not in ("int", "float") or not right or right in SPEC_TYPES):
                continue
            pres, how = "", ("OPERATOR", number, right or "Nil", OPERATORS[o["name"]])
            if o["name"] in "/%" and re.fullmatch(r"Vector\di", t) and right != "float":
                pres = " pre divisorOk(#1) else IntDivByZero" if right == "int" else f" pre {t}.divisorOk(#1) else IntDivByZero"
                # The engine cuts the int to 32 bits, and has no answer for the
                # smallest one by -1; the language divides in 64 (spec §4.4.1).
                how = ("DIVIDE_ITEMS", number, "one" if right == "int" else "", o["name"] == "%")
            add(".".join([t, WORDS[o["name"]]] + ([right] if right else [])), [t] + ([right] if right else []), o["return_type"], how, pres=pres)
        for c in cls["constructors"]:
            params = [a["type"] for a in c.get("arguments", [])]
            if t in SPEC_TYPES and (t not in ("Array", "Dictionary") or params in ([], [t])):
                continue
            add(".".join([t, "new", *params]), params, t, ("CONSTRUCTOR", number, "", c["index"]))
        if t in SPEC_TYPES:
            continue
        for m in cls.get("members", []):
            add(f"{t}.{m['name']}", [t], m["type"], ("MEMBER", number, m["name"], 0))
            add(f"{t}.with_{m['name']}", [t, m["type"]], t, ("WITH_MEMBER", number, m["name"], 0))
        if t in ITEMS and "indexing_return_type" in cls:
            pres, item = f" pre inRange(#1, {ITEMS[t]}) else IndexOutOfRange", cls["indexing_return_type"]
            add(f"{t}.axis", [t, "int"], item, ("AXIS", number, "", 0), pres=pres)
            add(f"{t}.with_axis", [t, "int", item], t, ("WITH_AXIS", number, "", 0), pres=pres)
        for c in cls.get("constants", []):
            if c["type"] != "int":
                add(f"{t}.{c['name']}", [], c["type"], ("CONSTANT", number, c["name"], 0))
        if re.fullmatch(r"Vector\di", t):
            add(f"{t}.divisorOk", [t], "bool", ("DIVISOR_OK", number, "", ITEMS[t]))
    for f in api["utility_functions"]:
        params = [a["type"] for a in f.get("arguments", [])]
        if f["is_vararg"]:
            params = ["String"]  # methods.txt has the text of all the arguments made first.
        add(f"util.{f['name']}", params, f.get("return_type"), ("UTILITY" + ("_ANY" if f["is_vararg"] else ""), 0, f["name"], f["hash"]), stateful=f["name"] in STATEFUL)
    return out


def generate(api_path, out_path, lean_path=None, forwards_path=None):
    api = json.loads(pathlib.Path(api_path).read_text(encoding="utf-8"))
    table = sorted(rows(api).items())
    if lean_path:
        fresh.write(lean_path, "".join(line + "\n" for _, (line, _) in table))
    if forwards_path:
        fresh.write(forwards_path, "".join(f'\t{{ "{name}", Forward::{how} }},\n' for name, how in FORWARDS.items()))
    if out_path:
        lines = [f'	{{ "{name}", "{line}", Builtin::{kind}, {number}, "{what}", {int(which)} }},' for name, (line, (kind, number, what, which)) in table]
        fresh.write(out_path, "// Generated by src/library/builtin_rows.py from the engine's API. Do not edit.\n" + "\n".join(lines) + "\n")


if __name__ == "__main__":
    generate(*sys.argv[1:])
