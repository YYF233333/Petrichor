"""The rows on the engine's own types (src/library/builtin_rows.py) as a Core-E program with a
method for each, and GDScript that works out what each has to give, by the expression that it has
for the row: `a.lerp(b, c)` for `Vector2.lerp`.

What has no such expression, or gives something else each time, is left out: LEFT_OUT in the
GDScript says why.
"""

import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "src/library"))
import rows as program
from builtin_rows import OPERATORS, STATEFUL, TYPES, rows

SYMBOLS = {n: s.removeprefix("unary") for s, n in OPERATORS.items()}
SILENT = {"util.push_error", "util.push_warning"}


def expression(params, how):
    kind, number, what, which = how
    t, names = TYPES[number], "abcdefghijklmnop"[: len(params)]
    if kind == "METHOD":
        return f"return a.{what}({', '.join(names[1:])})"
    if kind == "STATIC":
        return f"return {t}.{what}({', '.join(names)})"
    if kind == "CONSTRUCTOR":
        return f"return {t}({', '.join(names)})"
    if kind == "OPERATOR":
        return f"return {SYMBOLS[which]}a" if len(params) == 1 else f"return a {SYMBOLS[which]} b"
    if kind == "MEMBER":
        return f"return a.{what}"
    if kind == "WITH_MEMBER":
        return f"a.{what} = b; return a"
    if kind == "AXIS":
        return "return a[b]"
    if kind == "WITH_AXIS":
        return "a[b] = c; return a"
    if kind == "CONSTANT":
        return f"return {t}.{what}"
    if kind == "UTILITY":
        return f"return {what}({', '.join(names)})"
    if kind == "DIVIDE_ITEMS":
        return f"return a {'%' if which else '/'} b"
    if kind == "DIVISOR_OK":
        return "return " + " and ".join(f"a[{i}] != 0" for i in range(which))
    return None


def left_out(name, params, result, body, line):
    if result in ("Array", "Dictionary") and name.startswith(f"{result}.new.") and len(params) > 1:
        return "needs agreeing type tags, class names and scripts (project_build/constructors.pet)"
    if {"Callable", "Signal", "Object"} & {*params, result.removesuffix("?")}:
        return "a Callable, a Signal or an object, which the test does not compare"
    if name.removeprefix("util.") in STATEFUL or name in ("Array.shuffle", "Array.pick_random"):
        return "gives something else each time"
    if name in SILENT:
        return "writes to the console"
    if body is None:
        return "takes any number of arguments"
    if ".divisorOk(" in line and not name.endswith(".divisorOk"):
        return "has a check of the engine's in its precondition, which admission does not take yet"
    return None


def generate(api_path):
    """The program, the GDScript, and why each row is left out."""
    api = json.loads(pathlib.Path(api_path).read_text(encoding="utf-8"))
    all_rows = rows(api)
    made, table, functions, out = program.Program(), [], [], {}
    for name, (line, how) in sorted(all_rows.items()):
        m = re.match(r"(prim|request) [\w.]+\((.*?)\)(?: -> (\w+))?", line)
        params = m[2].split(", ") if m[2] else []
        done = re.search(r"done\(([\w?]*)\)", line)
        result = m[3] or (done[1] if done else "")
        body = expression(params, how)
        if why := left_out(name, params, result, body, line):
            out[name] = why
            continue
        made.lines[name] = line
        for fault in re.findall(r" else (\w+)", line):
            made.fault(fault)
        method = name.replace(".", "_")
        operands = ", ".join(f"a{i}" for i in range(len(params)))
        ask = "ask " if m[1] == "request" else ""
        made.method(method, params, result or None, f"op[{ask}{name}]({operands}) @m#func_1")
        if not result:
            body = body.replace("return ", "", 1) + "; return null"
        items = next((int(x) for x in re.findall(r"inRange\(#1, (\d+)\)", line)), 0)
        row = [method, params, items, "divisorOk(#1)" in line, how[0].startswith("WITH")]
        functions.append(f"static func f{len(table)}(v):\n\t" + "".join(f"var {x} = v[{i}]; " for i, x in enumerate("abcdefghijklmnop"[: len(params)])) + body + "\n")
        table.append(f"\t{json.dumps(row)},\n")
    script = f"""extends RefCounted

# Written by tests/library/engine_rows.py.

# The method, its types, how many items an index has, whether the second operand
# divides, and whether GDScript changes the first one.
const ROWS := [
{''.join(table)}]
const LEFT_OUT := {json.dumps(out, indent=chr(9))}

""" + "\n".join(functions)
    return made.text(), script, out
