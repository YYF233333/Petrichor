"""The type of each global function's result, by the types of its arguments: the checker against Godot.

    python tests/cases/functions.py [GODOT] [--program EXE] [--library LIB] [--show] [--all]

No rule of the checker can notice a line that is missing from its table, as `floor(Vector2i)` was.
The set is finite, so this goes through it: every utility function of the engine's API and `len`,
with every type that a Variant can hold for each argument. Godot calls the function (steps with a
result of null count as refused, as none of these functions gives null). The checker is asked for
the static type of the same call.

- A function with arguments of any type gets all pairs of types, and of three arguments all triples
  in Godot; the checker is asked for those that Godot takes, and for those whose later places are
  numbers or of the type of the first.
- One with typed arguments gets every type in one place, with fitting values in the others.

functions.txt lists the differences. Those behind `## On purpose` have the rule of the spec that says
so, those behind `## Wrong` are mistakes of the checker that wait for their repair, and those behind
`## Open` wait for a sentence of the spec. The run fails with a difference that is not in it, and with
a line of it that no difference needs any more.
"""

import argparse
import collections
import fnmatch
import itertools
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

import run

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.append(str(ROOT / "tests" / "exec"))  # Behind this folder, as both have a run.py.
from project_jobs import FLAGS, GODOT, without_console

API = ROOT / "thirdparty" / "godot-cpp" / "gdextension" / "extension_api-4-8.json"
WORK = ROOT / "build" / "function-types"
LISTED = HERE / "functions.txt"
PACKED = {f"Packed{n}Array": f"Packed{n}Array([{v}])" for n, v in (("Byte", "1"), ("Int32", "1"), ("Int64", "1"), ("Float32", "1.0"), ("Float64", "1.0"), ("String", '"a"'), ("Vector2", "Vector2()"), ("Vector3", "Vector3()"), ("Color", "Color()"), ("Vector4", "Vector4()"))}
# Values of each type. More than one where the result's type could follow the value.
VALUES = {
    "bool": ["true", "false"],
    "int": ["1", "3", "-2"],
    "float": ["1.5", "0.25", "-2.0"],
    "String": ['"1"', '"b"'],
    **{t: [f"{t}(1, 2)", f"{t}(3, 1)"] for t in ("Vector2", "Vector2i")},
    **{t: [f"{t}(1, 2, 3)", f"{t}(3, 1, 2)"] for t in ("Vector3", "Vector3i")},
    **{t: [f"{t}(1, 2, 3, 4)", f"{t}(4, 3, 2, 1)"] for t in ("Vector4", "Vector4i")},
    "Rect2": ["Rect2(1, 2, 3, 4)"],
    "Rect2i": ["Rect2i(1, 2, 3, 4)"],
    **{t: [f"{t}.IDENTITY"] for t in ("Transform2D", "Quaternion", "Basis", "Transform3D", "Projection")},
    "Plane": ["Plane(0, 1, 0, 1)"],
    "AABB": ["AABB(Vector3(), Vector3.ONE)"],
    "Color": ["Color(1, 0, 0)", "Color(0, 1, 0)"],
    "StringName": ['&"1"'],
    "NodePath": ['^"a"'],
    "RID": ["RID()"],
    "Object": ["node"],
    "Callable": ["Callable(node, \"get_name\")"],
    "Signal": ["node.ready"],
    "Dictionary": ["{1: 2}"],
    "Array": ["[1, 2]"],
    **{t: [v] for t, v in PACKED.items()},
    "PackedByteArray": ["var_to_bytes(1)"],  # So that bytes_to_var() has something to read.
}
NUMBERS = ("int", "float")
# Not called: they end the program or wait for a random number's state, and have no type to compare.
LEFT_OUT = {"seed", "randomize"}

Function = collections.namedtuple("Function", "name params result")


def functions():
    found = [Function("len", ["Variant"], "int")]
    for f in json.loads(API.read_text(encoding="utf-8"))["utility_functions"]:
        if f["name"] not in LEFT_OUT and "return_type" in f:
            params = [a["type"] for a in f.get("arguments", [])]
            found.append(Function(f["name"], params, f["return_type"]))
            if f["is_vararg"] and f["return_type"] == "Variant":
                found.append(Function(f["name"], [*params, "Variant"], f["return_type"]))
    return found


def calls(function):
    """Each tuple of types that Godot is asked for."""
    free = [i for i, t in enumerate(function.params) if t == "Variant"]
    fitting = [("float" if t == "float" else t) for t in function.params]
    if len(free) == len(function.params):
        return list(itertools.product(VALUES, repeat=len(free)))
    found = []
    for i in range(len(function.params)):
        for t in VALUES:
            found.append(tuple(t if j == i else ("int" if u == "Variant" else u) for j, u in enumerate(fitting)))
    return list(dict.fromkeys(found))


def in_godot(asked, godot):
    """(name, types) -> the types that the results have, for the calls that Godot takes."""
    lines = ["extends SceneTree", "", "var node := Node.new()", "var out := {}", ""]
    for n, f in enumerate(dict.fromkeys(asked)):
        names = "abcdefgh"[: len(f.params)]
        lines += [f"static func f{n}({', '.join(names)}):", f"\treturn {f.name}({', '.join(names)})", ""]
    lines += ["func _initialize() -> void:", "\tEngine.print_error_messages = false", "\tvar values := {"]
    lines += [f"\t\t\"{t}\": [{', '.join(v)}]," for t, v in VALUES.items()]
    lines += ["\t}"]
    for n, f in enumerate(dict.fromkeys(asked)):
        lines.append(f"\task({json.dumps(f.name)}, f{n}, JSON.parse_string(FileAccess.get_file_as_string(\"res://{n}.json\")), values)")
        (WORK / f"{n}.json").write_text(json.dumps(asked[f]), encoding="utf-8")
    lines += [
        "\tFileAccess.open(\"res://out.json\", FileAccess.WRITE).store_string(JSON.stringify(out))",
        "\tnode.free()",
        "\tquit()",
        "",
        "func ask(name: String, f: Callable, calls: Array, values: Dictionary) -> void:",
        "\tfor types: Array in calls:",
        "\t\tvar kinds := {}",
        "\t\tfor n in 9:",
        "\t\t\tvar args := []",
        "\t\t\tfor i in types.size():",
        "\t\t\t\tvar some: Array = values[types[i]]",
        "\t\t\t\targs.append(some[(n / (1 if i == 0 else 3) + (n if i == 2 else 0)) % some.size()])",
        "\t\t\tvar got = f.callv(args)",
        "\t\t\tif typeof(got) == TYPE_NIL:",
        "\t\t\t\tbreak  # Types that do not go together do not for any value.",
        "\t\t\tkinds[type_string(typeof(got))] = true",
        "\t\tif kinds:",
        "\t\t\tout[\"%s %s\" % [name, \" \".join(types)]] = kinds.keys()",
    ]
    (WORK / "main.gd").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    (WORK / "project.godot").write_text("config_version=5\n", encoding="utf-8", newline="\n")
    said = subprocess.run([godot, "--headless", "--path", WORK, "--script", "res://main.gd"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600, creationflags=FLAGS)
    if not (WORK / "out.json").exists():
        sys.exit("Godot does not come to the end:\n" + said.stdout.decode(errors="replace")[-3000:])
    found = json.loads((WORK / "out.json").read_text(encoding="utf-8"))
    return {(k.split(" ")[0], tuple(k.split()[1:])): sorted(v) for k, v in found.items()}


def of_checker(asked, program, library):
    """(name, types) -> the static type, or None where the checker refuses the call."""
    head = "struct Probe:\n\tvar x: int\n"
    projects, where = [], {}
    for n in range(0, len(asked), 400):
        text = head
        for m, (name, types) in enumerate(asked[n : n + 400]):
            params = ", ".join(f"{c}: {t}" for c, t in zip("abcdefgh", types))
            text += f"\nfunc f{m}({params}) -> void:\n\tvar r: Probe = {name}({', '.join('abcdefgh'[: len(types)])})\n"
            where[f"types/{n}", 5 + 3 * m + 1 - 1] = (name, types)
        projects.append(run.Project(f"types/{n}", [run.File("types.pet", text.encode(), 1, "types.pet")], []))
    ended = []
    reports, _ = run.reports_of(projects, [program.resolve(), library.resolve()], ended)
    if ended:
        sys.exit(f"the checker ended: {ended}")
    found, others = {}, {}
    for project in projects:
        for r in reports[project.name]:
            if r.severity != "error":
                continue
            call = where.get((project.name, r.line))
            if call is None:
                sys.exit(f"an error beside the calls: line {r.line} {r.text}")
            shown = re.fullmatch(r'Expected "Probe", found "(.*)"\.', r.text)
            if shown:
                found[call] = shown[1]
            elif not run.answers(r):
                found.setdefault(call, "unsupported")  # So the call counts neither as refused nor as typed.
            else:
                others[call] = f"{r.code}: {r.text}"
    return {call: None if call in others else found.get(call, "no error") for call in where.values()}, others


def like(static, results):
    """Whether the results have the static type."""
    static = static.removesuffix("?")
    if static == "Variant":
        return True
    return [{"Node": "Object", "WeakRef": "Object"}.get(static, static.partition("[")[0])] == results


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("godot", nargs="?", default=GODOT)
    options.add_argument("--program", type=pathlib.Path, default=run.PROGRAM)
    options.add_argument("--library", type=pathlib.Path, default=run.LIBRARY)
    options.add_argument("--show", action="store_true", help="every call that both take, with its type")
    options.add_argument("--all", action="store_true", help="all differences")
    given = options.parse_args()
    shutil.rmtree(WORK, ignore_errors=True)
    WORK.mkdir(parents=True)

    asked = {f: calls(f) for f in map(lambda f: Function(f.name, tuple(f.params), f.result), functions())}
    theirs = in_godot(asked, without_console(os.path.abspath(given.godot)))
    question = []
    for f, some in asked.items():
        for types in some:
            near = len(types) < 3 or f.params != ("Variant",) * len(types) or all(t in (*NUMBERS, types[0]) for t in types[1:])
            if near or (f.name, types) in theirs:
                question.append((f.name, types))
    ours, why = of_checker(list(dict.fromkeys(question)), given.program, given.library)

    listed, state = [], ""
    for line in LISTED.read_text(encoding="utf-8").splitlines():
        if line.startswith("## "):
            state = line[3:]
        elif line and not line.startswith("#"):
            listed.append((*(x.strip() for x in line.split(" | ")), state))
    used, wrong, same, known = set(), [], 0, collections.Counter()
    for call, static in ours.items():
        godot = theirs.get(call, [])
        if static is None and not godot or static is not None and godot and like(static, godot):
            same += 1
            if given.show and static:
                print(f"{call[0]}({', '.join(call[1])}) -> {static}")
            continue
        text, own, other = f"{call[0]}({', '.join(call[1])})", static or "refused", " or ".join(godot) or "refused"
        line = next((l for l in listed if fnmatch.fnmatchcase(text, l[0]) and fnmatch.fnmatchcase(own, l[1]) and fnmatch.fnmatchcase(other, l[2])), None)
        if line:
            used.add(line)
            known[line[-1]] += 1
        else:
            wrong.append(f"{text}: {own}, in Godot {other}" + (f"  ({why[call]})" if call in why else ""))
    for line in wrong[: None if given.all else 60]:
        print(line)
    if len(wrong) > 60 and not given.all:
        print(f"and {len(wrong) - 60} more; --all shows them")
    idle = [l for l in listed if l not in used]
    for line in idle:
        print(f"no difference needs this line any more: {' | '.join(line[:-1])}")
    print(f"{len(ours)} calls of {len({f.name for f in asked})} functions: {same} alike, {known['On purpose']} otherwise on purpose, {known['Wrong']} known to be wrong, {known['Open']} open, {len(wrong)} new")
    return 1 if wrong or idle else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    import index

    run.index = index
    sys.exit(main())
