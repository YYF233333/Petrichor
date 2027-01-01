"""The rows of Σ for the target's built-in types and functions, and a check that
no operation of the language is without one.

    python tests/core-e/catalogue.py [extension_api.json [builtin.e]]

src/ops/methods.txt says what each operation that the spec defines itself
becomes, on rows of src/ops/library.e. Everything else of the built-in types
and global functions keeps the engine's meaning, and its row follows from the
API by the rule of src/library/builtin_rows.py.

The check fails on a function that chapters 2 to 6 name in code, or a method
of T?, Result, Array or Dictionary, that has neither a line in methods.txt nor
a row by the rule, on a global function that takes any type and has no line, and
on a row that a line uses and nobody has.
"""

import collections
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
OPS = ROOT / "src" / "ops"
sys.path.insert(0, str(ROOT / "src" / "library"))

from builtin_rows import rows  # noqa: E402

API = ROOT / "thirdparty" / "godot-cpp" / "gdextension" / "extension_api-4-8.json"

# Names in the spec's code that are no functions of the library: notation of
# the spec, and functions, classes, cases and signals of its examples.
NOTATION = """Add Alias B C Ctor D E F Failed Full G Hit K LCA Link Lit MOVE Missing Move N Offset P P_F P_G P_cb P_delivery Pair Q R Running S S1 T U
    Unknown V X Y PackedInt32Array axis baseScript both box call_error case_name common cv data dispatch encode f first func g heal_all i icon j keyDomain left loc m make me name
    native nativeBase need next op pair project push required right root run s same self_name set_x show static_func super sync take hit echo warning_ignore
    warning_ignore_restore warning_ignore_start owner parent export_tool_button read_only kill Vector2i Node ConversionError Callable
    Cancelled Err Finished Ok Some Text default dictify end existing false h ident init serialize step there true val void""".split()
# Functions of GDScript that §3.5.3 says the language does not have.
ABSENT = {"Color8", "convert", "type_exists", "inst_to_dict", "dict_to_inst"}
# The hooks that a class defines for the engine or a loop to call, not calls of a program.
HOOKS = re.compile(r"_\w+$")


def named():
    """The functions and methods that chapters 2 to 6 name in code, each with a section."""
    out = {}
    for path in sorted((ROOT / "docs" / "spec").glob("0[2-6]-*.md")):
        section, fenced = "", False
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip().startswith("```"):
                fenced = not fenced
            heading = re.match(r"#{2,4} (\d+(?:\.\d+)+)", line)
            section = heading[1] if heading else section
            for code in [line] if fenced else re.findall(r"`([^`]+)`", line):
                for name in re.findall(r"([A-Za-z_]\w*)(?:\[[^\]]*\])?\(", code):
                    out.setdefault(name, section)
            # A list of methods names them without parentheses.
            if section == "3.5.2" or section == "3.5.3" or section == "4.5.1":
                for name in re.findall(r"`([a-z]\w+)`", line):
                    out.setdefault(name, section)
    return out


def option_methods():
    """The receiver and name of each method in the table of §3.5.2."""
    text = (ROOT / "docs" / "spec" / "03-typing-and-flow.md").read_text(encoding="utf-8")
    table = re.search(r"^ *\| 方法名 .*\n.*\n((?: *\|.*\n)+)", text, re.M)[1]
    for line in table.splitlines():
        names, option, result = [c.strip() for c in line.strip().strip("|").split(" | ")]
        for name in re.findall(r"`(\w+)`", names):
            if option != "—":
                yield "T?", name
            if result != "—":
                yield "Result[T, E]", name


def main(args):
    api = json.loads(pathlib.Path(args[0] if args else API).read_text(encoding="utf-8"))
    ruled, errors = {name: line for name, (line, _) in rows(api).items()}, []
    library = (OPS / "library.e").read_text(encoding="utf-8")
    declared = set(re.findall(r"^(?:prim|storage|request|contract) ([\w.]+)", library, re.M))
    faults, lines = {}, []
    for line in (OPS / "methods.txt").read_text(encoding="utf-8").splitlines():
        if line.startswith("fault "):
            faults[line.split()[1]] = line
        elif line and not line.startswith("#"):
            cells = line.split(" | ")
            if len(cells) != 4:
                errors.append(f"not four cells: {line}")
            else:
                lines.append(cells)

    # The faults and rows that the lines use, and the faults that the library's rows raise.
    raised = set(re.findall(r" (?:else|empty) (\w+)", library)) - {"K"}
    for _, source, form, fault in lines:
        for name in re.findall(r"\b(?:ask|direct) ([\w.]+)|@([\w.]+)|\b([a-z]\w*(?:\.\w+)*|[A-Z]\w+(?:\.\w+)+)\(", form):
            name = next(filter(None, name))
            if name == "Array.new.P":
                for cls in api["builtin_classes"]:
                    if cls["name"].startswith("Packed") and f"Array.new.{cls['name']}" not in ruled:
                        errors.append(f"{source}: no row Array.new.{cls['name']}")
                continue
            known = name in declared or name in ruled or name in BUILTIN
            if not known and not re.match(r"(?:make|view|value|values|case|raise|fail|copy|borrow|await|of|and|on|then|with|true|false|item|conv)$", name) and name not in ("site",):
                errors.append(f"{source}: no row {name}")
        raised |= set(re.findall(r"\b[A-Z][A-Za-z]+\b", fault)) if fault != "-" and "those" not in fault else set()
    errors += [f"no fault line for {k}" for k in sorted(raised - set(faults))]
    errors += [f"nothing raises {k}" for k in sorted(set(faults) - raised - {"MemberClash", "NoMatch", "Placeholder", "SlotEmpty", "StaticFailed", "WriteRefused"})]

    text = "\n".join(source for _, source, _, _ in lines)
    written = set(re.findall(r"([A-Za-z_]\w*)(?:\[[^\]]*\])?\(", text)) | set(re.findall(r"\b(?:op|for|await|conv) .*", text))
    methods = {m["name"] for c in api["builtin_classes"] + api["classes"] for m in c.get("methods", [])}
    # A constructor goes by the name of its class.
    functions = {f["name"] for f in api["utility_functions"] + api["builtin_classes"]}
    def lines_of(receiver):
        return {n for source in text.splitlines() if source.startswith(receiver) for n in re.findall(r"(\w+)\(", source)}

    for cls in api["builtin_classes"]:
        receiver = {"Array": "Array[T]", "Dictionary": "Dictionary[K, V]"}.get(cls["name"])
        if receiver:
            errors += [f"{receiver}.{m['name']}: no line" for m in cls["methods"] if m["name"] not in lines_of(receiver)]
    for receiver, name in option_methods():
        if name not in lines_of(receiver):
            errors.append(f"{receiver}.{name}: no line")
    # The engine finds the meaning of a Variant argument as it runs; the language knows the type.
    for f in api["utility_functions"]:
        if f["is_vararg"] or any(a["type"] == "Variant" for a in f.get("arguments", [])):
            if not re.search(rf"(?:^|, ){f['name']}\(", text, re.M):
                errors.append(f"{f['name']}: takes any type and has no line")
    for name, section in sorted(named().items()):
        if name.removeprefix("try_") not in written | methods | functions | ABSENT | set(NOTATION) and not HOOKS.match(name):
            errors.append(f"§{section} names {name}: no line, and not in the API")
    unused = declared - {n for *_, form, _ in lines for n in re.findall(r"[A-Za-z_][\w.]*", form)}

    kinds = collections.Counter(r.split()[0] for r in ruled.values())
    print(f"{len(lines)} lines, {len(faults)} faults; by the rule {kinds['prim']} primitives and {kinds['request']} requests; {len(declared)} rows in library.e")
    print("rows of library.e that no line names: " + ", ".join(sorted(unused)))
    print("\n".join(errors) or "no errors")
    if len(args) > 1:
        pathlib.Path(args[1]).write_text("type Object = class\n" + "\n".join(ruled.values()) + "\n", encoding="utf-8", newline="\n")
    return bool(errors)


# The primitives of lean/Ops/Table.lean, which no row lists.
BUILTIN = {"addInt", "subInt", "mulInt", "negInt", "divInt", "modInt", "eqInt", "ltInt", "leInt", "notBool", "eqBool", "divisorOk", "depthOk", "isRun"}

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(sys.argv[1:]))
