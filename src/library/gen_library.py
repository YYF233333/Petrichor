"""Read the signatures that the checker uses from src/ops/library.e.

Each entry of Library.lean names an operation at its operand and result types.
The checker uses the name for constant evaluation. The context, type descriptions
and source location passed at run time are not operands of a source expression.

    python src/library/gen_library.py [<library.e> <out directory>]
"""

import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
import fresh

DEFAULTS = (REPO / "src/ops/library.e", REPO / "build/gen/lean")

# Entries whose signatures depend on declarations or use runtime-only types.
SPECIAL = {
    "rt.fail.K", "rt.fail_with.K", "value.copy", "value.drop",
    "rt.binding_live.script.C", "rt.not_placeholder.script.C", "rt.task_plan", "rt.shares.script.C.self.p.get",
    "rt.depth", "member.script.C.s", "leaf.script.C.s.x", "static.script.C.s",
    "static.script.G.s", "static.script.C.k", "object.hold", "array.of",
    "array.rest", "seg.located", "seg.join", "seg.pop", "dict.take", "dict.key_refs", "dict.value_refs", "func.new.script.C.func.f", "func.self.script.C.func.f", "func.bind.script.C.func.f", "func.static.script.C.func.f",
    "func.static.script.C.self.m", "func.static.engine.Class.m.script.C.func.f", "func.static.new.script.C.script.C.func.f",
    "func.method.engine.Class.m.script.C.func.f", "func.method.script.C.self.m", "signal.of.script.C.signal.s", "signal.engine.Class.s",
    "signal.emit", "signal.connect", "signal.disconnect", "signal.connected",
    "signal.to_raw", "signal.from_raw",
    "signal.same_raw", "task.of", "signal.wait", "signal.wait_raw",
    "signal.get_name", "signal.get_object", "signal.get_object_id", "signal.is_null",
    "signal.connect_async", "task.start.script.C.func.f", "task.wait", "rt.ensure_class",
    "export.begin.member.script.C.s", "constant.known.static.script.C.s", "constant.publish.static.script.C.s",
    "object.new", "class.script", "object.deliver", "engine.call.Class.method", "engine.new.Node",
    "engine.try.Class.method", "engine.singleton.Name", "autoload.Name", "variant.accept",
    "script.C.self.m", "task.finish_task", "task.finish_sync",
}
BUILTINS = {
    "int": "int", "float": "float", "bool": "bool", "String": "string", "StringName": "stringName", "NodePath": "nodePath",
    "Array": "bareArray", "Dictionary": "bareDict", "Callable": "bareCallable", "Signal": "bareSignal",
}
# Letters that stand for a type; `B` is what a container without its item type is.
LETTERS = ["X", "Y", "S", "U", "K", "V", "J", "P", "T", "R", "E", "B", "F"]
# The classes of the engine that the library speaks of. Their names have fixed numbers
# (src/compiler/language_gen.py).
CLASSES = {"Object", "Node", "WeakRef", "Resource", "Script"}

def fail(message):
    raise SystemExit("gen_library.py: " + message)

def split(text):
    """The parts of a list between its commas."""
    parts, depth, now = [], 0, ""
    for c in text:
        depth += c in "([{"
        depth -= c in ")]}"
        if c == "," and depth == 0:
            parts.append(now.strip())
            now = ""
        else:
            now += c
    return parts + [now.strip()] if now.strip() else parts

class Foreign(Exception):
    """A type that is none of the language."""

def lean_type(text, letters):
    """The type as a Lean term; the letters it uses go into `letters`."""
    text = text.strip()
    if text.startswith("&"):
        return lean_type(text[1:], letters)
    if text == "()":
        return ".void"
    if text.endswith("?"):
        inner = text[:-1]
        return f"(.option {lean_type(inner[1:-1] if inner.startswith('(') else inner, letters)})"
    if m := re.fullmatch(r"func\((.*)\) -> (.*)", text):
        params = [lean_type(p, letters) for p in split(m[1])]
        return f"(Ty.mkFunc false [{', '.join(params)}] [] none {lean_type(m[2], letters)})"
    if m := re.fullmatch(r"(\w+)\[(.*)\]", text):
        args = [lean_type(a, letters) for a in split(m[2])]
        form = {"Array": "array", "Dictionary": "dict", "Task": "task", "Settled": "settled", "Result": "result", "PackedScene": "packedScene"}.get(m[1])
        if not form:
            raise Foreign(text)
        return f"(.{form} {' '.join(args)})"
    if text == "Variant":
        return ".variant"
    if text in BUILTINS:
        return f"(.builtin .{BUILTINS[text]})"
    if text in CLASSES:
        return f"(.cls (.engine Front.Word.«{text}») [])"
    # Any class or interface of a script, or enum: the caller says which.
    if text in ("script.C", "script.I", "script.E"):
        text = {"script.C": "T", "script.I": "S", "script.E": "E"}[text]
    if text == "Task":
        return "anyTask"
    if text == "ConversionError":
        return "(.struct_ Front.conversionError [])"
    if text in LETTERS:
        letters.add(text)
        return text
    raise Foreign(text)

LINE = re.compile(r"(prim|storage|request|contract) ([\w.]+)")

def closing(text, start):
    """Where the bracket that `text` has at `start` ends."""
    depth = 0
    for i in range(start, len(text)):
        depth += text[i] in "([{"
        depth -= text[i] in ")]}"
        if depth == 0:
            return i
    fail("an open bracket: " + text)

class Row:
    def __init__(self, line):
        m = LINE.match(line)
        if not m:
            fail("a line of another form: " + line)
        self.line, self.kind, self.name, at = line, m[1], m[2], m.end()
        self.types = []
        if line[at] == "[":
            end = closing(line, at)
            self.types, at = split(line[at + 1:end]), end + 1
        end = closing(line, at)
        self.params, self.rest = split(line[at + 1:end]), line[end + 1:]

    def lean_name(self):
        return re.sub(r"\W", "_", self.name)

def result_type(row):
    if row.kind == "prim":
        return re.match(r" -> (.*?)(?= pre |$)", row.rest)[1]
    if row.kind == "storage":
        return re.match(r": (.*?)(?= (?:ro|shared|pre|write|empty)\b|$)", row.rest)[1]
    if row.kind == "contract":
        return re.match(r" -> \((.*?)\) delta", row.rest)[1] or "()"
    # The normal reply supplies the result. Neither an exception nor a stop does.
    replies = row.rest.rsplit("{", 1)[1]
    normal, at = [], 0
    while m := re.compile(r" *(\w+)(?=\()").match(replies, at):
        end = closing(replies, m.end())
        kind = re.compile(r" (fault|stop)\b").match(replies, end + 1)
        if not kind:
            normal.append(replies[m.end() + 1:end])
        at = kind.end() if kind else end + 1
    if len(normal) != 1 or replies[at:].strip() != "}":
        fail("not one normal reply: " + row.line)
    results = split(normal[0])
    if len(results) > 1:
        raise Foreign("two results")
    return results[0] if results else "()"

def signatures(source):
    """The operation, its type variables, its parameters and its result."""
    for line in source.read_text(encoding="utf-8").splitlines():
        if not LINE.match(line):
            continue
        row = Row(line)
        if row.name in SPECIAL:
            continue
        letters = set()
        try:
            for t in row.types:
                lean_type(t.split(":")[0], letters)
            params = [lean_type(p, letters) for p in row.params if p not in ("Ctx", "Site") and not p.startswith("Type[")]
            result = lean_type(result_type(row), letters)
        except Foreign as why:
            fail(f"{row.name} has a type outside the language, {why}")
        order = [{"script.C": "T", "script.I": "S", "script.E": "E"}.get(t, t) for t in row.types]
        order = [t for t in order if t in letters]
        order += [t for t in LETTERS if t in letters and t not in order]
        yield row, order, params, result

def generate(source, out):
    done = []
    for row, order, params, result in signatures(source):
        arguments = f" ({' '.join(order)} : Ty)" if order else ""
        done.append(f"def {row.lean_name()}{arguments} : Row [{', '.join(params)}] {result} := ⟨`{row.name}⟩")
        if row.kind == "storage" and " ro" not in row.rest:
            inputs = ", ".join([*params, result])
            done.append(f"def {row.lean_name()}_write{arguments} : Row [{inputs}] .void := ⟨`{row.name}.write⟩")
    path = (out / "Library.lean").resolve()
    # A file outside the repository, as a trial has it, is not looked at again.
    guard = fresh.lean_check(REPO, "src/library/gen_library.py", [source.resolve().relative_to(REPO).as_posix()], path) \
        if source.resolve().is_relative_to(REPO) else ""
    text = f"""module

public import Front.Check.Row
public import Language.Words

/- Written by src/library/gen_library.py from {source.relative_to(REPO).as_posix() if source.is_relative_to(REPO) else source.name}. Do not edit. -/

{guard}
set_option linter.unusedVariables false

public section

namespace Check.Library
open Types

{chr(10).join(done)}

end Check.Library
"""
    out.mkdir(parents=True, exist_ok=True)
    fresh.write(path, text)
    print(f"{len(done)} typed operations for constant evaluation")

if __name__ == "__main__":
    generate(*(map(pathlib.Path, sys.argv[1:3]) if len(sys.argv) > 1 else DEFAULTS))
