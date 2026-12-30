"""Checks src/ops/library.e: a row that takes an object which nothing keeps
alive needs `rt.object_alive` or `rt.binding_live` of it first, or stands below
with the reason why it needs neither.

An `Unowned[C]` and a reference of an engine class may name an object that has
gone. No rule of admission sees that a row uses such an object (CoreK/Check.lean,
the third invariant), so its precondition in Σ is what refuses it.

    python tests/core-e/alive.py
"""

import pathlib
import re
import sys

LIBRARY = pathlib.Path(__file__).resolve().parents[2] / "src" / "ops" / "library.e"

# Why each of these rows needs no precondition.
FREE = {
    "rt.object_alive": "tells whether the object is there",
    "rt.binding_live.script.C": "tells whether the binding holds",
    "rt.not_placeholder.script.C": "an object that is gone has no line there, which is its error",
    "rt.shares.script.C.self.p.get": "an object that is gone has no line there, which is its error",
    "object.same": "compares two identities, which freed objects keep (4.4.2)",
    "object.weakref": "raises ObjectFreed by itself",
    "engine.free": "raises ObjectFreed by itself",
    "object.as": "a cast asks the engine for the object by its identity, and one that has gone is of no class",
    "object.recast": "a cast asks the engine for the object by its identity, and one that has gone is of no class",
    "signal.of.script.C.signal.s": "a Signal keeps the identity and a name. Each use of it looks for the object",
    "signal.engine.Class.s": "a Signal keeps the identity and a name. Each use of it looks for the object",
    "task.detach": "raises BindingTerminated by itself",
    "task.cancel": "compares the owner of the task with a binding, which stays the same after its object has gone",
    "object.deliver": "takes an object that this very code made, and raises BindingTerminated by itself",
    "export.begin.member.script.C.s": "looks for the script instance by its binding, and raises BindingTerminated by itself",
    "object.hold": "keeps an object that is RefCounted and raises HoldRefused by itself. Any other has nothing to keep",
    "engine.try.Class.method": "raises the error of a call that cannot be made by itself (6.2 point 3)",
}


def split(text):
    """The parts of a list between its commas, those inside of brackets aside."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "([{") - (c in ")]}")
        if c == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    return [p.strip() for p in parts + [text[start:]] if p.strip()]


def main():
    text = LIBRARY.read_text(encoding="utf-8")
    bases = dict(re.findall(r"^type ([\w.]+)(?:\[[^\]]*\])? = (?:class|interface)(?: extends ([\w.]+))?", text, re.M))

    def counted(name):
        """A reference of the class keeps the object, or is a task, which is none."""
        while name:
            if name in ("RefCounted", "Task"):
                return True
            name = bases.get(name)
        return False

    def fleeting(param):
        """The parameter names an object that this reference does not keep alive."""
        name = re.match(r"(?:Unowned\[)?([\w.]+)", param)
        return param.startswith("Unowned[") or (name[1] in bases and not counted(name[1]))

    errors, used, rows = [], set(), 0
    for line in text.splitlines():
        row = re.match(r"(?:request|storage|prim) ([\w.]+)(?:\[.*?\])?\(", line)
        if not row:
            continue
        depth, end = 1, row.end()
        while depth:
            depth += (line[end] in "([{") - (line[end] in ")]}")
            end += 1
        for i, param in enumerate(split(line[row.end() : end - 1])):
            if not fleeting(param):
                continue
            rows += 1
            looks = re.search(rf"\bpre\b.*@rt\.(?:object_alive|binding_live)[\w.]*(?:\[[^\]]*\])?\(#{i}\)", line[end:])
            if row[1] in FREE:
                used.add(row[1])
                if looks:
                    errors.append(f"{row[1]}: has the precondition, so it needs no reason here")
            elif not looks:
                errors.append(f"{row[1]}: takes a {param}, which may have gone, and has no precondition on #{i}")
    errors += [f"{name}: no row takes such an object under this name" for name in FREE.keys() - used]
    print(f"{rows} operands may name an object that has gone, {len(FREE)} rows need no precondition")
    for error in errors or ["no errors"]:
        print(error)
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
