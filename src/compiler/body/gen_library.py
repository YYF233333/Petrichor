"""Writes the Lean module Library from tests/core-e/pending/library.e: for each row of the
library whose operands and result are types of the language, a definition whose type says
what it takes and gives, such as

    def dict_get (N : Names) (K V : Ty) : Row [.dict K V, K] (.option V)

What is lent, what is checked first and what can fail comes from the same line. So the
checker names a row and its types, and Lean refuses it at others. `Ctx`, the site and each
`Type[X]` that a row starts with are no operands: the row puts them in front itself.

BY_HAND are the rows with a type that only Core-E has, or with a name that is made of a
declaration's; lean/Front/Check writes those. The script fails on a row that is neither.

The module LibraryCheck uses each of them at types of its own, for which `String` stands in
the place of every letter, and fails the build unless the program that comes out keeps
`Check.Fit` and has the very line of the library, with the same types put in.

    python src/compiler/body/gen_library.py [<library.e> <out directory>]
"""

import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[3]
DEFAULTS = (REPO / "tests/core-e/pending/library.e", REPO / "build/gen/lean")

BY_HAND = {
    "rt.fail.K": "raise", "rt.fail_with.K": "raise with a message", "value.copy": "Emit.copy", "value.drop": "Emit.drop",
    "rt.binding_live.script.C": "a precondition alone", "rt.not_placeholder.script.C": "a precondition alone",
    "rt.task_plan": "a wait", "rt.shares.script.C.self.p.get": "write-back", "rt.depth": "every call",
    "member.script.C.s": "a member", "leaf.script.C.s.x": "a member", "static.script.C.s": "a member", "static.script.G.s": "a member",
    "static.script.C.k": "a constant", "object.hold": "self as a value", "array.of": "a variadic tail", "array.rest": "a variadic tail",
    "dict.entry": "a loop, two results", "dict.take": "two results", "func.new.script.C.func.f": "a function value",
    "func.method.script.C.self.m": "a function value", "signal.of.script.C.signal.s": "a signal", "signal.engine.Class.s": "a signal",
    "signal.emit": "a signal", "signal.connect": "connect", "signal.disconnect": "connect", "signal.connected": "connect",
    "signal.to_raw": "Conv", "signal.from_raw": "Conv", "task.of": "a signal", "signal.wait": "await",
    "task.detach": "a task of any result", "task.cancel": "a task of any result", "task.all": "tasks of any result",
    "task.any": "tasks of any result", "array.as_tasks": "tasks of any result", "signal.wait_raw": "await", "signal.connect_async": "connect",
    "task.start.script.C.func.f": "the start of a task", "task.wait": "await", "rt.ensure_class": "static state",
    "object.new": "construction", "object.deliver": "construction", "engine.call.Class.method": "the engine", "engine.new.Node": "the engine",
    "engine.try.Class.method": "the engine", "engine.singleton.Name": "the engine", "autoload.Name": "the engine",
    "variant.accept": "the host's entries", "script.C.self.m": "a slot", "task.finish_task": "no call of a program",
    "task.finish_sync": "no call of a program",
}

BUILTINS = {
    "int": "int", "float": "float", "bool": "bool", "String": "string", "StringName": "stringName", "NodePath": "nodePath",
    "Array": "bareArray", "Dictionary": "bareDict", "Callable": "bareCallable", "Signal": "bareSignal",
}
# Letters that stand for a type; `B` is what a container without its item type is.
LETTERS = ["X", "Y", "S", "U", "K", "V", "J", "P", "T", "R", "E", "B", "F"]
# How the library writes a row for every signature.
ANY_FUNCTION = "func(int) -> int"
# The classes of the engine that the library speaks of. Their names have fixed numbers
# (src/compiler/language_gen.py).
CLASSES = {"Object", "Node", "WeakRef", "Resource", "Script"}
CAPS = {"Ord", "Default", "Native", "ToVariant", "NativeKey"}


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
    if text == ANY_FUNCTION:
        text = "F"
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
    if text == "ConversionError":
        return "N.conversionError"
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


def arg(text):
    if m := re.fullmatch(r"#(\d+)", text):
        return f".arg {m[1]}"
    if re.fullmatch(r"-?\d+", text):
        return f".lit (.int {text})"
    fail("an operand of a check: " + text)


def leaf(text, families, letters):
    if m := re.fullmatch(r"@([\w.]+)(?:\[(.*?)\])?\((.*)\)", text):
        family = families[m[1]]
        types = " ".join(lean_type(t, letters) for t in split(m[2] or ""))
        call = " ".join(filter(None, [family.lean_name() + "_family", "N", types]))
        return f".read ({call}) [{', '.join(map(arg, split(m[3])))}]"
    return f".val ({arg(text)})"


def needs(text, families, letters):
    """The checks `pre CHECK else FAULT` in `text`, and those after `write`."""
    before, after = [], []
    for m in re.finditer(r"(write )?pre (.*?) else (\w+)", text):
        check = m[2]
        if call := re.fullmatch(r"(\w+)\((.*)\)", check):
            name, args = call[1], split(call[2])
        else:
            name, args = "", [check]
        need = f".mk \"{name}\" [{', '.join(leaf(a, families, letters) for a in args)}] \"{m[3]}\""
        (after if m[1] else before).append(need)
    return before, after


def head(row, letters, more=()):
    """The parameters of the definition: a type for each letter, in the order of the row."""
    order = [t for t in ({"script.C": "T", "script.I": "S", "script.E": "E", ANY_FUNCTION: "F"}.get(u, u) for u in row.types) if t in letters]
    order += [x for x in LETTERS if x in letters and x not in order]
    return f"(N : Names)" + (f" ({' '.join(order)} : Ty)" if order else ""), order


def names_of(row, letters):
    """The type arguments of the row, as terms."""
    out = []
    for t in row.types:
        t = t.split(":")[0].strip()
        out.append(lean_type(t, letters))
    return out


def family(row, families):
    letters = set()
    types = names_of(row, letters)
    locators = [lean_type(p, letters) for p in row.params]
    m = re.match(r": (.*?)( ro)?( shared)?(?= pre | write | empty |$)(.*)", row.rest)
    content = lean_type(m[1], letters)
    pres, wpres = needs(m[4], families, letters)
    empty = re.search(r" empty (\w+)", m[4])
    before, _ = head(row, letters)
    args = " ".join(filter(None, ["N", " ".join(head(row, letters)[1])]))
    base = row.lean_name()
    write = "" if m[2] else f"""
def {base}_write {before} : Row [{', '.join(locators + [content])}] .void :=
  writing N (ps := [{', '.join(locators)}]) {content} fun _ => {base}_family {args}"""
    return f"""def {base}_family {before} : Family :=
  .mk `{row.name} [{', '.join(types)}] [{', '.join(locators)}] {content} {'.read' if m[2] else '.readWrite'} {str(bool(m[3])).lower()}
    [{', '.join(pres)}] [{', '.join(wpres)}] {f'(some "{empty[1]}")' if empty else 'none'}
def {base} {before} : Row [{', '.join(locators)}] {content} := reading N `{row.name} fun _ => {base}_family {args}{write}"""


def prim(row, families):
    letters = set()
    types = names_of(row, letters)
    params = [lean_type(p, letters) for p in row.params]
    m = re.match(r" -> (.*?)(?= pre |$)(.*)", row.rest)
    result = lean_type(m[1], letters)
    pres, _ = needs(m[2], families, letters)
    extra = f" (needs := fun _ => [{', '.join(pres)}])" if pres else ""
    return f"def {row.lean_name()} {head(row, letters)[0]} : Row [{', '.join(params)}] {result} := primitive N `{row.name} [{', '.join(types)}]{extra}"


def front(params):
    """What the row starts with that is no operand of the language, and the rest."""
    ctx = bool(params) and params[0] == "Ctx"
    params = params[ctx:]
    types = []
    while params and params[0].startswith("Type["):
        types.append(params[0][5:-1])
        params = params[1:]
    site = bool(params) and params[0] == "Site"
    return ctx, types, site, params[site:]


def request(row, families):
    letters = set()
    types = names_of(row, letters)
    ctx, described, site, rest = front(row.params)
    first = len(row.params) - len(rest)
    params = [lean_type(p, letters) for p in rest]
    text, replies = row.rest.rsplit("{", 1) if "{" in row.rest else fail("a request without replies: " + row.line)
    normal, faults, at = [], False, 0
    while m := re.compile(r" *(\w+)(?=\()").match(replies, at):
        end = closing(replies, m.end())
        kind = re.compile(r" (fault|stop)\b").match(replies, end + 1)
        if kind:
            faults |= kind[1] == "fault"
        else:
            normal.append((m[1], replies[m.end() + 1:end]))
        at = kind.end() if kind else end + 1
    if len(normal) != 1 or replies[at:].strip() != "}":
        fail("not one normal reply: " + row.line)
    tag, results = normal[0][0], split(normal[0][1])
    if len(results) > 1:
        raise Foreign("two results")
    result = lean_type(results[0], letters) if results else ".void"
    lent = [int(i) - first for m in [re.search(r" borrow \[(.*?)\]", text)] if m for i in split(m[1])]
    pres, _ = needs(text, families, letters)
    does = []
    if re.search(r" yields\b", text):
        does.append("yields := true")
    if faults:
        does.append("fails := true")
    if ctx:
        does.append("ctx := true")
    if described:
        does.append(f"types := [{', '.join(lean_type(t, letters) for t in described)}]")
    if site:
        does.append("site := true")
    if tag != "done":
        does.append(f'tag := "{tag}"')
    moves = " (moves := true)" if row.name in ("variant.of", "container.bare", "func.to_callable") else ""
    extra = f" (needs := fun _ => [{', '.join(pres)}])" if pres else ""
    return f"""def {row.lean_name()} {head(row, letters)[0]} : Row [{', '.join(params)}] {result} :=
  request N `{row.name} [{', '.join(types)}] {lent} {{ {', '.join(does)} }}{extra}{moves}"""


def contract(row, families):
    letters = set()
    types = names_of(row, letters)
    ctx, described, site, rest = front(row.params)
    if not ctx or site or [t.split(":")[0].strip() for t in row.types] != described or not row.rest.endswith("delta 0 { ok fault stop }"):
        fail("an entry of another form: " + row.line)
    params = [lean_type(p, letters) for p in rest]
    result = lean_type(re.match(r" -> \((.*?)\) delta", row.rest)[1] or "()", letters)
    lent = [i for i, p in enumerate(rest) if p.startswith("&")]
    bounds = []
    for t in row.types:
        name, _, caps = t.partition(":")
        caps = [c.strip() for c in caps.split("&") if c.strip()]
        if not set(caps) <= CAPS:
            fail("a bound: " + row.line)
        bounds.append(f"('{name.strip()}', [{', '.join(chr(34) + c + chr(34) for c in caps)}])")
    signature = f"([{', '.join(params)}], {result})"
    lets = "".join(f"let {t} := libraryParam '{t}'; " for t in types)
    return f"""def {row.lean_name()} {head(row, letters)[0]} : Row [{', '.join(params)}] {result} :=
  libraryEntry N `{row.name} [{', '.join(bounds)}] [{', '.join(types)}]
    (fun _ => {lets}{signature}) {lent}"""


# What stands for a letter in the check, as Lean and as Core-E has it.
SAMPLES = {"E": (".enum_ (.engine none 0) []", "Enum"), "F": ("Ty.mkFunc false [.builtin .string] [] none (.builtin .string)", "func(String) -> String")}
SAMPLE = (".builtin .string", "String")


# The library does not say who has the holding of an item that a packed array of texts gets.
ITEMS = {"packed.push": {"T": (".builtin .int", "int")}, "packed.insert": {"T": (".builtin .int", "int")}}


def at_samples(text, own):
    """A line of the library with the types of the check in it."""
    text = text.replace(ANY_FUNCTION, SAMPLES["F"][1])
    text = re.sub(r"\bscript\.E\b", SAMPLES["E"][1], re.sub(r"\bscript\.[CI]\b", "String", text))
    return re.sub(r"\b(%s)\b(?!\()" % "|".join(LETTERS), lambda m: own.get(m[1], SAMPLES.get(m[1], SAMPLE))[1], text)


def check(row, order):
    """The lines that the program has, and the use of the row."""
    own = ITEMS.get(row.name, {})
    if row.kind == "contract":
        # The head as it stands in the library, and the row at the types of the check.
        want = [row.line]
        if row.types:
            types = ", ".join(SAMPLE[1] for _ in row.types)
            params = ", ".join(at_samples(p, own) for p in row.params)
            result = at_samples(re.match(r" -> (\(.*?\)) delta", row.rest)[1], own)
            want.append(f"inst {row.name}[{types}]({params}) -> {result}")
    else:
        # CoreK/Text.lean prints the `?` of an optional function without brackets, as if the
        # result had it. Once it does, this fails, and the replacement goes.
        want = [at_samples(row.line, own).replace("(func(String) -> String)?", "func(String) -> String?")]
    types = " ".join(f"({own.get(t, SAMPLES.get(t, SAMPLE))[0]})" for t in order)
    lines = ", ".join('"' + w.replace("\\", "\\\\").replace('"', '\\"') + '"' for w in want)
    return f"  (\"{row.name}\", [{lines}], written (Library.{row.lean_name()} names {types}))"


def main():
    source, out = map(pathlib.Path, sys.argv[1:3]) if len(sys.argv) > 1 else DEFAULTS
    rows = [Row(l) for l in source.read_text(encoding="utf-8").splitlines() if re.match(r"(prim|storage|request|contract) ", l)]
    families = {r.name: r for r in rows if r.kind == "storage"}
    make = {"storage": family, "prim": prim, "request": request, "contract": contract}
    done, checks, by_hand = [], [], set()
    for row in sorted(rows, key=lambda r: r.kind != "storage"):
        if row.name in BY_HAND:
            by_hand.add(row.name)
            continue
        try:
            text = make[row.kind](row, families)
            done.append(text)
            params = re.search(rf"def {row.lean_name()} \(N : Names\)(?: \((.*?) : Ty\))?", text)[1]
            checks.append(check(row, (params or "").split()))
        except Foreign as why:
            fail(f"{row.name} has a type that is none of the language, {why}: add it to BY_HAND, with who writes it")
    if gone := set(BY_HAND) - by_hand:
        fail(f"BY_HAND has rows that the library has not: {', '.join(sorted(gone))}")
    text = f"""import Front.Check.Row
import Language.Words

/- Written by src/compiler/body/gen_library.py from {source.relative_to(REPO).as_posix() if source.is_relative_to(REPO) else source.name}. Do not edit. -/

set_option linter.unusedVariables false

namespace Check.Library
open Types CoreK

{chr(10).join(done)}

end Check.Library
"""
    out.mkdir(parents=True, exist_ok=True)
    (out / "Library.lean").write_text(text, encoding="utf-8", newline="\n")
    # In parts, since Lean reads a long list slowly.
    parts = [checks[i:i + 30] for i in range(0, len(checks), 30)]
    lists = "\n".join(f"#eval holds [\n{(',' + chr(10)).join(part)}]" for part in parts)
    (out / "LibraryCheck.lean").write_text(f"""import Library
import Front.Check.Sample
import CoreE.Text

/- Written by src/compiler/body/gen_library.py, whose head says what it checks. Do not edit. -/

namespace Check.LibraryCheck
open Types Sample

def written {{ps : List Ty}} {{t : Ty}} (r : Row ps t) : CoreE.EProgram × Option String := Sample.written fun vs => r.run names vs .none

/-- The rows whose use is not what the library says. -/
def holds (rows : List (String × List String × (CoreE.EProgram × Option String))) : IO Unit := do
  for (name, want, p, why) in rows do
    if let some why := why then throw <| .userError s!"{{name}}: {{why}}"
    let lines := (CoreE.EProgram.print p).splitOn "\\n"
    for line in want do
      unless lines.contains line do
        let kind := (line.splitOn " ").headD ""
        throw <| .userError s!"{{name}}: the library has\\n  {{line}}\\nand the row says\\n  {{lines.filter fun l => l.startsWith (kind ++ \" \" ++ name)}}"

{lists}

end Check.LibraryCheck
""", encoding="utf-8", newline="\n")
    print(f"{len(done)} rows of the library, {len(by_hand)} written by hand")


if __name__ == "__main__":
    main()
