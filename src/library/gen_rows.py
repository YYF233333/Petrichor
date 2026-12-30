"""Writes rows.gen.h and rows.gen.cpp from src/ops/library.e: for each row that C++ answers, the
declaration of its function, such as

    // request array.push[T](Array[T], T, Site) take [1] borrow [0] pre ... { done() failed(Fault) fault }
    FaultKind array_push(const Type &T, List a0, Owned a1);

and the code that gets the operands out of the slots and the answer back in, which the executor
calls. A row without its function does not link, and a function of other types does not compile.

How a type stands in a declaration (src/library/value.h):

- int, bool, float: int64_t, bool, double.
- String, Variant, Array and the engine's others: a const reference where the row borrows, Held<String>
  where it takes.
- A letter such as T: Lent or Owned. Each letter of the row is a parameter of its own first, the
  type's record; script.C stands there as C.
- Array[T], Dictionary[K, V], a packed array P: List, Table, Packed, the same for both, since they
  have an identity: a function that takes one lets go of it (Owned).
- What the row gives: the value, a Container for Array[T] and Dictionary[K, V]; behind a pointer to
  its slots if the type has a letter in it. With
  an answer `fault`, Or<value>, or the fault alone.
- A storage gives its content, or bool with the content behind a pointer where it can be Empty.
  A second function, NAME_swap, writes a slot and gives back what was there.

ELSEWHERE are the rows with another home, LATER those that have no function yet: a program that asks
one is refused when it loads, by the row's name.

    python src/library/gen_rows.py [<out directory>]
"""

import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
import fresh
from gen_library import Row, closing, split

LIBRARY = REPO / "src/ops/library.e"
METHODS = REPO / "src/ops/methods.txt"
LISTS = pathlib.Path(__file__).with_name("rows.txt")

ENGINE = {"String", "StringName", "NodePath", "Variant", "Array", "Dictionary", "Callable", "Signal"}
SCALARS = {"int": "int64_t", "bool": "bool", "float": "double"}
LETTERS = {"T", "K", "V", "S", "P", "R", "script.C", "script.I", "script.E"}
OBJECTS = {"Object", "Node", "WeakRef", "Script", "script.C", "script.I"}


def fail(message):
    raise SystemExit("gen_rows.py: " + message)


def lists():
    """The rows that rows.txt names under each of its headings."""
    out, now = {}, None
    for line in LISTS.read_text(encoding="utf-8").splitlines():
        line = line.split("#")[0].strip()
        if line.endswith(":"):
            now = out.setdefault(line[:-1], {})
        elif line:
            name, _, why = line.partition(" ")
            now[name] = why.strip()
    return out


class Operand:
    """An operand of a row: what its parameter is called and how it leaves the slots."""

    def __init__(self, text, index, taken):
        self.text, self.index, self.taken = text, index, taken
        self.name = f"a{index}"

    def declared(self):
        t = self.text
        if t in SCALARS:
            return SCALARS[t]
        if t in ENGINE:
            return f"Held<{t}>" if self.taken else f"const {t} &"
        if t in OBJECTS:
            return "ObjectRef"
        if t == "Site":
            return "SiteRef"
        if self.taken:
            return "Owned"
        if t.startswith("Array["):
            return "List"
        if t.startswith("Dictionary["):
            return "Table"
        if t == "P":
            return "Packed"
        return "Lent"

    def read(self, at):
        """The operand out of the slots at `at`, its type's record at `o.type`."""
        t, o, deref = self.text, f"s.operand({self.index})", f"*({at})"
        if t == "int":
            return f"int64_t({deref})"
        if t == "bool":
            return f"{deref} != 0"
        if t == "float":
            return f"float_of({deref})"
        if t in ENGINE:
            return f"Held<{t}>({at})" if self.taken else f"lent<{t}>({at})"
        kind = self.declared()
        if kind == "Table":
            assert self.index == 0
            return f"Table(s.native_table, {at})"
        return f"{kind}({at})" if kind in ("ObjectRef", "SiteRef") else f"{kind}({o}, {at})"


def replies(text):
    """The answers of a request: (tag, payload, 'fault', 'stop' or '')."""
    out, at = [], 0
    while m := re.compile(r" *(\w+)(?=\()").match(text, at):
        end = closing(text, m.end())
        kind = re.compile(r" (fault|stop)\b").match(text, end + 1)
        out.append((m[1], split(text[m.end() + 1:end]), kind[1] if kind else ""))
        at = kind.end() if kind else end + 1
    return out


def marked(text, word):
    m = re.search(rf" {word} \[(.*?)\]", text)
    return [int(i) for i in split(m[1])] if m else []


class Function:
    def __init__(self, row):
        self.row = row
        self.needs_result = row.name in {"dict.key_refs", "dict.value_refs"}
        self.name = re.sub(r"\W", "_", row.name)
        self.letters = [t for t in row.types if t in LETTERS]
        # The item of a packed array, which the row does not name among its types.
        text = row.line
        taken = marked(row.rest, "take")
        self.operands = [Operand(p, i, i in taken) for i, p in enumerate(row.params) if not p.startswith("Type[")]
        # A trailing Site on a container write belongs to its item, not to the operation's preconditions.
        self.item_site = self.operands.pop() if len(self.operands) > 1 and self.operands[-1].text == "Site" else None
        self.faults = False
        self.empty = False
        if row.kind == "request":
            answers = replies(row.rest[row.rest.rindex("{") + 1:])
            normal = [a for a in answers if not a[2]]
            self.normal = answers.index(normal[0]) if normal else None
            self.fault = next((i for i, a in enumerate(answers) if a[2] == "fault"), None)
            self.faults = self.fault is not None
            self.gives = normal[0][1] if normal else []
        elif row.kind == "prim":
            self.gives = [re.match(r" -> (.*?)(?= pre |$)", row.rest)[1]]
        else:
            m = re.match(r": (.*?)( ro)?( shared)?(?= pre | write | empty |$)(.*)", row.rest)
            self.gives, self.writes, self.empty = [m[1]], not m[2], " empty " in m[4]

    def by_value(self):
        """The one result as a C++ value, or None if it goes behind a pointer."""
        if len(self.gives) != 1:
            return None
        t = self.gives[0]
        if t.endswith("?"):
            return None
        return SCALARS.get(t) or (t if t in ENGINE else None) or ("ObjectRef" if t in OBJECTS else None) or ("Container" if re.match(r"(Array|Dictionary)\[", t) else None)

    def optional(self):
        return len(self.gives) == 1 and self.gives[0].endswith("?")

    def results(self):
        if self.optional():
            return ["OptionOut r0"]
        return [] if self.by_value() or not self.gives else [f"Slot *r{i}" for i in range(len(self.gives))]

    def parameters(self):
        out = [f"const Type &{t.removeprefix('script.')}" for t in self.letters]
        if self.needs_result:
            out.append("const Type &result")
        out += [f"{o.declared()}{'' if o.declared().endswith('&') else ' '}{o.name}" for o in self.operands]
        return out + self.results()

    def returns(self):
        value = self.by_value()
        if self.row.kind == "storage" and self.empty:
            return f"std::optional<{value}>" if value else "bool"
        if self.faults:
            return f"Or<{value}>" if value else "FaultKind"
        return value or "void"

    def declarations(self):
        out = [f"// {self.row.line}", f"{self.returns()} {self.name}({', '.join(self.parameters())});"]
        if self.row.kind == "storage" and self.writes:
            # What was there; false where nothing was, or what does not fit the type.
            keys = self.parameters()[:len(self.parameters()) - len(self.results())]
            out.append(f"bool {self.name}_swap({', '.join(keys + ['const Slot *p_new', 'Slot *r_old'])});")
        return out

    def call(self, read):
        """The call, its operands read by `read(i)`; the results go to r and on."""
        given = [f"s.type({self.row.types.index(t)})" for t in self.letters]
        if self.needs_result:
            given.append("*s.result")
        given += [o.read(read(o.index)) for o in self.operands]
        if self.optional():
            given.append("OptionOut{ *s.result, r }")
        elif self.results():
            given += ["r"] + [f"r + s.after({i})" for i in range(1, len(self.gives))]
        return f"rows::{self.name}({', '.join(given)})"

    def give(self, value):
        """The statements that write a result that comes as a value."""
        t = self.gives[0]
        if t == "int":
            return f"*r = Slot({value});"
        if t == "bool":
            return f"*r = {value} ? 1 : 0;"
        if t == "float":
            return f"*r = bits_of({value});"
        return f"give(r, {value});"

    def code(self):
        kind, value = self.row.kind, self.by_value()
        if kind == "prim":
            call = self.call(lambda i: f"static_cast<const Slot *>(p[{i}])")
            body = self.give(call) if value else call + ";"
            return f"""void prim_{self.name}(void *c, const void *const *p, void *result) {{
	[[maybe_unused]] const Bound &s = *static_cast<const Bound *>(c);
	Slot *r = static_cast<Slot *>(result);
	{body}
}}
"""
        operands = lambda i: f"a + s.at({i})"
        call = self.call(operands)
        start = "	[[maybe_unused]] const Bound &s = *static_cast<const Bound *>(c);\n"
        if kind == "request":
            if self.faults and value:
                body = f"""	auto &&answer = {call};
	if (answer.fault) {{
		*r = answer.fault;
		return {self.fault};
	}}
	{self.give('std::move(answer.value)')}
	return {self.normal};
"""
            elif self.faults:
                site = f", {self.item_site.read(operands(self.item_site.index))}" if self.item_site else ""
                body = f"""	if (const FaultKind fault = {call}; fault != FaultKind::NONE) {{
		*r = fault_slot(fault{site});
		return {self.fault};
	}}
	return {self.normal};
"""
            else:
                body = f"	{self.give(call) if value else call + ';'}\n	return {self.normal};\n"
            return f"uint32_t ask_{self.name}(exec::Thread &, void *c, const Slot *a, Slot *r) {{\n{start}{body}}}\n"
        # The host returns presence independently of the content.
        if self.empty and value:
            body = f"\tconst auto found = {call};\n\tif (found) {{\n\t\t{self.give('*found')}\n\t}}\n\treturn found.has_value();\n"
        elif self.empty:
            body = f"\treturn {call};\n"
        else:
            body = f"\t{self.give(call) if value else call + ';'}\n\treturn true;\n"
        out = f"bool load_{self.name}(exec::Thread &, void *c, const Slot *a, Slot *r) {{\n{start}{body}}}\n"
        if self.writes:
            keys = call[len(f"rows::{self.name}("):-len(", r)")] if self.results() else call[len(f"rows::{self.name}("):-1]
            out += f"bool swap_{self.name}(exec::Thread &, void *c, const Slot *a, const Slot *n, Slot *r) {{\n{start}\treturn rows::{self.name}_swap({keys}, n, r);\n}}\n"
        return out


def c_string(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def strings(items):
    return "{ " + ", ".join(map(c_string, items)) + " }" if items else "{}"


def entry(function, row, state):
    """The row in the table: its name, its types and its line as a program writes it."""
    pointers = "nullptr, nullptr, nullptr, nullptr"
    if function:
        n = function.name
        pointers = {
            "prim": f"prim_{n}, nullptr, nullptr, nullptr",
            "request": f"nullptr, ask_{n}, nullptr, nullptr",
            "storage": f"nullptr, nullptr, load_{n}, {f'swap_{n}' if row.kind == 'storage' and function.writes else 'nullptr'}",
        }[row.kind]
    gives = function.gives if function else []
    return f"	{{ {c_string(row.name)}, {c_string(row.line)}, {strings(row.types)}, {strings(row.params)}, {strings(gives)}, {pointers}, {c_string(state)} }},"


def generate(out):
    rows = [Row(l) for l in LIBRARY.read_text(encoding="utf-8").splitlines() if re.match(r"(prim|storage|request) ", l)]
    named = lists()
    elsewhere, later = named["ELSEWHERE"], named["LATER"]
    names = {r.name for r in rows}
    for name in [*elsewhere, *later]:
        if name not in names:
            fail(f"rows.txt names {name}, which the library has not")
    if both := elsewhere.keys() & later.keys():
        fail(f"rows.txt names {', '.join(sorted(both))} twice")
    functions = {r.name: Function(r) for r in rows if r.name not in elsewhere and r.name not in later}
    faults = re.findall(r"^fault (\w+)", METHODS.read_text(encoding="utf-8"), re.M)
    head = "// Generated by src/library/gen_rows.py from src/ops/library.e, methods.txt and src/library/rows.txt. Do not edit.\n"
    out.mkdir(parents=True, exist_ok=True)
    declared = "\n".join("\n".join(f.declarations()) for f in functions.values())
    fresh.write(out / "faults.gen.h", f"""{head}
#pragma once

#include <cstdint>

namespace petrichor::library {{

// The kinds of program error (src/ops/methods.txt).
enum class FaultKind : uint32_t {{
	NONE,
{chr(10).join(f'	{f},' for f in faults)}
}};

}} // namespace petrichor::library
""")
    fresh.write(out / "rows.gen.h", f"""{head}
#pragma once

#include "library/value.h"

namespace petrichor::library::rows {{

{declared}

}} // namespace petrichor::library::rows
""")
    code = "\n".join(f.code() for f in functions.values())
    table = "\n".join(entry(functions.get(r.name), r, "elsewhere" if r.name in elsewhere else "later" if r.name in later else "") for r in rows)
    fresh.write(out / "rows.gen.cpp", f"""{head}
#include "library/bind.h"
#include "library/rows.gen.h"

#include <utility>

namespace petrichor::library {{

namespace {{

using namespace godot;

{code}
}} // namespace

const Entry ENTRIES[] = {{
{table}
}};
const size_t ENTRIES_COUNT = {len(rows)};

const char *const FAULT_NAMES[] = {{ {', '.join(map(c_string, ['', *faults]))} }};

}} // namespace petrichor::library
""")
    print(f"{len(functions)} rows with a function, {len(elsewhere)} elsewhere, {len(later)} later")


if __name__ == "__main__":
    generate(pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else REPO / "build/gen/library")
