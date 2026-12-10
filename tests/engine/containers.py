"""Typed containers that others write into (spec §1.5, §3.8, §10.1;
architecture §3). Generated cases each write or look up one value in an
Array or Dictionary typed with an element or key type, by this language
through an untyped view or a typed container's own methods, by GDScript, by
the engine's methods called by name, or by set() of the member holding the
container. A value that went in is then read by subscript, for, a method's
result or a typed parameter. RULES gives what each must do, read from the
spec and the engine facts, not from the implementation; each case has a
twin that writes a value that fits and reads it back.

The language group of run.py writes the cases into a copy of the built test
project, builds it and runs a scene for each element type.
"""

import json
import re
import time
from pathlib import Path

FOLDER = "containers"

# What a write or a lookup gives.
OK = "ok"                     # no error: a reader gives what the container holds
AT_WRITE = "at write"         # a program error at the write or lookup (or at the member set)
ENGINE = "engine"             # the engine reports an error and writes nothing, or converts
CONVERTED = "converted"       # (ENGINE for a value the engine converts: no error)
AT_READ = "at read"           # it goes in, and is a program error where it is read
FOUND_NOTHING = "not found"   # a lookup finds nothing, without an error

# The level at which a value does not fit. The engine records one level of
# a container's type, one builtin type, class and script (engine facts,
# container_type_validate.h:37-40): int for an enum of this language, Object
# for an interface, the class and script for a class. Below it are an inner
# container's type, an enum's value, an interface, and None where the type
# is not T?.
ENGINE_LEVEL, DEEP = "engine level", "deep"

# The rule table, by who writes and the level of the misfit.
RULES = {
    # §3.8: writing through an untyped view a value that does not fit, or
    # looking one up, is a program error. [Known limitation]: a view checks
    # only the level the engine records; inner container types, enum values
    # and interfaces are checked when read, as is the None written into
    # Array[Node].
    ("view", ENGINE_LEVEL): AT_WRITE,
    ("view", DEEP): AT_READ,
    ("lookup", ENGINE_LEVEL): AT_WRITE,
    ("lookup", DEEP): FOUND_NOTHING,
    # §3.8: assign() meeting such an element is a program error. A typed
    # container's own assign(), append_array() and merge() write through no
    # view, so the limitation does not apply: the whole type is checked
    # (§1.5, values trusted before they are used as their type).
    ("own", ENGINE_LEVEL): AT_WRITE,
    ("own", DEEP): AT_WRITE,
    # §1.5: the engine's API behaves as it does. A typed container converts
    # what can_convert_strict converts, and otherwise reports an error and
    # writes nothing (engine facts, container_type_validate.h:55-75); what it
    # takes below its level is a program error where this language reads it
    # (§1.5, §3.8).
    ("gdscript", ENGINE_LEVEL): ENGINE,
    ("gdscript", DEEP): AT_READ,
    ("engine", ENGINE_LEVEL): ENGINE,
    ("engine", DEEP): AT_READ,
    # §10.1: a value set() writes into a member is checked against the
    # member's declared type, at the member.
    ("set", ENGINE_LEVEL): AT_WRITE,
    ("set", DEEP): AT_WRITE,
}
# §3.8 [known limitation]: resize() through a view fills in the engine's
# default, null or an untyped empty container; one that does not fit the
# declared type is a program error where it is read. GDScript and the engine
# fill in the same (engine facts, array.cpp:306-318).
RESIZE_MISFIT = AT_READ
# An empty container typed otherwise has no element that does not fit
# (§3.8), so assign() through a view or a typed container's own empties it.
# The engine refuses a source typed otherwise that it cannot convert and
# leaves the container as it was (engine facts, array.cpp:252-266, 276).
ASSIGN_OTHERWISE = {"view": OK, "own": OK, "gdscript": ENGINE}
# get_or_add() of a key the Dictionary has writes nothing (§3.8 makes a
# write an error, and the engine takes the default only for a missing key:
# core/variant/dictionary.cpp:188-200, ed1daf0), so a default that does not
# fit is no error.
GET_OR_ADD_PRESENT = OK

READERS = ["index", "for", "method", "entry"]


class Type:
    def __init__(self, name, decl, first, first_show, good, good_show, default, show, misfits, positions=("array", "key", "value")):
        self.name, self.decl, self.first, self.first_show, self.good, self.good_show = name, decl, first, first_show, good, good_show
        # What resize() fills in as it reads, or None when it does not fit.
        self.default = default
        self.show = show
        # (label, expression, level, what the engine converts it to or None)
        self.misfits = misfits
        self.positions = positions


TYPES = [
    Type("int", "int", "3", "3", "5", "5", "0", ["return str(v)"],
         [("string", '"x"', ENGINE_LEVEL, None), ("float", "1.5", ENGINE_LEVEL, "1")]),
    Type("enum", "State", "State.OFF", "0", "State.ON", "1", "0", ["var n: int = v", "return str(n)"],
         [("27", "27", DEEP, None), ("string", '"x"', ENGINE_LEVEL, None)]),
    Type("interface", "Marked", "Marker.new()", "1", "OtherMarker.new()", "4", None, ["return str(v.mark())"],
         [("unmarked", "Unmarked.new()", DEEP, None), ("none", "None", DEEP, None), ("int", "5", ENGINE_LEVEL, None)]),
    Type("nullable", "Marked?", "Marker.new()", "1", "OtherMarker.new()", "4", "none", ["if v == None:", '\treturn "none"', "return str(v.mark())"],
         [("unmarked", "Unmarked.new()", DEEP, None), ("int", "5", ENGINE_LEVEL, None)]),
    Type("inner", "Item", "Item.new()", "1", "SubItem.new()", "3", None, ["return str(v.tag())"],
         [("other", "Other.new()", ENGINE_LEVEL, None), ("none", "None", DEEP, None)]),
    Type("nested", "Array[int]", "ints(1)", "[1]", "ints(7)", "[7]", None, ["return str(v)"],
         [("strings", "strings()", DEEP, None), ("untyped", "[7]", DEEP, None), ("string", '"x"', ENGINE_LEVEL, None)]),
    Type("node", "Node", 'node("f")', "f", 'node("g")', "g", None, ["return str(v.name)"],
         [("none", "None", DEEP, None), ("resource", "Resource.new()", ENGINE_LEVEL, None), ("freed", "freed()", ENGINE_LEVEL, None)]),
    # A GDScript inner class, which this language cannot name (BACKLOG.md):
    # its container is held as an untyped view and read by its size.
    Type("gdscript_inner", None, "Gd.inner()", "", "Gd.inner()", "", None, None,
         [("plain", "RefCounted.new()", ENGINE_LEVEL, None)], positions=("array",)),
]

# Array writes: (name, through a view, GDScript's helper, the engine's call or
# None, where the value goes).
ARRAY_OPS = [
    ("subscript", "raw[0] = x", "a_subscript", None, "replace"),
    ("set", "raw.set(0, x)", "a_set", ("set", "[0, x]"), "replace"),
    ("append", "raw.append(x)", "a_append", ("append", "[x]"), "end"),
    ("push_back", "raw.push_back(x)", None, None, "end"),
    ("push_front", "raw.push_front(x)", "a_push_front", ("push_front", "[x]"), "front"),
    ("insert", "raw.insert(1, x)", "a_insert", ("insert", "[1, x]"), "end"),
    ("fill", "raw.fill(x)", "a_fill", ("fill", "[x]"), "replace"),
    ("assign", "raw.assign([x])", "a_assign", ("assign", "[[x]]"), "only"),
    ("append_array", "raw.append_array([x])", "a_append_array", ("append_array", "[[x]]"), "end"),
]
ARRAY_OWN = [("assign", "a.assign(src)", "only"), ("append_array", "a.append_array(src)", "end")]
# Dictionary writes, of a key (with the value 1) or of a value (under "b").
DICT_OPS = [
    ("subscript", "raw[{k}] = {v}", "d_subscript", None, "add"),
    ("set", "raw.set({k}, {v})", "d_set", ("set", "[{k}, {v}]"), "add"),
    ("get_or_add", "raw.get_or_add({k}, {v})", "d_get_or_add", ("get_or_add", "[{k}, {v}]"), "add"),
    ("merge", "raw.merge({{{k}: {v}}})", "d_merge", ("merge", "[{{{k}: {v}}}]"), "add"),
    ("assign", "raw.assign({{{k}: {v}}})", "d_assign", ("assign", "[{{{k}: {v}}}]"), "only"),
]
DICT_OWN = [("merge", "a.merge(src)", "add"), ("assign", "a.assign(src)", "only")]
# Writes that GDScript and the engine make with a value that does not fit at
# the engine's level, which test the engine more than this language.
ENGINE_LEVEL_OPS = {"append", "assign", "set", "merge"}
# Lookups through a view: (name, statement, result when not found, when found).
LOOKUPS = {
    "array": [
        ("has", "return str(raw.has(x))", "false", "true"),
        ("find", "return str(raw.find(x))", "-1", "0"),
        ("rfind", "return str(raw.rfind(x))", "-1", "0"),
        ("count", "return str(raw.count(x))", "0", "1"),
        ("erase", "raw.erase(x)", "done", "done"),
        ("bsearch", "raw.bsearch(x)", "done", "done"),
    ],
    "key": [
        ("has", "return str(raw.has(x))", "false", "true"),
        ("erase", "return str(raw.erase(x))", "false", "true"),
        ("get", "return str(raw.get(x) == None)", "true", "false"),
        ("get_default", "return str(raw.get(x, 0))", "0", "9"),
        ("has_all", "return str(raw.has_all([x]))", "false", "true"),
    ],
    "value": [
        ("find_key", "return str(raw.find_key(x) == None)", "true", "false"),
    ],
}

HEADER = """# Generated by tests/engine/containers.py.
extends RefCounted

const Gd = preload("res://containers/writers.gd")

pub enum State { OFF, ON }

pub interface Marked:
	func mark() -> int

pub class Marker implements Marked:
	pub func mark() -> int:
		return 1

pub class OtherMarker implements Marked:
	pub func mark() -> int:
		return 4

pub class Unmarked:
	pub func mark() -> int:
		return 2

pub class Item:
	pub func tag() -> int:
		return 1

pub class SubItem extends Item:
	pub func tag() -> int:
		return 3

pub class Other:
	pub func tag() -> int:
		return 2

var made: Array[Node] = []

func node(name: String) -> Node:
	var n := Node.new()
	n.name = name
	made.append(n)
	return n

func freed() -> Node:
	var n := Node.new()
	n.free()
	return n

func ints(n: int) -> Array[int]:
	return [n]

func strings() -> Array[String]:
	return ["s"]

func other_array() -> Array[String]:
	return []

func other_dictionary() -> Dictionary[String, String]:
	return {}

pub func cleanup() -> void:
	for n in made:
		n.free()
	made.clear()
"""

WRITERS_GD = """# Generated by tests/engine/containers.py: GDScript and the engine write.
extends RefCounted


class GdItem extends RefCounted:
	pass


static func inner() -> Object:
	return GdItem.new()


static func inner_array() -> Array:
	var a: Array[GdItem] = [GdItem.new()]
	return a


static func a_subscript(a: Array, x: Variant) -> void:
	a[0] = x


static func a_set(a: Array, x: Variant) -> void:
	a.set(0, x)


static func a_append(a: Array, x: Variant) -> void:
	a.append(x)


static func a_push_front(a: Array, x: Variant) -> void:
	a.push_front(x)


static func a_insert(a: Array, x: Variant) -> void:
	a.insert(1, x)


static func a_fill(a: Array, x: Variant) -> void:
	a.fill(x)


static func a_assign(a: Array, x: Variant) -> void:
	a.assign([x])


static func a_assign_from(a: Array, source: Array) -> void:
	a.assign(source)


static func a_append_array(a: Array, x: Variant) -> void:
	a.append_array([x])


static func a_resize(a: Array) -> void:
	a.resize(2)


static func d_subscript(d: Dictionary, k: Variant, v: Variant) -> void:
	d[k] = v


static func d_set(d: Dictionary, k: Variant, v: Variant) -> void:
	d.set(k, v)


static func d_get_or_add(d: Dictionary, k: Variant, v: Variant) -> void:
	d.get_or_add(k, v)


static func d_merge(d: Dictionary, k: Variant, v: Variant) -> void:
	d.merge({k: v})


static func d_assign(d: Dictionary, k: Variant, v: Variant) -> void:
	d.assign({k: v})


static func d_assign_from(d: Dictionary, source: Dictionary) -> void:
	d.assign(source)


static func by_call(c: Variant, method: StringName, args: Array) -> void:
	var f := Callable.create(c, method)
	if args.size() == 1:
		f.call(args[0])
	else:
		f.call(args[0], args[1])


static func by_callv(c: Variant, method: StringName, args: Array) -> void:
	Callable.create(c, method).callv(args)


static func enter(o: Object, method: StringName, c: Variant) -> Variant:
	return o.call(method, c)


static func set_member(o: Object, member: StringName, c: Variant) -> void:
	o.set(member, c)
"""

DRIVER = """# Generated by tests/engine/containers.py: runs the cases of one file.
extends Node


class Errors extends Logger:
	var mutex := Mutex.new()
	var reported: Array[String] = []

	func _log_error(_function: String, file: String, line: int, code: String, rationale: String, _editor_notify: bool, error_type: int, _script_backtraces: Array[ScriptBacktrace]) -> void:
		if error_type != ERROR_TYPE_ERROR and error_type != ERROR_TYPE_SCRIPT:
			return
		var text := code if rationale.is_empty() else rationale
		mutex.lock()
		reported.append("%s:%d: %s" % [file.get_file(), line, text] if error_type == ERROR_TYPE_SCRIPT and file.begins_with("res://") else text)
		mutex.unlock()

	func taken() -> Array[String]:
		mutex.lock()
		var all := reported.duplicate()
		reported.clear()
		mutex.unlock()
		return all


@export var cases_path: String
@export var names: PackedStringArray


func _ready() -> void:
	var errors := Errors.new()
	OS.add_logger(errors)
	var cases: Object = load(cases_path).new()
	for name in names:
		var result: Variant = cases.call(name)
		cases.cleanup()
		print("CASE ", JSON.stringify([name, str(result), errors.taken()]))
	OS.remove_logger(errors)
	print("containers: ran ", names.size(), " cases of ", cases_path)
	get_tree().quit()
"""


class File:
    """One generated .pet file, which keeps the line of each statement it adds."""

    def __init__(self, type_):
        self.type = type_
        self.lines = HEADER.splitlines()
        self.cases = []
        self.marks = {}

    def add(self, line, mark=None):
        self.lines.append(line)
        if mark:
            self.marks[mark] = len(self.lines)
        return len(self.lines)

    def text(self):
        return "\n".join(self.lines) + "\n"


def container(position, decl):
    return {"array": f"Array[{decl}]", "key": f"Dictionary[{decl}, int]", "value": f"Dictionary[String, {decl}]"}[position]


def filled(position, first):
    return {"array": f"[{first}]", "key": f"{{{first}: 9}}", "value": f'{{"a": {first}}}'}[position]


def readers(f, position):
    """The readers of a position, each a function whose reading line is marked."""
    t = f.type
    if t.decl is None:
        return
    if position == t.positions[0]:
        f.add("")
        f.add(f"func show(v: {t.decl}) -> String:")
        for line in t.show:
            f.add("\t" + line)
    ctype = container(position, t.decl)
    f.add("")
    if position == "array":
        f.add(f"func read_index_array(a: {ctype}) -> String:")
        f.add('\tvar s := ""')
        f.add("\tfor i in a.size():")
        f.add("\t\tvar v := a[i]", "index array")
        f.add('\t\ts += show(v) + ","')
        f.add("\treturn s")
        f.add("")
        f.add(f"func read_for_array(a: {ctype}) -> String:")
        f.add('\tvar s := ""')
        f.add("\tfor v in a:", "for array")
        f.add('\t\ts += "-"')
        f.add('\t\ts += show(v) + ","')
        f.add('\t\ts += "."')
        f.add("\treturn s")
        f.add("")
        f.add(f"func read_method_array(a: {ctype}) -> String:")
        f.add("\tvar first := a.front()", "method array")
        f.add("\tvar last := a.back()", "method array back")
        f.add('\treturn show(first) + "," + show(last) + ","')
    elif position == "key":
        f.add(f"func read_index_key(d: {ctype}) -> String:")
        f.add('\tvar s := ""')
        f.add("\tfor i in d.size():")
        f.add("\t\tvar k := d.keys()[i]", "index key")
        f.add('\t\ts += show(k) + ","')
        f.add("\treturn s")
        f.add("")
        f.add(f"func read_for_key(d: {ctype}) -> String:")
        f.add('\tvar s := ""')
        f.add("\tfor k in d:", "for key")
        f.add('\t\ts += "-"')
        f.add('\t\ts += show(k) + ","')
        f.add('\t\ts += "."')
        f.add("\treturn s")
        if not t.decl.endswith("?"):
            f.add("")
            f.add(f"func read_method_key(d: {ctype}) -> String:")
            f.add('\tvar s := ""')
            f.add("\tfor n in d.values():")
            f.add("\t\tvar k := d.find_key(n).unwrap()", "method key")
            f.add('\t\ts += show(k) + ","')
            f.add("\treturn s")
    else:
        f.add(f"func read_index_value(d: {ctype}) -> String:")
        f.add('\tvar s := ""')
        f.add("\tfor k in d:")
        f.add("\t\tvar v := d[k]", "index value")
        f.add('\t\ts += show(v) + ","')
        f.add("\treturn s")
        f.add("")
        f.add(f"func read_for_value(d: {ctype}) -> String:")
        f.add('\tvar s := ""')
        f.add("\tfor v in d.values():", "for value")
        f.add('\t\ts += "-"')
        f.add('\t\ts += show(v) + ","')
        f.add('\t\ts += "."')
        f.add("\treturn s")
        f.add("")
        f.add(f"func read_method_value(d: {ctype}) -> String:")
        f.add('\tvar s := ""')
        f.add("\tfor k in d:")
        f.add("\t\tvar v := d.get(k).unwrap()", "method value")
        f.add('\t\ts += show(v) + ","')
        f.add("\treturn s")
    f.add("")
    f.add(f"pub func take_{position}(a: {ctype}) -> String:", f"entry {position}")
    f.add(f"\treturn read_for_{position}(a)")
    f.add("")
    f.add(f"pub var held_{position}: {ctype} = {'[]' if position == 'array' else '{}'}", f"member {position}")


def shown(position, reader, contents):
    """What a reader gives for contents, the shown elements, keys or values."""
    if reader == "size":
        return str(len(contents))
    if position == "array" and reader == "method":
        return f"{contents[0]},{contents[-1]},"
    return "".join(f"-{c},." if reader in ("for", "entry") else f"{c}," for c in contents)


def after(position, effect, first, written, default=None):
    """The contents shown after a write, or None if what was written is read."""
    if position == "array":
        return {"replace": [written], "end": [first, written], "front": [written, first], "only": [written], "resize": [first, default]}[effect]
    return {"add": [first, written], "only": [written]}[effect]


def read_line(f, position, reader, effect):
    """The line where a reader meets the written value that does not fit."""
    if reader == "entry":
        return f.marks[f"entry {position}"]
    if position == "array" and reader == "method" and effect in ("end", "resize"):
        return f.marks["method array back"]
    return f.marks[f"{reader} {position}"]


class Case:
    def __init__(self, name, outcome, line, result, group, marks):
        self.name, self.outcome, self.line, self.result, self.group, self.marks = name, outcome, line, result, group, marks


# Where the implementation departs from RULES, as BACKLOG.md lists, each
# telling its departure from the error line a case expected: (the line
# expected, the line reported) -> whether it is the known one.
KNOWN = {
    # A for loop reports an element that does not fit after the first at its
    # body's last line, which the loop goes back from.
    "a for loop's misfit after the first is reported at its body's last line": lambda c, position, line: c.line == c.marks[f"for {position}"] and line == c.line + 3,
    # Whether an entry check (a parameter, set() of a member) looks at each
    # element for an enum's value and None in a type that is not T?, or
    # leaves them to the read (BACKLOG.md, Open questions).
    "an entry check leaves an enum's value and None in a container to the read": lambda c, position, line: c.group[2] in ("27", "none", "resize") and c.line in (c.marks[f"entry {position}"], c.marks[f"member {position}"]) and
    line in [c.marks[k] for k in c.marks if k.endswith(position) or k == f"method {position} back"] + [c.marks[f"for {position}"] + 3],
}


def case(f, name, body, outcome, line, result, group):
    f.add("")
    f.add(f"pub func {name}() -> String:")
    marks = {}
    for item in body:
        text, mark = item if isinstance(item, tuple) else (item, None)
        number = f.add("\t" + text)
        if mark:
            marks[mark] = number
    if line == "write":
        line = marks["write"]
    f.cases.append(Case(name, outcome, line, result, group, f.marks))


def reader_call(position, reader, var="a"):
    if reader == "size":
        return f"return str({var}.size())"
    if reader == "entry":
        return f'return str(Gd.enter(self, "take_{position}", {var}))'
    return f"return read_{reader}_{position}({var})"


def expect(f, position, reader, outcome, effect, first_show, written_show, default=None):
    """The line and result of a write's case, by its outcome."""
    if outcome == AT_WRITE:
        return "write", ""
    if outcome == AT_READ:
        return read_line(f, position, reader, effect), ""
    if outcome == ENGINE and written_show is None:
        return None, shown(position, reader, [first_show])
    return None, shown(position, reader, after(position, effect, first_show, written_show, default))


def view_of(position):
    return "var raw: Array = a" if position == "array" else "var raw: Dictionary = a"


def write_statement(position, writer, op, ordinal):
    """The statement by which `writer` writes x with `op`, the engine's call
    by call() or callv() in turn."""
    _, view, helper, call, _ = op
    if position == "array":
        if writer == "view":
            return view
        if writer == "gdscript":
            return f"Gd.{helper}(a, x)"
        method, args = call
        return f'Gd.{"by_call" if ordinal % 2 == 0 else "by_callv"}(a, "{method}", {args})'
    k, v = ("x", "1") if position == "key" else ('"b"', "x")
    if writer == "view":
        return view.format(k=k, v=v)
    if writer == "gdscript":
        return f"Gd.{helper}(a, {k}, {v})"
    method, args = call
    return f'Gd.{"by_call" if ordinal % 2 == 0 else "by_callv"}(a, "{method}", {args.format(k=k, v=v)})'


def generate_type(t):
    f = File(t)
    counter = [0]

    def name(*parts):
        counter[0] += 1
        return re.sub(r"\W", "_", "_".join(parts)) + f"_{counter[0]}"

    for position in t.positions:
        readers(f, position)
        ctype = container(position, t.decl) if t.decl else "Array"
        init = filled(position, "f") if t.decl else "Gd.inner_array()"
        # find_key() of Dictionary[T?, V] gives T??, which the compiler refuses yet.
        all_readers = [r for r in READERS if not (position == "key" and r == "method" and t.decl.endswith("?"))] if t.decl else ["size"]
        first = "var f := " + t.first if t.decl else "var f: Variant = a[0]"
        setup = [f"var a: {ctype} = {init}", first] if not t.decl else [first, f"var a: {ctype} = {init}"]
        ops = ARRAY_OPS if position == "array" else DICT_OPS
        own_ops = (ARRAY_OWN if position == "array" else DICT_OWN) if t.decl else []
        writers = ["view", "own", "gdscript", "engine"] if t.decl else ["view"]
        for w, writer in enumerate(writers):
            if writer == "own":
                listed = [(o[0], o[1], o[2]) for o in own_ops]
            else:
                listed = [(op[0], op, op[4]) for op in ops if (writer == "view" or (op[2] if writer == "gdscript" else op[3]))]
            for o, (opname, op, effect) in enumerate(listed):
                reader = all_readers[(o + w) % len(all_readers)]
                for label, expr, level, converted in [(None, t.good, None, None)] + t.misfits:
                    if writer in ("gdscript", "engine") and level == ENGINE_LEVEL and opname not in ENGINE_LEVEL_OPS:
                        continue
                    outcome = OK if label is None else RULES[(writer, level)]
                    written = t.good_show if label is None else converted
                    if outcome == ENGINE and converted is not None:
                        outcome = CONVERTED
                    line, result = expect(f, position, reader, outcome, effect, t.first_show, written)
                    body = setup + [f"var x: Variant = {expr}"]
                    if writer == "view":
                        body += [view_of(position), (write_statement(position, writer, op, o), "write")]
                    elif writer == "own":
                        src = "[x]" if position == "array" else ("{x: 1}" if position == "key" else '{"b": x}')
                        body += [f"var src: {'Array' if position == 'array' else 'Dictionary'} = {src}", (op, "write")]
                    else:
                        body += [(write_statement(position, writer, op, o), "write")]
                    body.append(reader_call(position, reader))
                    case(f, name(position, writer, opname, label or "fits", reader), body, outcome, line, result, (position, writer, label or "fits", level or OK))
        # Lookups through a view.
        for opname, statement, missing, found in LOOKUPS[position]:
            for label, expr, level, converted in [(None, "f", None, None)] + t.misfits:
                outcome = OK if label is None else RULES[("lookup", level)]
                result = found if label is None else (missing if outcome == FOUND_NOTHING else "")
                body = setup + [f"var x: Variant = {expr}", view_of(position), (statement, "write")]
                if not statement.startswith("return"):
                    body.append(f'return "{result}"' if result else 'return "done"')
                case(f, name(position, "lookup", opname, label or "fits"), body, outcome, "write" if outcome == AT_WRITE else None, result, (position, "lookup", label or "fits", level or OK))
        if not t.decl:
            continue
        # resize() fills in the engine's default.
        if position == "array":
            for w, writer in enumerate(["view", "gdscript", "engine"]):
                reader = all_readers[(w + 1) % len(all_readers)]
                statement = {"view": "raw.resize(2)", "gdscript": "Gd.a_resize(a)", "engine": 'Gd.by_callv(a, "resize", [2])'}[writer]
                outcome = OK if t.default is not None else RESIZE_MISFIT
                line, result = expect(f, position, reader, outcome, "resize", t.first_show, None, t.default) if outcome != OK else (None, shown(position, reader, [t.first_show, t.default]))
                body = setup + ([view_of(position)] if writer == "view" else []) + [(statement, "write"), reader_call(position, reader)]
                case(f, name(position, writer, "resize", reader), body, outcome, line, result, (position, writer, "resize", OK if outcome == OK else DEEP))
        # assign() of an empty container typed otherwise.
        for writer, outcome in ASSIGN_OTHERWISE.items():
            other = "other_array()" if position == "array" else "other_dictionary()"
            kind = "Array" if position == "array" else "Dictionary"
            statement = {"view": "raw.assign(o)", "own": "a.assign(o)", "gdscript": "Gd.a_assign_from(a, o)" if position == "array" else "Gd.d_assign_from(a, o)"}[writer]
            result = "" if outcome == OK else shown(position, "for", [t.first_show])
            body = setup + [f"var o: {kind} = {other}"] + ([view_of(position)] if writer == "view" else []) + [(statement, "write"), reader_call(position, "for")]
            case(f, name(position, writer, "assign_otherwise"), body, outcome, None, result, (position, writer, "typed otherwise", OK))
        # get_or_add() of a key that is there, with a default that does not fit.
        if position == "value":
            for label, expr, level, converted in [(None, t.good, None, None)] + t.misfits:
                body = setup + [f"var x: Variant = {expr}", view_of(position), ('raw.get_or_add("a", x)', "write"), reader_call(position, "for")]
                case(f, name(position, "view", "get_or_add_present", label or "fits"), body, GET_OR_ADD_PRESENT, None, shown(position, "for", [t.first_show]), (position, "view", "get_or_add present", label or "fits"))
        # set() of the member with a container: untyped, typed holding a
        # value that does not fit below the engine's level, or one that fits.
        member = f"held_{position}"
        sources = [("untyped container", t.good, None)] + [(label, expr, "deep") for label, expr, level, _ in t.misfits if level == DEEP] + [("fits", t.good, "fits")]
        for s, (label, expr, kind) in enumerate(sources):
            reader = all_readers[s % 3]
            body = setup + [f"{member} = {init}", f"var x: Variant = {expr}"]
            if kind is None:
                body.append("var c: Variant = " + {"array": "[x]", "key": "{x: 1}", "value": '{"b": x}'}[position])
            else:
                body += [f"var t: {ctype} = {init}", "var raw: " + ("Array" if position == "array" else "Dictionary") + " = t",
                         {"array": "raw.append(x)", "key": "raw[x] = 1", "value": 'raw["b"] = x'}[position], "var c: Variant = t"]
            body += [(f'Gd.set_member(self, "{member}", c)', "write"), reader_call(position, reader, member)]
            if kind == "fits":
                outcome, line, result = OK, None, shown(position, reader, after(position, "end" if position == "array" else "add", t.first_show, t.good_show))
            else:
                outcome, line, result = RULES[("set", DEEP if kind else ENGINE_LEVEL)], f.marks[f"member {position}"], shown(position, reader, [t.first_show])
            case(f, name(position, "set", label, reader), body, outcome, line, result, (position, "set", label, OK if kind == "fits" else DEEP))
    return f


def generate(project):
    """Writes the cases into `project`, and returns them by scene."""
    folder = Path(project) / FOLDER
    folder.mkdir()
    (folder / "writers.gd").write_text(WRITERS_GD, encoding="utf-8")
    (folder / "driver.gd").write_text(DRIVER, encoding="utf-8")
    scenes = {}
    for t in TYPES:
        f = generate_type(t)
        (folder / f"{t.name}.pet").write_text(f.text(), encoding="utf-8")
        names = ", ".join(f'"{c.name}"' for c in f.cases)
        (folder / f"{t.name}.tscn").write_text(f"""[gd_scene format=3]

[ext_resource type="Script" path="res://{FOLDER}/driver.gd" id="1"]

[node name="Containers" type="Node"]
script = ExtResource("1")
cases_path = "res://{FOLDER}/{t.name}.pet"
names = PackedStringArray({names})
""", encoding="utf-8")
        scenes[f"res://{FOLDER}/{t.name}.tscn"] = (t.name, f.cases)
    return scenes


ERROR_LINE = re.compile(r"\b(SCRIPT ERROR|ERROR): ")


def check(file, cases, output, known):
    """The failures of a scene's run: each case as RULES expects, but for a
    departure KNOWN lists, which goes in `known` by its name; and no error
    outside the cases."""
    ran = {}
    logged = 0
    for line in output.splitlines():
        if line.startswith("CASE "):
            name, result, errors = json.loads(line[5:])
            ran[name] = (result, errors)
            logged += len(errors)
    failures = []
    own = re.compile(rf"^{re.escape(file)}\.pet:(\d+): ")
    for c in cases:
        if c.name not in ran:
            failures.append((c, "did not run", None))
            continue
        result, errors = ran[c.name]
        lines = [int(m[1]) for e in errors if (m := own.match(e))]
        others = [e for e in errors if not own.match(e)]
        if c.outcome in (OK, FOUND_NOTHING, CONVERTED):
            ok = not errors
        elif c.outcome == ENGINE:
            ok = not lines and bool(others)
        else:
            ok = lines == [c.line] and not others
            departure = None if ok or len(lines) != 1 or others or result != "" else next((name for name, departs in KNOWN.items() if departs(c, c.group[0], lines[0])), None)
            if departure:
                known[departure] = known.get(departure, 0) + 1
                continue
        if not ok or result != c.result:
            failures.append((c, result, errors))
    printed = len(ERROR_LINE.findall(output))
    return failures, printed - logged


def run_group(tests, godot):
    """Runs the cases in a copy of the built test project (tests is run.py)."""
    if tests.older(tests.ENGINE, "4.7"):
        tests.say("containers: skipped, as RULES follow the engine facts of 4.7")
        return
    started = time.monotonic()
    with tests.scratch() as project:
        scenes = generate(project)
        count = sum(len(cases) for _, cases in scenes.values())
        code, output = tests.run(godot, "-e", "--path", str(project), "--", "--petrichor-build")
        if not tests.expect_run("containers: build", code, output):
            return
        failed = 0
        known = {}
        for scene, (file, cases) in scenes.items():
            code, output = tests.run(godot, "--path", str(project), scene)
            failures, unlogged = check(file, cases, output, known)
            failed += len(failures)
            report = []
            groups = {}
            for c, result, errors in failures:
                groups.setdefault(c.group, []).append((c, result, errors))
            for group, items in groups.items():
                report.append(f"{len(items)} × {file} {' '.join(map(str, group))}:")
                for c, result, errors in items[:4]:
                    report.append(f"    {c.name}: expected {c.outcome}{'' if c.line is None else f' at line {c.line}'} giving {c.result!r}, got {result!r} with {errors}")
            tests.expect(f"containers: {file}: {len(cases)} cases as the rules say", code == 0 and not failures and not unlogged, "\n".join(report + ([f"{unlogged} error(s) outside the cases"] if unlogged else []) + ([output[-3000:]] if code != 0 else [])))
        for name in KNOWN:
            tests.expect(f"containers: still departs as known: {name}", name in known, "no case departs so: drop it from KNOWN and BACKLOG.md")
        tests.say(f"containers: {count} cases in {time.monotonic() - started:.0f} s, {failed} failed, {sum(known.values())} as known ({', '.join(f'{n} {name}' for name, n in known.items())})")
