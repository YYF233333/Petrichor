"""Compiles scripts from their text (lean/Front/Build.lean) and holds the programs to the spec.

    python tests/compile/run.py [--keep]

Each project is compiled by build-test, which needs no engine, and the functions of its programs
run on Lean's semantics of Core-K (corek-trace), which knows nothing of the compiler. What is
expected follows from docs/spec, by the sections named with each case. Build both programs first:
`lake build build-test corek-trace` in lean/. `--keep` leaves the projects and programs in
build/compile-test.

What this cannot notice: anything of the engine or of the C++ executor, which tests/exec/rebuild.py
runs. `build-test` answers for the engine, with a few classes, and `Host` here answers what a
program asks while it runs. The order in which files are found is in tests/exec/project_build.py.
"""
import concurrent.futures
import pathlib
import re
import shutil
import struct
import subprocess
import sys
from textwrap import indent

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/exec"))
from project_jobs import JOBS

BIN = ROOT / "lean/.lake/build/bin"
OUT = ROOT / "build/compile-test"
CLASS = "script.in.res_3a_2f_2fcode_2epet"  # What Front/Naming.lean calls that of res://code.pet.
SELF = f"obj1@1:{CLASS}"  # The host supplies the class of the binding, including for calls on self.
failures = []
notices = {}  # (project, path) -> the (severity, code, text) of each warning and hint that `compiled` read.


def check(holds, what):
    if not holds:
        failures.append(what)
        print("FAIL", what)


def run(command, refusal=None):
    """What it prints, or None if it fails and its errors have the text `refusal`."""
    done = subprocess.run([str(part) for part in command], capture_output=True, encoding="utf-8")
    if done.returncode and refusal and refusal in done.stderr:
        return None
    if done.returncode:
        raise SystemExit(f"{command[0]}: exit code {done.returncode}\n{done.stdout}{done.stderr}")
    return done.stdout


def compiled(name, scripts):
    """The project `scripts`, a text for each path: for each path (status, errors)."""
    folder = OUT / name
    shutil.rmtree(folder, ignore_errors=True)
    (folder / "project").mkdir(parents=True)
    for path, source in scripts.items():
        (folder / "project" / path).write_bytes(source.encode())
    found, last, said = {}, None, None
    for line in run([BIN / "build-test", folder / "out", folder / "project", *scripts]).splitlines():
        if line.startswith(("\twarning\t", "\thint\t")):
            said.append(tuple(line[1:].split("\t", 2)))
        elif line.startswith("\t"):
            last[1].append(line[1:])
        else:
            status, path = line.split("\t")
            last = found[path.removeprefix("res://")] = (status, [])
            said = notices[name, path.removeprefix("res://")] = []
    check(list(found) == list(scripts), f"{name}: an answer for each script, in their order: {list(found)}")
    return found


def number(x):
    """A float as Core-K writes it."""
    return "0x" + struct.pack(">d", x).hex()


class Host:
    """Does what a program asks, and keeps account of the texts that it makes for it."""

    def __init__(self):
        self.texts, self.freed, self.printed, self.failed = {}, [], [], None
        self.there = []  # For each print, the texts that nobody has let go of by then.

    def new(self, content):
        self.texts[len(self.texts) + 1] = content
        return f"#{len(self.texts)}"

    def read(self, value):
        if not value.startswith("#"):
            return value[1:-1]
        check(int(value[1:]) not in self.freed, f"a text is read behind its end: {value}")
        return self.texts[int(value[1:])]

    def does(self, name, args):
        if name.startswith("rt.fail."):
            self.failed = name.removeprefix("rt.fail.")
        elif name == f"rt.ensure_class[{CLASS}]":
            # This fixture has no static state to initialize.
            return
        elif name == "value.text[int]":
            self.new(args[0])
        elif name in ("value.copy[String]", "value.text[String]"):
            self.new(self.read(args[0]))
        elif name == "text.concat":
            self.new(self.read(args[0]) + self.read(args[1]))
        elif name == "rt.print":
            self.printed.append(self.read(args[0]))
            self.there.append({text for i, text in self.texts.items() if i not in self.freed})
        elif name == "value.drop[String]":
            self.read(args[0])
            self.freed.append(int(args[0][1:]))
        else:
            raise SystemExit(f"the program asks {name}{args}, which this host does not know")


class Ran:
    """A run of a function of code.pet in the project `name`, on an object whose member `n` is an int and `log` a text, or
    which has none yet. `gone` names the request behind whose answer the object has lost its script."""

    def __init__(self, name, function, args=(), n=None, log=None, depth=0, gone=None):
        out = OUT / name / "out"
        declared = (out / "0.txt").read_text(encoding="utf-8")
        host, live = Host(), "true"
        members = {} if n is None else {"n": str(n), "log": host.new(log)}

        def store():
            slots = {f"rt.binding_live.{CLASS}[{SELF}]": live, "rt.object_alive[obj1]": "true", "rt.depth[]": depth}
            return [f"{slot}={value}" for slot, value in slots.items() if f"storage {slot[:slot.index('[')]}(" in declared] + \
                [f"member.{CLASS}.{member}[{SELF}]={value}" for member, value in members.items()]

        def goes(lines):
            (out / "runs.txt").write_text("\n".join(lines + ["expect ?"]) + "\n", encoding="utf-8")
            printed = run([BIN / "corek-trace", "--print", out / "runs.txt", out], refusal="does not take the answer")
            return printed and printed.strip("\n").rsplit(" => ", 1)

        def answered(given):
            return lines + [f"reply 0 {given} ; " + " ".join(store())]

        lines = [f"case 0.txt {CLASS}.{function} sync(0) {SELF} {' '.join(str(a) for a in args)}", *(f"store {slot}" for slot in store())]
        self.trace, end = goes(lines)
        while True:
            members.update(re.findall(rf"swap member\.{re.escape(CLASS)}\.(\w+)\[{re.escape(SELF)}\]:(.+?)<-", self.trace))
            if end != "running":
                break
            # A run shows a request only with its answer, and takes one with as many values as the request gives.
            given, (trace, _) = next((given, end) for given in ("", f"#{len(host.texts) + 1}") if (end := goes(answered(given))))
            asked, given_to = re.match(r"([\w.]+(?:\[[\w.]+\])?)\((.*?)\)(?:; |$)", trace[len(self.trace):].removeprefix("; ")).groups()
            host.does(asked, given_to.split(", ") if given_to else [])
            live = "false" if asked == gone else live
            lines = answered("fault3" if host.failed else given)
            self.trace, end = goes(lines)
        self.end = host.failed or end.removesuffix(" gives []")
        self.printed, self.n = host.printed, members.get("n")
        self.there, self.freed = host.there, [host.texts[i] for i in host.freed]
        self.log = host.texts[int(members["log"][1:])] if "log" in members else None
        kept = {int(i) for i in re.findall(r"#(\d+)", " ".join([end, *members.values()]))}
        check(sorted(host.freed) == sorted(set(host.texts) - kept), f"{function} lets each text go once, but for {kept}: {host.freed} of {list(host.texts)}: {self.trace}")


CODE = """extends Node

var n := 0
var log := "a"
const STEP = 3

func sum(to: int) -> int:
	var total := 0
	var i := 0
	while true:
		i += 1
		if i > to:
			break
		if i % STEP == 0:
			continue
		total += i
	return total

func mark(x: int) -> int:
	n = n * 10 + x
	return x

func order() -> int:
	n = mark(1) + mark(2) * mark(3)
	return n

func late() -> void:
	n -= mark(4)

func open(a: int) -> bool:
	return a > 0 and mark(a) > 1 or a == -1

func larger(x: int, y: float) -> float:
	return y if x < y else x

func parts(x: int, y: float) -> float:
	return x / 2 * y - x

func rem(a: int, b: int) -> int:
	return a % b

func sign_of(x: int) -> int:
	var s: int
	if x > 0:
		s = 1
	elif x < 0:
		s = -1
	return s

func add(x: String) -> String:
	log += x
	return log

func say(x: int) -> void:
	var line := "x is "
	print(line, x)
	print(add("b") + add("c"))

func first() -> void:
	print(1)
	second()

func second() -> void:
	print(2)
"""


def runs():
    found = compiled("runs", {"code.pet": CODE})["code.pet"]
    check(found == ("done", []), f"code.pet compiles: {found}")
    if found != ("done", []):
        return

    def gives(function, args, end, n=0, after=None):
        r = Ran("runs", f"func.{function}", args, n, "a")
        after = n if after is None else after
        check((r.end, r.n, r.log) == (end, str(after), "a"), f"{function}{tuple(args)} is {end} and leaves n at {after}: {r.end} {r.n} {r.log}")
        return r

    # §3.6: `break` and `continue` go by the nearest loop, and what the loop assigns is there behind it.
    for to, total in ((10, 37), (3, 3), (0, 0)):
        gives("sum", [to], f"ok({total})")
    # §4.2: operands from the left to the right, whatever binds tighter.
    r = gives("order", [], "ok(7)", after=7)
    check(re.findall(rf"\.n\[{re.escape(SELF)}\]:(\S+?)<-", r.trace) == ["1", "12", "123", "7"], f"order marks 1, 2 and 3: {r.trace}")
    # §4.3.2: the right side runs before the target is read.
    gives("late", [], "ok()", n=50, after=500)
    # §3.5.1: `and` and `or` evaluate the right side only where the left one leaves it open.
    for a, end, after in ((-1, "true", 0), (-2, "false", 0), (1, "false", 1), (2, "true", 2)):
        gives("open", [a], f"ok({end})", after=after)
    # §3.2.3: the arms have the type float in common. §3.5.1: `/` of two ints is an int, also beside a float.
    gives("larger", [3, number(2.5)], f"ok({number(3.0)})")
    gives("parts", [5, number(1.5)], f"ok({number(-2.0)})")
    # §3.5.1: the remainder has the sign of the left operand.
    for a, b, end in ((-7, 3, "ok(-1)"), (7, -3, "ok(1)"), (7, 0, "IntDivByZero")):
        gives("rem", [a, b], end)
    # §2.2 point 3: a variable without a value starts with that of its type.
    for x, s in ((5, 1), (-5, -1), (0, 0)):
        gives("sign_of", [x], f"ok({s})")

    # §5.1.2: the initial values, in the order of the source. §4.1.3 point 2: each is worked out one layer further in.
    r = Ran("runs", "class.attach")
    check((r.end, r.n, r.log) == ("ok()", "0", "a"), f"attach sets n and log: {r.end} {r.n} {r.log}")
    check(re.findall(r"swap member\.\S+\.(\w+)\[", r.trace) == ["n", "log"], f"in their order: {r.trace}")
    r = Ran("runs", "class.attach", depth=1024)
    check((r.end, r.n) == ("CallDepth", None), f"attach at the last layer fails: {r.trace}")
    # A text is a value: what a function gives away stays as it was, whatever the variable gets later (§4.4.1).
    r = Ran("runs", "func.say", [3], 0, "a")
    check((r.end, r.printed, r.log) == ("ok()", ["x is 3", "ababc"], "abc"), f"say(3): {r.end} {r.printed} {r.log}")
    # §4.2.2 point 2: a call on `self` needs the script that the object had.
    for gone, end, printed in ((None, "ok()", ["1", "2"]), ("rt.print", "BindingTerminated", ["1"])):
        r = Ran("runs", "func.first", (), 0, "a", gone=gone)
        check((r.end, r.printed) == (end, printed), f"first: {r.end} {r.printed}")


SHOP = """extends Node

const BACKORDERS = true
const CLOSED = false
const VERBOSE = true

var n := 0
var log := "a"

func sell() -> bool:
	n -= 1
	if n >= 0 or BACKORDERS:
		return true

# Sells one to each customer, with nothing in stock too.
func trade(customers: int) -> int:
	var sold := 0
	while sell() or BACKORDERS:
		if CLOSED:
			break
		sold += 1
		if sold >= customers:
			return sold

# A star for each piece, up to three.
func label(count: int) -> void:
	if VERBOSE:
		var stars := ""
		var head := "nuts" + ": "
		var i := 0
		while i < count:
			i += 1
			if i == 4:
				stars += " and " + "more"
				break
			stars += "*"
		(print)(head + stars)
	print("done")
"""


def shop():
    """Loops and branches in an everyday script. tests/exec/rebuild/burn.pet is another one."""
    found = compiled("shop", {"code.pet": SHOP})["code.pet"]
    check(found == ("done", []), f"shop: code.pet compiles: {found}")
    if found[0] != "done":
        return
    # §4.1.1 point 2: `sell` runs before each round, though the condition always holds. §3.7.1 points 2 and 5, §3.7.3 point 1:
    # nobody gets to `break`, nor to the end of either function.
    for customers, n, after in ((1, 2, 1), (3, 1, -2)):
        r = Ran("shop", "func.trade", [customers], n, "a")
        check((r.end, r.n) == (f"ok({customers})", str(after)), f"trade({customers}) takes n from {n} to {after}: {r.end} {r.n}")
    # §4.3.1: what a statement makes goes at its end, and a local at the end of its block, `head` before `stars`. `Ran` finds
    # a text that goes twice or never.
    for count, stars in ((0, ""), (2, "**"), (9, "*** and more")):
        r = Ran("shop", "func.label", [count], 0, "a")
        check((r.end, r.printed) == ("ok()", ["nuts: " + stars, "done"]), f"label({count}): {r.end} {r.printed}")
    order = [text for text in r.freed if text in ("nuts: ", stars)]
    check(" and more" not in r.there[0] and r.there[1] <= {"a", "done"} and order == ["nuts: ", stars], f"label lets go of its texts in time: {r.there} {r.freed}")


FINE = "extends Node\n\nfunc f() -> int:\n\treturn 9\n"
UNDECLARED = "extends Node\n\nfunc _ready() -> void:\n\tprint(other)\n"


def is_marked(error):
    """It says nothing against the source."""
    return error.split(": ", 1)[1].startswith("[unsupported] ")


def refused():
    """An error in a source is said to be one, stands where it is, and leaves the other files."""
    cases = {
        # A String is no int (§3.1.1).
        "type.pet": ("extends Node\n\nvar hp := 10\n\nfunc _ready() -> void:\n\thp = \"a\"\n", "6:7"),
        # Nothing has this name (§2.3).
        "name.pet": (UNDECLARED, "4:8"),
        # A block has a name once, and the parameters stand in that of the function (§2.3.2).
        "dupe.pet": ("extends Node\n\nfunc f(x: int, x: int) -> int:\n\treturn x\n", "3:16"),
        # The end of a function that gives a value can be reached (§3.7.2).
        "end.pet": ("extends Node\n\nfunc f(x: int) -> int:\n\tif x > 0:\n\t\treturn 1\n", None),
        # `void` is no type argument, also where only the place of the call tells it (§2.6.1, §3.5.4).
        "void.pet": ("extends Node\n\nfunc find[T]() -> (func() -> T)?:\n\treturn None\n\nfunc f() -> (func() -> void)?:\n\treturn find()\n", "7:13"),
    }
    found = compiled("refused", {**{path: source for path, (source, _) in cases.items()}, "fine.pet": FINE})
    for path, (_, place) in cases.items():
        status, errors = found[path]
        check(status == "invalid" and not all(map(is_marked, errors)), f"{path} is invalid, and an error says so: {status} {errors}")
        check(all(e.startswith(f"res://{path}:{place or ''}") for e in errors), f"{path}: the errors stand at {place}: {errors}")
    check(found["fine.pet"][0] == "done", f"fine.pet beside them compiles: {found['fine.pet']}")

    def undeclared(errors):
        return [e.startswith("res://name.pet:4:8: ") and '"other"' in e for e in errors] == [True]

    # A file that breaks off (§1.4) without a class_name takes no name from the others.
    broken = "extends Node\n\nfunc _ready() -> void:\n\tprint(1\n"
    found = compiled("broken", {"syntax.pet": broken, "name.pet": UNDECLARED, "fine.pet": FINE})
    check([status for status, _ in found.values()] == ["invalid", "invalid", "done"], f"beside a file that breaks off: {found}")
    check(undeclared(found["name.pet"][1]), f"name.pet has its own error: {found['name.pet']}")

    # With a class_name that nobody can read, a name that nothing has could be that one: its file has no error of its own, and
    # says which one it rests on.
    found = compiled("unnamed", {"syntax.pet": "class_name\n" + broken, "name.pet": UNDECLARED, "fine.pet": FINE})
    check([status for status, _ in found.values()] == ["invalid", "invalid", "done"], f"beside a class_name without a name: {found}")
    check(["res://syntax.pet" in e for e in found["name.pet"][1]] == [True], f"name.pet rests on syntax.pet: {found['name.pet']}")

    # One that can be read is the name of that class, and of no other: only what uses it rests on its file.
    found = compiled("named", {"syntax.pet": "class_name Broken\n" + broken, "name.pet": UNDECLARED, "use.pet": "extends Node\n\nvar held: Broken?\n", "fine.pet": FINE})
    check([status for status, _ in found.values()] == ["invalid", "invalid", "invalid", "done"], f"beside a class that breaks off: {found}")
    check(undeclared(found["name.pet"][1]), f"name.pet has its own error: {found['name.pet']}")
    check(["res://syntax.pet" in e for e in found["use.pet"][1]] == [True], f"use.pet rests on syntax.pet: {found['use.pet']}")

    # An enum without cases (§2.1.4) breaks nothing off, so an error elsewhere stays one.
    found = compiled("empty", {"empty.pet": "extends Node\n\nenum Nothing {}\n", "name.pet": UNDECLARED})
    check(all(map(is_marked, found["empty.pet"][1])), f"empty.pet has no error: {found['empty.pet']}")
    check(found["name.pet"][0] == "invalid" and all(e.startswith("res://name.pet:4:8") for e in found["name.pet"][1]), f"name.pet beside it has its own: {found['name.pet']}")


MISUSED = """extends Node

@warning_ignore_start("onready_export")
var hp := 5
@warning_ignore_start("onready_export")
var armor := 6
@warning_ignore_restore("onready_export")
@warning_ignore_restore("onready_export")

func _ready() -> void:
	@warning_ignore(12345)
	print(hp + armor)
"""

WARNED = """extends Node

@warning_ignore("onready_export")
@onready @export var hp: int = 5
@onready @export var armor: int = 6
"""

NAMED = """extends Node

const RULE := "onready_export"

@warning_ignore_start(RULE)
@onready @export var hp: int = 5
@warning_ignore_restore("onready" + "_export")
@onready @export var armor: int = 6
"""

NAMED_WITHIN = """extends Node

const RULE := "root_path"

func f(n: int) -> int:
	@warning_ignore(RULE)
	return n
"""

NO_NAMES = """extends Node

const RULE := "root_path"
var hp := 5
@warning_ignore_start(1 + 2)
@warning_ignore_start(hp)

func f() -> int:
	const RULE := 5
	@warning_ignore(RULE)
	return hp
"""

HEAD = """@warning_ignore_start("onready_export")
@warning_ignore("unused_ignore")
extends Node

@warning_ignore("root_path")
var hp := 5
@warning_ignore_start("unused_ignore")
@warning_ignore("root_path")
var armor := 6
"""


def loop_heads():
    """§3.7.2: recheck at the settled head and keep independent errors when a head is unresolved."""
    loops = "".join("\t" * i + "while on:\n" for i in range(1, 10))
    body = "\t" * 10
    enter = "extends Node\nfunc f(on: bool, x: int?) -> void:\n\tif x == None:\n\t\treturn\n"
    clear = enter + loops + body + "x = None\n"
    typo = enter + """	while on:
		if x == None:
			pass
		if missing is int:
			pass
		x = None
"""
    cycle = """extends Node
class Base:
	pass
class Derived extends Base:
	pass
func g(on: bool, x: int?) -> void:
	var f: Callable = func() -> Base: return Base.new()
""" + loops + indent("""f = func():
	if f.call() is Base:
		return Derived.new()
	return Base.new()
var wrong: String = on
x = missing
""", body)
    # Every loop loses a different narrowing. The signature of g depends on the innermost write.
    inner = 'f = func() -> String: return ""\n'
    for i in range(12):
        inner = (f"var v{i} := x\nif v{i} == None:\n\treturn\nwhile on:\n" + indent(inner + f"v{i} = None\n", "\t"))
    pressure = """extends Node
func test(on: bool, x: int?) -> void:
	var f: Callable = func() -> int: return 1
	var g: Callable = func() -> int: return 1
	while on:
		if g.call() is String:
			pass
		g = func(): return f.call()
""" + indent(inner, "\t\t")
    found = compiled("heads", {"clear.pet": clear, "use.pet": clear + "\tvar v: int = x\n", "cycle.pet": cycle,
                               "typo.pet": typo, "pressure.pet": pressure})
    status, errors = found["pressure.pet"]
    check(status in ("done", "unsupported") and all(map(is_marked, errors)), f"a pending signature gives no source error: {errors}")
    check(found["clear.pet"] == ("done", []), f"the inner assignment removes the narrowing: {found['clear.pet']}")
    for path, wanted in {
        "use.pet": [('15:15', 'Expected "int", found "int?"')],
        "typo.pet": [('8:6', '"missing" is not declared')],
        "cycle.pet": [('16:10', 'The type of "f" is not the same in every round'),
                      ('21:31', 'Expected "String", found "bool"'), ('22:15', '"missing" is not declared')],
    }.items():
        status, errors = found[path]
        check(status == "invalid" and len(errors) == len(wanted) and
              all(any(e.startswith(f"res://{path}:{place}: {why}") for e in errors) for place, why in wanted),
              f"{path} reports only {wanted}: {status} {errors}")


def annotated():
    """Exports (§6.5.1) and annotations about warnings (§2.5). A warning is no error (§7.1.2)."""
    grid = "extends Node\n@export var grid: Array[Array[Array[Array[Array[Array[int]]]]]] = []\n"
    result = compiled("grid", {"grid.pet": grid})["grid.pet"]
    check(result == ("done", []), f"the inspector can store the array: {result}")

    found = compiled("notes", {"misused.pet": MISUSED, "warned.pet": WARNED, "useless.pet": "extends Node\n\n@warning_ignore(\"onready_export\")\nvar hp := 5\n",
                               "named.pet": NAMED, "named_within.pet": NAMED_WITHIN, "no_names.pet": NO_NAMES, "head.pet": HEAD})

    def places(path, texts):
        return [":".join(text.removeprefix(f"res://{path}:").split(":")[:2]) for text in texts if not is_marked(text)]

    def lines(path, texts):
        return [int(place.split(":")[0]) for place in places(path, texts)]

    # What is ignored cannot be ignored again, what is not cannot be restored, and 12345 is the name of no warning.
    errors = found["misused.pet"][1]
    check(sorted(set(lines("misused.pet", errors))) == [5, 8, 11], f"misused.pet has errors in the lines 5, 8 and 11: {errors}")
    check(found["useless.pet"] == ("done", []), f"useless.pet compiles: {found['useless.pet']}")
    # §3.6.3 point 2: an argument is a constant, with the names that the code there has. 1 + 2 and the RULE of `f` are the name
    # of no warning, and the variable is no constant. Each is an error of the source, at the argument.
    status, errors = found["no_names.pet"]
    check(status == "invalid" and sorted(set(places("no_names.pet", errors))) == ["10:18", "5:23", "6:23"], f"no_names.pet has errors at 5:23, 6:23 and 10:18: {status} {errors}")
    for path in ("named_within.pet", "head.pet"):
        check(found[path] == ("done", []), f"{path} compiles: {found[path]}")
    # §2.2 point 3: `@onready` beside `@export` is legal and gets a warning.
    for path in ("warned.pet", "named.pet"):
        check(all(map(is_marked, found[path][1])), f"{path} has no error: {found[path]}")
    # In named.pet a constant opens the region and another one of that value ends it. In head.pet the hints of lines 1 and 5
    # stand before and behind the head of the class, where line 2 ignores them, and that of line 8 is in the region of line 7.
    for path, wanted in (("warned.pet", [("warning", "onready_export", 5)]), ("useless.pet", [("hint", "unused_ignore", 3)]),
                         ("named.pet", [("warning", "onready_export", 8)]), ("named_within.pet", [("hint", "unused_ignore", 6)]),
                         ("head.pet", [("hint", "unused_ignore", 1), ("hint", "unused_ignore", 5)])):
        said = [(severity, code, *lines(path, [text])) for severity, code, text in notices["notes", path]]
        check(said == wanted, f"{path} is told {wanted}: {said}")


def field_defaults():
    """A field default can call code that fills a later slot (§5.1.1)."""
    def gate(name, fields, first):
        return f"""class_name {name}

{fields}
@late static var value: int
static var first{first}
static var saved := value

static func prime() -> int:
	value = 7
	return 1
"""

    fixed = "struct Slot:\n\tvar id: int = 1\n"
    scripts = {
        "gate.pet": gate("Gate", "struct Slot:\n\tvar id: int = Gate.prime()\n", ": Slot"),
        "empty.pet": gate("EmptyGate", "struct Slot:\n\tpass\n", " := Slot()"),
        "fixed.pet": gate("FixedGate", fixed, " := Slot()"),
        "nested.pet": gate("NestedGate", fixed + "struct Outer:\n\tvar slot: Slot = Slot()\n", ": Outer"),
    }
    found = compiled("field_defaults", scripts)
    check(found["gate.pet"] == ("done", []), f"the default can fill value before saved reads it: {found['gate.pet']}")
    for path in ("empty.pet", "fixed.pet", "nested.pet"):
        status, errors = found[path]
        line = scripts[path].split("saved := value")[0].count("\n") + 1
        early = any(e.startswith(f"res://{path}:{line}:") and '"value"' in e and not is_marked(e) for e in errors)
        check(status == "invalid" and early, f"{path}: reading value is too early: {found[path]}")


def unknown():
    """What nobody can tell is no answer: a script that rests on it gets no program, and no error that it does not have."""
    # Which of the two classes `Clash` is meant, nothing says (§2.1.1). A parameter hides them (§2.3).
    scripts = {"code.pet": "extends Node\n\nfunc f() -> int:\n\treturn Clash.K\n", "a.pet": "class_name Clash\npub const K: int = 1\n"}
    found = compiled("one", scripts)
    check(found["code.pet"][0] == "done", f"with one class of the name: {found}")
    if found["code.pet"][0] == "done":
        r = Ran("one", "func.f")
        check(r.end == "ok(1)", f"its constant is 1: {r.end}")
        # Inlining the value must keep the declaration it came from. Otherwise an old caller
        # could run with a file that now gives the constant another value (§8.2.2).
        program = (OUT / "one/out/0.txt").read_text(encoding="utf-8")
        check('unit "res://a.pet"' in program and "decl script.Clash " in program, f"the owner of Clash.K is missing: {program}")
    found = compiled("two", {**scripts, "z.pet": scripts["a.pet"].replace("1", "2"), "hides.pet": "extends Node\n\nfunc f(Clash: int) -> int:\n\treturn Clash\n"})
    check([found[path][0] for path in ("a.pet", "z.pet", "hides.pet")] == ["invalid", "invalid", "done"], f"with two: {found}")
    check(found["code.pet"][0] != "done", f"code.pet gets no program from one of the two: {found['code.pet']}")

    # What `$Kid` is, the scenes tell (§6.6.2), and what a resource is, its file (§6.6.3). build-test has neither.
    unsupported = {"shelf.pet": "class_name Shelf\nextends Node\n\npub var child := $Kid\n",
                   "reader.pet": "extends Node\n\nfunc child_of(a: Shelf) -> Node2D:\n\treturn a.child\n",
                   "prize.pet": "extends Node\n\nfunc f() -> int:\n\treturn preload((\"res://prize.tres\")).coins\n"}
    # Here nothing asks for a node: a parameter of the name, and a method of a class that is no node.
    done = {"names.pet": "extends Node\n\nfunc f(get_node: int) -> int:\n\treturn get_node\n",
            "own.pet": "extends RefCounted\n\nfunc get_node(path: String) -> int:\n\treturn 7\n\nfunc f() -> int:\n\treturn get_node(\"Kid\")\n"}
    for path, (status, errors) in compiled("materials", {**unsupported, **done}).items():
        wanted = "done" if path in done else "unsupported"
        check(status == wanted and bool(errors) == (path in unsupported) and all(map(is_marked, errors)), f"{path} is {wanted}, and its errors say so: {status} {errors}")


# Each compiles projects of its own, into folders of its own.
with concurrent.futures.ThreadPoolExecutor(JOBS) as threads:
    for part in [threads.submit(part) for part in (runs, shop, refused, annotated, unknown, loop_heads, field_defaults)]:
        part.result()
if "--keep" not in sys.argv and not failures:
    shutil.rmtree(OUT, ignore_errors=True)
print("failed:", len(failures))
sys.exit(1 if failures else 0)
