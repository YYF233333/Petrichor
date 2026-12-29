"""Writes programs in which a constant and a function work out the same expression.

    python tests/cases/pairs.py SEED [--pairs N] [--depth N] [--without N,N,...]

The compiler works out a constant in Lean, and the running program works out the same
operations in C++ (§3.6.3 point 2). No proof covers that both agree. So each pair of a
program is

    const C3: T = expression
    func f3() -> T: return expression

and `pair3()` shows both, bit by bit where floats are in it. The two lines have to be the
same. If the compiler reports the constant as one that always fails, the function has to end
in a `ProgramError`, and in no other case. Nobody works out what is right, so what both get
wrong in the same way is not seen here: the cases of chapters 3 and 4 have the values.

The expressions are made of the operators and functions of §3.5.1 to §3.5.3 that the
language itself has, on values at the limits of their types (§4.4). The same seed gives the
same program, and a pair is found again by its number. `--without` leaves the constants of
these pairs out, which is the second run for those that the compiler has refused.
"""

import argparse
import collections
import random
import re
import sys

Pair = collections.namedtuple("Pair", "type expression")

# Values, as they are written. A negative one is in parentheses, as it can stand before `**` and `.`.
VALUES = {
    "int": """0 1 (-1) 2 3 7 (-7) 10 31 32 63 64 255 256 65536 2147483647 (-2147483648) 2147483648
        4294967296 9007199254740992 9007199254740993 9223372036854775807 (-9223372036854775808)""".split(),
    "float": """0.0 (-0.0) 1.0 (-1.0) 0.5 1.5 2.5 (-2.5) 0.1 0.3 1e-7 16777217.0 9007199254740993.0 1e16 123456789.125
        9223372036854775807.0 (-9223372036854775808.0) 3.4028235e38 1e39 1e308 5e-324 2.2250738585072014e-308
        INF (-INF) NAN PI""".split(),
    "bool": ["true", "false"],
    "String": ['""', '"a"', '"ab"', '"B"', '"12"', '" -3.5x"', '"1e3"', '"é"', '"e\\u0301"', '"漢字"', '"🙂"', '"a\\tb\\n"', '"%d"', '"%s|%s"'],
    "StringName": ['&"a"', '&"漢字"', '&""'],
    "Vector2i": ["Vector2i(0, 0)", "Vector2i(3, -7)", "Vector2i(2147483647, -2147483648)", "Vector2i(4294967297, 5)"],
    "Vector2": ["Vector2(0.1, -0.0)", "Vector2(1, 2)", "Vector2(INF, NAN)", "Vector2(16777217.0, 1e39)", "Vector2(1e-46, 0.5)"],
    "Vector3": ["Vector3(0.1, 0.2, 0.3)", "Vector3(1, -1, 0)", "Vector3(NAN, 1, INF)"],
    "Color": ["Color(0.1, 0.2, 0.3)", "Color(1, 0, 0, 0.5)", "Color(2, -1, 0)"],
    "Mode": ["Mode.ONE", "Mode.TWO", "Mode.LOW"],
    "Shape": ["Shape.Empty", "Shape.Round(size = 0.5)", "Shape.Round(size = NAN)", 'Shape.Named(name = "é", n = 3)'],
    "Hit": ["Hit()", "Hit(damage = 5)", "Hit(damage = -1, weight = NAN)", "Hit(parts = [1, 2])"],
    "Array[int]": ["[]", "[1]", "[1, 2]", "[2, 1, 2]", "[9223372036854775807, -1]"],
    "Array[float]": ["[]", "[0.5]", "[NAN, 1.0]", "[0.1, -0.0]", "[1, 2.5]"],
    "Array[String]": ["[]", '["a", "漢字"]', '["b", "a", ""]'],
    "Array[Array[int]]": ["[]", "[[1], [2, 3]]", "[[], [1, 2]]"],
    "Dictionary[String, int]": ["{}", '{"a": 1, "b": 2}', '{"b": 2, "a": 1}', '{"漢": -1}'],
    "Dictionary[float, int]": ["{0.0: 1, 1.5: 2}", "{NAN: 3}", "{-0.0: 1, 1.5: 2}"],
    "Dictionary[Array[float], int]": ["{}", "{[NAN]: 1, [0.0]: 2, []: 3}", "{[-0.0]: 3, [0.1, -0.0]: 4}"],
    "Dictionary[int?, int]": ["{None: 1, 1: 2}", "{1: 2, None: 1}"],
    "Dictionary[Hit, int]": ["{Hit(weight = NAN): 1, Hit(parts = [1, 2]): 2}", "{Hit(damage = 5): 3, Hit(weight = -0.0): 4}"],
    "Dictionary[Dictionary[float, int], int]": ["{{0.0: 1, 1.5: 2}: 1, {NAN: 3}: 2}", "{{1.5: 2, -0.0: 1}: 3}"],
    "Dictionary[Variant, int]": ['{1: 1, 1.0: 2, "a": 3}', "{[1]: 1, [1.0]: 2, [NAN]: 3}", '{&"a": 1, ["a"]: 2, {"a": 1, "b": 2}: 3}'],
    "int?": ["None", "Some(1)", "Some(-9223372036854775808)"],
    "float?": ["None", "Some(NAN)", "Some(0.1)"],
    "int??": ["None", "Some(None)", "Some(Some(3))"],
    "Result[int, String]": ["Ok(1)", 'Err("é")'],
}
ALL = list(VALUES)
# In the middle of an expression `[]`, `None` and `Ok(1)` do not tell their type (§3.2.1), so
# all values of these types are constants of their own.
OWN = [type_ for type_ in ALL if type_.startswith(("Array[", "Dictionary[", "Result[")) or type_.endswith("?")]
NUMBERS = ["int", "float"]
VECTORS = ["Vector2", "Vector3"]
ORDERED = ["String", "StringName", "Mode", "Shape", "Hit", "Vector2", "Vector2i", "Array[int]", "Array[float]",
           "Array[Array[int]]", "int?", "float?", "int??", "Result[int, String]"]
ITEMS = {"Array[int]": "int", "Array[float]": "float", "Array[String]": "String", "Array[Array[int]]": "Array[int]"}

# What gives a type: an expression with a hole `{T}` for each operand. An operand is in parentheses.
ROWS = collections.defaultdict(list)


def row(type_, *expressions):
    ROWS[type_] += expressions


for op in "+ - * / % ** & | ^ << >>".split():
    row("int", f"{{int}} {op} {{int}}")
for op in "+ - * / **".split():
    row("float", *(f"{{{a}}} {op} {{{b}}}" for a, b in (("float", "float"), ("float", "int"), ("int", "float"))))
row("int", "-{int}", "+{int}", "~{int}", "int({float})", "int({bool})", "int({String})", "{Mode} + {int}", "{Mode} | {Mode}",
    "abs({int})", "sign({int})", "floor({int})", "min({int}, {int})", "max({int}, {int}, {int})", "clamp({int}, {int}, {int})",
    "wrap({int}, {int}, {int})", "posmod({int}, {int})", "snapped({int}, {int})", "snappedi({float}, {int})", "floori({float})",
    "ceili({float})", "roundi({float})", "ord({String})", "len({String})", "{Vector2i}.x", "{Vector2i}.y", "{Hit}.damage",
    "{int} if {bool} else {int}", "{int?}.unwrap()", "{int?}.unwrap_or({int})", "{Result[int, String]}.unwrap()",
    "{Result[int, String]}.unwrap_or({int})", "{Dictionary[String, int]}[{String}]", "{Dictionary[String, int]}.get({String}, {int})")
row("float", "-{float}", "float({int})", "float({String})", "{float} if {bool} else {float}", "abs({float})", "sign({float})",
    "floor({float})", "ceil({float})", "round({float})", "min({float}, {float})", "max({float}, {int}, {float})",
    "clamp({float}, {float}, {float})", "wrap({float}, {float}, {float})", "lerp({float}, {float}, {float})",
    "lerp({int}, {int}, {float})", "snapped({float}, {float})", "{Vector2}.x", "{Vector2}.y", "{Vector3}.z", "{Color}.r",
    "{Color}.a", "{Hit}.weight", "{float?}.unwrap_or({float})")
row("bool", "not {bool}", "{bool} and {bool}", "{bool} or {bool}", "bool({int})", "{String} in {String}",
    "{String} in {Dictionary[String, int]}", "{float} in {Dictionary[float, int]}", "{int} in [{int}, {float}]", "{int?} == None")
for op in "== != < <= > >=".split():
    row("bool", *(f"{{{a}}} {op} {{{b}}}" for a in NUMBERS for b in NUMBERS), f"{{Mode}} {op} {{int}}", f"{{String}} {op} {{StringName}}")
for t in ALL:
    row("bool", f"{{{t}}} == {{{t}}}", f"{{{t}}} != {{{t}}}")
    row("String", f"str({{{t}}})", f'"%s" % [{{{t}}}]')
    row(t, f"{{{t}}} if {{bool}} else {{{t}}}")
for t in ORDERED:
    row("bool", f"{{{t}}} < {{{t}}}", f"{{{t}}} >= {{{t}}}")
row("String", "{String} + {String}", "{StringName} + {String}", "char({int})", "str({int}, {float}, {String})", '"%d" % {int}',
    '"%05d|%x" % [{int}, {int}]', '"%.3f" % {float}', '"%10.2f|%-6s|" % [{float}, {String}]', '"%s" % []', "{String} % {int}",
    "{Result[int, String]}.err().unwrap_or({String})")
row("Vector2i", "{Vector2i} + {Vector2i}", "{Vector2i} * {int}", "{Vector2i} / {int}", "{Vector2i} % {int}", "{Vector2i} / {Vector2i}",
    "-{Vector2i}", "Vector2i({int}, {int})", "Vector2i({Vector2})", "abs({Vector2i})")
for t in VECTORS:
    row(t, f"{{{t}}} + {{{t}}}", f"{{{t}}} * {{{t}}}", f"{{{t}}} / {{{t}}}", f"{{{t}}} * {{float}}", f"{{float}} * {{{t}}}",
        f"{{{t}}} / {{float}}", f"-{{{t}}}", f"abs({{{t}}})", f"floor({{{t}}})")
row("Vector2", "Vector2({float}, {float})", "Vector2({Vector2i})")
row("Vector3", "Vector3({float}, {float}, {float})")
row("Color", "Color({float}, {float}, {float}, {float})", "{Color} * {float}", "{Color} + {Color}")
row("Mode", "Mode({int})")
row("Hit", "Hit(damage = {int}, weight = {float})", "Hit(parts = {Array[int]})")
row("Shape", "Shape.Round(size = {float})", "Shape.Named(name = {String}, n = {int})")
for t, item in ITEMS.items():
    row(t, f"{{{t}}} + {{{t}}}", f"[{{{item}}}, {{{item}}}]", f"{{{t}}}.slice({{index}}, {{index}})")
    row(item, f"{{{t}}}[{{index}}]", f"{{{t}}}.front()", f"{{{t}}}.back()")
    row("int", f"len({{{t}}})", f"{{{t}}}.find({{{item}}})", f"{{{t}}}.count({{{item}}})")
    row("bool", f"{{{item}}} in {{{t}}}", f"{{{t}}}.has({{{item}}})", f"{{{t}}}.is_empty()")
for t in ("Array[int]", "Array[float]", "Array[String]"):
    row(ITEMS[t], f"{{{t}}}.min()", f"{{{t}}}.max()")
row("Array[int]", "range({index}, {index})", "range({index}, {index}, {step})", "{Dictionary[String, int]}.values()", "{Hit}.parts")
row("Array[String]", "{Dictionary[String, int]}.keys()")
row("Dictionary[String, int]", "{{\"1\" + {String}: {int}, \"2\" + {String}: {int}}}")
# The keys that the engine compares in another way, or has no form for.
KEYED = {"Dictionary[Array[float], int]": ["[{float}]", "{Array[float]}"], "Dictionary[int?, int]": ["{int?}", "{int}"],
         "Dictionary[Hit, int]": ["{Hit}"], "Dictionary[Dictionary[float, int], int]": ["{Dictionary[float, int]}"],
         "Dictionary[Variant, int]": ["{int}", "{float}", "{String}", "{StringName}", "[{int}]", "[{float}]", "[{StringName}]", "{Array[int]}"]}
for t, keys in KEYED.items():
    row(t, f"{{{t}}}.merged({{{t}}}, {{bool}})")
    row("int", f"len({{{t}}})", *(f"{{{t}}}[{key}]" for key in keys), *(f"{{{t}}}.get({key}, {{int}})" for key in keys))
    row("bool", *(f"{key} in {{{t}}}" for key in keys))
row("Dictionary[Array[float], int]", "{{[{float}]: {int}, [{float}, 1.0]: {int}}}")
row("Array[float]", "{Dictionary[Array[float], int]}.keys().front()")
row("int??", "{Dictionary[int?, int]}.find_key({int})")
row("int?", "{Array[int]}.get({index})", "{Dictionary[String, int]}.get({String})", "Some({int})", "{int?}.or({int?})",
    "{int??}.flatten()", "{Result[int, String]}.ok()")
row("float?", "Some({float})", "{Array[float]}.get({index})")
row("int??", "Some({int?})")
row("Result[int, String]", "{int?}.ok_or({String})")
# A step of 0 is an error of the compiler in a function too (§3.5.3).
SMALL = {"index": ["0", "1", "2", "-1", "-3", "5"], "step": ["1", "2", "-1", "3"]}

# What shows a value: a string that differs if a bit of the value does. Every NaN is the same.
SHOW = {
    "int": "return str(x)",
    "bool": "return str(x)",
    "float": 'return "nan" if is_nan(x) else PackedFloat64Array([x]).to_byte_array().hex_encode()',
    "String": "return x.to_utf8_buffer().hex_encode()",
    "StringName": "return show_String(x)",
    "Vector2i": 'return str(x.x) + "," + str(x.y)',
    "Vector2": 'return show_float(x.x) + "," + show_float(x.y)',
    "Vector3": 'return show_float(x.x) + "," + show_float(x.y) + "," + show_float(x.z)',
    "Color": 'return show_float(x.r) + "," + show_float(x.g) + "," + show_float(x.b) + "," + show_float(x.a)',
    "Mode": "return str(int(x))",
    "Shape": """match x:
		Shape.Round(var size): return "Round " + show_float(size)
		Shape.Named(var name, var n): return "Named " + show_String(name) + " " + str(n)
		Shape.Empty: return "Empty\"""",
    "Hit": 'return show_int(x.damage) + " " + show_float(x.weight) + " " + show_Array_int(x.parts)',
    # `str` keeps 1 from 1.0 and a name from a text, and shows no float that needs all its bits.
    "Dictionary[Variant, int]": "return str(x)",
    "Result[int, String]": """match x:
		Ok(var n): return "Ok " + show_int(n)
		Err(var s): return "Err " + show_String(s)""",
}
HEAD = """\
# Made by `python tests/cases/pairs.py {call}`. Of each pair both lines have to be the same (§3.6.3 point 2).

enum Mode {{ ONE = 1, TWO = 2, LOW = -5 }}

enum Shape {{ Round(size: float), Named(name: String, n: int), Empty }}

struct Hit:
	var damage: int = 0
	var weight: float = 0.5
	var parts: Array[int] = []

"""


def named(type_):
    return re.sub(r"\W+", "_", type_.replace("??", "_opt2").replace("?", "_opt")).strip("_")


def shown(type_):
    """The function that shows a value of the type."""
    if type_ in SHOW:
        body = SHOW[type_]
    elif type_.endswith("?"):
        body = f'if x == None: return "None"\n\treturn "Some(" + show_{named(type_[:-1])}(x) + ")"'
    elif type_.startswith("Array["):
        body = f'var all := "["\n\tfor item in x: all += show_{named(type_[6:-1])}(item) + ";"\n\treturn all + "]"'
    else:
        key, value = type_[11:-1].rsplit(", ", 1)
        body = f'var all := "{{"\n\tfor key in x: all += show_{named(key)}(key) + ":" + show_{named(value)}(x[key]) + ";"\n\treturn all + "}}"'
    return f"func show_{named(type_)}(x: {type_}) -> String:\n\t{body}\n"


def expression(random_, type_, depth):
    if type_ in SMALL:
        return random_.choice(SMALL[type_])
    if depth == 0 or random_.random() < 0.15:
        n = random_.randrange(len(VALUES[type_]))
        return f"{named(type_).upper()}_{n}" if type_ in OWN else VALUES[type_][n]
    whole = random_.choice(ROWS[type_])

    def operand(hole):
        inner = expression(random_, hole[1], depth - 1)
        # Alone in brackets or between commas it needs no parentheses.
        alone = re.search(r"[(\[,] ?$", whole[: hole.start()]) and re.match(r" ?[)\],]", whole[hole.end() :])
        return inner if alone or re.fullmatch(r"[\w.]+|\(.*\)|\"[^\"]*\"|&\"[^\"]*\"", inner) and inner.count("(") < 2 else f"({inner})"

    return re.sub(r"\{([A-Z][\w\[\], ?]*|int\??\??|float\??|bool|index|step)\}", operand, whole).replace("{{", "{").replace("}}", "}")


def make(seed, pairs=60, depth=3):
    """The pairs of a seed. Each has a seed of its own, so that it is the same in a shorter program."""
    found = []
    for n in range(pairs):
        own = random.Random(f"{seed}/{n}")
        type_ = ALL[n % len(ALL)]
        found.append(Pair(type_, expression(own, type_, 1 + own.randrange(depth))))
    return found


def program(call, pairs, without=()):
    lines = [HEAD.format(call=call)]
    lines.append("\n".join(f"const {named(type_).upper()}_{n}: {type_} = {value}" for type_ in OWN for n, value in enumerate(VALUES[type_])) + "\n")
    lines += [shown(type_) for type_ in ALL]
    for n, pair in enumerate(pairs):
        show = f"show_{named(pair.type)}"
        const = n not in without
        lines.append((f"const C{n}: {pair.type} = {pair.expression}\n" if const else "") + f"func f{n}() -> {pair.type}: return {pair.expression}\n"
                     f"@reflect func pair{n}() -> void:\n" + (f"\tprint({show}(C{n}))\n" if const else "") + f"\tprint({show}(f{n}()))\n")
    return "\n".join(lines)


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("seed", type=int)
    options.add_argument("--pairs", type=int, default=60)
    options.add_argument("--depth", type=int, default=3)
    options.add_argument("--without", type=lambda text: {int(n) for n in text.split(",")}, default=set())
    given = options.parse_args()
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    print(program(" ".join(sys.argv[1:]), make(given.seed, given.pairs, given.depth), given.without), end="")


if __name__ == "__main__":
    main()
