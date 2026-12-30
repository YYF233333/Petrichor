"""Writes what the language itself has, for Lean and for C++, from
src/ops/methods.txt: its operators, conversions, methods and functions.

So far that is the list of its words (`words` below). The name table of a project takes
them in first, so a word has the same number everywhere, its place in the list, and nobody
looks one up by its text:

    build/gen/lean/Language/Words.lean   `Front.words`, and `Word.append` for each
    build/gen/compiler/words.gen.h       the same list for C++
    build/gen/lean/Language/HostRows.lean   effects and dimensions from the runtime's built-in rows
    build/gen/lean/builtins.e           the default API's rows for a standalone Lean build

Every line of methods.txt is in one of three places:

- the part `builtins` (tests/front/parts.txt) has it, and the script reads it;
- the part has it, and it is in BY_HAND, with the reason why the script cannot read it;
- another part of the checker has it, by the rule that it states.

    python src/compiler/language_gen.py [<words.gen.h> <lean dir>]
"""

import copy
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
sys.path.insert(0, str(REPO / "src/library"))
import fresh
import builtin_rows
import gen_library

SCRIPT = "src/compiler/language_gen.py"
METHODS = "src/ops/methods.txt"
LIBRARY = "src/ops/library.e"

BASIC = {"int": "int", "float": "float", "bool": "bool", "String": "string", "StringName": "stringName",
         "NodePath": "nodePath", "Vector2": "vector2", "Vector2i": "vector2i", "Vector3": "vector3", "Vector4": "vector4",
         "Color": "color", "Array": "bareArray", "Dictionary": "bareDict", "Callable": "bareCallable",
         "Signal": "bareSignal"}
# The packed arrays, with the type of their items.
PACKED = {"PackedByteArray": "int", "PackedInt32Array": "int", "PackedInt64Array": "int", "PackedFloat32Array": "float",
          "PackedFloat64Array": "float", "PackedStringArray": "String", "PackedVector2Array": "Vector2",
          "PackedVector3Array": "Vector3", "PackedVector4Array": "Vector4", "PackedColorArray": "Color"}
BASIC |= {name: name[0].lower() + name[1:] for name in PACKED}
HOST = {"Object", "WeakRef", "Node", "Resource", "Error", "ConversionError"}
VARS = ["R", "T", "K", "V", "E", "U", "S", "F", "P", "J", "C", "A", "B", "X", "Y"]

class Unread(Exception):
    pass

class Lexer:
    TOKEN = re.compile(r"\s*(->|#\d+|i'|-?\d+(?![\w.])|@?[A-Za-z_][\w.]*|[()\[\]{},?=:]|\"\"|\S)")

    def __init__(self, text):
        self.text, self.at, self.toks = text, 0, []
        pos = 0
        while pos < len(text.rstrip()):
            m = self.TOKEN.match(text, pos)
            self.toks.append(m.group(1))
            pos = m.end()

    def peek(self, n=0):
        return self.toks[self.at + n] if self.at + n < len(self.toks) else None

    def next(self):
        t = self.peek()
        if t is None:
            raise Unread("ends early")
        self.at += 1
        return t

    def eat(self, t):
        if self.peek() == t:
            self.at += 1
            return True
        return False

    def want(self, t):
        if not self.eat(t):
            raise Unread(f"`{t}` expected at `{' '.join(self.toks[self.at:self.at + 4])}`")

    def done(self):
        return self.at >= len(self.toks)

def type_(lx):
    t = lx.next()
    if t == "func":
        lx.want("(")
        ps = items(lx, ")", type_)
        t = ("func", ps, type_(lx) if lx.eat("->") else ("void",))
    elif t == "(" and lx.eat(")"):
        t = ("void",)
    elif t == "Variant":
        t = ("variant",)
    elif lx.peek() == "[":
        lx.want("[")
        args = items(lx, "]", type_)
        if t not in ("Array", "Dictionary", "Result", "Settled", "Task", "Signal", "PackedScene"):
            raise Unread(f"type {t}[...]")
        t = (t, *args)
    elif t in VARS:
        t = ("var", t)
    elif t in BASIC:
        t = ("basic", t)
    elif t in HOST:
        t = ("host", t)
    else:
        raise Unread(f"type `{t}`")
    while lx.eat("?"):
        t = ("Option", t)
    return t

def items(lx, end, one):
    out = []
    while not lx.eat(end):
        out.append(one(lx))
        if not lx.eat(","):
            lx.want(end)
            break
    return out

def param(lx):
    if lx.peek() == "." or lx.peek(1) == "...":
        raise Unread("any number of arguments")
    t = type_(lx)
    default = None
    if lx.eat("="):
        default = lx.next()
        if lx.eat("("):
            lx.want(")")
            default += "()"
    return t, default

def forms_op(lx):
    lx.want("op")
    name = ""
    while lx.peek() != "(":
        name += lx.next()
    lx.want("(")
    ps = items(lx, ")", param)
    if not lx.done():
        raise Unread("a condition in words: " + " ".join(lx.toks[lx.at:]))
    return [("op", None, name, ps)]

def forms(source):
    """The forms of a line: (kind, receiver, name, parameters)."""
    if source.startswith("Dictionary.has("):
        raise Unread("three forms with one result")
    if source == "P(Array)":
        raise Unread("a bare array where the row takes one of items")
    lx, out, recv = Lexer(source), [], None
    if lx.eat("op"):
        name = ""
        while lx.peek() != "(":
            name += lx.next()
        lx.want("(")
        ps = items(lx, ")", param)
        if lx.done():
            return [("op", None, name, ps)]
        rest = " ".join(lx.toks[lx.at:])
        if not lx.eat(",") or not re.match(r"[<>=(]", lx.peek()):
            raise Unread("a condition in words: " + rest)
        lx.toks[lx.at - 1:lx.at] = ["op"]
        lx.at -= 1
        return [("op", None, name, ps)] + forms_op(lx)
    if lx.eat("conv"):
        a = type_(lx)
        lx.want("to")
        b = type_(lx)
        if not lx.done():
            raise Unread("a condition in words: " + " ".join(lx.toks[lx.at:]))
        return [("conv", None, "", [(a, None), (b, None)])]
    while True:
        start = lx.at
        try:
            t = type_(lx)
        except Unread:
            t = None
        if t is not None and lx.peek() == "[":
            raise Unread("indexing")
        if t is not None and (lx.peek() or "").startswith("."):
            recv = t
            tok = lx.next()
            name = tok[1:] or lx.next()
        else:
            lx.at = start
            tok = lx.next()
            if not re.fullmatch(r"[A-Za-z_][\w.]*", tok):
                raise Unread(f"form at `{tok}`")
            if "." in tok:
                owner, name = tok.split(".", 1)
                if "." in name:
                    raise Unread(f"form at `{tok}`")
                recv = ("var", owner) if owner in VARS else ("basic", owner) if owner in BASIC else ("static", owner)
            else:
                name = tok
        lx.want("(")
        ps = items(lx, ")", param)
        out.append(("method" if recv else "function", recv, name, ps))
        if lx.done():
            return out
        lx.want(",")

def code(lx):
    e = code1(lx)
    if lx.peek() == "," and lx.peek(1) == "then":
        lx.next(), lx.next()
        return ("seq", e, code(lx))
    return e

def code1(lx):
    t = lx.next()
    if re.fullmatch(r"#\d+", t):
        return ("arg", int(t[1:]))
    if t == "i'":
        return ("index",)
    if re.fullmatch(r"-?\d+", t) or t in ("true", "false"):
        if not (t == "true" and lx.peek() == "("):
            return ("lit", t)
    if t == "copy":
        return ("copy", code1(lx))
    if t == "raise":
        return ("raise", lx.next())
    if t == "fail":
        lx.want("("), lx.want("ask")
        kind = lx.next()
        lx.want("("), lx.want("site"), lx.want(",")
        text = code1(lx)
        lx.want(")"), lx.want(")")
        return ("raise", kind.split(".")[-1], text)
    if t == "make":
        start = lx.at
        try:
            type_(lx)
        except Unread:
            lx.at = start
        if lx.peek() in ("(", None):
            lx.at = start
        tag = lx.next()
        return ("make", tag, items(lx, ")", code1) if lx.eat("(") else [])
    if t == "case":
        e = code1(lx)
        lx.want("{")
        arms = []
        while not lx.eat("}"):
            tag = lx.next()
            lx.want("(")
            xs = items(lx, ")", lambda l: l.next())
            lx.want("->")
            arms.append((tag, xs, code1(lx)))
            if not lx.eat(","):
                lx.want("}")
                break
        return ("case", e, arms)
    if t in ("ask", "direct"):
        name = lx.next()
        lx.want("(")
        return (t, name, items(lx, ")", code1))
    if re.fullmatch(r"@?[A-Za-z_][\w.]*", t):
        if lx.eat("("):
            args = items(lx, ")", code1)
            return ("load", t[1:], args) if t[0] == "@" else ("value", args) if t == "value" else ("prim", t, args)
        if re.fullmatch(r"[a-z]", t):
            return ("bound", t)
    raise Unread(f"code at `{t}`")

def parse_codes(text, count):
    """The code of each of `count` forms, which stand in one line in the same order."""
    text = text.split(";")[0]  # What follows is a remark on the order of releases.
    deep = re.fullmatch(r"(.*), or (.*) for true", text)
    lx = Lexer(deep.group(1) if deep else text)
    out = [code(lx)]
    while lx.eat(","):
        out.append(code(lx))
    if not lx.done():
        raise Unread("words after the code: " + " ".join(lx.toks[lx.at:])[:50])
    if deep:
        out = [("case", ("arg", 1), [("true", [], parse_codes(deep.group(2), 1)[0]), ("false", [], out[0])])]
    if len(out) != count and len(out) != 1:
        raise Unread(f"{count} forms, {len(out)} codes")
    return out if len(out) == count else out * count

def lines(path):
    for n, line in enumerate(open(path, encoding="utf-8"), 1):
        line = line.strip()
        if line and line[0] != "#" and not line.startswith("fault "):
            spec, source, core, faults = [x.strip() for x in line.replace("op |(", "op \0(").split(" | ")]
            source = source.replace("\0", "|")
            source, result = source.rsplit(" -> ", 1) if " -> " in source else (source, "()")
            yield n, spec, source, result, core, faults

def read(source, result, core):
    fs = forms(source)
    lx = Lexer(result)
    r = type_(lx)
    if not lx.done():
        raise Unread("the result in words")
    return fs, r, parse_codes(core, len(fs))

# The rules whose lines are the part `builtins`; a line's rule is a number of the spec.
MINE = ("3.2.1", "3.5", "4.4", "4.5.1")

ENGINE = "the rule of the engine's API gives it, so it comes from the view"
KINDS = "the types have a condition that types alone do not say"
OTHER_OP = "said by another operator"
INDEX = "an index, which has a lookup of its own"
LITERAL = "a literal, which the goal builds"
MANY = "takes any number of arguments"
BY_KIND = "the code goes by the kind of the operands"
AS = "said by another line"
WORDS = "the code is in words"
SITE = "needs the place in the source"

# By the form as the file has it, so that a changed line is looked at again.
BY_HAND = {
    "op +(int, float), and alike with one int": BY_KIND,
    "op /(Vector2i, int)": BY_KIND,
    "op %(Vector2i, int)": BY_KIND,
    "op /(Vector2i, Vector2i)": BY_KIND,
    "op %(Vector2i, Vector2i)": BY_KIND,
    "op +(Vector2, Vector2), and the other arithmetic of the engine's types": ENGINE,
    "op +(String, String), either a StringName": BY_KIND,
    "op +(PackedByteArray, PackedByteArray)": ENGINE,
    "op %(String, Array[T])": WORDS,
    "op %(String, T)": WORDS,
    "op ==(E, E), E an enum without payloads": KINDS,
    "op ==(E, int)": KINDS,
    "op ==(String, String), either a StringName": BY_KIND,
    "op ==(Object, Object)": KINDS,
    "op ==(func, func)": KINDS,
    "op ==(func, Callable)": KINDS,
    "op ==(signal(...), Signal)": KINDS,
    "op ==(Vector2, Vector2), and the other types of the engine without identity": ENGINE,
    "op ==(T?, None)": KINDS,
    "op ==(Variant, null)": KINDS,
    "op ==(T, T), T with parts or a type parameter": KINDS,
    "op ==(Variant, T), T native": KINDS,
    "op !=(A, B)": OTHER_OP,
    "op <(E, E), E an enum without payloads": KINDS,
    "op <(Vector2, Vector2), and the other types the engine orders": ENGINE,
    "op <(T, T), T a bool, a type with parts or a type parameter": KINDS,
    "op <=(T, T), T a bool, a type with parts or a type parameter": KINDS,
    "op >(A, B), >=(A, B)": OTHER_OP,
    "op in(T, PackedInt32Array)": BY_KIND,
    "op in(T, [a, b]), a literal": LITERAL,
    "op in(String, String)": ENGINE,
    "op not in(A, B)": OTHER_OP,
    "Array[T][i]": INDEX,
    "Array[T][i] = v": INDEX,
    "Array[Variant][i]": INDEX,
    "Array[P][i], P a packed array": INDEX,
    "Array[T].get(i)": WORDS,
    "Array[T].set(i, T)": AS,
    "Array[T].front()": BY_KIND,
    "Array[T].back()": BY_KIND,
    "Array[T].is_typed(), is_same_typed(Array), get_typed_builtin(), get_typed_class_name(), get_typed_script()": ENGINE,
    "[a, b]": LITERAL,
    "Dictionary[K, V][k]": INDEX,
    "Dictionary[K, V][k] = v": INDEX,
    "Dictionary[K, V].set(K, V)": AS,
    "Dictionary[K, V].erase(K)": WORDS,
    "Dictionary[K, V].merged(Dictionary[J, U], bool = false)": WORDS,
    "Dictionary[K, V].recursive_equal(Dictionary, int)": ENGINE,
    "Dictionary[K, V].is_typed(), is_typed_key(), is_typed_value(), is_same_typed(Dictionary), is_same_typed_key(Dictionary), is_same_typed_value(Dictionary)": ENGINE,
    "Dictionary[K, V].get_typed_key_builtin(), get_typed_value_builtin(), get_typed_key_class_name(), get_typed_value_class_name(), get_typed_key_script(), get_typed_value_script()": ENGINE,
    "{a: b}": LITERAL,
    "Dictionary.values()": WORDS,
    "Dictionary.duplicate(bool = false)": WORDS,
    "Dictionary.merged(Dictionary[J, U], bool = false)": WORDS,
    "Dictionary[k]": INDEX,
    "Dictionary[k] = v, set(Variant, Variant)": INDEX,
    "Dictionary.has(Variant), get(Variant), erase(Variant), has_all(Array)": WORDS,
    "P(Array)": WORDS,
    "P[i]": INDEX,
    "P[i] = v": INDEX,
    "P.erase(S)": WORDS,
    "P.get(int)": AS,
    "P.set(int, T)": AS,
    "P.slice(int, int = size())": ENGINE,
    "String[i]": INDEX,
    "PI, TAU, INF, NAN": LITERAL,
    "str(a, b, ...)": MANY,
    "print(a, b, ...)": MANY,
    "print_debug(a, b, ...)": MANY,
    "print_stack()": SITE,
    "get_stack()": SITE,
    "print_rich(a, ...), printerr(a, ...), printraw(a, ...), print_verbose(a, ...), push_error(a, ...), push_warning(a, ...)": ENGINE,
    "printt(a, ...), prints(a, ...)": MANY,
    "is_instance_valid(x)": WORDS,
    "floor(T), ceil(T), round(T), abs(T), sign(T)": BY_KIND,
    "floori(float), ceili(float), roundi(float)": BY_KIND,
    "min(a, b, ...)": MANY,
    "max(a, b, ...)": MANY,
    "clamp(T, T, T)": BY_KIND,
    "wrap(T, T, T)": BY_KIND,
    "lerp(T, T, float)": BY_KIND,
    "snapped(int, int), snappedi(x, step)": WORDS,
    "snapped(Vector2, Vector2), and the other vectors": ENGINE,
    "range(int, int, int) as a value": WORDS,
    "type_convert(Variant, int), var_to_str(Variant), str_to_var(String), var_to_bytes(Variant), bytes_to_var(PackedByteArray), var_to_bytes_with_objects(Variant), bytes_to_var_with_objects(PackedByteArray), hash(Variant), is_same(Variant, Variant)": ENGINE,
    "instance_from_id(int)": ENGINE,
}

def is_mine(spec):
    return any(spec == m or spec.startswith(m + ".") for m in MINE)

def sort(path):
    """The lines read, those by hand, and what is wrong with BY_HAND."""
    ours, by_hand, wrong = [], [], []
    for n, spec, source, result, core, faults in lines(path):
        if not is_mine(spec):
            continue
        try:
            ours.append((n, source, faults, *read(source, result, core)))
            if source in BY_HAND:
                wrong.append(f"{path}:{n}: the script reads `{source}`, so take it out of BY_HAND")
        except Unread as e:
            by_hand.append((n, source))
            if source not in BY_HAND:
                wrong.append(f"{path}:{n}: {e}. Write `{source}` so that the script reads it, or put it into BY_HAND")
    for source in BY_HAND.keys() - {s for _, s in by_hand} - {o[1] for o in ours}:
        wrong.append(f"{path}: no line `{source}`, which is in BY_HAND")
    return ours, by_hand, wrong

# ---- The table -------------------------------------------------------------------------

def library():
    """Of each row of the library: how many types it takes, and which abilities its
    entries ask for, by the types of their operands."""
    out = {}
    for row, letters, _, result in gen_library.signatures(REPO / LIBRARY):
        bounds = [(x.split(":")[0].strip(), c.strip()) for x in row.types if ":" in x for c in x.split(":")[1].split("&")]
        operands = [p.lstrip("&") for p in row.params if p not in ("Ctx", "Site") and not p.startswith("Type[")]
        out[row.name] = (len(letters), bounds, operands, result != ".void")
    return out

def variables(t):
    if t[0] == "var":
        return [t[1]]
    out = []
    for part in t[1:]:
        for u in part if isinstance(part, list) else [part] if isinstance(part, tuple) else []:
            out += variables(u)
    return out

def lean(t):
    """The type as a term of `Ty`."""
    head, *args = t
    if head == "var":
        return args[0]
    if head == "basic":
        return f"(.builtin .{BASIC[args[0]]})"
    if head == "host":
        return f"(.cls (.engine Front.Word.{args[0]}) [])"
    if head in ("variant", "void"):
        return "." + head
    if head == "func":
        return f"(Ty.mkFunc false [{', '.join(map(lean, args[0]))}] [] none {lean(args[1])})"
    name = {"Option": "option", "Array": "array", "Dictionary": "dict", "Result": "result", "Task": "task",
            "Settled": "settled"}[head]
    return f"(.{name} {' '.join(map(lean, args))})"

def match_type(pattern, t, found):
    """The types in `t` for the letters of the library's `pattern`."""
    if pattern[0] == "var":
        found.setdefault(pattern[1], t)
    elif pattern[0] == t[0]:
        for p, u in zip(pattern[1:], t[1:]):
            for a, b in zip(p, u) if isinstance(p, list) else [(p, u)]:
                if isinstance(a, tuple):
                    match_type(a, b, found)

# The arms of a `case` in the order of the type.
TAGS = {"None": ("option", ["None", "Some"]), "Some": ("option", ["None", "Some"]), "Ok": ("result", ["Ok", "Err"]),
        "Err": ("result", ["Ok", "Err"]), "true": ("bool", ["false", "true"]), "false": ("bool", ["false", "true"])}
SIZES = {"Array": "array.size", "Dictionary": "dict.size", "var": "packed.size"}

# The same method of a bare container, whose items are Variants (§3.5.2 point 2), is made of
# the line for `Array[T]` or `Dictionary[K, V]`: it is handed over in a view (§8.2.2).
# These give a bare one again.
STAYS_BARE = {"filter", "slice", "duplicate", "duplicate_deep", "merged"}
# These put an argument into the container. The label that the engine's one may have decides
# what it is stored as, or refuses it with ElementType (§6.1.2).
STORES = {"append", "push_back", "push_front", "insert", "fill"}
# A bare dictionary finds its keys as the engine does, by rows of its own.
BY_KEY = {"get", "set", "has", "erase", "get_or_add", "has_all", "size", "is_empty", "keys", "values",
          "clear", "is_read_only", "make_read_only", "duplicate"}

class Entry:
    bare = False

    def __init__(self, source, kind, recv, name, params, result, code, faults, rows):
        self.source, self.kind, self.recv, self.name, self.params = source, kind, recv, name, params
        self.result, self.code, self.rows = result, code, rows
        self.faults = [] if faults == "-" else faults.split()
        self.types = [t for t, _ in params]
        every = ([recv] if recv else []) + self.types + [result]
        # `P` is a packed array and `T` the type of its items, which its own type settles.
        packed = ["P", "T"] if recv == ("var", "P") else []
        self.vars = list(dict.fromkeys(packed + [v for t in every for v in variables(t)]))
        self.least = sum(1 for _, d in params if d is None)
        self.asks = self.find_asks()

    def operand(self, i):
        return ([self.recv] if self.recv else []) + self.types if i is None else self.operand(None)[i]

    def find_asks(self):
        out = []

        def walk(e):
            if e[0] == "direct" and e[1] in self.rows:
                _, bounds, operands, _ = self.rows[e[1]]
                found = {}
                for p, a in zip(operands, e[2]):
                    if a[0] == "arg":
                        match_type(type_(Lexer(p)), self.operand(a[1]), found)
                for letter, ability in bounds:
                    v = found[letter]
                    if v[0] != "var":
                        raise Unread(f"{ability} is asked of {v}")
                    out.append(f".has {self.vars.index(v[1])} .{ability[0].lower() + ability[1:]}")
            for part in e[1:]:
                for x in part if isinstance(part, list) else [part]:
                    if isinstance(x, tuple) and x and x[0] in ("copy", "case", "ask", "direct", "load", "value", "prim", "seq", "make"):
                        walk(x)
                    elif isinstance(x, tuple) and len(x) == 3 and x[0] in TAGS:
                        walk(x[2])
        walk(self.code)
        if self.kind == "op" and self.name == "in" and self.types[1][0] == "Array":
            out.append(".equals 0 1")
        if not self.recv:
            return out
        if self.recv == ("var", "P"):
            return out + [f".equals {self.vars.index(v)} {self.vars.index('T')}" for t in self.types for v in variables(t) if v not in "PT"]
        # A variable that neither the receiver nor the result nor a function names is that
        # of an argument which only meets the items of the receiver.
        given = variables(self.recv) if self.recv else []
        inside = given + variables(self.result) + [v for t in self.types if t[0] == "func" for v in variables(t)]
        items = given[-1:] * 2 if len(given) < 2 else given
        for t in self.types:
            free = [v for v in variables(t) if v not in inside]
            if t[0] == "var" and free:
                out.append(f".equals {self.vars.index(t[1])} {self.vars.index(given[-1])}")
            elif free:
                pairs = zip(variables(t), items if len(free) == 2 else given[-1:])
                out += [f".into {self.vars.index(a)} {self.vars.index(b)}" for a, b in pairs]
        return list(dict.fromkeys(out))

    def needs_view(self):
        # A row on the whole value can take the bare container itself. In particular,
        # its keys need not be legal keys of a shared Dictionary[Variant, Variant].
        return self.bare and not (self.code[0] == "ask" and self.code[1].startswith("value."))

    # The code with `given` arguments. `depth` counts what the arms around have bound.
    def term(self, e, given, bound):
        first = 1 if self.recv else 0
        t = lambda x, more=(): self.term(x, given, bound + list(more))
        if e[0] == "arg":
            if e[1] < first + given:
                x = f"(.arg {e[1]})"
                if e[1] == 0 and self.needs_view():
                    return f"(.row as{self.recv[0]} (.cons {x} .nil))"
                if self.bare and self.name in STORES and self.operand(e[1]) == self.recv[1]:
                    return self.row("array.admit", [t(("arg", 0)), x])
                return x
            return self.default(self.params[e[1] - first][1])
        if e[0] == "bound":
            return f"(.arg {first + given + len(bound) - 1 - bound[::-1].index(e[1])})"
        if e[0] == "index":
            return self.row("indexFrom", [t(("arg", 1)), self.default("size()")])
        if e[0] == "lit":
            return f"(.bool {e[1]})" if e[1] in ("true", "false") else f"(.int ({e[1]}))"
        if e[0] == "copy":
            return t(e[1])  # A place that keeps a value gets a copy from the writer.
        if e[0] == "seq":
            return f"(.seq {t(e[1])} {t(e[2])})"
        if e[0] == "value":
            f, *args = e[1]
            return f"(.call {t(f)} {self.cons([t(a) for a in args])})"
        if e[0] == "make":
            return f"(.row make{e[1]} {self.cons([t(a) for a in e[2]])})"
        if e[0] in ("ask", "direct", "load", "prim"):
            return self.row(e[1], [t(a) for a in e[2]])
        if e[0] == "case" and e[1][0] == "arg" and e[1][1] >= first + given:
            chosen = self.params[e[1][1] - first][1]  # A default decides it.
            return next(t(body) for tag, _, body in e[2] if tag == chosen)
        if e[0] == "case":
            kind, order = TAGS[e[2][0][0]]
            arms = {tag: (xs, body) for tag, xs, body in e[2]}
            out = ".nil"
            for tag in reversed(order):
                xs, body = arms[tag]
                if body[0] == "raise":
                    fault = body[1] if len(body) == 2 else self.faults[0]
                    text = f"With \"{fault}\" {t(body[2], xs)}" if len(body) == 3 else f" \"{fault}\""
                    out = f"(.raise{text} {out})"
                else:
                    out = f"(.cons {t(body, xs)} {out})"
            return f"(.case {t(e[1])} .{kind} {out})"
        raise Unread(f"no term for {e[0]}")

    def cons(self, items):
        out = ".nil"
        for x in reversed(items):
            out = f"(.cons {x} {out})"
        return out

    def row(self, name, args):
        if name in self.rows:
            types = " _" * self.rows[name][0]
            f = f"(Library.{re.sub(r'[^A-Za-z0-9_]', '_', name)}{types})" if types else f"Library.{re.sub(r'[^A-Za-z0-9_]', '_', name)}"
        elif re.fullmatch(r"[a-z]\w*", name):
            f = f"(core .{name})"
        else:
            raise Unread(f"the library has no {name}")
        return f"(.row {f} {self.cons(args)})"

    def default(self, d):
        if d == "size()":
            return self.row(SIZES[self.recv[0]], [self.term(("arg", 0), 0, [])])
        return f"(.bool {d})" if d in ("true", "false") else f"(.int ({d}))"

    def of_bare(self):
        """The entry for the bare container, if this line gives it."""
        if self.kind != "method" or self.recv[0] not in ("Array", "Dictionary") or \
                self.recv[0] == "Dictionary" and self.name in BY_KEY:
            return None
        out = copy.copy(self)
        out.bare = True
        if self.name in STORES:
            out.faults = [*self.faults, "ElementType"]
        return out

    def owner(self):
        if self.bare:
            return {"Array": "bareArray", "Dictionary": "bareDict"}[self.recv[0]]
        return {"Option": "option", "Result": "result", "Array": "array", "Dictionary": "dict", "var": "packed",
                "basic": "text"}[self.recv[0]]

    def lean_name(self):
        if self.kind == "op":
            kinds = [{"basic": t[-1], "host": t[-1], "var": "T", "variant": "Variant"}.get(t[0], t[0]) for t in self.types]
            return "_".join([OPS[self.name], *kinds])
        return f"{self.owner()}_{self.name}" if self.recv else self.name

    def definition(self, name):
        vs = f"[{', '.join(self.vars)}]"
        items = variables(self.recv) if self.recv else []
        # The items of a bare container are Variants, whatever the engine's label says.
        ats = f"[{', '.join('.variant' if self.bare and v in items else v for v in self.vars)}]"
        bare = f"(.builtin .{BASIC[self.recv[0]]})" if self.bare else ""
        stays = self.bare and self.name in STAYS_BARE
        fun = lambda body, other: f"fun _ => {body}" if not self.vars else f"fun | {vs} => {body} | _ => {other}"
        lines = [f"/-- `{self.source}` -/", f"def {name} : Entry where"]
        if self.vars:
            lines.append(f"  vars := {len(self.vars)}")
        if self.recv:
            known = variables(self.recv)
            if self.bare:
                lines.append(f"  known := fun | {bare[1:-1]} => some [{', '.join('.variant' for _ in items)}] | _ => none")
            elif self.recv[0] == "var":
                lines.append("  known := fun | t@(.builtin b) => b.elem?.map fun u => [t, .builtin u] | _ => none")
            else:
                lines.append(f"  known := fun | {lean(self.recv)[1:-1]} => some [{', '.join(known)}] | _ => none")
            lines.append(f"  receiver := {fun('[' + (bare or lean(self.recv)) + ']', '[]')}")
        lines.append(f"  params := {fun('[' + ', '.join(map(lean, self.types)) + ']', '[]')}")
        lines += [f"  least := {self.least}", f"  result := {fun(bare if stays else lean(self.result), '.void')}"]
        if self.asks:
            lines.append(f"  asks := [{', '.join(self.asks)}]")
        # What a row gives beside, such as the items that `clear` has taken out, goes when
        # the statement ends.
        drops = self.result == ("void",) and self.code[0] in ("ask", "direct") and self.rows[self.code[1]][3]
        lines.append("  form := fun")
        for given in range(self.least, len(self.params) + 1):
            term = self.term(self.code, given, [])
            if stays and self.needs_view():
                term = f"(.row bare{self.recv[0]} (.cons {term} .nil))"
            lines.append(f"    | {ats}, {given} => some {f'(.seq {term} .unit)' if drops else term}")
        lines.append("    | _, _ => none")
        return "\n".join(lines)

OPS = {"+": "add", "-": "subtract", "*": "multiply", "/": "divide", "%": "modulo", "**": "power", "&": "bitAnd", "|": "bitOr",
       "^": "bitXor", "<<": "shiftLeft", ">>": "shiftRight", "==": "equal", "<": "less", "<=": "lessEqual", "in": "in_",
       "and": "and", "or": "or", "not": "not", "~": "bitNot", "unary-": "negate", "unary+": "plus"}

def spell_out(forms_, result):
    """A form that takes a packed array as an argument, once for each kind of them."""
    for (kind, recv, name, params), code_ in forms_:
        if kind == "function" and (name == "P" or any(t == ("var", "P") for t, _ in params)):
            for packed, item in PACKED.items():
                put = {"P": ("basic", packed), "T": ("basic", item)}
                yield (kind, recv, packed if name == "P" else name, [(put[t[1]] if t[0] == "var" else t, d) for t, d in params],
                       put[result[1]] if result[0] == "var" else result, code_)
        else:
            yield kind, recv, name, params, result, code_

def entries(ours):
    """The entries of the lines read, by their names in Lean."""
    rows, out = library(), {}
    for n, source, faults, forms_, result, codes in ours:
        for form in spell_out(zip(forms_, codes), result):
            entry = Entry(source, *form, faults, rows)
            for e in filter(None, [entry, entry.of_bare()]):
                base = e.lean_name()
                lean_name, i = base, 2
                while lean_name in out:
                    lean_name, i = f"{base}_{i}", i + 1
                out[lean_name] = e
    return out

def lean_table(out, path):
    """The module Language.Table: the entries, and by what they are looked up."""
    methods, functions, plain, explicit = {}, {}, {1: [], 2: []}, {}
    for name, e in out.items():
        if e.kind == "op":
            if all(t[0] == "basic" for t in e.types) and not e.vars:
                plain[len(e.types)].append((OPS[e.name], [BASIC[t[1]] for t in e.types], name))
        elif e.recv:
            methods.setdefault(e.owner(), {}).setdefault(e.name, []).append(name)
        elif e.name in PACKED:
            explicit.setdefault(BASIC[e.name], []).append(name)
        else:
            functions.setdefault(e.name, []).append(name)

    def by_word(names):
        rows = ",\n    ".join(f"(Front.Word.«{w}», [{', '.join(es)}])" for w, es in names.items())
        return f"byWord [\n    {rows}]"

    definitions = "\n\n".join(e.definition(name) for name, e in out.items())
    owners = "\n\n".join(f"/-- By the number of the name. -/\ndef {owner}Methods : Array (List Entry) := {by_word(names)}"
                         for owner, names in methods.items())
    unary = "\n".join(f"  | .{op}, .{a} => some {name}" for op, (a,), name in plain[1])
    binary = "\n".join(f"  | .{op}, .{a}, .{b} => some {name}" for op, (a, b), name in plain[2])
    new = "\n".join(f"  | .{p} => [{', '.join(names)}]" for p, names in explicit.items())
    every = ",\n    ".join(f"(\"{name}\", [{', '.join(chr(34) + f + chr(34) for f in e.faults)}], {name})" for name, e in out.items())
    return f"""module

public import Front.Check.Entry
import Language.Words
import Library
public import SyntaxKinds

/-
Written by {SCRIPT}, whose head says what is here. Do not edit.
-/

{fresh.lean_check(REPO, SCRIPT, [METHODS, LIBRARY, "src/library/gen_library.py"], path)}
set_option linter.unusedVariables false

public section

namespace Check.Builtin.Table
open Types SyntaxKinds

{definitions}

/-! ## Lookups -/

def byWord (rows : List (UInt32 × List Entry)) : Array (List Entry) :=
  rows.foldl (fun a (w, es) => a.setIfInBounds w.toNat es) (Array.replicate Front.words.size [])

{owners}

def functions : Array (List Entry) := {by_word(functions)}

/-- The operators whose two types say all. -/
def binary : BinaryOp → Builtin → Builtin → Option Entry
{binary}
  | _, _, _ => none

def unary : UnaryOp → Builtin → Option Entry
{unary}
  | _, _ => none

/-- `PackedByteArray(...)`. -/
def explicit : Builtin → List Entry
{new}
  | _ => []

/-- Each with the program errors that methods.txt gives it. -/
def all : List (String × List String × Entry) := [
    {every}]

end Check.Builtin.Table
"""

# Called by name, these go before every member of a class (§2.3 point 3, §3.5.3), and so do
# the engine's functions, which are not here. The lines of other rules that have one:
FUNCTIONS_ELSEWHERE = ["is_instance_of", "load", "preload"]
# Hidden by any nearer declaration: the constructors of the built-in sums, the constants.
HIDDEN = ["Some", "Ok", "Err", "Finished", "Cancelled", "PI", "TAU", "INF", "NAN"]
# `Front.languageType`.
TYPES = ["void", "Variant", "Array", "Dictionary", "PackedScene", "Result", "Task", "Settled", "Default", "Ord",
         "Native", "ToVariant", "NativeKey", "bool", "int", "float", "String", "StringName", "NodePath", "RID",
         "Vector2", "Vector2i", "Vector3", "Vector3i", "Vector4", "Vector4i", "Rect2", "Rect2i", "Transform2D",
         "Transform3D", "Plane", "Quaternion", "AABB", "Basis", "Projection", "Color", "Callable", "Signal",
         "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array",
         "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedVector4Array", "PackedColorArray"]
# Declarations and members that a rule speaks of.
SPOKEN_OF = ["Error", "Object", "RefCounted", "Resource", "Node", "WeakRef", "Script", "ConversionError", "CancelReason", "new", "_init",
             "_static_init", "readonly"]
# What methods.txt calls a method that a program declares.
ANY = {"f", "m", "try_m"}

def names(source):
    """The functions and the members that a form names, also where its types cannot be read:
    `get` in `P.get(int)`, `max` in `Array[T].min(), max()`."""
    if re.match(r"op |conv |for |await |x ", source):
        return [], []
    flat, depth = "", 0  # Of what stands in brackets, only that a call has them.
    for c in source:
        if c in ")]}":
            depth -= 1
        if depth == 0 and c not in ")]}[{":
            flat += c
        if c in "([{":
            depth += 1
    functions, members, inside = [], [], False
    for form in re.split(r",", flat):
        m = re.fullmatch(r"(?:(\w+\??\??|func\()\.)?([a-z_]\w*)\((?: as a value)?", form.strip())
        if m:
            inside = inside or m.group(1) is not None
            (members if inside else functions).append(m.group(2))
    return functions, members

def words(path):
    """The names that the language gives a meaning, each once: the functions, then those
    that any nearer declaration hides, and then the others. With them go the two counts."""
    functions, members = [], []
    for _, spec, source, _, _, _ in lines(path):
        f, m = names(source)
        if spec.startswith("3.5.3") and BY_HAND.get(source) != ENGINE:
            functions += f
        # In chapter 6 the receiver can be left out: `get_node(path)`.
        if BY_HAND.get(source) != ENGINE:
            members += m + (f if spec[0] == "6" else [])
    functions = list(dict.fromkeys(functions + FUNCTIONS_ELSEWHERE))
    out = [w for w in dict.fromkeys(functions + HIDDEN + TYPES + SPOKEN_OF + members) if w not in ANY]
    return out, len(functions), len(functions) + len(HIDDEN)

def lean_words(out, functions, hidden, path):
    rows, line = [], ""
    for w in out:
        if len(line) + len(w) > 90:
            rows.append(line.rstrip())
            line = ""
        line += f'"{w}", '
    text = "\n    ".join([*rows, line.rstrip(", ")])
    numbers = "\n".join(f"@[match_pattern] abbrev «{w}» : UInt32 := {i}" for i, w in enumerate(out))
    return f"""/-
Written by {SCRIPT}. Do not edit.
-/
module

{fresh.lean_check(REPO, SCRIPT, [METHODS], path)}
public section

namespace Front

/-- The names that the language itself gives a meaning. The name table of a project takes
them in first, so the number of a name is its place here (C++: words.gen.h). -/
def words : Array String :=
  #[{text}]

/-- The numbers below this are the functions of the language, which go before every member
of a class (§2.3 point 3, §3.5.3). -/
def functionWords : UInt32 := {functions}

/-- Those from there up to this are hidden by any nearer declaration: the constructors of
the built-in sums, and the constants. -/
def hiddenWords : UInt32 := {hidden}

/-! `Word.append` is the number of "append". -/

namespace Word

{numbers}

end Word
end Front
"""

def cxx_words(out):
    rows = "\n".join(f'\t"{w}", // {i}' for i, w in enumerate(out))
    return f"""// Written by {SCRIPT}. Do not edit.
#pragma once

#include <string_view>

namespace petrichor {{

// The names that the language itself gives a meaning. A project's name table takes them in
// first and in this order, so that the number of each is its place here, as Lean has it
// (build/gen/lean/Language/Words.lean).
inline constexpr std::string_view LANGUAGE_WORDS[] = {{
{rows}
}};

}} // namespace petrichor
"""

def lean_host_rows(path):
    """Let constant folding and emission use the same facts as the runtime."""
    def names(values):
        return ", ".join(f'"{s}"' for s in sorted(values))

    items = "\n".join(f"  | .{t[0].lower() + t[1:]} => some {n}" for t, n in builtin_rows.ITEMS.items())
    return f"""module

public import Types.Ty

/- Written by {SCRIPT} from src/library/builtin_rows.py. Do not edit. -/

{fresh.lean_check(REPO, SCRIPT, ["src/library/builtin_rows.py"], path)}
public section

namespace Check.Builtin.Host
open Types

def stateful : List String := [{names(builtin_rows.STATEFUL)}]

def forwards : List String := [{names(builtin_rows.FORWARDS)}]

def items : Builtin → Option Nat
{items}
  | _ => none

end Check.Builtin.Host
"""

def generate(out_h, lean_dir):
    ours, _, wrong = sort(REPO / METHODS)
    if wrong:
        sys.exit("\n".join(wrong))
    out, functions, hidden = words(REPO / METHODS)
    path = pathlib.Path(lean_dir) / "Language/Words.lean"
    fresh.write(path, lean_words(out, functions, hidden, path.resolve()))
    fresh.write(out_h, cxx_words(out))
    path = pathlib.Path(lean_dir) / "Language/Table.lean"
    fresh.write(path, lean_table(entries(ours), path.resolve()))
    path = pathlib.Path(lean_dir) / "Language/HostRows.lean"
    fresh.write(path, lean_host_rows(path.resolve()))

if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        sys.exit(__doc__)
    out_h, lean_dir = sys.argv[1:] or [REPO / "build/gen/compiler/words.gen.h", REPO / "build/gen/lean"]
    version = re.search(r'^DEFAULT_API = "([\d.]+)"', (REPO / "SConstruct").read_text(encoding="utf-8"), re.M)[1]
    api = REPO / "thirdparty/godot-cpp/gdextension" / f"extension_api-{version.replace('.', '-')}.json"
    if not api.is_file():
        sys.exit(f"{api} is missing. Run git submodule update --init thirdparty/godot-cpp.")
    generate(out_h, lean_dir)
    builtin_rows.generate(api, None, pathlib.Path(lean_dir) / "builtins.e")
