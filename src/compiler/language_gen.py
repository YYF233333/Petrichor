"""Writes what the language itself has, for Lean and for C++, from
tests/core-e/pending/methods.txt: its operators, conversions, methods and functions.

So far that is the list of its words (`words` below). The name table of a project takes
them in first, so a word has the same number everywhere, its place in the list, and nobody
looks one up by its text:

    build/gen/lean/Language/Words.lean   `Front.words`, and `Word.append` for each
    build/gen/compiler/words.gen.h       the same list for C++

Every line of methods.txt is in one of three places:

- the part `builtins` (tests/front/parts.txt) has it, and the script reads it;
- the part has it, and it is in BY_HAND, with the reason why the script cannot read it;
- another part of the checker has it, by the rule that it states.

    python src/compiler/language_gen.py [<words.gen.h> <lean dir>]
"""

import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
import fresh

SCRIPT = "src/compiler/language_gen.py"
METHODS = "tests/core-e/pending/methods.txt"

BASIC = {"int": "int", "float": "float", "bool": "bool", "String": "string", "StringName": "stringName",
         "NodePath": "nodePath", "Vector2": "vector2", "Vector2i": "vector2i", "PackedByteArray": "packedByteArray",
         "PackedInt32Array": "packedInt32Array", "Array": "bareArray", "Dictionary": "bareDict",
         "Callable": "bareCallable", "Signal": "bareSignal"}
HOST = {"Object", "WeakRef", "Node", "Resource", "Error", "ConversionError"}
VARS = ["R", "T", "K", "V", "E", "U", "S", "F", "P", "J", "C", "A", "B", "X"]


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
                recv, name = ("static", tok.split(".")[0]), tok.split(".")[1]
                if tok.count(".") > 1:
                    raise Unread(f"form at `{tok}`")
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
    "op ==(Vector2, Vector2), and the other types of the engine without identity": ENGINE,
    "op ==(T?, None)": KINDS,
    "op ==(Variant, null)": KINDS,
    "op ==(T, T), T with parts or a type parameter": KINDS,
    "op ==(Variant, T), T native": KINDS,
    "op !=(A, B)": OTHER_OP,
    "op <(E, E), E an enum without payloads": KINDS,
    "op <(Vector2, Vector2), and the other types the engine orders": ENGINE,
    "op <(T, T), T with parts or a type parameter": KINDS,
    "op <=(T, T), T with parts or a type parameter": KINDS,
    "op >(A, B), >=(A, B)": OTHER_OP,
    "op in(T, PackedInt32Array)": ENGINE,
    "op in(T, [a, b]), a literal": LITERAL,
    "op in(String, String)": ENGINE,
    "op not in(A, B)": OTHER_OP,
    "Array[T][i]": INDEX,
    "Array[T][i] = v": INDEX,
    "Array[P][i], P a packed array": INDEX,
    "Array[T].get(i)": WORDS,
    "Array[T].set(i, T)": AS,
    "Array[T].is_typed(), is_same_typed(Array), get_typed_builtin(), get_typed_class_name(), get_typed_script()": ENGINE,
    "[a, b]": LITERAL,
    "Dictionary[K, V][k]": INDEX,
    "Dictionary[K, V][k] = v": INDEX,
    "Dictionary[K, V].merged(Dictionary[J, U], bool = false)": WORDS,
    "Dictionary[K, V].recursive_equal(Dictionary, int)": ENGINE,
    "Dictionary[K, V].is_typed(), is_typed_key(), is_typed_value(), is_same_typed(Dictionary), is_same_typed_key(Dictionary), is_same_typed_value(Dictionary)": ENGINE,
    "Dictionary[K, V].get_typed_key_builtin(), get_typed_value_builtin(), get_typed_key_class_name(), get_typed_value_class_name(), get_typed_key_script(), get_typed_value_script()": ENGINE,
    "{a: b}": LITERAL,
    "Dictionary[k]": INDEX,
    "Dictionary[k] = v, set(Variant, Variant)": INDEX,
    "P[i]": INDEX,
    "P[i] = v": INDEX,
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
SPOKEN_OF = ["Object", "RefCounted", "Resource", "Node", "ConversionError", "CancelReason", "new", "_init",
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
    numbers = "\n".join(f"abbrev «{w}» : UInt32 := {i}" for i, w in enumerate(out))
    return f"""/-
Written by {SCRIPT}. Do not edit.
-/

{fresh.lean_check(REPO, SCRIPT, [METHODS], path)}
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


def generate(out_h, lean_dir):
    _, _, wrong = sort(REPO / METHODS)
    if wrong:
        sys.exit("\n".join(wrong))
    out, functions, hidden = words(REPO / METHODS)
    path = pathlib.Path(lean_dir) / "Language/Words.lean"
    fresh.write(path, lean_words(out, functions, hidden, path.resolve()))
    fresh.write(out_h, cxx_words(out))


if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        sys.exit(__doc__)
    generate(*(sys.argv[1:] or [REPO / "build/gen/compiler/words.gen.h", REPO / "build/gen/lean"]))
