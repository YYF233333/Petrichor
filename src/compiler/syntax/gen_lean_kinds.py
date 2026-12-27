"""Writes the Lean module SyntaxKinds from cst.h and token.h: the node kinds with
their layouts, the slots of each Slots kind, the attribute bits, the operators,
and the codes of the tokens that say what a literal is. lean/Front/Tree.lean
says in terms of them what each form of the tree is made of.

Every number in the module is read from the headers, so a kind, bit or slot
that only moves is followed without an edit. `SyntaxKinds.table` is all of it
as text; Front/Syntax.lean pins that text, so any change to the headers fails
the Lean build until someone has looked at what the tree needs.

    python src/compiler/syntax/gen_lean_kinds.py [<cst.h> <token.h> <out.lean>]
"""

import pathlib
import re
import sys
import textwrap

REPO = pathlib.Path(__file__).resolve().parents[3]
DEFAULTS = (REPO / "src/compiler/syntax/cst.h", REPO / "src/compiler/syntax/token.h", REPO / "build/gen/lean/SyntaxKinds.lean")

# What a Literal's or a Name's one token can be. `None` is an Identifier.
VALUE_TOKENS = ("Identifier", "Int", "Float", "String", "StringName", "NodePath", "False", "Null", "Super", "True")
# Punctuation that ends in "=" and assigns nothing.
COMPARISONS = ("==", "!=", "<=", ">=")
LEAN_KEYWORDS = {"at", "by", "class", "def", "do", "else", "end", "extends", "for", "from", "fun", "have", "if", "in", "let", "match", "open", "return", "show", "then", "where", "with"}


def fail(message):
    raise SystemExit("gen_lean_kinds.py: " + message)


def lean_name(name):
    """`ClassDecl` and `LUA_STYLE` as `classDecl` and `luaStyle`."""
    if name.isupper():
        first, *rest = name.lower().split("_")
        name = first + "".join(word.capitalize() for word in rest)
    name = name[0].lower() + name[1:]
    return name + "_" if name in LEAN_KEYWORDS else name


def without_comments(text):
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def block_after(text, opening, what):
    """The text between the braces that follow the only match of `opening`."""
    found = list(re.finditer(opening + r"\s*\{", text))
    if len(found) != 1:
        fail(f"{len(found)} definitions of {what}")
    start = at = found[0].end()
    depth = 1
    while depth:
        depth += {"{": 1, "}": -1}.get(text[at], 0)
        at += 1
    return text[start : at - 1]


def enumerators(body, what):
    """The names of an enum whose values are their positions."""
    names = [n.strip() for n in body.split(",") if n.strip()]
    for name in names:
        if not re.fullmatch(r"[A-Za-z]\w*", name):
            fail(f"{what}: cannot read the enumerator {name!r}")
    return names


def macro_rows(text, macro, row):
    """The arguments of each row of an X-macro, whose rows are all there is."""
    found = re.search(rf"#define {macro}\([^)]*\)((?:[^\n]*\\\n)*[^\n]*)", text)
    if not found:
        fail(f"no {macro}")
    body = found.group(1).replace("\\\n", " ")
    rest = re.sub(row, "", body).strip()
    if rest:
        fail(f"{macro}: cannot read {rest[:60]!r}")
    return re.findall(row, body)


def read_kinds(cst):
    return macro_rows(cst, "PETRICHOR_NODE_KINDS", r"\bN\(\s*(\w+)\s*,\s*(Slots|List)\s*\)")


def read_slots(cst):
    body = block_after(cst, r"namespace slot", "namespace slot")
    row = r"namespace (\w+)\s*\{\s*enum\s*:\s*uint8_t\s*\{([^{}]*)\}\s*;\s*\}"
    rest = re.sub(row, "", body).strip()
    if rest:
        fail(f"namespace slot: cannot read {rest[:60]!r}")
    return [(name, enumerators(names, "slot::" + name)) for name, names in re.findall(row, body)]


def read_attributes(cst):
    body = block_after(block_after(cst, r"namespace attr", "namespace attr"), r"enum\s*:\s*uint8_t", "the enum of namespace attr")
    bits = []
    for item in filter(None, (i.strip() for i in body.split(","))):
        found = re.fullmatch(r"(\w+)\s*=\s*1\s*<<\s*([0-7])", item)
        if not found:
            fail(f"namespace attr: cannot read {item!r}")
        bits.append((found.group(1), 1 << int(found.group(2))))
    return bits


def read_enum(cst, name):
    return enumerators(block_after(cst, rf"enum class {name}\s*:\s*uint8_t", name), name)


def read_tokens(token):
    """Each token's code, and the assignment operators among them."""
    rows = macro_rows(token, "PETRICHOR_SYNTAX_TOKENS", r'\b([XKP])\(\s*(\w+)\s*,\s*"([^"]*)"\s*\)')
    codes = {name: code for code, (_, name, _) in enumerate(rows)}
    missing = [name for name in VALUE_TOKENS if name not in codes]
    if missing:
        fail(f"PETRICHOR_SYNTAX_TOKENS has no {', '.join(missing)}")
    assigns = [name for form, name, spelling in rows if form == "P" and spelling.endswith("=") and spelling not in COMPARISONS]
    return codes, assigns


def coded(name, doc, members):
    """An enumeration with the codes of its members and the way back."""
    names = [lean_name(m) for m, _ in members]
    if len(set(names)) != len(names):
        fail(f"{name}: two members have one Lean name")
    return [
        f"/-- {doc} -/",
        f"inductive {name} where",
        *(f"  | {n}" for n in names),
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        f"def {name}.code : {name} → UInt8",
        *(f"  | .{n} => {code}" for n, (_, code) in zip(names, members)),
        "",
        f"def {name}.ofCode? : UInt8 → Option {name}",
        *(f"  | {code} => some .{n}" for n, (_, code) in zip(names, members)),
        "  | _ => none",
        "",
        f"theorem {name}.ofCode?_code (x : {name}) : ofCode? x.code = some x := by",
        "  cases x <;> rfl",
        "",
        f"theorem {name}.code_of_ofCode? {{c : UInt8}} {{x : {name}}} (h : ofCode? c = some x) : x.code = c := by",
        "  unfold ofCode? at h",
        "  split at h <;> first | (cases h; rfl) | cases h",
        "",
    ]


def render(cst, token):
    kinds, slots, attributes = read_kinds(cst), read_slots(cst), read_attributes(cst)
    codes, assigns = read_tokens(token)
    binary, unary = read_enum(cst, "BinaryOp"), read_enum(cst, "UnaryOp")
    if len(kinds) > 255:
        fail("a node kind no longer fits a byte below 255, which ends a list on the wire")

    lines = [
        "/- Generated by src/compiler/syntax/gen_lean_kinds.py from cst.h and token.h. Do not edit. -/",
        "module",
        "",
        "public section",
        "",
        "namespace SyntaxKinds",
        "",
        "inductive Layout where",
        "  | slots",
        "  | list",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        *coded("NodeKind", "`syntax::NodeKind`.", [(name, code) for code, (name, _) in enumerate(kinds)]),
        "@[expose] def NodeKind.layout : NodeKind → Layout",
        *(f"  | .{lean_name(name)} => .{layout.lower()}" for name, layout in kinds),
        "",
        *coded("BinaryOp", "`syntax::BinaryOp`.", [(name, code) for code, name in enumerate(binary)]),
        *coded("UnaryOp", "`syntax::UnaryOp`.", [(name, code) for code, name in enumerate(unary)]),
        *coded("AssignOp", "The tokens that assign, by their `syntax::TokenKind`.", [(name, codes[name]) for name in assigns]),
        *coded("ValueToken", "The tokens that a Literal or a Name can be, by their `syntax::TokenKind`.", [(name, codes[name]) for name in VALUE_TOKENS]),
        "/-- `syntax::attr`: a bit of a node's attributes. Which apply depends on the kind. -/",
        "inductive Attr where",
        *(f"  | {lean_name(name)}" for name, _ in attributes),
        "  deriving DecidableEq, Repr",
        "",
        "def Attr.bit : Attr → UInt8",
        *(f"  | .{lean_name(name)} => {bit}" for name, bit in attributes),
        "",
        "/-- The slots of one namespace of `syntax::slot`, in their order: the place in",
        "`all` is the bit in the slot mask. -/",
        "class Slots (S : Type) where",
        "  all : List S",
        "",
        "namespace Slot",
        "",
    ]
    for name, members in slots:
        lines += [
            f"inductive {name} where",
            *(f"  | {lean_name(m)}" for m in members),
            "  deriving DecidableEq",
            "",
            f"instance : Slots {name} := ⟨[{', '.join('.' + lean_name(m) for m in members)}]⟩",
            "",
        ]
    table = [
        "kinds " + " ".join(f"{name}:{layout}" for name, layout in kinds),
        *(f"slot::{name} " + " ".join(members) for name, members in slots),
        "attr " + " ".join(f"{name}={bit}" for name, bit in attributes),
        "BinaryOp " + " ".join(binary),
        "UnaryOp " + " ".join(unary),
        "assign " + " ".join(f"{name}={codes[name]}" for name in assigns),
        "value " + " ".join(f"{name}={codes[name]}" for name in VALUE_TOKENS),
    ]
    lines += [
        "end Slot",
        "",
        "/-- All of the above as the headers spell it. -/",
        "def table : List String := [",
        ",\n".join(f'  "{line}"' for row in table for line in textwrap.wrap(row, 92, subsequent_indent="  ")) + "]",
        "",
        "end SyntaxKinds",
        "",
    ]
    return "\n".join(lines)


def generate(cst_path, token_path, out_path):
    cst, token = (without_comments(pathlib.Path(p).read_text(encoding="utf-8")) for p in (cst_path, token_path))
    text = render(cst, token)
    out = pathlib.Path(out_path)
    # Lake rebuilds what imports the module when its file is newer.
    if not out.exists() or out.read_text(encoding="utf-8") != text:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    if len(sys.argv) not in (1, 4):
        fail("expected no arguments, or <cst.h> <token.h> <out.lean>")
    generate(*(sys.argv[1:] or DEFAULTS))
