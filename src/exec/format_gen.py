"""Generates the artifact form of Core-K programs on both sides: the Lean
encoder and decoder, a Lean program that writes artifacts, and the C++
decoder that the executor loads them with.

The format is the types of lean/CoreK/Syntax.lean and its imports that a Program is made of,
field by field, under the encoding below. This script reads those types from
those files, so a change there changes the format with it: the format
id changes, the C++ structs gain or lose the field, and the generated Lean,
which builds and takes apart every value by its constructor and all of its
fields, stops compiling until the two agree again.

Every item is a 32-bit little-endian word or a run of them:

    String      a word: the index of the string in the string table
    UInt32      a word
    Nat         a word; the encoder refuses 2^32 and more
    Int64       two words, low then high, two's complement
    UInt64      two words, low then high
    Bool        a word, 0 or 1
    Option T    a word, 0 or 1, then T when 1
    Array T     a word, the count, then the items (List T the same)
    A × B       A, then B
    structure   its fields in order
    inductive   a word, the position of the constructor, then its fields

An artifact is a header of HEADER_WORDS words, then the body: the string
table (a count, then each string as its byte length and its UTF-8 bytes,
zero-padded to a word) and the Program. The header holds the magic, the
format id, the body's length in words and its FNV-1a hash, and the admission
record: the fingerprint of what vouches for the program and the hash that it
vouches for, both 0 when nothing does. That is the checker (the text of
Check.lean and of the CoreK modules it imports) for a program that may run by
itself, and the rule for parts (that of Parts.lean) for one that is the part
of a program that the checker admitted. Every item takes at least one
word, so a count above the words left is a corrupt artifact, found before
anything is allocated.

    python src/exec/format_gen.py [<Syntax.lean> <Check.lean> <out.h> <out.cpp> <lean dir>]
"""

import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "src"))
import fresh

DEFAULTS = [os.path.join(REPO, p) for p in (
    "lean/CoreK/Syntax.lean", "lean/CoreK/Check.lean", "build/gen/exec/kformat.gen.h",
    "build/gen/exec/kformat.gen.cpp", "build/gen/lean")]
ENCODING = "corek-artifact 1"
MAGIC = 0x4B544550  # "PETK"
HEADER_WORDS = 10
PRIMITIVES = ("String", "UInt32", "Nat", "Int64", "UInt64", "Bool")
CXX_KEYWORDS = {"new", "delete", "case", "default", "class", "int", "bool", "float", "this", "register", "operator", "template", "union", "struct", "public", "private", "switch", "do", "for", "while", "if", "else", "return", "goto", "auto", "char", "const", "void"}


def fnv64(data):
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def _strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _type(text, where):
    """Parses a type: a name, Option/Array/List applied to one, or A × B."""
    tokens = re.findall(r"[\w.]+|[()×]", text)
    pos = 0

    def prod():
        nonlocal pos
        left = app()
        if pos < len(tokens) and tokens[pos] == "×":
            pos += 1
            return ("Prod", left, prod())
        return left

    def app():
        nonlocal pos
        assert pos < len(tokens), f"{where}: type ends early: {text}"
        head = tokens[pos]
        pos += 1
        if head in ("Option", "Array", "List"):
            return (head, atom())
        if head == "(":
            pos -= 1
            return atom()
        return head

    def atom():
        nonlocal pos
        head = tokens[pos]
        if head == "(":
            pos += 1
            t = prod()
            assert tokens[pos] == ")", f"{where}: expected ) in {text}"
            pos += 1
            return t
        pos += 1
        return head

    t = prod()
    assert pos == len(tokens), f"{where}: unexpected {tokens[pos:]} in {text}"
    return t


def _fields(text, where):
    """The fields of a constructor: groups `(a b : T)`, in order."""
    fields, i = [], 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        assert text[i] == "(", f"{where}: expected a field (x : T): {text[i:]}"
        depth, j = 0, i
        while True:
            depth += {"(": 1, ")": -1}.get(text[j], 0)
            if depth == 0:
                break
            j += 1
        names, _, ty = text[i + 1 : j].partition(":")
        for name in names.split():
            fields.append((name, _type(ty, where)))
        i = j + 1
    return fields


def read_types(path):
    """The abbreviations, structures and inductives of a Lean file and of
    those it imports, as lean_files finds them:
    {name: ("alias", type) | ("structure", [(field, type)]) |
    ("inductive", [(ctor, [(field, type)])])}."""
    types = {}
    for file in lean_files(path, [os.path.dirname(os.path.dirname(os.path.abspath(path)))]):
        types.update(_file_types(file))
    return types


def _file_types(path):
    with open(path, encoding="utf-8") as file:
        lines = _strip_comments(file.read().replace("\r\n", "\n")).split("\n")
    types, i = {}, 0
    while i < len(lines):
        line = lines[i]
        where = f"{path}:{i + 1}"
        i += 1
        m = re.match(r"abbrev (\w+) := (.+)$", line)
        if m:
            types[m.group(1)] = ("alias", _type(m.group(2), where))
            continue
        m = re.match(r"(structure|inductive) (\w+) where\s*$", line)
        if not m:
            continue
        kind, name = m.groups()
        body = []
        while i < len(lines) and (not lines[i].strip() or lines[i].startswith((" ", "\t"))):
            if lines[i].strip() and not lines[i].strip().startswith("deriving"):
                body.append((f"{path}:{i + 1}", lines[i].strip()))
            i += 1
        if kind == "structure":
            fields = []
            for at, text in body:
                field, _, rest = text.partition(" : ")
                assert re.fullmatch(r"\w+", field), f"{at}: expected 'name : Type': {text}"
                fields.append((field, _type(rest.split(" := ")[0], at)))
            types[name] = ("structure", fields)
        else:
            # A constructor's fields may go on over the next lines.
            lines_of = []
            for at, text in body:
                if text.startswith("|"):
                    lines_of.append((at, text))
                else:
                    assert lines_of, f"{at}: expected a constructor: {text}"
                    lines_of[-1] = (lines_of[-1][0], lines_of[-1][1] + " " + text)
            ctors = []
            for at, text in lines_of:
                for part in text.split("|")[1:]:
                    ctor, _, rest = part.strip().partition(" ")
                    ctors.append((ctor, _fields(rest, at)))
            types[name] = ("inductive", ctors)
    return types


class Format:
    def __init__(self, types):
        self.types = types
        self.order = []  # Named types reachable from Program, each after the types it holds.
        self._visit("Program", [])

    def resolve(self, t):
        while isinstance(t, str) and t in self.types and self.types[t][0] == "alias":
            t = self.types[t][1]
        return t

    def _visit(self, t, path):
        t = self.resolve(t)
        if isinstance(t, tuple):
            for sub in t[1:]:
                self._visit(sub, path)
            return
        if t in PRIMITIVES or t in self.order:
            return
        assert t in self.types, f"Syntax.lean has no type {t} (reached by {' > '.join(path)}); format_gen.py knows {', '.join(PRIMITIVES)}"
        assert t not in path, f"{t} holds itself ({' > '.join(path + [t])}); the format has no recursive types"
        kind, body = self.types[t]
        fields = body if kind == "structure" else [f for _, fs in body for f in fs]
        for _, ft in fields:
            self._visit(ft, path + [t])
        self.order.append(t)

    def describe(self, t):
        t = self.resolve(t)
        if isinstance(t, tuple):
            if t[0] == "Prod":
                return f"({self.describe(t[1])} × {self.describe(t[2])})"
            return f"{t[0]} {self.describe(t[1])}"
        return t

    def text(self):
        """The format, in one canonical text: its id is this text's hash."""
        out = [ENCODING]
        for name in self.order:
            kind, body = self.types[name]
            if kind == "structure":
                out.append(f"structure {name} " + " ".join(f"({f} : {self.describe(t)})" for f, t in body))
            else:
                out.append(f"inductive {name} " + " ".join(f"| {c}" + "".join(f" ({f} : {self.describe(t)})" for f, t in fs) for c, fs in body))
        return "\n".join(out) + "\n"


def _snake(name):
    return re.sub(r"(?<=[a-z0-9])([A-Z])", r"_\1", name).lower()


def _upper(name):
    return _snake(name).upper()


def _pascal(name):
    return name[0].upper() + name[1:]


def _member(name):
    name = _snake(name)
    return name + "_" if name in CXX_KEYWORDS else name


# C++ ------------------------------------------------------------------------


def _cxx_type(fmt, t):
    if isinstance(t, str) and t in fmt.types and fmt.types[t][0] == "alias" and fmt.resolve(t) in PRIMITIVES:
        return "k::" + t
    t = fmt.resolve(t)
    if isinstance(t, tuple):
        if t[0] == "Prod":
            return f"std::pair<{_cxx_type(fmt, t[1])}, {_cxx_type(fmt, t[2])}>"
        if t[0] == "Option":
            return f"std::optional<{_cxx_type(fmt, t[1])}>"
        return f"std::vector<{_cxx_type(fmt, t[1])}>"
    # Qualified: a constructor's struct may have the name of another type.
    return {"String": "k::Str", "UInt32": "uint32_t", "Nat": "uint32_t", "Int64": "int64_t", "UInt64": "uint64_t", "Bool": "bool"}.get(t, "k::" + t)


def _cxx_read(fmt, t, target, indent):
    """Statements that read a value of type t into `target`, or return false."""
    t = fmt.resolve(t)
    pad = "\t" * indent
    if isinstance(t, tuple):
        if t[0] == "Prod":
            return _cxx_read(fmt, t[1], f"{target}.first", indent) + _cxx_read(fmt, t[2], f"{target}.second", indent)
        if t[0] == "Option":
            return (
                f"{pad}{{\n{pad}\tbool present;\n{pad}\tif (!r.flag(present)) {{\n{pad}\t\treturn false;\n{pad}\t}}\n"
                f"{pad}\tif (present) {{\n{pad}\t\t{target}.emplace();\n"
                + _cxx_read(fmt, t[1], f"(*{target})", indent + 2)
                + f"{pad}\t}}\n{pad}}}\n"
            )
        item = f"{target}[i{indent}]"
        return (
            f"{pad}{{\n{pad}\tuint32_t count;\n{pad}\tif (!r.count(count)) {{\n{pad}\t\treturn false;\n{pad}\t}}\n"
            f"{pad}\t{target}.resize(count);\n{pad}\tfor (uint32_t i{indent} = 0; i{indent} < count; i{indent}++) {{\n"
            + _cxx_read(fmt, t[1], item, indent + 2)
            + f"{pad}\t}}\n{pad}}}\n"
        )
    call = {"String": "str", "UInt32": "word", "Nat": "word", "Int64": "i64", "UInt64": "u64", "Bool": "flag"}.get(t)
    if call:
        return f"{pad}if (!r.{call}({target})) {{\n{pad}\treturn false;\n{pad}}}\n"
    return f"{pad}if (!read(r, {target})) {{\n{pad}\treturn false;\n{pad}}}\n"


def _with_locs(fmt):
    """The types with a Loc somewhere in them."""
    found = {"Loc"}

    def has(t):
        t = fmt.resolve(t)
        return any(map(has, t[1:])) if isinstance(t, tuple) else t in found

    while True:
        more = {name for name in fmt.order if any(has(t) for t in _parts(fmt.types[name]))} - found
        if not more:
            return has
        found |= more


def _parts(definition):
    kind, body = definition
    return [t for _, t in body] if kind == "structure" else [t for _, fs in body for _, t in fs]


def _cxx_locs(fmt, has, t, value, indent):
    """Statements that put the places in `value`, of type t, into r_locs."""
    t = fmt.resolve(t)
    pad = "\t" * indent
    if not has(t):
        return ""
    if t == "Loc":
        return f"{pad}r_locs.push_back(&{value});\n"
    if not isinstance(t, tuple):
        return f"{pad}add_locs({value}, r_locs);\n"
    if t[0] == "Prod":
        return _cxx_locs(fmt, has, t[1], f"{value}.first", indent) + _cxx_locs(fmt, has, t[2], f"{value}.second", indent)
    if t[0] == "Option":
        return f"{pad}if ({value}) {{\n" + _cxx_locs(fmt, has, t[1], f"(*{value})", indent + 1) + f"{pad}}}\n"
    return f"{pad}for (const auto &i{indent} : {value}) {{\n" + _cxx_locs(fmt, has, t[1], f"i{indent}", indent + 1) + f"{pad}}}\n"


def cxx_header(fmt, format_id, checker_id, parts_id):
    out = [
        "// Generated by src/exec/format_gen.py from lean/CoreK/Syntax.lean. Do not edit.\n",
        "#pragma once\n\n#include <cstddef>\n#include <cstdint>\n#include <optional>\n#include <string>\n#include <utility>\n#include <variant>\n#include <vector>\n\n",
        "// A Core-K program as lean/CoreK/Syntax.lean has it, and its artifact's\n// header (format_gen.py tells the encoding).\n",
        "namespace petrichor::exec::k {\n\n",
        f"constexpr uint32_t MAGIC = 0x{MAGIC:08X};\n",
        f"constexpr uint32_t HEADER_WORDS = {HEADER_WORDS};\n",
        f"// The hash of the format's canonical text.\nconstexpr uint64_t FORMAT_ID = 0x{format_id:016X}ull;\n",
        f"// The fingerprint of lean/CoreK/Check.lean and the CoreK modules it imports:\n// the checker whose admission this build accepts.\nconstexpr uint64_t CHECKER_ID = 0x{checker_id:016X}ull;\n",
        f"// That of lean/CoreK/Parts.lean and what it imports: the rule by which a part of an\n// admitted program stands for it, together with the other parts.\nconstexpr uint64_t PARTS_ID = 0x{parts_id:016X}ull;\n\n",
        "// The index of a string in Artifact::strings.\nusing Str = uint32_t;\n",
    ]
    for name, (kind, body) in fmt.types.items():
        if kind == "alias" and not isinstance(body, tuple) and body in PRIMITIVES and name in _used_aliases(fmt):
            out.append(f"using {name} = {_cxx_type(fmt, body)};\n")
    out.append("\n")
    for name in fmt.order:
        kind, body = fmt.types[name]
        if kind == "structure":
            out.append(f"struct {name} {{\n")
            out += [f"\t{_cxx_type(fmt, t)} {_member(f)};\n" for f, t in body]
            out.append("};\n\n")
            continue
        if all(not fs for _, fs in body):
            out.append(f"enum class {name} : uint32_t {{\n" + "".join(f"\t{_upper(c)},\n" for c, _ in body) + "};\n\n")
            continue
        out.append(f"struct {name} {{\n\tenum Kind : uint32_t {{\n")
        out += [f"\t\t{_upper(c)},\n" for c, _ in body]
        out.append("\t};\n")
        for c, fs in body:
            out.append(f"\tstruct {_pascal(c)} {{\n" + "".join(f"\t\t{_cxx_type(fmt, t)} {_member(f)};\n" for f, t in fs) + "\t};\n")
        out.append(f"\tstd::variant<{', '.join(_pascal(c) for c, _ in body)}> v;\n\n")
        out.append("\tKind kind() const { return Kind(v.index()); }\n")
        out.append("\ttemplate <typename T>\n\tconst T &as() const { return std::get<T>(v); }\n")
        out.append("\ttemplate <typename T>\n\tconst T *if_is() const { return std::get_if<T>(&v); }\n")
        out.append("};\n\n")
    out.append(
        "struct Header {\n"
        "\tuint64_t format_id;\n\tuint32_t body_words;\n\tuint64_t body_hash;\n"
        "\t// CHECKER_ID or PARTS_ID, and the hash of the body that it vouches for; both 0\n\t// when nothing does.\n"
        "\tuint64_t checker_id;\n\tuint64_t admitted_hash;\n};\n\n"
        "struct Artifact {\n\tHeader header;\n\tstd::vector<std::string> strings;\n\tProgram program;\n\n"
        "\tconst std::string &str(Str p_index) const { return strings[p_index]; }\n};\n\n"
        "// Reads an artifact. Each count, index into the string table and\n// constructor is checked against the bytes, so that any input gives either\n"
        "// an artifact or `r_error`, in time linear in its size. Indices between\n// the program's own tables are left to the loader.\n"
        "bool decode(const uint8_t *p_data, size_t p_size, Artifact &r_artifact, std::string &r_error);\n\n"
        "// Every place in the source that the program names, in the order of the artifact.\n"
        "std::vector<const Loc *> locs_of(const Program &p_program);\n\n"
        "uint64_t fnv64(const uint8_t *p_data, size_t p_size);\n\n"
        "} // namespace petrichor::exec::k\n"
    )
    return "".join(out)


def _used_aliases(fmt):
    used = set()

    def walk(t):
        if isinstance(t, tuple):
            for sub in t[1:]:
                walk(sub)
        elif t in fmt.types and fmt.types[t][0] == "alias":
            used.add(t)

    for name in fmt.order:
        kind, body = fmt.types[name]
        for _, t in body if kind == "structure" else [f for _, fs in body for f in fs]:
            walk(t)
    return used


CXX_READER = """namespace {

struct Reader {
	const uint8_t *data;
	size_t words;
	size_t at = 0;
	size_t strings = 0;
	std::string &error;

	bool fail(const char *p_what) {
		error = "word " + std::to_string(at) + ": " + p_what;
		return false;
	}
	bool word(uint32_t &r_value) {
		if (at >= words) {
			return fail("the artifact ends early");
		}
		std::memcpy(&r_value, data + at * 4, 4);
		at++;
		return true;
	}
	bool count(uint32_t &r_value) {
		if (!word(r_value)) {
			return false;
		}
		// Each item takes at least one word.
		return r_value <= words - at || fail("a count exceeds the words left");
	}
	bool flag(bool &r_value) {
		uint32_t w;
		if (!word(w)) {
			return false;
		}
		r_value = w == 1;
		return w <= 1 || fail("a flag is neither 0 nor 1");
	}
	bool str(uint32_t &r_value) {
		return word(r_value) && (r_value < strings || fail("a string index past the string table"));
	}
	bool i64(int64_t &r_value) {
		uint32_t lo, hi;
		if (!word(lo) || !word(hi)) {
			return false;
		}
		r_value = int64_t(uint64_t(lo) | uint64_t(hi) << 32);
		return true;
	}
	bool u64(uint64_t &r_value) {
		uint32_t lo, hi;
		if (!word(lo) || !word(hi)) {
			return false;
		}
		r_value = uint64_t(lo) | uint64_t(hi) << 32;
		return true;
	}
	bool tag(uint32_t &r_value, uint32_t p_count, const char *p_type) {
		if (!word(r_value)) {
			return false;
		}
		if (r_value < p_count) {
			return true;
		}
		error = "word " + std::to_string(at - 1) + ": no constructor " + std::to_string(r_value) + " of " + p_type;
		return false;
	}
};

"""


def cxx_source(fmt):
    out = [
        "// Generated by src/exec/format_gen.py from lean/CoreK/Syntax.lean. Do not edit.\n\n",
        '#include "exec/kformat.gen.h"\n\n#include <cstring>\n#include <string>\n\n',
        "namespace petrichor::exec::k {\n\n",
        CXX_READER,
    ]
    for name in fmt.order:
        out.append(f"bool read(Reader &r, {name} &r_value);\n")
    out.append("\n")
    for name in fmt.order:
        kind, body = fmt.types[name]
        out.append(f"bool read(Reader &r, {name} &r_value) {{\n")
        if kind == "structure":
            for f, t in body:
                out.append(_cxx_read(fmt, t, f"r_value.{_member(f)}", 1))
            out.append("\treturn true;\n}\n\n")
            continue
        if all(not fs for _, fs in body):
            out.append(f'\tuint32_t tag;\n\tif (!r.tag(tag, {len(body)}, "{name}")) {{\n\t\treturn false;\n\t}}\n\tr_value = {name}(tag);\n\treturn true;\n}}\n\n')
            continue
        out.append(f'\tuint32_t tag;\n\tif (!r.tag(tag, {len(body)}, "{name}")) {{\n\t\treturn false;\n\t}}\n\tswitch (tag) {{\n')
        for i, (c, fs) in enumerate(body):
            out.append(f"\t\tcase {i}: {{\n\t\t\t{name}::{_pascal(c)} value;\n")
            for f, t in fs:
                out.append(_cxx_read(fmt, t, f"value.{_member(f)}", 3))
            out.append("\t\t\tr_value.v = std::move(value);\n\t\t\treturn true;\n\t\t}\n")
        out.append("\t}\n\treturn false;\n}\n\n")
    has = _with_locs(fmt)
    holders = [name for name in fmt.order if name != "Loc" and has(name)]
    out += [f"void add_locs(const {name} &p_value, std::vector<const Loc *> &r_locs);\n" for name in holders]
    out.append("\n")
    for name in holders:
        kind, body = fmt.types[name]
        out.append(f"void add_locs(const {name} &p_value, std::vector<const Loc *> &r_locs) {{\n")
        if kind == "structure":
            out += [_cxx_locs(fmt, has, t, f"p_value.{_member(f)}", 1) for f, t in body]
        for c, fs in body if kind != "structure" else []:
            if inside := "".join(_cxx_locs(fmt, has, t, f"value->{_member(f)}", 2) for f, t in fs):
                out.append(f"\tif (const auto *value = p_value.if_is<{name}::{_pascal(c)}>()) {{\n{inside}\t}}\n")
        out.append("}\n\n")
    out.append(
        """} // namespace

std::vector<const Loc *> locs_of(const Program &p_program) {
	std::vector<const Loc *> locs;
	add_locs(p_program, locs);
	return locs;
}

uint64_t fnv64(const uint8_t *p_data, size_t p_size) {
	uint64_t hash = 0xCBF29CE484222325ull;
	for (size_t i = 0; i < p_size; i++) {
		hash = (hash ^ p_data[i]) * 0x100000001B3ull;
	}
	return hash;
}

bool decode(const uint8_t *p_data, size_t p_size, Artifact &r_artifact, std::string &r_error) {
	if (p_size % 4 != 0) {
		r_error = "the artifact is not a whole number of words";
		return false;
	}
	Reader r{ p_data, p_size / 4, 0, 0, r_error };
	uint32_t magic;
	Header &h = r_artifact.header;
	if (!r.word(magic) || !r.u64(h.format_id) || !r.word(h.body_words) || !r.u64(h.body_hash) || !r.u64(h.checker_id) || !r.u64(h.admitted_hash)) {
		return false;
	}
	if (magic != MAGIC) {
		r_error = "not a Core-K artifact";
		return false;
	}
	if (h.format_id != FORMAT_ID) {
		r_error = "made for another format of Core-K artifacts";
		return false;
	}
	if (h.body_words != r.words - HEADER_WORDS) {
		r_error = "the header gives another length than the artifact has";
		return false;
	}
	if (fnv64(p_data + HEADER_WORDS * 4, size_t(h.body_words) * 4) != h.body_hash) {
		r_error = "the body does not match its hash";
		return false;
	}
	uint32_t strings;
	if (!r.count(strings)) {
		return false;
	}
	r_artifact.strings.resize(strings);
	for (std::string &s : r_artifact.strings) {
		uint32_t bytes;
		if (!r.word(bytes)) {
			return false;
		}
		const size_t words = (size_t(bytes) + 3) / 4;
		if (words > r.words - r.at) {
			return r.fail("a string runs past the artifact");
		}
		s.assign(reinterpret_cast<const char *>(p_data + r.at * 4), bytes);
		r.at += words;
	}
	r.strings = strings;
	if (!read(r, r_artifact.program)) {
		return false;
	}
	return r.at == r.words || r.fail("words follow the program");
}

} // namespace petrichor::exec::k
"""
    )
    return "".join(out)


# Lean -----------------------------------------------------------------------


def _lean_enc(fmt, t, value):
    """A Lean term of type EncM Unit that writes `value` of type t."""
    t = fmt.resolve(t)
    if isinstance(t, tuple):
        if t[0] == "Prod":
            return f"(match {value} with | (a, b) => do {_lean_enc(fmt, t[1], 'a')}; {_lean_enc(fmt, t[2], 'b')})"
        fn = {"Option": "opt", "Array": "arr", "List": "lst"}[t[0]]
        return f"({fn} (fun x => {_lean_enc(fmt, t[1], 'x')}) {value})"
    prim = {"String": "str", "UInt32": "w", "Nat": "nat", "Int64": "i64", "UInt64": "u64", "Bool": "flag"}.get(t)
    return f"({prim or 'enc' + t} {value})"


def _lean_dec(fmt, t):
    """A Lean term of type DecM α that reads a value of type t."""
    t = fmt.resolve(t)
    if isinstance(t, tuple):
        if t[0] == "Prod":
            return f"(do let a ← {_lean_dec(fmt, t[1])}; let b ← {_lean_dec(fmt, t[2])}; pure (a, b))"
        fn = {"Option": "ropt", "Array": "rarr", "List": "rlst"}[t[0]]
        return f"({fn} {_lean_dec(fmt, t[1])})"
    prim = {"String": "rstr", "UInt32": "rw", "Nat": "rnat", "Int64": "ri64", "UInt64": "ru64", "Bool": "rflag"}.get(t)
    return prim or "dec" + t


LEAN_CODEC_HEAD = """-- Generated by src/exec/format_gen.py from lean/CoreK/Syntax.lean. Do not edit.
import Std.Data.HashMap
import CoreK.Syntax

/-
The artifact form of a Core-K program (src/exec/format_gen.py tells the
encoding). Every value is built and taken apart by its constructor with all
of its fields, so this module stops compiling when Syntax.lean and the
format disagree.
-/

{fresh}
namespace KArtifact
open CoreK

def magic : UInt32 := {magic}
def formatId : UInt64 := {format_id}
/-- The fingerprint of lean/CoreK/Check.lean and the CoreK modules it imports. -/
def checkerId : UInt64 := {checker_id}
/-- That of lean/CoreK/Parts.lean and the CoreK modules it imports. -/
def partsId : UInt64 := {parts_id}

/-- What vouches for a program (§8.2.3). -/
inductive Admission where
  | none
  /-- `CoreK.check` has admitted it, and it may run by itself. -/
  | whole
  /-- `CoreK.Program.checkParts` has found it a part of an admitted program. It may run
  only with the other parts. -/
  | part
  deriving DecidableEq, Repr

def Admission.id : Admission → UInt64
  | .none => 0
  | .whole => checkerId
  | .part => partsId

structure Enc where
  words : Array UInt32 := #[]
  strs : Array String := #[]
  index : Std.HashMap String UInt32 := {{}}

abbrev EncM := StateT Enc (Except String)

def w (x : UInt32) : EncM Unit := modify fun s => {{ s with words := s.words.push x }}

def nat (n : Nat) : EncM Unit :=
  if n < 4294967296 then w (UInt32.ofNat n) else throw (toString n ++ " does not fit in a word")

def flag (b : Bool) : EncM Unit := w (if b then 1 else 0)

def u64 (v : UInt64) : EncM Unit := do
  w v.toUInt32
  w (v >>> 32).toUInt32

def i64 (v : Int64) : EncM Unit := u64 v.toUInt64

def str (x : String) : EncM Unit := do
  let s ← get
  match s.index[x]? with
  | some i => w i
  | none =>
    let i := UInt32.ofNat s.strs.size
    set {{ s with strs := s.strs.push x, index := s.index.insert x i }}
    w i

def opt {{α : Type}} (f : α → EncM Unit) : Option α → EncM Unit
  | none => w 0
  | some a => do w 1; f a

def arr {{α : Type}} (f : α → EncM Unit) (xs : Array α) : EncM Unit := do
  nat xs.size
  for x in xs do f x

def lst {{α : Type}} (f : α → EncM Unit) (xs : List α) : EncM Unit := arr f xs.toArray

structure Dec where
  data : ByteArray
  pos : Nat := 0
  strs : Array String := #[]

abbrev DecM := StateT Dec (Except String)

def rw : DecM UInt32 := do
  let s ← get
  let p := s.pos
  let b := s.data
  if h : p + 4 ≤ b.size then
    set {{ s with pos := p + 4 }}
    return b[p].toUInt32 ||| (b[p+1].toUInt32 <<< 8) ||| (b[p+2].toUInt32 <<< 16) ||| (b[p+3].toUInt32 <<< 24)
  else throw ("byte " ++ toString p ++ ": the artifact ends early")

def rnat : DecM Nat := do return (← rw).toNat

def rflag : DecM Bool := do
  match ← rw with
  | 0 => pure false
  | 1 => pure true
  | x => throw ("a flag is " ++ toString x)

def ru64 : DecM UInt64 := do
  let lo ← rw
  let hi ← rw
  return lo.toUInt64 ||| (hi.toUInt64 <<< 32)

def ri64 : DecM Int64 := do return (← ru64).toInt64

def rstr : DecM String := do
  let i ← rw
  match (← get).strs[i.toNat]? with
  | some x => pure x
  | none => throw ("string " ++ toString i ++ " is past the string table")

def ropt {{α : Type}} (f : DecM α) : DecM (Option α) := do
  match ← rw with
  | 0 => pure none
  | 1 => some <$> f
  | x => throw ("an option is " ++ toString x)

def rarr {{α : Type}} (f : DecM α) : DecM (Array α) := do
  let n ← rw
  let mut out := #[]
  for _ in [0:n.toNat] do
    out := out.push (← f)
  return out

def rlst {{α : Type}} (f : DecM α) : DecM (List α) := do return (← rarr f).toList

"""


def lean_codec(fmt, format_id, checker_id, parts_id, check):
    out = [LEAN_CODEC_HEAD.format(magic=MAGIC, format_id=format_id, checker_id=checker_id, parts_id=parts_id, fresh=check)]
    for name in fmt.order:
        kind, body = fmt.types[name]
        if kind == "structure":
            args = " ".join(f"a{i}" for i in range(len(body)))
            steps = "; ".join(_lean_enc(fmt, t, f"a{i}") for i, (_, t) in enumerate(body)) or "pure ()"
            out.append(f"def enc{name} (x : {name}) : EncM Unit :=\n  match x with\n  | {name}.mk {args} => do {steps}\n\n")
        else:
            out.append(f"def enc{name} : {name} → EncM Unit\n")
            for i, (c, fs) in enumerate(body):
                args = "".join(f" a{j}" for j in range(len(fs)))
                steps = "".join(f"; {_lean_enc(fmt, t, f'a{j}')}" for j, (_, t) in enumerate(fs))
                out.append(f"  | {name}.{c}{args} => do w {i}{steps}\n")
            out.append("\n")
    for name in fmt.order:
        kind, body = fmt.types[name]
        if kind == "structure":
            reads = "".join(f"  let a{i} ← {_lean_dec(fmt, t)}\n" for i, (_, t) in enumerate(body))
            args = " ".join(f"a{i}" for i in range(len(body)))
            out.append(f"def dec{name} : DecM {name} := do\n{reads}  return {name}.mk {args}\n\n")
        else:
            out.append(f"def dec{name} : DecM {name} := do\n  match ← rw with\n")
            for i, (c, fs) in enumerate(body):
                reads = "".join(f"let a{j} ← {_lean_dec(fmt, t)}; " for j, (_, t) in enumerate(fs))
                args = "".join(f" a{j}" for j in range(len(fs)))
                out.append(f"  | {i} => do {reads}return {name}.{c}{args}\n")
            out.append(f'  | t => throw ("no constructor " ++ toString t ++ " of {name}")\n\n')
    out.append(
        f"""def fnv64 (bytes : ByteArray) (start : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 0xCBF29CE484222325
  for hi : i in [start:bytes.size] do
    h := (h ^^^ bytes[i].toUInt64) * 0x100000001B3
  return h

def pushWord (b : ByteArray) (x : UInt32) : ByteArray :=
  ((b.push x.toUInt8).push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

def pushU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  pushWord (pushWord b x.toUInt32) (x >>> 32).toUInt32

/-- The artifact of `p`, for which this build vouches by `admission`. -/
def encode (p : Program) (admission : Admission) : Except String ByteArray := do
  let ((), s) ← (encProgram p).run {{}}
  let mut body := pushWord ByteArray.empty (UInt32.ofNat s.strs.size)
  for x in s.strs do
    let u := x.toUTF8
    body := pushWord body (UInt32.ofNat u.size)
    body := body ++ u
    body := match body.size % 4 with
      | 1 => ((body.push 0).push 0).push 0
      | 2 => (body.push 0).push 0
      | 3 => body.push 0
      | _ => body
  for x in s.words do
    body := pushWord body x
  let words := body.size / 4
  if words ≥ 4294967296 then throw "the program does not fit in an artifact"
  let hash := fnv64 body 0
  let mut out := pushWord ByteArray.empty magic
  out := pushU64 out formatId
  out := pushWord out (UInt32.ofNat words)
  out := pushU64 out hash
  out := pushU64 out admission.id
  out := pushU64 out (if admission == .none then 0 else hash)
  return out ++ body

def headerBytes : Nat := {HEADER_WORDS * 4}

/-- Checks the magic and the format, and gives the body's length in words. -/
def decHeader : DecM Nat := do
  if (← rw) ≠ magic then throw "not a Core-K artifact"
  let f ← rw
  let g ← rw
  if (f.toUInt64 ||| (g.toUInt64 <<< 32)) ≠ formatId then throw "made for another format of Core-K artifacts"
  return (← rw).toNat

def decBody : DecM Program := do
  let n ← rw
  let mut strs := #[]
  for _ in [0:n.toNat] do
    let len := (← rw).toNat
    let s ← get
    if s.pos + len > s.data.size then throw "a string runs past the artifact"
    let some x := String.fromUTF8? (s.data.extract s.pos (s.pos + len)) | throw "a string is not UTF-8"
    strs := strs.push x
    set {{ s with pos := s.pos + (len + 3) / 4 * 4 }}
  modify fun s => {{ s with strs }}
  let p ← decProgram
  if (← get).pos ≠ (← get).data.size then throw "bytes follow the program"
  return p

def u64At (bytes : ByteArray) (k : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for h : i in [:min 8 (bytes.size - k)] do
    have hi : i < min 8 (bytes.size - k) := h.upper
    x := x ||| (bytes[k + i].toUInt64 <<< (8 * i).toUInt64)
  return x

/-- The program of an artifact, and how this build vouches for it. -/
def decode (bytes : ByteArray) : Except String (Program × Admission) := do
  let (n, _) ← decHeader.run {{ data := bytes }}
  if bytes.size ≠ headerBytes + 4 * n then throw "the header gives another length than the artifact has"
  let hash := u64At bytes 16
  if fnv64 bytes headerBytes ≠ hash then throw "the body does not match its hash"
  let vouched := if u64At bytes 32 == hash then u64At bytes 24 else 0
  let admission : Admission := if vouched == checkerId then .whole else if vouched == partsId then .part else .none
  let (p, _) ← decBody.run {{ data := bytes, pos := headerBytes }}
  return (p, admission)

end KArtifact
"""
    )
    return "".join(out)


LEAN_MAIN = """-- Generated by src/exec/format_gen.py. Do not edit.
import CoreK.Text
import CoreK.Check
import KArtifact.Codec

open CoreK

/-- `k-artifact <in.k>=<out> ...` reads each Core-K text, writes its artifact
to `<out>.petk` and its canonical text to `<out>.txt`, and checks that the
artifact decodes to the same program. An artifact records the admission of a
program that `CoreK.check` accepts. -/
def main (args : List String) : IO UInt32 := do
  let mut failed : UInt32 := 0
  for arg in args do
    let (src, dst) := match arg.splitOn "=" with
      | [a, b] => (a, b)
      | _ => (arg, arg)
    match parse (← IO.FS.readFile src) with
    | .error e => IO.eprintln s!"{src}: {e}"; failed := failed + 1
    | .ok p =>
      let admitted : KArtifact.Admission := match check p with
        | .ok () => .whole
        | .error _ => .none
      match KArtifact.encode p admitted with
      | .error e => IO.eprintln s!"{src}: {e}"; failed := failed + 1
      | .ok bytes =>
        match KArtifact.decode bytes with
        | .error e => IO.eprintln s!"{src}: the artifact does not decode: {e}"; failed := failed + 1
        | .ok (q, a) =>
          if q != p || a != admitted then
            IO.eprintln s!"{src}: the artifact decodes to another program"
            failed := failed + 1
          else
            IO.FS.writeBinFile (dst ++ ".petk") bytes
            IO.FS.writeFile (dst ++ ".txt") p.print
  return failed
"""


def lean_files(path, roots=("lean",)):
    """The Lean file and the modules under `roots` it imports, directly or
    not, each after the modules it imports. Modules outside them (Init, Std)
    come with the toolchain."""
    roots = [os.path.abspath(root) for root in roots]
    order = []

    def visit(path):
        if path in order:
            return
        with open(path, encoding="utf-8") as file:
            for module in re.findall(r"(?m)^import ([\w.]+)\s*$", file.read()):
                for root in roots:
                    imported = os.path.join(root, *module.split(".")) + ".lean"
                    if os.path.exists(imported):
                        visit(imported)
                        break
        order.append(path)

    visit(os.path.abspath(path))
    return order


def generate(syntax, check, out_h, out_cpp, lean_dir):
    fmt = Format(read_types(syntax))
    format_id = fnv64(fmt.text().encode())
    lean = os.path.dirname(os.path.dirname(os.path.abspath(check)))

    def fingerprint(module):
        text = b""
        for path in lean_files(module, [lean]):
            with open(path, "rb") as file:
                text += file.read().replace(b"\r\n", b"\n")
        return fnv64(text)

    checker_id = fingerprint(check)
    parts_id = fingerprint(os.path.join(lean, "CoreK", "Parts.lean"))
    os.makedirs(os.path.join(lean_dir, "KArtifact"), exist_ok=True)
    codec = os.path.join(lean_dir, "KArtifact", "Codec.lean")
    # The files that decide the format; lean/lakefile.toml has them as inputs too.
    sources = [os.path.relpath(p, REPO).replace(os.sep, "/") for p in lean_files(syntax, [os.path.join(REPO, "lean")])]
    check = fresh.lean_check(REPO, "src/exec/format_gen.py", sources, os.path.abspath(codec))
    outputs = {
        out_h: cxx_header(fmt, format_id, checker_id, parts_id),
        out_cpp: cxx_source(fmt),
        codec: lean_codec(fmt, format_id, checker_id, parts_id, check),
        os.path.join(lean_dir, "KArtifact", "Main.lean"): LEAN_MAIN,
        os.path.join(lean_dir, "KArtifact", "format.txt"): fmt.text(),
    }
    for path, text in outputs.items():
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        # Unchanged output keeps its time, so that Lake does not rebuild.
        if os.path.exists(path):
            with open(path, encoding="utf-8", newline="") as file:
                if file.read() == text:
                    continue
        with open(path, "w", encoding="utf-8", newline="\n") as file:
            file.write(text)


if __name__ == "__main__":
    if len(sys.argv) not in (1, 6):
        sys.exit(__doc__)
    generate(*(sys.argv[1:] or DEFAULTS))
