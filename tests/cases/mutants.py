"""Makes programs with one mistake in each function from the programs that run.

    python tests/cases/mutants.py WORK [MOST]

WORK is a directory for the results, made if it is not there, and MOST the
largest number of variants for a program (all without it). A program that runs
is accepted as it stands. Here each variant of it has one change in every
function that has a place for one. Each change is an error whatever the types
around it are, and its line has the mark of a refused program (README.md), so a
runner for those takes these too: every marked error at its place, and no other.
A checker that never looks at an expression, or that lets one mistake hide the
next function, is found this way.

The changes:

- value: `Stranger()`, a value of a structure of its own, where a type is asked
  for: after `return`, as the value of a variable with a written type, as an
  argument, as a condition, as an operand.
- name: a name that nothing declares, for a variable or a function.
- member: a name that no type has, after a dot.
- type: a type that nothing declares, for a local variable.
- count: an argument too many or too few.
- twice: a local variable declared twice.
- return: the last `return` of a function is gone.

Prints how many there are of each. The same programs give the same results.
"""

import collections
import pathlib
import re
import sys

import index

TOKEN = re.compile(r'''(?P<comment>\#.*)|(?P<text>[r&^]?(?:"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'))|(?P<number>\d[\w.]*)'''
                   r'''|(?P<name>[A-Za-z_]\w*)|(?P<sign>->|:=|\*\*|<<|>>|[=!<>+\-*/%&|^]=|&&|\|\||\S)|(?P<space>\s+)''')
WORDS = set("""if elif else for while match when return break continue pass var const func async await and or not in is as self
super true false null None Some Ok Err static class struct enum signal extends implements interface pub assert abstract get set
void PI TAU INF NAN""".split())
# Of dictionaries: `d.nowhere` is the value of a key there.
KEYED = set("""get get_or_add merge merged keys values has_all erase find_key recursive_equal set has sort clear size assign duplicate
is_empty duplicate_deep hash make_read_only is_read_only""".split())
# Of built-in types, while programs here declare functions of the same names too.
SHARED = set("find count remove_at length reverse replace fill match format is_valid_int to_int to_float".split()) | KEYED
STRANGER = "\n\nstruct Stranger:\n{}var nothing: int = 0\n"
HEAD = re.compile(r"(?:@\w+(?:\([^)]*\))? )*(?:pub |static |async |override )*func (\w+)(\[.*?\])?\(")

Token = collections.namedtuple("Token", "kind text start end depth")
Function = collections.namedtuple("Function", "name line params result open")
Change = collections.namedtuple("Change", "kind function line text mark")


def tokens(line):
    """The tokens of a line without comments and spaces, each with the depth of its brackets."""
    found, depth = [], 0
    for m in TOKEN.finditer(line):
        if m.lastgroup in ("comment", "space"):
            continue
        depth -= m[0] in (")", "]", "}")
        found.append(Token(m.lastgroup, m[0], m.start(), m.end(), depth))
        depth += m[0] in ("(", "[", "{")
    return found


def split(line, found, first, last):
    """The parts between commas of the tokens from first to last, as (start, end) in the line."""
    if first > last:
        return []
    level, parts, start = found[first].depth, [], found[first].start
    for t in found[first:last + 1]:
        if t.text == "," and t.depth == level:
            parts.append((start, t.start))
            start = t.end
    parts.append((start, found[last].end))
    return [(a + len(line[a:b]) - len(line[a:b].lstrip()), b) for a, b in parts if line[a:b].strip()]


def unbroken(text):
    """The text with each statement that goes on behind a `\\` in one line."""
    made, joined = [], False
    for line in text.splitlines():
        if joined:
            before, line = made.pop(), line.lstrip()
            line = before + (" " if re.search(r"\w$", before) and re.match(r"\w", line) else "") + line
        found = [] if line.lstrip().startswith("#") else tokens(line)
        joined = bool(found) and found[-1].text == "\\"
        made.append(line[:found[-1].start] if joined else line)
    return "\n".join(made) + "\n"


def closing(found, i):
    """The index of the bracket that closes the one at i, or None."""
    return next((j for j in range(i + 1, len(found)) if found[j].depth == found[i].depth and found[j].text in (")", "]", "}")), None)


def type_parameters(text):
    lists = re.findall(r"(?:class|class_name|struct|enum|interface|func) \w+\[([^()\n]*?)\][\s(:{]", text)
    return {m for each in lists for m in re.findall(r"(\w+)(?=\s*(?::|,|$))", each)}


class Program:
    def __init__(self, text):
        self.text = text
        self.lines = [re.sub(r"\s+$", "", l) for l in text.splitlines()]
        self.tokens = [[] if l.lstrip().startswith("#") else tokens(l) for l in self.lines]
        self.open = type_parameters(text)
        self.fields = set(re.findall(r"^\s*(?:@\w+(?:\([^)]*\))? )*(?:pub |static )*var (\w+)", text, re.M))
        # Names that a local variable, a parameter or a loop has somewhere.
        self.variables = set(re.findall(r"\b(?:var|for|const) (\w+)", text)) | set(re.findall(r"[(,] ?(\w+): ", text))
        self.functions, self.place = {}, {}
        self.read()

    def read(self):
        """Finds the functions, and for each line that is a statement of its own the function it is in."""
        blocks, depth = [], 0
        for n, (line, found) in enumerate(zip(self.lines, self.tokens)):
            if not found:
                continue
            whole = depth == 0
            total = sum(t.text in "([{" for t in found) - sum(t.text in ")]}" for t in found)
            single = whole and total == 0
            depth += total
            if not whole:
                continue
            indent = len(line) - len(line.lstrip())
            while blocks and blocks[-1][0] >= indent:
                blocks.pop()
            head = HEAD.match(line.lstrip())
            if head and single:
                function = self.head(line, found, n, head)
                self.functions[n] = function
                blocks.append((indent, "function", n))
                colon = self.body(found)
                if colon is not None and colon < len(found) - 1:
                    self.place[n] = (n, found[colon + 1].start, "function")
                continue
            kinds = [b[1] for b in blocks]
            if single and "function" in kinds and "closed" not in kinds[kinds.index("function"):]:
                self.place[n] = (next(b[2] for b in reversed(blocks) if b[1] == "function"), indent, blocks[-1][1])
            if found[-1].text == ":":
                lambda_ = any(t.text == "func" for t in found)
                accessor = found[0].text in ("get", "set")
                blocks.append((indent, "closed" if lambda_ or accessor or not single or head else found[0].text, n))

    def body(self, found):
        """The index of the `:` that ends the head of a function."""
        i = next(i for i, t in enumerate(found) if t.text == "func")
        depth = found[i].depth
        start = next(j for j in range(i, len(found)) if found[j].text == "(")
        return next((j for j in range(closing(found, start), len(found)) if found[j].text == ":" and found[j].depth == depth), None)

    def head(self, line, found, n, m):
        start = next(i for i, t in enumerate(found) if t.text == "(" and i and found[i - 1].text in (m[1], "]") and any(u.text == "func" for u in found[:i]))
        end = closing(found, start)
        params = []
        for a, b in split(line, found, start + 1, end - 1):
            p = re.match(r"(\.\.\.)?(\w+)\s*(?::\s*(.*?))?\s*(:?=.*)?$", line[a:b])
            params.append((p[2], p[3], bool(p[4]), bool(p[1])))
        rest = re.match(r"\s*->\s*(.+?):(?:\s|$)", line[found[end].end:])
        return Function(m[1], n, params, rest[1] if rest else None, bool(m[2]))

    def known(self, name):
        """The one function of this name, if it has a written type for each parameter."""
        found = [f for f in self.functions.values() if f.name == name]
        if len(found) != 1 or found[0].open or name in self.variables or any(p[1] is None or p[3] for p in found[0].params):
            return None
        return found[0]

    def concrete(self, written):
        """Whether a written type has no type parameter in it."""
        return written and not self.open & set(re.findall(r"\w+", written)) and "Stranger" not in written

    # What can be changed.

    def changes(self):
        for n, (owner, start, parent) in self.place.items():
            line, found = self.lines[n], self.tokens[n]
            found = [t for t in found if t.start >= start]
            words = {t.text for t in found}
            if parent == "match" or words & {";", "$", "func"} or re.search(r"%[A-Z]", line) or not found:
                continue
            function = self.functions[owner]
            make = lambda kind, a, b, new, code, piece: Change(kind, owner, n, line[:a] + new + line[b:], f"{code} at `{piece}`")
            first = found[0].text
            narrows = first in ("if", "elif", "while", "match", "assert") and (words & {"is", "None", "null", "Some", "is_instance_of", "true", "false"} or first == "match")
            yield from self.values(n, found, function, first, make, narrows)
            if not narrows and not self.risky(found):
                yield from self.names(found, first, make)
            if not narrows:
                yield from self.calls(n, found, make, line)
            yield from self.statements(n, owner, function, found, first, line, make)

    def values(self, n, found, function, first, make, narrows):
        line, end = self.lines[n], found[-1].end
        wrong = lambda a, b: make("value", a, b, "Stranger()", "mismatch", "Stranger()")
        if first == "return" and len(found) > 1 and self.concrete(function.result) and function.result != "void":
            yield wrong(found[1].start, end)
        if first in ("if", "elif", "while") and not narrows:
            colon = next((t for t in found if t.text == ":" and t.depth == 0), None)
            if colon:
                yield wrong(found[1].start, colon.start)
        declared = re.match(r"var (\w+): ([^=]+?) = (?=\S)", line[found[0].start:])
        if declared and found[-1].text != ":" and self.concrete(declared[2]):
            yield wrong(found[0].start + declared.end(), end)
        if len(found) > 2 and found[0].kind == "name" and found[1].text == "=" and self.type_of(n, found[0].text, function):
            yield wrong(found[2].start, end)
        for i, t in enumerate(found[1:-1], 1):
            right, after = found[i + 1], found[i + 2] if i + 2 < len(found) else None
            if (t.text in ("+", "-", "*", "/", "<", ">", "<=", ">=") and found[i - 1].kind in ("name", "number") and found[i - 1].text not in WORDS
                    and right.kind in ("name", "number") and right.text not in WORDS and (after is None or after.text in (")", ",", "]", ":"))
                    and sum(line.count(x) for x in [t.text]) == 1 and line[t.start - 1] == " " and not narrows):
                yield make("value", right.start, right.end, "Stranger()", "no_operator", t.text)

    def type_of(self, n, name, function):
        """The written type of a local variable or parameter that is assigned in line n, if one can tell."""
        inside = [m for k in range(function.line + 1, n) if (m := re.match(rf"\s*var {name}\b(?:: ([^=]+?)(?: =|$))?", self.lines[k]))]
        types = [m[1] for m in inside] or [p[1] for p in function.params if p[0] == name]
        good = len(types) == 1 and self.concrete(types[0]) and not re.match(r"Callable|Signal|func|async", types[0])
        return good and not any(f"for {name}" in self.lines[k] for k in range(function.line, n))

    def names(self, found, first, make):
        for i, t in enumerate(found):
            before, after = found[i - 1].text if i else "", found[i + 1].text if i + 1 < len(found) else ""
            if t.kind != "name" or t.text in WORDS or not re.match(r"[a-z_]\w", t.text + "_") or t.text == "_":
                continue
            if before == ".":
                receiver = found[i - 2].text
                method = after == "("
                if receiver == "super" or (t.text in KEYED if method else t.text not in self.fields) or i == 2 and after == "=":
                    continue
                yield make("member", t.start, t.end, "nowhere", "no_member", "nowhere")
            elif self.is_read(found, i, first, before, after):
                yield make("name", t.start, t.end, "nowhere", "undeclared", "nowhere")

    def risky(self, found):
        """Whether something here takes its type from what is around it, so that a second error would follow from a change."""
        return any(t.text in ("None", "null", "Some", "Ok", "Err", "bind") for t in found) or any(
            a.text + b.text in ("[]", "{}") or a.text == "=" and a.depth for a, b in zip(found, found[1:]))

    def is_read(self, found, i, first, before, after):
        """Whether the name at i is read there, and is no declaration, type, key or target."""
        if before in ("var", "const", "as", "is", "for", "@") or before == "not" and i > 1 and found[i - 2].text == "is":
            return False
        if after in ("=", ":=") or i == 0 and after.endswith("=") and after not in ("==", "!=", "<=", ">="):
            return False
        if first in ("var", "const", "for"):
            stop = next((j for j, t in enumerate(found) if t.text in ("=", ":=", "in") and t.depth == 0), len(found))
            if i < stop:
                return False
        depth, j = found[i].depth, i
        while j and not (found[j].text == "[" and found[j].depth < depth):
            j -= 1
        # Within the brackets of a type, as in `Array[int]`.
        return not (found[j].text == "[" and j and re.match(r"[A-Z]", found[j - 1].text) and found[j - 1].kind == "name")

    def calls(self, n, found, make, line):
        for i, t in enumerate(found[:-1]):
            if t.kind != "name" or found[i + 1].text != "(" or not (function := self.known(t.text)):
                continue
            end = closing(found, i + 1)
            if end is None or i > 1 and found[i - 1].text == "." and (found[i - 2].text == "super" or found[i - 2].text != "self" and t.text in SHARED):
                continue
            a, b, parts = found[i + 1].start, found[end].end, split(line, found, i + 2, end - 1)
            inner = line[a + 1:b - 1]
            whole = [p for p in function.params if not p[2]]
            for new, right in ((inner + ", 0" if parts else "0", len(parts) == len(function.params)), (line[a + 1:parts[-2][1]] if len(parts) > 1 else "", len(parts) == len(whole) and parts)):
                piece = f"({new})"
                if right and "`" not in piece and index.times(piece, line[:a] + piece + line[b:]) == 1:
                    yield make("count", a, b, piece, "arg_count", piece)
            for (c, d), p in zip(parts, function.params):
                if self.concrete(p[1]):
                    yield make("value", c, d, "Stranger()", "mismatch", "Stranger()")

    def statements(self, n, owner, function, found, first, line, make):
        declared = re.match(r"var (\w+)(?:: (\w+))?(?= |$)", line[found[0].start:])
        if declared and n != owner and found[-1].text != ":":
            name, written = declared[1], declared[2]
            if index.times(name, line) == 1:
                yield Change("twice", owner, n, f"{line}\n{line}", f"duplicate at `{name}`")
            if written and self.concrete(written) and " =" in line and not self.risky(found):
                a = found[0].start + declared.start(2)
                yield make("type", a, a + len(written), "Nowhere", "undeclared", "Nowhere")
        if first == "return" and len(found) > 1 and function.result not in (None, "void"):
            later = [k for k in self.place if k > n and self.place[k][0] == owner]
            indent = len(line) - len(line.lstrip())
            if not later and self.place[n][2] == "function" and index.times(function.name, self.lines[owner]) == 1 and self.reached(n, owner, indent):
                new = line[:found[0].start] + "pass"
                yield Change("return", owner, n, new, f"no_return at `{function.name}`")

    def reached(self, n, owner, indent):
        """Whether what stands before the last line is nothing that always leaves."""
        for k in range(n - 1, owner, -1):
            if self.tokens[k] and len(self.lines[k]) - len(self.lines[k].lstrip()) == indent:
                return self.tokens[k][0].text not in ("match", "else", "while", "return")
        return True


def variant(program, changes):
    """The program with these changes, one in a function, without its steps."""
    lines, marks = list(program.lines), collections.defaultdict(list)
    for c in changes:
        lines[c.line] = c.text
        marks[c.function if c.kind == "return" else c.line].append(c.mark)
    out = []
    for n, line in enumerate(lines):
        if line.startswith("#>") and not re.match(rf"#> (?:\d|{index.GODOT})", line):
            continue
        head, _, last = line.rpartition("\n")
        if marks[n]:
            found = tokens(last)
            last = last[:found[-1].end] + "".join(f"  #! {m}" for m in marks[n])
        out.append(head + "\n" + last if head else last)
    spaces = re.search(r"^ +(?=\S)", program.text, re.M)
    return "\n".join(out) + STRANGER.format(spaces[0] if spaces else "\t")


def variants(text, most=None):
    """[(program, changes)]: the nth has the nth change of each function."""
    program, each = Program(unbroken(text)), collections.defaultdict(list)
    for c in program.changes():
        each[c.function].append(c)
    count = max(map(len, each.values()), default=0)
    picked = range(count) if most is None or count <= most else [k * count // most for k in range(most)]
    for k in picked:
        changes = [of[k] for of in each.values() if k < len(of)]
        yield variant(program, changes), changes


def taken(path):
    """Whether the file is one program that runs, of one file."""
    text = path.read_text(encoding="utf-8")
    return path.parent.parent == index.HERE and "#!" not in text and '"""' not in text and not text.startswith(index.APART)


def main(work, most):
    work.mkdir(parents=True, exist_ok=True)
    count, programs, written = collections.Counter(), 0, 0
    for path in index.files():
        if not taken(path):
            continue
        programs += 1
        for k, (made, changes) in enumerate(variants(path.read_text(encoding="utf-8"), most)):
            (work / f"{path.parent.name}-{path.stem}-{k:03}.pet").write_text(made, encoding="utf-8", newline="\n")
            written += 1
            count.update(c.kind for c in changes)
    print(f"{written} programs from {programs}, with {sum(count.values())} changes:", ", ".join(f"{k} {n}" for k, n in count.most_common()))


if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else None)
