"""Changes sources where spec 01 says that nothing changes, and compares the trees.

    python tests/grammar/changes.py [SEED [ROUNDS]]

The sources are the programs of tests/cases that are read and those of tests/compiler/syntax-inputs. Each
is changed ROUNDS times (3) in each way, at about one place in six. A way names the clause that says it:

- in brackets a line break is a blank (1.1.3a), and a `\\` before one does nothing (1.1.3b);
- a `\\` before a line break goes on with the line, over empty lines and comments (1.1.3b);
- empty lines, blank lines and comments do not count, whatever is before them (1.2.1);
- between two statements or members `;` stands for the line break (1.1.4), and one can stand at the end;
- a list in brackets can end in a comma (1.4);
- the depth of a block says nothing but where it ends, in tabs or in spaces (1.2.1, 1.2.2);
- CR LF ends a line like LF (1.1.1).

What it cannot notice: a mistake that both sources share, and what the sources do not use.
"""

import collections
import random
import re
import sys

import cases
import reader

NODE = re.compile(r"\((\w+)@(\d+)-(\d+)|\)|\"(?:[^\"\\]|\\.)*\"")
WORD = re.compile(rb"#[^\n]*|[&^r]?(\"\"\"|'''|\"|')|[A-Za-z_\x80-\xff][\w\x80-\xff]*|\d[\w.]*|[ \t\r\n\\]+|.", re.S)
# Nodes whose parts are a list in brackets that can end in a comma, if it has a part.
LISTS = {"arrayLiteral", "dictLiteral", "callLink"}
SIMPLE = {"varDecl", "constDecl", "exprStmt", "assignStmt", "returnStmt", "assertStmt", "passStmt", "breakStmt",
          "continueStmt", "breakpointStmt", "signalDecl", "enumDecl"}


class Node:
    def __init__(self, kind, first, last):
        self.kind, self.first, self.last, self.parts = kind, first, last, []

    def all(self):
        yield self
        for part in self.parts:
            yield from part.all()


def tree(text):
    """The nodes of a tree as `grammar places` writes it."""
    top = Node("top", 0, 0)
    stack = [top]
    for found in NODE.finditer(text):
        if found[1]:
            stack.append(Node(found[1], int(found[2]), int(found[3])))
            stack[-2].parts.append(stack[-1])
        elif found[0] == ")":
            stack.pop()
    assert stack == [top]
    return top.parts[0]


def words(source):
    """Where the words stand, roughly: a sign of several characters is several words, but a gap between
    two words that has characters is one."""
    found, at = [], 0
    while at < len(source):
        word = WORD.match(source, at)
        end = word.end()
        if word[1]:
            while not source.startswith(word[1], end):
                end += 2 if source[end : end + 1] == b"\\" else 1
            end += len(word[1])
        if not re.match(rb"[#\s\\]", word[0]):
            found.append((at, end))
        at = end
    return found


class Source:
    def __init__(self, source, places):
        self.source, self.root = source, tree(places)
        self.words, self.nodes = words(source), list(self.root.all())
        # What is open around a place: a bracket, or the body of a lambda.
        self.spans, self.bodies, self.ends, stack = [], set(), set(), []
        for first, last in self.words:
            word = source[first:last]
            if word in (b"(", b"[", b"{"):
                stack.append(first)
            elif word in (b")", b"]", b"}"):
                self.spans.append((stack.pop(), last - 1, True))
        for node in self.nodes:
            if node.kind == "lambda":
                bodies = [b for b in node.parts if b.kind == "block"]
                self.spans += [(b.first - 1, b.last, False) for b in bodies]
                self.bodies |= {b.first for b in bodies}
                self.ends |= {b.last for b in bodies}
        self.many_lines = any(b"\n" in source[a:b] for a, b in self.words)

    def in_brackets(self, gap):
        """Whether the last thing opened around the gap is a bracket. Before the body of a lambda a
        line break opens a block."""
        if gap[1] in self.bodies:
            return False
        around = [s for s in self.spans if s[0] < gap[0] and gap[1] <= s[1]]
        return bool(around) and max(around)[2]

    def gaps(self):
        """The blanks between two words."""
        for (_, first), (last, _) in zip(self.words, self.words[1:]):
            if first < last:
                yield first, last


def nothing(rng):
    """Lines that do not count."""
    return "".join(rng.choice(["\n", "  \n", "\t \t\n", "# A remark.\n", " \t # if x:\n", "\t\t\t#: \\\n"]) for _ in range(rng.randrange(3)))


def blanks(rng):
    return "".join(rng.choice(" \t") for _ in range(rng.randrange(5)))


def pick(rng, items):
    items = list(items)
    return [i for i in items if rng.random() < 1 / 6] or ([rng.choice(items)] if items else [])


def in_brackets(s, rng):
    for first, _ in pick(rng, [g for g in s.gaps() if s.in_brackets(g)]):
        # Behind the body of a lambda a `\` still belongs to it (1.2.4a2).
        ends = ["", " ", " # A remark."] if first in s.ends else ["", " ", " # A remark.", " \\"]
        yield first, first, rng.choice(ends) + "\n" + nothing(rng) + blanks(rng)


def slashes(s, rng):
    for first, _ in pick(rng, [g for g in s.gaps() if b"\n" not in s.source[g[0] : g[1]]]):
        yield first, first, blanks(rng) + "\\\n" + nothing(rng) + blanks(rng)


def empty_lines(s, rng):
    for at in pick(rng, [s.source.index(b"\n", a) for a, b in s.gaps() if b"\n" in s.source[a:b]]):
        yield at + 1, at + 1, nothing(rng) + rng.choice(["\n", "\t# A remark.\n"])


def pairs(s):
    """Two statements or members one after the other, of which the first ends without a block."""
    for node in s.nodes:
        if node.kind in ("block", "file"):
            for one, two in zip(node.parts, node.parts[1:]):
                between = s.source[one.last : two.first]
                in_block = any(n.last == one.last and n.kind in ("block", "accessorList") for n in one.all())
                if one.kind in SIMPLE and b"\n" in between and not re.search(rb"[;\\#]", between) and not in_block:
                    yield one, two


def semicolons(s, rng):
    for one, two in pick(rng, pairs(s)):
        yield one.last, two.first, rng.choice([";", " ; ", ";\t"])


def last_semicolons(s, rng):
    for one, _ in pick(rng, pairs(s)):
        yield one.last, one.last, rng.choice([";", " ; "])


def commas(s, rng):
    for node in pick(rng, [n for n in s.nodes if n.kind in LISTS and n.parts]):
        end = max(p.last for p in node.parts)
        if re.fullmatch(rb"[ \t]*[\])}]", s.source[end : node.last]):
            yield end, end, rng.choice([",", " , "])


def depths(s, rng):
    if not s.many_lines and b"\\" not in s.source:
        unit = rng.choice([" ", "  ", "    ", "\t\t"])
        for found in re.finditer(rb"^\t+", s.source, re.M):
            yield found.start(), found.end(), unit * len(found[0])


def carriage_returns(s, rng):
    if not s.many_lines:
        for found in re.finditer(b"\n", s.source):
            yield found.start(), found.end(), "\r\n"


WAYS = [in_brackets, slashes, empty_lines, semicolons, last_semicolons, commas, depths, carriage_returns]


def changed(source, edits):
    out, at = b"", 0
    for first, last, text in sorted(edits):
        if first >= at:
            out += source[at:first] + text.encode()
            at = last
    return out + source[at:]


def originals():
    """[name, source] of what is to be read."""
    named = [(name, source) for name, source, marks in cases.programs() if not any(m[2] in cases.CODES for m in marks)]
    inputs = reader.ROOT / "tests" / "compiler" / "syntax-inputs"
    return named + [(f.relative_to(inputs).as_posix(), f.read_bytes()) for f in sorted(inputs.rglob("*.pet"))]


def main(seed=1, rounds=3):
    rng, named = random.Random(seed), originals()
    before, places = (reader.sources([s for _, s in named], how) for how in ("trees", "places"))
    trials = []
    for (name, source), result, place in zip(named, before, places):
        if not reader.refused(result):
            s = Source(source, place)
            for way in WAYS:
                for _ in range(rounds):
                    if edits := list(way(s, rng)):
                        trials.append((way.__name__, name, changed(source, edits), result, len(edits)))
    after = reader.sources([t[2] for t in trials])
    count, wrong = collections.Counter(), collections.defaultdict(list)
    for (way, name, new, result, edits), got in zip(trials, after):
        count[way, "sources"] += 1
        count[way, "places"] += edits
        if got != result:
            wrong[way].append((name, new, got))
    for way in WAYS:
        way = way.__name__
        print(f"{way}: {count[way, 'sources']} sources, {count[way, 'places']} places, {len(wrong[way])} different")
        for name, new, got in wrong[way][:6]:
            print(f"  {name}: {got[:120] if got.startswith('!') else 'another tree'}")
            if got.startswith("!"):
                line = int(got.split(" ")[2].split(":")[0])
                print("    " + "\n    ".join(new.decode().split("\n")[max(0, line - 4) : line + 1]))
    return bool(wrong)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(*map(int, sys.argv[1:])))
