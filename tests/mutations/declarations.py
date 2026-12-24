"""The declarations in the files of lean/, for run.py: where each one stands, what it names, and a fingerprint of it."""

import collections
import functools
import hashlib
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
# The libraries that have rules or checks of them.
OWN = "Types", "Grammar", "Meaning", "SpecAudit", "Basis"

MARK = re.compile(r"""--[^\n]*|/-|(?<![\w'])r(?P<hash>#*)".*?"(?P=hash)|"|(?<![\w'!?])'(?:\\(?:x..|u....|.)|[^\\'\n])'|[{}]""", re.S)
NAME = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
# What stands at the left edge and still belongs to what is above it.
GOES_ON = re.compile(r"\||[)\]}⟩]|(?:where|termination_by|decreasing_by|deriving(?! instance)|with|by|else|then|in)\b")
HEAD = re.compile(rf"(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*(#?\w+)\s*({NAME})?")


def plain(text):
    """The text with a space for each character of a comment and \\0 for each one of a string, and line breaks kept."""
    out = list(text)

    def blank(start, end, with_):
        out[start:end] = [c if c == "\n" else with_ for c in text[start:end]]
        return end

    def code(at, inside):
        """Goes to the end, or to the brace that ends a piece of code `inside` a string."""
        depth = 0
        while mark := MARK.search(text, at):
            at = mark.end()
            if mark[0].startswith("--"):
                blank(mark.start(), at, " ")
            elif mark[0] == "/-":
                level = 1
                while level:
                    edge = re.compile(r"/-|-/").search(text, at)
                    level, at = level + (1 if edge[0] == "/-" else -1), edge.end()
                blank(mark.start(), at, " ")
            elif mark[0] == '"':
                at = string(at, text[at - 2:at - 1] == "!")
            elif mark[0] not in "{}":
                blank(mark.start(), at, "\0")
            elif mark[0] == "}" and inside and not depth:
                return mark.start()
            else:
                depth += 1 if mark[0] == "{" else -1
        return len(text)

    def string(at, holds_code):
        start = at - 1
        while True:
            edge = re.compile(r'\\.|"|\{' if holds_code else r'\\.|"', re.S).search(text, at)
            at = edge.end()
            if edge[0] == '"':
                return blank(start, at, "\0")
            if edge[0] == "{":
                blank(start, at, "\0")
                start = code(at, True)
                at = start + 1

    code(0, False)
    return "".join(out)


class Command:
    """A declaration or another command: from one that begins at the left edge to the next."""

    def __init__(self, path, line, text, bare):
        self.path, self.line, self.text, self.bare = path, line, text, bare
        self.word, self.name = HEAD.match(bare).groups() if HEAD.match(bare) else ("", None)
        if self.word.startswith("#"):   # What follows is what it checks, and no name of its own.
            self.name = None

    @functools.cached_property
    def words(self):
        """The text without comments, and with one space for each run of them, but for strings."""
        out, at = [], 0
        for part in re.finditer(r"\0+", self.bare):
            out += [*self.bare[at:part.start()].split(), self.text[part.start():part.end()]]
            at = part.end()
        return " ".join([*out, *self.bare[at:].split()])


class Lean:
    """The files under lean/ of a tree."""

    def __init__(self, tree):
        self.root = tree / "lean"
        self.paths = {p.relative_to(self.root).as_posix(): p for p in self.root.rglob("*.lean") if ".lake" not in p.parts}

    @functools.lru_cache(None)
    def commands(self, path):
        text = self.paths[path].read_text(encoding="utf-8")
        bare = plain(text)
        edges = [m.start() for m in re.finditer(r"^(?=[^\s\0])", bare, re.M) if not GOES_ON.match(bare, m.start())]
        return [Command(path, text.count("\n", 0, start) + 1, text[start:end], bare[start:end]) for start, end in zip(edges, [*edges[1:], len(text)])]

    def at(self, path, line):
        """The command that a line of a file is in."""
        return next((c for c in reversed(self.commands(path)) if c.line <= line), None)

    @functools.lru_cache(None)
    def behind(self, path):
        """The file and all that it imports, also through others."""
        named = re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", self.paths[path].read_text(encoding="utf-8"), re.M)
        return frozenset([path]).union(*(self.behind(p) for p in (n.replace(".", "/") + ".lean" for n in named) if p in self.paths))

    @functools.lru_cache(None)
    def all_behind(self, path):
        """The fingerprint of all that is in a file and in those behind it."""
        return sha("\n".join(sorted(c.words for p in self.behind(path) for c in self.commands(p))))

    @functools.lru_cache(None)
    def tries(self, path):
        """Whether a file is there for its checks, and has no rule."""
        return path.split("/")[0] in ("SpecAudit", "Basis") or any(c.word == "#guard" for c in self.commands(path))

    def asked(self, kind):
        """The files that a kind of run asks for: the rules with their checks (`own`), the proofs, or all of them. One that only
        imports others is no part of it."""
        own = [p for p in self.paths if p.removesuffix(".lean").split("/")[0] in OWN and any(c.word != "import" for c in self.commands(p))]
        return own if kind == "all" else [p for p in own if ("Proof" in p.split("/")) == (kind == "proofs")]

    @functools.cached_property
    def uses(self):
        """What each declaration names, as Lean has it. The tree has to be built."""
        # Two programs cannot be imported together, as both declare `main`. Neither has a rule or a check.
        modules = [module(p) for p in self.asked("own") if not p.endswith("Main.lean")]
        said = subprocess.run(["lake", "env", "lean", "--run", HERE / "uses.lean", *modules], cwd=self.root, capture_output=True, encoding="utf-8")
        if said.returncode:
            sys.exit(said.stderr)
        places, names = {}, {}
        for line in said.stdout.splitlines():
            place, name, *names[name] = line.split("\t")
            path, _, end = place.partition(":")
            places[name] = self.at(path, int(end)) if path in self.paths else None
        found = collections.defaultdict(set)
        for name, command in places.items():
            todo, seen = [name] if command else [], set()
            while todo:
                for n in names[todo.pop()]:
                    if n in names and n not in seen:
                        seen.add(n)
                        if places[n]:
                            found[command].add(places[n])
                        else:
                            todo.append(n)
        return found

    def named(self, command):
        """What a command names. One that leaves nothing in Lean, as `#guard`, is read: a name in it counts for all things that
        have it in the files with checks."""
        if command in self.uses:
            return self.uses[command]
        names = {part for name in re.findall(NAME, command.bare) for part in name.split(".")}
        return {c for p in self.behind(command.path) if self.tries(p) for c in self.commands(p) if c.name and c.name.split(".")[-1] in names}

    def print(self, commands):
        """The fingerprint of some commands with what they name."""
        return sha("\n".join(sorted({c.words for c in commands}.union(*({n.words for n in self.named(c)} for c in commands)))))


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()[:12]
