"""The declarations in the files of lean/, for run.py: where each one stands, what it names, and a fingerprint of it."""

import collections
import functools
import hashlib
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "src"))
import lean_source  # noqa: E402

# The libraries that have rules or checks of them.
OWN = "Types", "Grammar", "Meaning", "SpecAudit", "Basis"

# What continues the previous command at the same indentation.
GOES_ON = re.compile(r"\||[)\]}⟩]|(?:where|termination_by|decreasing_by|deriving(?! instance)|with|by|else|then|in)\b")
HEAD = re.compile(rf"{lean_source.MODIFIERS}(#?\w+)\s*({lean_source.NAME})?")
# Commands that say where others stand, and hold no rule and no check.
FRAME = {"module", "prelude", "import", "section", "end", "namespace", "open", "export"}


class Command:
    """A declaration or another command, including its attributes and modifiers."""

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
        bare = lean_source.plain(text)
        edges, margin = [], 0
        for indent in re.finditer(r"^[ \t]*(?=[^\s\0])", bare, re.M):
            at = indent.end()
            if (margin is not None and len(indent[0]) > margin) or GOES_ON.match(bare, at):
                continue
            edges.append(at)
            head = HEAD.match(bare, at)
            margin = None if head and head[1] in ("namespace", "section") else len(indent[0])
        # Attributes and modifiers on lines of their own begin the command below them.
        edges = [e for before, e in zip([None, *edges], edges) if before is None or not re.fullmatch(lean_source.MODIFIERS, bare[before:e])]
        return [Command(path, text.count("\n", 0, start) + 1, text[start:end], bare[start:end]) for start, end in zip(edges, [*edges[1:], len(text)])]

    def at(self, path, line):
        """The command that a line of a file is in."""
        return next((c for c in reversed(self.commands(path)) if c.line <= line), None)

    @functools.lru_cache(None)
    def behind(self, path):
        """The file and all that it imports, also through others."""
        named = lean_source.imports(self.paths[path])
        return frozenset([path]).union(*(self.behind(p) for p in (n.replace(".", "/") + ".lean" for n in named) if p in self.paths))

    @functools.lru_cache(None)
    def tries(self, path):
        """Whether a file is there for its checks, and has no rule."""
        return path.split("/")[0] in ("SpecAudit", "Basis") or any(c.word == "#guard" for c in self.commands(path))

    def asked(self, kind):
        """The files that a kind of run asks for: the rules with their checks (`own`), the proofs, or all of them. One that only
        imports others is no part of it."""
        own = [p for p in self.paths if p.removesuffix(".lean").split("/")[0] in OWN and any(c.word not in FRAME or re.search(r"\bin\b", c.bare) for c in self.commands(p))]
        return own if kind == "all" else [p for p in own if ("Proof" in p.split("/")) == (kind == "proofs")]

    @functools.cached_property
    def uses(self):
        """What each declaration names, as Lean has it. The tree has to be built."""
        # Command-line programs declare `main` and contain no rules or checks.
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
        names = {part for name in re.findall(lean_source.NAME, command.bare) for part in name.split(".")}
        return {c for p in self.behind(command.path) if self.tries(p) for c in self.commands(p) if c.name and c.name.split(".")[-1] in names}

    def print(self, commands):
        """The fingerprint of some commands with what they name."""
        return sha("\n".join(sorted({c.words for c in commands}.union(*({n.words for n in self.named(c)} for c in commands)))))


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()[:12]
