"""Makes the rules in Lean wrong on purpose, one mistake at a time, and shows whether a check notices.

    python tests/mutations/run.py [NAME | ADDRESS | BATCH ...] [--again] [--full] [--proofs]

list.toml has the mistakes, in batches. Each names a clause of docs/spec by its address, says in
words what is wrong with it, and has the text that stands in a file and the text put there instead.
One mistake can change several places: a rule that is written as a relation and as a function is
wrong in both only then, and the proof that they agree does not stand in the way.

All of this happens in build/mutations/tree, a copy that is brought up to date first. The files of
the checkout are only read. The copy is built as it is, and has to pass. Then it is built once for
each mistake: putting in the next one takes the last one out, and what Lake has built of the copy as
it is comes back from build/mutations/cache. `lake` has to be on the PATH. build/mutations can be
deleted at any time, and is made again.

What a build shows:

- found: a check of what the rules do fails. That is a `#guard` that gives another value, a theorem
  of SpecAudit, which has the examples of the text, or one of Basis that asks for an answer of Godot.
- versions: only proofs about our own definitions fail, as where a relation and its function part.
- broken: something does not compile, or a fingerprint is another one.
- green: nothing fails.

Only `found` counts as noticed. A theorem that fails is wrong now, or its proof no longer fits and it
still holds. Where Lean has worked out that it is wrong, or a `#guard` fails, the check stands with
`value` in the record, and otherwise with `proof`: such a one is to be read before it is believed.
A module that fails keeps those that import it from being built. Checks in these did not run, and
stand with the result. `versions` or `broken` beside such checks says nothing of what they would show.

record.jsonl has a line for each build. A mistake that was found is not built again as long as three
fingerprints are the same:

- rule: the declarations that are changed, with those that they name;
- change: the texts of the change;
- check: one of the checks that found it, with the declarations that it names.

A fingerprint leaves out comments and spaces, and goes one step far. At 7a885211 one step from
`Expr.check` has 100 declarations and all steps have 304; from `row`, the operators, 14 and 84. With
all steps nearly every change of a rule would have everything built again. What one step does not
notice: a change behind a declaration that is named, and one on the way from the check to the rule,
as where another rule refuses the program first. `--again` builds without asking the record, and is
for the last run before the work is handed back. What was not found is always built again.

`--full` builds the default targets of lean/lakefile.toml, which take the checker with them.

The proofs of lean/Meaning/Proof are about the functions of lean/Meaning/Judge. One can break where a rule is
only written in another way, so they stand apart: `--proofs` builds them behind each mistake that the rest
leaves green, and says beside the result whether they go through. That never makes a mistake `found`.
"""

import argparse
import collections
import datetime
import functools
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
import tomllib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tests" / "cases"))
import index  # noqa: E402

LIST, RECORD = HERE / "list.toml", HERE / "record.jsonl"
WORK = ROOT / "build" / "mutations"
TREE, LOGS, CACHE = WORK / "tree", WORK / "logs", WORK / "cache"
# The libraries that have rules or checks of them, and the targets for all of these.
OWN = "Types", "Grammar", "Meaning", "SpecAudit", "Basis"
TARGETS = [*OWN, "BasisClaims", "BasisProofs", "BasisAnswers", "BasisRefuses"]
PROOFS, PROOF_TARGET = "Meaning/Proof", "MeaningProof"
MAKES = {"looser": "takes more", "stricter": "refuses more", "other": "does something else"}
# In seconds. A mistake can keep Lean busy for ever.
LIMIT = 900


# The declarations of the files.

MARK = re.compile(r"""--[^\n]*|/-|(?<![\w'])r(?P<hash>#*)".*?"(?P=hash)|"|(?<![\w'!?])'(?:\\(?:x..|u....|.)|[^\\'\n])'|[{}]""", re.S)
NAME = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
# What stands at the left edge and still belongs to what is above it.
GOES_ON = re.compile(r"\||[)\]}⟩]|(?:where|termination_by|decreasing_by|deriving(?! instance)|with|by|else|then|in)\b")
HEAD = re.compile(rf"(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*(#?\w+)\s*({NAME})?")
PROVES = {"theorem", "example", "met"}
CHECKS = PROVES | {"#guard", "asked", "clause"}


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
    """The files under lean/ of the copy."""

    def __init__(self):
        self.root = TREE / "lean"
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
    def tries(self, path):
        """Whether a file is there for its checks, and has no rule."""
        return path.split("/")[0] in ("SpecAudit", "Basis") or any(c.word == "#guard" for c in self.commands(path))

    @functools.cached_property
    def uses(self):
        """What each declaration names, as Lean has it. The copy has to be built."""
        modules = [p.removesuffix(".lean").replace("/", ".") for p in self.paths if own(p)]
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


def own(path):
    """Whether a file under lean/ is of the libraries that are built for each mistake."""
    return path.removesuffix(".lean").split("/")[0] in OWN and not path.removesuffix(".lean").startswith(PROOFS)


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()[:12]


# The list and the record.

class Mistake:
    def __init__(self, entry, batch):
        self.batch, self.name, self.rule, self.makes, self.wrong = batch, entry["name"], entry["rule"], entry["makes"], entry["wrong"]
        self.edits = [(e["file"], e["old"], e["new"]) for e in entry["edits"]]
        self.change = sha(json.dumps(self.edits))

    def fault(self, rules):
        """What is wrong with the entry itself, for the files as they are now."""
        if self.rule not in rules:
            return f"docs/spec has no clause {self.rule}"
        if self.makes not in MAKES:
            return f"`makes` is one of {', '.join(MAKES)}"
        for file, old, new in self.edits:
            count = (ROOT / file).read_text(encoding="utf-8").count(old) if (ROOT / file).is_file() else 0
            if count != 1:
                return f"in {file} this stands {count} times and not once:\n    {old}"
            if old == new:
                return "it changes nothing"
        return None

    def places(self, lean):
        """The declarations that it changes."""
        for file, old, _ in self.edits:
            path = file.removeprefix("lean/")
            if path in lean.paths:
                text = lean.paths[path].read_text(encoding="utf-8")
                first = text.count("\n", 0, text.index(old)) + 1
                yield from {lean.at(path, line) for line in range(first, first + old.count("\n") + 1)} - {None}


def stands(entry, lean):
    """Whether one of the checks that found a mistake is still there as it was."""
    return entry["result"] == "found" and any(
        by in ("value", "proof") and path in lean.paths and any(c.name == name and lean.print([c]) == print_ for c in lean.commands(path))
        for path, _, name, by, print_ in entry["failed"])


# The copy.

def bring():
    """Brings the copy to the state of the checkout, and says which commit that is, with a `+` where files are changed."""
    def git(*args):
        return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True).stdout.decode()
    names = {n for n in git("ls-files", "-z", "-co", "--exclude-standard").split("\0") if n and (ROOT / n).is_file()}
    # What other programs write for Lean.
    names |= {p.relative_to(ROOT).as_posix() for p in (ROOT / "build" / "gen").rglob("*") if p.is_file()}
    if not (TREE / "lean" / ".lake").exists():
        part = WORK / "lake.part"
        shutil.rmtree(part, ignore_errors=True)
        shutil.copytree(ROOT / "lean" / ".lake", part)
        (TREE / "lean").mkdir(parents=True, exist_ok=True)
        part.rename(TREE / "lean" / ".lake")
    for path in [p for p in TREE.rglob("*") if ".lake" not in p.parts and p.is_file()]:
        if path.relative_to(TREE).as_posix() not in names:
            path.unlink()
    for name in names:
        data, copy = (ROOT / name).read_bytes(), TREE / name
        if not copy.exists() or copy.read_bytes() != data:
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(data)
    return git("rev-parse", "--short=8", "HEAD").strip() + ("+" if git("status", "--porcelain", "--", ".", ":!tests/mutations").strip() else "")


def build(name, targets):
    """The exit code, None where it took too long, what Lake says, and the seconds."""
    LOGS.mkdir(parents=True, exist_ok=True)
    log, start = LOGS / f"{name}.txt", time.monotonic()
    env = {**os.environ, "LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true", "LAKE_CACHE_DIR": str(CACHE)}
    with log.open("wb") as out:
        run = subprocess.Popen(["lake", "build", *targets], cwd=TREE / "lean", stdout=out, stderr=subprocess.STDOUT, env=env,
                               creationflags=0x4000 if os.name == "nt" else 0)
        try:
            code = run.wait(LIMIT)
        except subprocess.TimeoutExpired:
            code = None
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(run.pid)] if os.name == "nt" else ["kill", str(run.pid)], capture_output=True)
            run.wait()
    return code, log.read_text(encoding="utf-8", errors="replace"), round(time.monotonic() - start)


def cached():
    return {p for p in CACHE.rglob("*") if p.is_file()}


# What a build shows.

ERROR = re.compile(r"^error: ([^\s:]+\.lean):(\d+):\d+: (.*?)(?=^(?:error|warning|info|trace): |^[✖✔ℹ⚠] |^Some required|\Z)", re.M | re.S)
BUILT = re.compile(r"Built ([\w.]+)")
FAILED = re.compile(r"^- ([\w.]+)$", re.M)
# A hypothesis that is an answer of Godot, as `(h : TextToPath gives)`.
ANSWER = re.compile(r"\((?:\w+ )+: [A-Z][\w.]* gives\)")
# These say nothing of whether a statement holds: Lean gave up, or the proof names a constructor that the change took out.
SILENT = re.compile(r"maximum recursion depth|deterministic\) timeout|out of memory|^Unknown (?:constant|identifier)|^Invalid alternative name")


def shown(command, message):
    """What the failure of a command shows: a `value` or a `proof` that finds the mistake, that two `versions` part, or that
    something is `broken`."""
    if SILENT.search(message):
        return "broken"
    if command.word == "#guard":
        return "value" if "did not evaluate to `true`" in message else "broken"
    if command.word == "asked":
        return "value" if message.startswith("Godot gives") else "broken"
    top = command.path.split("/")[0]
    asks = top == "Basis" and ANSWER.search(command.bare)
    if top == "SpecAudit" and command.word in PROVES or asks and command.word in PROVES | {"def"}:
        return "value" if re.search(r"^is false", message, re.M) else "proof"
    return "versions" if command.word in PROVES else "broken"


def judge(code, said, base, full, edited):
    """The result, the checks that failed, and the files with checks that were not built."""
    now, failed, built = Lean(), {}, set()
    for path, line, message in ERROR.findall(said):
        command = now.at(path, int(line)) if path in now.paths else None
        by = shown(command, message) if command else "broken"
        key = (path, command.line if command else int(line))
        if key not in failed or failed[key][3] == "broken":
            print_ = base.print([base.at(*key)]) if by in ("value", "proof") else None
            failed[key] = [*key, command and command.name, by, print_]
    down = {m.replace(".", "/") + ".lean" for m in FAILED.findall(said)} & now.paths.keys()
    if code is None:   # Lake was stopped, and names only what was built until then.
        failed["time"] = [f"stopped after {LIMIT} s", 0, None, "broken", None]
        down = {file.removeprefix("lean/") for file in edited} & now.paths.keys()
        built = {m.replace(".", "/") + ".lean" for m in BUILT.findall(said)}
    missed = sorted(p for p in now.paths if p not in down | built and down & now.behind(p) and (full or own(p))
                    and any(c.word in CHECKS for c in now.commands(p)))
    kinds = {f[3] for f in failed.values()}
    result = "green" if code == 0 else "found" if kinds & {"value", "proof"} else "versions" if "versions" in kinds else "broken"
    return result, list(failed.values()), missed


def told(entry):
    """A result in one line."""
    by = collections.Counter(f[3] for f in entry["failed"])
    parts = [entry["result"]]
    if by:
        parts.append(f"{', '.join(f'{k} {n}' for k, n in by.items())} in {', '.join(sorted({f[0] for f in entry['failed']}))}")
    if entry["not_reached"]:
        parts.append(f"{len(entry['not_reached'])} files with checks not reached")
    if entry.get("proofs"):
        parts.append(f"the proofs {entry['proofs']}")
    return "; ".join(parts)


def run(chosen, again, full, proofs):
    """The last line of the record for each mistake."""
    targets, commit = [] if full else TARGETS, bring()
    code, said, seconds = build("as it is", targets)
    print(f"as it is: {'passes' if code == 0 else 'FAILS'}, {seconds} s", flush=True)
    if code == 0 and proofs:
        code, said, seconds = build("the proofs as they are", [PROOF_TARGET])
        print(f"the proofs: {'pass' if code == 0 else 'FAIL'}, {seconds} s", flush=True)
    if code != 0:
        sys.exit(said[-3000:])
    base, kept = Lean(), cached()
    lines = [json.loads(line) for line in RECORD.read_text(encoding="utf-8").splitlines()] if RECORD.exists() else []
    results, todo = {}, []
    for m in chosen:
        m.print = base.print(list(m.places(base)))
        before = next((e for e in reversed(lines) if (e["name"], e["change"], e["rule_print"]) == (m.name, m.change, m.print)), None)
        if before and stands(before, base) and not again:
            results[m] = before
            print(f"{m.name}: as at {before['commit']}, {told(before)}")
        else:
            todo.append(m)
    as_it_is, changed = {file: (TREE / file).read_bytes() for m in todo for file, _, _ in m.edits}, set()
    for m in todo:
        texts = {file: as_it_is[file] for file in changed}
        for file, old, new in m.edits:
            texts[file] = texts.get(file, as_it_is[file]).replace(old.encode(), new.encode())
        for file, text in texts.items():
            (TREE / file).write_bytes(text)
        changed = {file for file, _, _ in m.edits}
        code, said, seconds = build(m.name, targets)
        go = {0: "go through", None: "were stopped"}.get(build(f"{m.name}, proofs", [PROOF_TARGET])[0], "do not go through") if proofs and code == 0 else None
        for path in cached() - kept:
            path.chmod(0o600)
            path.unlink()
        result, failed, missed = judge(code, said, base, full, changed)
        results[m] = entry = {
            "at": datetime.datetime.now().isoformat(timespec="minutes"), "commit": commit, "name": m.name, "rule": m.rule, "makes": m.makes,
            "wrong": m.wrong, "result": result, "failed": failed, "not_reached": missed, "seconds": seconds, "targets": "all" if full else "own", **({"proofs": go} if go else {}),
            "rule_print": m.print, "change": m.change}
        with RECORD.open("a", encoding="utf-8", newline="\n") as out:
            out.write(json.dumps(entry, ensure_ascii=False) + "\n")
        print(f"{m.name}: {told(entry)}, {seconds} s", flush=True)
    return results


def count(listed, results, rules):
    """How many of each batch were found, and how many clauses have mistakes."""
    for batch in dict.fromkeys(m.batch for m in results):
        shows = collections.Counter(e["result"] + (" by a proof alone" if e["result"] == "found" and not any(f[3] == "value" for f in e["failed"]) else "")
                                    for m, e in results.items() if m.batch == batch)
        print(f"{batch}: " + ", ".join(f"{k} {n}" for k, n in shows.items()))
    makes = collections.defaultdict(set)
    for m in listed:
        makes[m.rule].add(m.makes)
    clauses = [a for a, (_, leaf) in rules.items() if leaf and a[0] in "23456"]
    both = sum({"looser", "stricter"} <= makes[a] for a in clauses)
    print(f"of {len(clauses)} clauses of chapters 2 to 6, {both} have a looser and a stricter mistake in list.toml, and {sum(bool(makes[a]) for a in clauses) - both} have others")


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("which", nargs="*", metavar="NAME | ADDRESS | BATCH", help="all of them without it")
    args.add_argument("--again", action="store_true", help="build also what the record has as found")
    args.add_argument("--full", action="store_true", help="build the default targets of lean/lakefile.toml")
    args.add_argument("--proofs", action="store_true", help="build also lean/Meaning/Proof behind each mistake that is green")
    args = args.parse_args()
    listed = [Mistake(entry, batch) for batch, entries in tomllib.loads(LIST.read_text(encoding="utf-8")).items() for entry in entries]
    rules = index.rules()
    lost = [w for w in args.which if not any(w in (m.name, m.rule, m.batch) for m in listed)]
    twice = [n for n, k in collections.Counter(m.name for m in listed).items() if k > 1]
    if lost or twice:
        sys.exit(f"list.toml has nothing for {', '.join(lost)}" if lost else f"list.toml has twice: {', '.join(twice)}")
    chosen = [m for m in listed if not args.which or {m.name, m.rule, m.batch} & set(args.which)]
    faults = [f"{m.name}: {fault}" for m in chosen if (fault := m.fault(rules))]
    if faults:
        sys.exit("list.toml does not fit the files:\n" + "\n".join(faults))
    count(listed, run(chosen, args.again, args.full, args.proofs), rules)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
