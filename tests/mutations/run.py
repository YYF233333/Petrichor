"""Makes the rules in Lean wrong on purpose, one mistake at a time, and shows whether a check notices.

    python tests/mutations/run.py [NAME | ADDRESS | BATCH ...] [--again] [--jobs N] [--proofs | --full]

list.toml has the mistakes, in batches. Each names a clause of docs/spec by its address, says in
words what is wrong with it, and has the text that stands in a file and the text put there instead.
One mistake can change several places: a rule that is written as a relation and as a function is
wrong in both only then, and the proof that they agree does not stand in the way.

All of this happens in copies, build/mutations/1 and so on, that are brought up to date first. The
files of the checkout are only read. A copy is built as it is, and has to pass. Then it is built once
for each mistake: putting in the next one takes the last one out, and what Lake has built of the copy
as it is comes back from a cache. `lake` has to be on the PATH. `--jobs N` has N copies, each with a
mistake of its own at a time, and the results are those of one after another. build/mutations can be
deleted at any time, and is made again.

What a build shows:

- found: a check of what the rules do fails. That is a `#guard` that gives another value, a theorem
  of SpecAudit, which has the examples of the text, or one of Basis that asks for an answer of Godot.
  Or the programs of tests/cases come out otherwise than without the mistake (below).
- versions: only proofs about our own definitions fail, as where a relation and its function part.
- broken: something does not compile, or a fingerprint is another one.
- green: nothing fails.

Only `found` counts as noticed. A theorem that fails is wrong now, or its proof no longer fits and it
still holds. Where Lean has worked out that it is wrong, or a `#guard` fails, the check stands with
`value` in the record, and otherwise with `proof`: such a one is to be read before it is believed.
A module that fails keeps those that import it from being built. Checks in these did not run, and
stand with the result. `versions` or `broken` beside such checks says nothing of what they would show.

Behind each build all programs of tests/cases go through the meaning in Lean, as tests/cases/entry.py
does it, and are held against what they gave without the mistake. Only what differs counts, and stands
in the record as `cases`: the name of the case, and whether code is `refused` that has no such mark, code
with a mark is `taken`, a case gives something `else`, or a reading is `misread`. What finds a mistake
there and what does in Lean is counted apart. `cases_lost` has the cases whose refusal came to nothing,
as something in them has no rule any more. They find nothing, since entry.py does not fail for them. Where a module behind the programs does
not compile none of them runs, and `tests/cases` stands with what was not reached. Many forms have no
rules yet, so many cases say nothing. Of a mistake that is not found the last lines say how many cases
cite its clause, and how many of them say something.

What is built are the rules and their checks, without the modules in a folder `Proof` that no check
imports. These prove something of our own definitions. That one breaks does not say that the rule is
wrong, and together they take longer than all the rest. `--proofs` builds them and nothing else, and
`--full` the default targets of lean/lakefile.toml, which take the checker with them. Each of the
three kinds has lines of its own in the record.

record.jsonl has a line for each build. A mistake that was found is not built again as long as three
fingerprints are the same:

- rule: the declarations that are changed, with those that they name;
- change: the texts of the change;
- check: one of the checks that found it, with the declarations that it names. For a case that is its
  program and every module behind the programs, as any rule there can have a say in what it gives.

A fingerprint leaves out comments and spaces, and those of rule and check go one step far. At 7a885211 one step from
`Expr.check` has 100 declarations and all steps have 304; from `row`, the operators, 14 and 84. With
all steps nearly every change of a rule would have everything built again. What one step does not
notice: a change behind a declaration that is named, and one on the way from the check to the rule,
as where another rule refuses the program first. `--again` builds without asking the record, and is
for the last run before the work is handed back. What was not found is always built again.

In a copy of the tree without Git, as on another machine, the variable RL_COMMIT says which commit it
is. Lines are only ever added to record.jsonl. Where two copies of it have grown apart, all lines of
both belong in it.
"""

import argparse
import collections
import datetime
import json
import os
import pathlib
import platform
import queue
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
import tomllib

from declarations import Lean, module, sha
from programs import MAIN, Programs

if os.name == "nt":
    import msvcrt
else:
    import fcntl

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tests" / "cases"))
import index  # noqa: E402

LIST, RECORD = HERE / "list.toml", HERE / "record.jsonl"
WORK = ROOT / "build" / "mutations"
LOGS, KEPT, PROGRAMS = WORK / "logs", WORK / "record.jsonl", WORK / "programs"
# What a copy has of the tree, and which folders it leaves out.
ROOTS = "lean", "docs", "src", "tests", "build/gen"
SKIP = {".lake", ".godot", "__pycache__", "bin"}
MAKES = {"looser": "takes more", "stricter": "refuses more", "other": "does something else"}
PROVES = {"theorem", "example", "met"}
CHECKS = PROVES | {"#guard", "asked", "clause"}
# In seconds. A mistake can keep Lean busy for ever.
LIMIT = 900
# So many of the cases that find a mistake stand in the record by name.
MOST = 10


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


def stands(entry, lean, programs):
    """Whether one of the checks or cases that found a mistake is still there as it was."""
    return entry["result"] == "found" and (any(
        by in ("value", "proof") and path in lean.paths and any(c.name == name and lean.print([c]) == print_ for c in lean.commands(path))
        for path, _, name, by, print_ in entry["failed"]) or any(programs.print(name, lean) == print_ for name, _, print_ in entry["cases"]))


# The copies.

def version():
    """The commit of the tree, with a `+` where files are changed."""
    if not (ROOT / ".git").exists():
        return os.environ.get("RL_COMMIT") or sys.exit("no Git here, and RL_COMMIT does not say which commit this is")
    def git(*args):
        return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, encoding="utf-8").stdout.strip()
    return git("rev-parse", "--short=8", "HEAD") + ("+" if git("status", "--porcelain", "--", ".", ":!tests/mutations") else "")


def files(root):
    for top in ROOTS:
        for folder, inner, names in os.walk(root / top):
            inner[:] = [d for d in inner if d not in SKIP]
            yield from ((pathlib.Path(folder) / n).relative_to(root).as_posix() for n in names)


def remove(folder):
    def again(function, path, _):   # Lake makes its results read-only.
        os.chmod(path, 0o600)
        function(path)
    if folder.exists():
        shutil.rmtree(folder, onerror=again)


def alone():
    """Keeps a second run out of the copies as long as the file it gives is open."""
    WORK.mkdir(parents=True, exist_ok=True)
    held = (WORK / "lock").open("a")
    try:
        if os.name == "nt":
            msvcrt.locking(held.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            fcntl.flock(held, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        sys.exit("another run is still at work in build/mutations")
    return held


class Copy:
    def __init__(self, number, held):
        self.root, self.held = WORK / str(number), held
        self.tree, self.cache, self.changed = self.root / "tree", self.root / "cache", set()

    def bring(self):
        """Brings the copy to the state of the checkout."""
        names = set(files(ROOT))
        for name in set(files(self.tree)) - names:
            (self.tree / name).unlink()
        for name in names:
            data, copy = (ROOT / name).read_bytes(), self.tree / name
            if not copy.exists() or copy.read_bytes() != data:
                copy.parent.mkdir(parents=True, exist_ok=True)
                copy.write_bytes(data)

    def start(self):
        """Takes over what the checkout has built, the first time."""
        built = self.tree / "lean" / ".lake"
        if built.exists() or not (ROOT / "lean" / ".lake").exists():
            return
        part = self.root / "part"
        remove(part)
        shutil.copytree(ROOT / "lean" / ".lake", part)
        built.parent.mkdir(parents=True, exist_ok=True)
        part.rename(built)

    def take(self, other):
        """Takes over what another copy has built. A result is never written again, so both can have the same file."""
        remove(self.cache)
        shutil.copytree(other.cache, self.cache, copy_function=lambda a, b: os.link(a, b) if "artifacts" in pathlib.Path(a).parts else shutil.copyfile(a, b))

    def call(self, command, log):
        """The exit code, None where it took too long, what the command says, and the seconds."""
        LOGS.mkdir(parents=True, exist_ok=True)
        log, start = LOGS / log, time.monotonic()
        env = {**os.environ, "LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true", "LAKE_CACHE_DIR": str(self.cache)}
        # On Linux a Lake that outlives its run, as when the connection to the machine breaks, still keeps others out.
        apart = {"creationflags": 0x4000} if os.name == "nt" else {"start_new_session": True, "pass_fds": [self.held.fileno()]}
        with log.open("wb") as out:
            run = subprocess.Popen(command, cwd=self.tree / "lean", stdout=out, stderr=subprocess.STDOUT, env=env, **apart)
            try:
                code = run.wait(LIMIT)
            except subprocess.TimeoutExpired:
                code = None
                if os.name == "nt":
                    subprocess.run(["taskkill", "/T", "/F", "/PID", str(run.pid)], capture_output=True)
                else:
                    os.killpg(run.pid, signal.SIGKILL)
                run.wait()
        return code, log.read_text(encoding="utf-8", errors="replace"), round(time.monotonic() - start)

    def build(self, name, targets):
        return self.call(["lake", "build", *targets], f"{name}.txt")

    def says(self, name):
        """The same of the command for the programs of the cases. All that stands behind it has to be built."""
        return self.call(["lake", "env", "lean", "--run", MAIN, PROGRAMS], f"{name}.cases.txt")

    def cached(self):
        return {p for p in self.cache.rglob("*") if p.is_file()}

    def tries(self, mistake, as_it_is, targets):
        """What Lake gives with the mistake in and the last one out. What it has built then does not stay in the cache."""
        texts, kept = {file: as_it_is[file] for file in self.changed}, self.cached()
        for file, old, new in mistake.edits:
            texts[file] = texts.get(file, as_it_is[file]).replace(old.encode(), new.encode())
        for file, text in texts.items():
            (self.tree / file).write_bytes(text)
        self.changed = {file for file, _, _ in mistake.edits}
        built = self.build(mistake.name, targets)
        for path in self.cached() - kept:
            path.chmod(0o600)
            path.unlink()
        return built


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


def judge(code, said, base, now, kind, edited):
    """The checks that failed, the files that failed with them, and those with checks that were not built for that."""
    failed, built = {}, set()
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
    asked = now.paths.keys() if kind == "all" else frozenset().union(*map(now.behind, now.asked(kind)))
    missed = sorted(p for p in asked if p not in down | built and down & now.behind(p) and any(c.word in CHECKS for c in now.commands(p)))
    return list(failed.values()), down, missed


def result(code, failed, cases):
    kinds = {f[3] for f in failed}
    if kinds & {"value", "proof"} or cases:
        return "found"
    return "versions" if "versions" in kinds else "broken" if kinds or code != 0 else "green"


def told(entry):
    """A result in one line."""
    by = collections.Counter(f[3] for f in entry["failed"])
    parts = [entry["result"]]
    if by:
        parts.append(f"{', '.join(f'{k} {n}' for k, n in by.items())} in {', '.join(sorted({f[0] for f in entry['failed']}))}")
    if entry["cases"]:
        places = list(dict.fromkeys(name.partition(" | ")[0] for name, _, _ in entry["cases"]))
        parts.append(f"cases {', '.join(f'{k} {n}' for k, n in entry['cases_all'].items())} in {', '.join(places[:3])}{' and others' * (len(places) > 3)}")
    if entry["cases_lost"]:
        parts.append(f"refusals without a rule any more in {len(entry['cases_lost'])} cases{' or more' * (len(entry['cases_lost']) == MOST)}")
    if entry["not_reached"]:
        parts.append(f"{len(entry['not_reached'])} files with checks not reached")
    return "; ".join(parts)


def recorded():
    """The lines of the record. In a copy of the tree without Git, the next one that is brought there takes the place of the
    record, and a run that was broken off has not handed its lines over: what it wrote is put back from build/mutations."""
    lines, kept = (path.read_text(encoding="utf-8").splitlines() if path.exists() else [] for path in (RECORD, KEPT))
    left = [line for line in kept if line not in lines] if not (ROOT / ".git").exists() else []
    KEPT.unlink(missing_ok=True)
    for line in left:
        record(line)
    return lines + left


def record(line):
    for path in (RECORD, KEPT):
        with path.open("a", encoding="utf-8", newline="\n") as out:
            out.write(line + "\n")


def passes(copy, targets):
    code, said, seconds = copy.build(f"copy {copy.root.name} as it is", targets)
    print(f"copy {copy.root.name} as it is: {'passes' if code == 0 else 'FAILS'}, {seconds} s", flush=True)
    if code != 0:
        sys.exit(said[-3000:])


def run(chosen, again, kind, jobs):
    """The last line of the record for each mistake."""
    commit, held = version(), alone()
    first, *others = [Copy(n, held) for n in range(1, jobs + 1)]
    first.start()
    first.bring()
    base, programs = Lean(first.tree), Programs()
    own, proofs = (["+" + module(p) for p in base.asked(k)] for k in ("own", "proofs"))
    # The rules are built for all kinds, as the fingerprints ask Lean what they name.
    whole, targets = {"own": (own, own), "proofs": (own + proofs, proofs), "all": ([], [])}[kind]
    passes(first, whole)
    if kind != "proofs":
        programs.write(PROGRAMS)
        _, said, seconds = first.says("as it is")
        as_said = programs.read(said) or sys.exit(said[-3000:])
        print(f"the cases as it is: {sum(len(s.wrong) for s in as_said)} do not fit, {seconds} s", flush=True)
    entries = [json.loads(line) for line in recorded()]
    results, todo, waiting, done = {}, [], queue.SimpleQueue(), queue.SimpleQueue()
    for m in chosen:
        m.print = base.print(list(m.places(base)))
        # A line without `cases` is older than their use here.
        before = next((e for e in reversed(entries) if (e["name"], e["change"], e["rule_print"], e["targets"]) == (m.name, m.change, m.print, kind) and "cases" in e), None)
        if before and stands(before, base, programs) and not again:
            results[m] = before
            print(f"{m.name}: as at {before['commit']}, {told(before)}")
        else:
            todo.append(m)
            waiting.put(m)
    others = others[:max(0, len(todo) - 1)]
    for copy in others:
        copy.bring()
        copy.take(first)
        passes(copy, whole)
    as_it_is = {file: (first.tree / file).read_bytes() for m in todo for file, _, _ in m.edits}

    def shows(copy, m):
        """The result, the checks that failed, the cases that differ, those that say nothing any more, what was not reached, and the seconds."""
        code, said, seconds = copy.tries(m, as_it_is, targets)
        now, cases, lost = Lean(copy.tree), [], []
        failed, down, missed = judge(code, said, base, now, kind, copy.changed)
        if kind != "proofs" and (code is None or down & now.behind(MAIN)):
            missed.append("tests/cases")
        elif kind != "proofs":
            stopped, said, more = copy.says(m.name)
            seconds += more
            if stopped == 0 and (now_said := programs.read(said)):
                cases, lost = programs.differ(as_said, now_said, base)
            else:
                failed.append(["tests/cases", 0, None, "broken", None])
        return result(code, failed, cases), failed, cases, lost, missed, seconds

    def work(copy):
        try:
            while True:
                m = waiting.get_nowait()
                done.put((m, shows(copy, m)))
        except queue.Empty:
            pass
        except Exception as error:
            done.put((None, error))

    for copy in [first, *others]:
        threading.Thread(target=work, args=[copy], daemon=True).start()
    for _ in todo:
        m, shown_ = done.get()
        if m is None:
            raise shown_
        outcome, failed, cases, lost, missed, seconds = shown_
        results[m] = entry = {
            "at": datetime.datetime.now().astimezone().isoformat(timespec="seconds"), "commit": commit, "name": m.name, "rule": m.rule, "makes": m.makes,
            "wrong": m.wrong, "result": outcome, "failed": failed, "cases": cases[:MOST],
            "cases_all": collections.Counter(what for _, what, _ in cases), "cases_lost": lost[:MOST], "not_reached": missed, "seconds": seconds, "jobs": 1 + len(others),
            "on": f"{platform.system()}, {os.cpu_count()} threads", "targets": kind, "rule_print": m.print, "change": m.change}
        record(json.dumps(entry, ensure_ascii=False))
        print(f"{m.name}: {told(entry)}, {seconds} s", flush=True)
    for m in chosen if kind != "proofs" else []:
        if results[m]["result"] != "found":
            print(f"{m.name} is not found, and {programs.about(m.rule, as_said)}")
    return {m: results[m] for m in chosen}


def found_by(entry):
    """What found a mistake: a check in Lean, a case, or both. Otherwise the result."""
    if entry["result"] != "found":
        return entry["result"]
    kinds = {f[3] for f in entry["failed"]}
    lean = "a value in Lean" if "value" in kinds else "a proof in Lean" if "proof" in kinds else None
    return "found by " + " and ".join(filter(None, [lean, "a case" if entry["cases"] else None]))


def count(listed, results, rules):
    """How many of each batch were found and by what, and how many clauses have mistakes."""
    for batch in dict.fromkeys(m.batch for m in results):
        shows = collections.Counter(found_by(e) for m, e in results.items() if m.batch == batch)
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
    args.add_argument("--jobs", type=int, default=1, metavar="N", help="how many copies are built at a time")
    kind = args.add_mutually_exclusive_group()
    kind.add_argument("--proofs", action="store_const", dest="kind", const="proofs", default="own", help="build the proofs that no check imports, and nothing else")
    kind.add_argument("--full", action="store_const", dest="kind", const="all", help="build the default targets of lean/lakefile.toml")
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
    count(listed, run(chosen, args.again, args.kind, args.jobs), rules)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
