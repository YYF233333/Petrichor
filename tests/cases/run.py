"""Compares what the compiler reports for the cases with their marks.

    python tests/cases/run.py [CASES] [--front DIR] [--program EXE] [--library LIB] [--parser] [--mutants [MOST]] [--pairs SEEDS] [--only TEXT] [--warnings] [--accept] [--write FILE] [--against FILE]

- CASES is the folder with the cases (its README.md says what a mark is), this one
  without it. It can be that of another worktree.
- --program names the `case_reports` that every program goes through, in one process.
  Without it that is the one that `scons case_reports` builds in this tree. It can be
  that of another worktree.
- --library names the Lean library that finds all but the parser's errors. Without it
  that is the one that `scons lean_library` builds in this tree. It can be that of
  another worktree.
- --parser does without the library: only the parser speaks, and all other marks wait.
- --mutants takes the programs that mutants.py makes, at most MOST from each one (20).
- --pairs takes the programs that pairs.py makes from the seeds 1 to SEEDS. In them the
  compiler may report that a constant always fails, and nothing else.
- --only takes the programs with TEXT in their names, and shows all that is reported
  for them.
- --warnings lists the warnings and hints without a mark, which are no failure.
- --write lists the marks with how each has come out, and --against compares them with
  such a list of another revision, one by one (states.py).

What is counted, by the part of the checker that answers for the mark:

- found: a report of the code, whose position lies in the piece;
- elsewhere: a report on the same line, at another place or with another code;
- missed: no report on the line, though what it needs is written;
- waiting: no report, and a part that it needs is not written yet;
- too much: an error without a mark. In a program without marks every error is.

OPEN lists each mark that is not found, and each error without a mark, by the file, the
title of its case, the code and the line of code. The run fails with whatever is not in
it, so that a mark that was found cannot begin to wait unseen, and with whatever is gone
from it. --accept says the same and writes it anew; its diff is what a change has repaired, and what it has
lost. The pairs have lines of their own there, for the seeds that a run takes. The run of
the mutants, of some programs or of the parser alone takes what waits as it is.

Which part a mark is of follows from the rules in the case's title and the code, by the
tables `diagnostics.txt` and `parts.txt` in DIR (tests/front). They leave several parts
where a rule shows only by an error of another one, as an inferred type does by a value
that does not fit. A missing mark is waiting

- if none of its parts is written, which parts.txt says by `(done)`;
- or if the program has an error `internal` with the text `PART: not written yet`,
  with which the checker says that it had to leave something out. Such an error is
  never too much, and any other `internal` is. For a mark all of whose parts are
  written, only one on the same line counts, or that of the file (`files`) if the mark
  is in the body of a function or among the arguments of an annotation;
- or if it is in a scene, a resource or project.godot, and `case_reports` does not say
  that it runs `scenes`.
"""

import argparse
import bisect
import collections
import pathlib
import re
import subprocess
import sys
import tempfile

import states

ROOT = pathlib.Path(__file__).resolve().parents[2]
PROGRAM = ROOT / "tests" / "compiler" / "bin" / ("case_reports.exe" if sys.platform == "win32" else "case_reports")
LIBRARY = ROOT / "tests" / "exec" / "project" / "bin" / ("petrichor_admit.windows.x86_64.dll" if sys.platform == "win32" else "libpetrichor_admit.linux.x86_64.so")
STATES = ("found", "elsewhere", "missed", "waiting")
LEFT_OUT = re.compile(r"could not compile (\w+): not written yet\.")
SECONDS = 600
OPEN = pathlib.Path(__file__).parent / "open.txt"
ENDS = 10  # So often a process can end early before the run gives up.

File = collections.namedtuple("File", "path bytes line source")  # `line` is that of its first line in `source`.
Project = collections.namedtuple("Project", "name files marks")
Mark = collections.namedtuple("Mark", "path line begin end code rules piece")  # The columns are in bytes.
Report = collections.namedtuple("Report", "path line column severity code text")


# The programs.


def marks_in(path, text, encoding, sign, rules):
    found = []
    for number, line in enumerate(text.splitlines(), 1):
        title = re.match(rf"#> ((?:{index.ADDRESS} ?)+):", line)
        rules = title[1].split() if title else rules
        if sign not in line:
            continue
        code, *marks = line.split(sign)
        for name, piece in (index.REFUSAL.fullmatch(m.strip()).groups() for m in marks):
            word = re.escape(piece)
            at = re.search((r"(?<!\w)" if re.match(r"\w", piece) else "") + word + (r"(?!\w)" if re.search(r"\w$", piece) else ""), code)
            begin = len(code[:at.start()].encode(encoding))
            found.append(Mark(path, number, begin, begin + len(piece.encode(encoding)), name, tuple(rules), piece))
    return found


def written(text):
    """The bytes of a program as a line below its title asks for them, and their encoding."""
    asked = {line for line in text.splitlines() if line.startswith("#> written ")}
    if "#> written with CR LF" in asked:
        return b"\xef\xbb\xbf" + text.replace("\n", "\r\n").encode(), "utf-8"
    encoding = "latin-1" if "#> written in Latin-1" in asked else "utf-8"
    return text.encode(encoding), encoding


def script(path, text, line, source, rules=()):
    data, encoding = written(bare(text, "#!"))
    return File(path, data, line, source), marks_in(path, text, encoding, "#!", rules)


def bare(text, sign):
    """Without the marks, whose quotes would close a string that the program leaves open."""
    return re.sub(rf"  {sign} .*", "", text)


def cases():
    lib = [File(f"lib/{p.name}", p.read_bytes(), 1, f"lib/{p.name}") for p in sorted((index.HERE / "lib").glob("*.pet"))]
    folders = {}
    for path in index.files():
        source, key = path.relative_to(index.HERE).as_posix(), index.program(path)
        if path.parent.name == "lib":
            continue
        if key != path:
            folders.setdefault(key, []).append(path)
            continue
        parts = index.parts(path)
        line = path.read_text(encoding="utf-8").count("\n") - sum(text.count("\n") for _, text in parts) + 1
        for key, text in parts:
            file, marks = script(path.name, text, line, source)
            yield Project(source.removesuffix(".pet") + (f"#{key[1]}" if isinstance(key, tuple) else ""), [file, *lib], marks)
            line += text.count("\n")
    for folder, scripts in folders.items():
        files, marks, name = list(lib), [], folder.relative_to(index.HERE).as_posix()
        titles = {a for p in scripts for l in re.findall(rf"^#> ((?:{index.ADDRESS} ?)+):", p.read_text(encoding="utf-8"), re.M) for a in l.split()}
        for path in sorted(p for p in folder.rglob("*") if p.is_file()):
            own, source = path.relative_to(folder).as_posix(), path.relative_to(index.HERE).as_posix()
            if path in scripts:
                file, some = script(own, path.read_text(encoding="utf-8"), 1, source, sorted(titles))
            else:
                file, some = File(own, path.read_bytes(), 1, source), []
                if path in index.scenes():
                    text = path.read_text(encoding="utf-8")
                    file, some = file._replace(bytes=bare(text, ";!").encode()), marks_in(own, text, "utf-8", ";!", sorted(titles))
            files.append(file)
            marks += some
        yield Project(name, files, marks)


def mutated(most):
    import mutants

    for project in cases():
        path = index.HERE / f"{project.name}.pet"
        if path.exists() and mutants.taken(path):
            for n, (text, _) in enumerate(mutants.variants(path.read_text(encoding="utf-8"), most)):
                file, marks = script(path.name, text, 1, f"{project.name}+{n}")
                # The rules in the titles have nothing to do with the mistakes.
                yield Project(f"{project.name}+{n}", [file, *project.files[1:]], [m._replace(rules=()) for m in marks])


def paired(seeds):
    import pairs

    for seed in range(1, seeds + 1):
        yield Project(f"pairs/{seed}", [File("pairs.pet", pairs.program(str(seed), pairs.make(seed)).encode(), 1, f"pairs/{seed}")], [])


def refused(project, report):
    """Whether it is only that the constant of a pair always fails."""
    return report.code == "const_fails" and project.files[0].bytes.splitlines()[report.line - 1].startswith(b"const C")


# The reports.


def blob(project):
    """As case_reports reads it."""
    files = (f"file {len(f.bytes)} {f.path}\n".encode() + f.bytes + b"\n" for f in project.files)
    return f"project {project.name}\n".encode() + b"".join(files)


def reports_of(projects, command, r_ended):
    """name -> its reports. Where a process ends early goes into r_ended, and another one takes the rest."""
    found, runs, left = {}, set(), list(projects)
    while left:
        with tempfile.TemporaryDirectory() as folder:
            into, out = pathlib.Path(folder, "projects"), pathlib.Path(folder, "reports")
            into.write_bytes(b"".join(map(blob, left)))
            with out.open("wb") as f:
                try:
                    # The program looks for the description of the engine from the root of the repository.
                    process = subprocess.run([command[0], into, *command[1:]], stdout=f, stderr=subprocess.PIPE, timeout=SECONDS, cwd=ROOT)
                    why = f"exit code {process.returncode} {process.stderr.decode(errors='replace').strip()}"
                except subprocess.TimeoutExpired:
                    why = f"no end after {SECONDS} s"
            some, done = collections.defaultdict(list), set()
            for line in out.read_bytes().decode(errors="replace").split("\n"):
                kind, *fields = line.split("\t")
                if kind == "runs":
                    runs = set(fields)
                elif kind == "done":
                    done.add(fields[0])
                elif kind == "report" and len(fields) == 7:
                    some[fields[0]].append(fields[1:])
        for p in left:
            if p.name in done:
                found[p.name] = [placed(p, *fields) for fields in some[p.name]]
        left = [p for p in left if p.name not in done]
        if left:
            r_ended.append((left[0], why))
            left = left[1:] if len(r_ended) < ENDS else []
    return found, runs


def placed(project, path, begin, _, severity, code, text):
    # The language's own declarations are in a file of the compiler.
    data = next((f.bytes for f in project.files if f.path == path), b"")
    starts = [0, *(m.end() for m in re.finditer(b"\n", data))]
    line = bisect.bisect_right(starts, int(begin))
    # A byte order mark is no part of the first line.
    skipped = 3 if line == 1 and data.startswith(b"\xef\xbb\xbf") else 0
    start = starts[line - 1] + skipped
    # What is wrong at the end of a line lies in a piece that ends there.
    end = len(data[start:].split(b"\n", 1)[0].rstrip(b"\r"))
    return Report(path, line, min(int(begin) - start, max(end - 1, 0)), severity, code, text)


# The parts.


class Parts:
    def __init__(self, folder, runs):
        self.runs = runs
        codes, rules = (folder / "diagnostics.txt").read_text(encoding="utf-8").split("## Rules", 1)
        cells = lambda text, n: [c for l in text.splitlines() if not l.startswith("#") and len(c := [x.strip() for x in l.split(" | ")]) == n]
        self.finders = {c[0]: set(c[2].split(", ")) for c in cells(codes, 6)}
        parts = cells((folder / "parts.txt").read_text(encoding="utf-8"), 3)
        self.written = {p for p, table, what in parts if table not in ("d", "q", "m") and "(done)" in what} if runs != {"parser"} else set()
        given = [(p, *name.partition(" ")[::2]) for p, table, names in parts if table == "d" for name in names.split(", ")]
        self.lines = []
        for c in cells(rules.split("## No diagnostic")[0], 4):
            fit = [g for g in given if (c[0] + ".").startswith(g[1] + ".") and g[2] in " | ".join(c)]
            best = max(((bool(g[2]), len(g[1])) for g in fit), default=None)
            self.lines.append((c[0], set(c[2].split(", ")), {g[0] for g in fit if (bool(g[2]), len(g[1])) == best}))

    def of(self, mark):
        """The parts that can answer for a mark: one, if the tables are clear about it."""
        finders = self.finders.get(mark.code, set())
        if finders == {"parser"}:
            return {"parser"}
        own = lambda rule: any(re.match(re.escape(rule) + r"(?!\d)", r) for r in mark.rules)
        of_code = [(rule, parts) for rule, codes, parts in self.lines if mark.code in codes]
        found = {p for rule, parts in of_code if own(rule) for p in parts} or {p for _, parts in of_code for p in parts}
        return found | ({"parser"} if "parser" in finders else set())

    def there(self, answer):
        """Whether one of these parts of the checker is written, or the parser alone answers."""
        return bool(answer & self.written) or answer == {"parser"}


# The comparison.


def names_of(project, places):
    """The name of each (path, line, what): the file, the title of the case above it, what, and the line of code.

    A second one with all the same has a number, in the order of the text."""
    files, names, times = {f.path: f for f in project.files}, [], collections.Counter()
    for path, line, what in places:
        file = files.get(path)
        above = file.bytes.decode(errors="replace").splitlines()[:line] if file else []
        # A program with planted mistakes has the name of its case and a number.
        source = re.sub(r"(\.pet)?(\+\d+)?$", "", file.source) if file else path
        title = next((m[1] for l in reversed(above) if (m := re.fullmatch(rf"#> (?:(?:{index.ADDRESS} ?)+|{index.GODOT}): (.+)", l))), "")
        name = f"{source}{': ' + title if title else ''} | {what} | {above[-1].strip() if above else ''}"
        times[name] += 1
        names.append(name + (f" ({times[name]})" if times[name] > 1 else ""))
    return names


def compare(project, reports, parts, r_count, r_wrong, r_states):
    """Counts by (part, state), and puts what is wrong into r_wrong as (source:line, mark, reports, name).

    r_states gets how each mark has come out, by its name, and each error without a mark."""
    where = lambda path, line: next((f"{f.source}:{f.line + line - 1}" for f in project.files if f.path == path), path)
    gaps = [(m[1], r) for r in reports if r.code == "internal" and (m := LEFT_OUT.search(r.text))]
    left = [r for r in reports if r.code != "internal" or not LEFT_OUT.search(r.text)]

    def add(kind, at, mark, near, name):
        r_wrong[kind].append((at, mark, near, name))
        # Several mutants of a program have marks of the same name.
        if kind != "waiting" or r_states.get(name, "found") == "found":
            r_states[name] = kind

    fits = lambda m, r: m.path == r.path and m.line == r.line and m.begin <= r.column < m.end and m.code == r.code
    missing = []
    for mark, name in zip(project.marks, names_of(project, [(m.path, m.line, m.code) for m in project.marks])):
        report = next((r for r in left if fits(mark, r)), None)
        if report:
            left.remove(report)
            r_count[name_of(parts.of(mark)), "found"] += 1
            r_states.setdefault(name, "found")
        else:
            missing.append((mark, name))
    for mark, name in missing:
        near = [r for r in left if (r.path, r.line) == (mark.path, mark.line) and r.severity == "error"]
        near = [r for r in near if r.code == mark.code] or [r for r in near if mark.begin <= r.column < mark.end] or near
        answer = parts.of(mark)
        if mark.path.endswith((".tscn", ".tres", ".godot")) and "scenes" not in parts.runs:
            waits = True
        elif answer <= parts.written:
            waits = any(in_body(project, mark) if part == "files" else r.line == mark.line for part, r in gaps if r.path == mark.path)
        else:
            waits = not parts.there(answer) or gaps and answer != {"parser"}
        state = "elsewhere" if near else "waiting" if waits else "missed"
        r_count[name_of(answer), state] += 1
        if near:
            left.remove(near[0])
        add(state, where(mark.path, mark.line), f"{mark.code} at `{mark.piece}`", near[:1], name)
    errors = [r for r in left if r.severity == "error"]
    for r, name in zip(errors, names_of(project, [(r.path, r.line, f"{r.code or 'no code'} without a mark") for r in errors])):
        add("too much", where(r.path, r.line), "", [r], name)
    for r in left:
        if r.severity != "error":
            r_wrong["without a mark"].append((where(r.path, r.line), "", [r], ""))
    return {part for part, _ in gaps}


def in_body(project, mark):
    """Whether a mark is in the body of a function or an accessor, or an argument of an annotation."""
    lines = next(f.bytes for f in project.files if f.path == mark.path).decode(errors="replace").splitlines()
    line, depth = lines[mark.line - 1], lambda l: len(l) - len(l.lstrip())
    for own in re.finditer(r"@\w+\([^)]*\)|\bfunc\b.*?\)(?: -> [^:]+)?:(?=.*\S)", line):
        if mark.begin >= (own.start() + own[0].index("(") if own[0][0] == "@" else own.end()):
            return own[0][0] != "@" or mark.begin < own.end()
    indent = depth(line)
    for above in reversed(lines[:mark.line - 1]):
        if above.strip() and depth(above) < indent:
            if re.search(r"\bfunc\b.*:\s*(#.*)?$|^\s*(get|set\(.*\)):", above):
                return True
            indent = depth(above)
    return False


def name_of(parts):
    return next(iter(parts)) if len(parts) == 1 else "several" if parts else "none"


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("cases", nargs="?", type=pathlib.Path, default=pathlib.Path(__file__).parent)
    options.add_argument("--front", type=pathlib.Path, default=ROOT / "tests" / "front")
    options.add_argument("--program", type=pathlib.Path, default=PROGRAM)
    options.add_argument("--library", type=pathlib.Path, default=LIBRARY)
    options.add_argument("--parser", action="store_true")
    options.add_argument("--mutants", nargs="?", type=int, const=20)
    options.add_argument("--pairs", type=int)
    options.add_argument("--only")
    options.add_argument("--warnings", action="store_true")
    options.add_argument("--accept", action="store_true")
    options.add_argument("--write", type=pathlib.Path)
    options.add_argument("--against", type=pathlib.Path)
    given = options.parse_args()
    if not given.parser and not given.library.is_file():
        print(f"{given.library} is not there: build it with `scons lean_library`, or give --parser to try the parser alone")
        return 1
    global index
    sys.path.insert(0, str(given.cases.resolve()))
    import index

    made = paired(given.pairs) if given.pairs else cases() if given.mutants is None else mutated(given.mutants)
    projects = [p for p in made if not given.only or given.only in p.name]
    if not projects:
        print("no such program")
        return 1
    count, wrong, ended = collections.Counter(), collections.defaultdict(list), []
    reports, runs = reports_of(projects, [given.program.resolve(), *([] if given.parser else [given.library.resolve()])], ended)
    if given.pairs:
        reports = {p.name: [r for r in reports[p.name] if not refused(p, r)] for p in projects if p.name in reports}
    parts, waits, came_out = Parts(given.front, runs), collections.Counter(), {}
    for project in projects:
        if project.name in reports:
            waits.update(compare(project, reports[project.name], parts, count, wrong, came_out))
            for r in reports[project.name] if given.only else []:
                print(f"{project.name} {r.path}:{r.line}:{r.column + 1} {r.severity} {r.code}: {r.text}")

    whole = given.mutants is None and not (given.pairs or given.only or given.parser)
    listed = states.read(OPEN)
    # What this run says something about: the pairs of the seeds that it takes, or all but the pairs.
    seeds = {f"pairs/{n}" for n in range(1, (given.pairs or 0) + 1)}
    mine = lambda name: name.split(" | ")[0] in seeds if given.pairs else not name.startswith("pairs/")
    now = {name: state for name, state in came_out.items() if state != "found"}
    changed = [c for c in states.changes({n: state for n, state in listed.items() if mine(n)}, now) if whole or given.pairs or c[2]]
    # Without all cases, what only waits is of no account.
    fresh = {name for name, was, is_ in changed if is_ and (whole or is_ != "waiting")}
    if given.mutants is not None:
        # A mistake may be planted in the line of one that is known.
        by_code = lambda name: name.split(" | ")[:2]
        listed_so = [by_code(name) for name in listed]
        fresh = {name for name in fresh if by_code(name) not in listed_so}
    known = sum(state != "waiting" for state in now.values()) - sum(now[name] != "waiting" for name in fresh)

    for kind, what in ("waiting", f"found before or new, and not in {OPEN.name}"), ("elsewhere", "a report at another place or of another code"), ("missed", "no report"), ("too much", "an error without a mark"), ("without a mark", "warnings and hints"):
        found = [w for w in wrong[kind] if w[3] in fresh] if kind != "without a mark" else wrong[kind] if given.warnings else []
        states.show(f"{kind}: {what}", [f"{at}" + (f" {mark}" if mark else "") + "".join(f"{', but' if mark else ''} {r.code or 'no code'} at column {r.column + 1}: {r.text}" for r in near) for at, mark, near, _ in found])
    gone = [name for name, _, is_ in changed if is_ is None]
    states.show(f"found now, or gone, and still in {OPEN.name}: take them out with --accept", gone)
    for project, why in ended:
        print(f"\nthe program ended in {project.name}: {why}")

    print(f"\n{'':14}" + "".join(f"{s:>10}" for s in STATES))
    for part in sorted({p for p, _ in count}, key=lambda p: (p != "parser", p not in parts.written, p)):
        print(f"{part:14}" + "".join(f"{count[part, s] or '-':>10}" for s in STATES))
    total = {s: sum(n for (_, state), n in count.items() if state == s) for s in STATES}
    print(f"{'all':14}" + "".join(f"{total[s]:>10}" for s in STATES))
    unmarked = sum(not p.marks for p in projects)
    if len(reports) + len(ended) < len(projects):
        print(f"{len(projects) - len(reports) - len(ended)} programs were not run, as the program ended {len(ended)} times")
    much = sum(name in fresh for *_, name in wrong["too much"])
    print(f"{len(projects)} programs, {unmarked} without marks; {much} errors too much" + (f"; {known} known from {OPEN.name}" if known else ""))
    if given.write:
        states.write(given.write, came_out)
    if given.against:
        states.against(given.against, came_out)
    if waits:
        print("programs with something left out, by the part that is not written:", ", ".join(f"{p} {n}" for p, n in waits.most_common()))
    if given.accept:
        if not (whole or given.pairs and not given.only) or ended:
            print("--accept wants a run of all cases, or of the pairs, that comes to its end")
            return 1
        listed = {name: state for name, state in listed.items() if not mine(name)} | now
        states.write(OPEN, listed, "The marks that the checker does not find yet, and what it reports without one. Made by `python tests/cases/run.py --accept`.")
        return 0
    return 1 if fresh or gone or ended else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
