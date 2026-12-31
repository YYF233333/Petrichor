"""Compares what the compiler reports for the cases with their marks.

    python tests/cases/run.py [CASES] [--front DIR] [--program EXE] [--library LIB] [--parser] [--mutants [MOST]] [--pairs SEEDS] [--only TEXT] [--warnings] [--write FILE] [--against FILE] [--accept]

- CASES is the folder with the cases (its README.md says what a mark is), this one
  without it. It can be that of another worktree.
- --program names the `case_reports` that every program goes through, in one process.
  Without it that is the one that `scons case_reports` builds in this tree. It can be
  that of another worktree.
- --library names the Lean library that checks the programs as for the editor. Without it
  that is the one that `scons lean_library` builds in this tree. It can be that of
  another worktree.
- --parser does without the library: only the parser in C++ speaks, and all other marks wait.
- --mutants takes the programs that mutants.py makes, at most MOST from each one (20).
- --pairs takes the programs that pairs.py makes from the seeds 1 to SEEDS. In them the
  compiler may report that a constant always fails, and nothing else.
- --only takes the programs with TEXT in their names, and shows all that is reported
  for them.
- --full keeps every unmatched diagnostic in the log, including those beyond the preview.
- --warnings lists the warnings and hints without a mark, which are no failure.
- --write lists the marks with how each has come out, and --against compares them with
  such a list of another revision, one by one (states.py).
- --accept writes what the compiler does not support to gaps.txt.

What is counted, by the part of the checker that answers for the mark:

- found: a report of the code, whose position lies in the piece;
- elsewhere: a report on the same line, at another place or with another code;
- missed: no report on the line;
- hidden: no report, where the check of the program did not get as far. The file has a
  syntax error, the program something that the compiler does not support, or the scene
  something that was not looked at;
- waiting: the requested run omits the checker or scenes;
- too much: an error without a mark. In a program without marks every error is.

A mark elsewhere or missed and an error too much fail a full check. With --parser,
marks that wait are counted separately. A missing implementation is a gap in the
checker and cannot establish that a program is illegal: an error that begins with
`[unsupported]` answers for no mark. gaps.txt has how often each of them comes in a full
run, and how many marks are hidden. Any other number fails too, so nothing new can hide
there and what is done has to go. What the check could not look at in a scene is listed,
and answers for no mark either.

The parser in C++ and the one in Lean both have to refuse what a mark for the parser is
at. The first says which mistake it is, and is held to the code and the place. The second
says `syntax` in that line, or in the next one where only that shows it: `@export` alone
can go on.

A syntax error hides the marks behind it in its file. recovery.txt has what the check says of
such a file without the lines at fault. Each run but one with --parser, --mutants or --pairs
holds that to a check of a copy with these lines blank, under the name recovery/PROGRAM: a
report that is recorded there has to come with its bytes, severity and code. Any other error
without a mark is one too much. A mark that recovery.txt does not have counts in the program
as written alone, and what the compiler does not support is listed as a gap.

Which part a mark is of follows from the rules in the case's title and the code, by the
tables `diagnostics.txt` and `parts.txt` in DIR (tests/front). They leave several parts
where a rule shows only by an error of another one, as an inferred type does by a value
that does not fit. Only a run of the relevant part can answer for a mark.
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
sys.path.insert(0, str(ROOT / "src" / "admit"))
import lean_library

PROGRAM = ROOT / "tests" / "compiler" / "bin" / ("case_reports.exe" if sys.platform == "win32" else "case_reports")
LIBRARY = ROOT / "tests" / "exec" / "project" / "bin" / lean_library.file_name({"win32": "windows", "darwin": "macos"}.get(sys.platform, "linux"), lean_library.host_arch())
STATES = ("found", "elsewhere", "missed", "hidden", "waiting")
SECONDS = 600
ENDS = 10  # So often a process can end early before the run gives up.

File = collections.namedtuple("File", "path bytes line source")  # `line` is that of its first line in `source`.
Project = collections.namedtuple("Project", "name files marks other", defaults=((),))  # A report may answer an `other` mark, and none has to.
Mark = collections.namedtuple("Mark", "path line begin end code rules piece recorded", defaults=(None,))  # The columns are in bytes. `recorded` is the severity and span in recovery.txt.
Report = collections.namedtuple("Report", "path line column severity code text span")  # `span` is in the bytes of the file, or None.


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


def marked_bytes(file, mark):
    start = sum(map(len, file.bytes.split(b"\n")[:mark.line - 1])) + mark.line - 1
    if mark.line == 1 and file.bytes.startswith(b"\xef\xbb\xbf"):
        start += 3
    return start + mark.begin, start + mark.end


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


def recovered(programs):
    """A copy of each program in recovery.txt without its syntax errors, and the reports recorded for it."""
    named, projects = {p.name: p for p in programs}, []
    for section in re.split(r"^## ", (index.HERE / "recovery.txt").read_text(encoding="utf-8"), flags=re.M)[1:]:
        head, *rows = section.splitlines()
        name, blank = re.fullmatch(r"(\S+)\.pet, lines? ([\d, ]+) blank", head).groups()
        blank = {int(n) for n in blank.split(", ")}
        file, *lib = named[name].files
        text = b"\n".join(b" " * len(line) if n in blank else line for n, line in enumerate(file.bytes.split(b"\n"), 1))
        marks, other = [], [m for m in named[name].marks if m.line not in blank]
        for row in rows:
            if row and not row.startswith("#"):
                line, column, begin, end, severity, code, piece = re.fullmatch(r" +(\d+):(\d+) +\[(\d+),(\d+)\) +(?:(warning|hint) )?(\w+) +(.+)", row).groups()
                at = int(column) - 1
                mark = Mark(file.path, int(line), at, at + len(piece.encode()), code, (), piece)
                if own := next((m for m in other if m._replace(rules=()) == mark), None):
                    other.remove(own)
                marks.append((own or mark)._replace(recorded=(severity or "error", (int(begin), int(end)))))
        projects.append(Project(f"recovery/{name}", [file._replace(bytes=text, source=f"recovery/{name}.pet"), *lib], marks, other))
    return projects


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
    return answers(report) and report.code == "const_fails" and report.line > 0 and project.files[0].bytes.splitlines()[report.line - 1].startswith(b"const C")


# The reports.


def answers(report):
    """Whether it says something of the source, and not that the compiler does not support or did not check something."""
    return report.severity != "gap" and not report.text.startswith("[unsupported] ")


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


def placed(project, path, begin, stop, severity, code, text):
    if begin == "-":
        return Report(path, 0, 0, severity, code, text, None)  # No mark is in line 0.
    # The language's own declarations are in a file of the compiler.
    data = next((f.bytes for f in project.files if f.path == path), b"")
    starts = [0, *(m.end() for m in re.finditer(b"\n", data))]
    line = bisect.bisect_right(starts, int(begin))
    # A byte order mark is no part of the first line.
    skipped = 3 if line == 1 and data.startswith(b"\xef\xbb\xbf") else 0
    start = starts[line - 1] + skipped
    # What is wrong at the end of a line lies in a piece that ends there.
    end = len(data[start:].split(b"\n", 1)[0].rstrip(b"\r"))
    return Report(path, line, min(int(begin) - start, max(end - 1, 0)), severity, code, text, (int(begin), int(stop)))


# The parts.


class Parts:
    def __init__(self, folder, runs):
        self.runs = runs
        codes, rules = (folder / "diagnostics.txt").read_text(encoding="utf-8").split("## Rules", 1)
        cells = lambda text, n: [c for l in text.splitlines() if not l.startswith("#") and len(c := [x.strip() for x in l.split(" | ")]) == n]
        self.finders = {c[0]: set(c[2].split(", ")) for c in cells(codes, 6)}
        parts = cells((folder / "parts.txt").read_text(encoding="utf-8"), 3)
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

# The comparison.


def names_of(project, places):
    """The name of each (path, line, what): the file, the title of the case above it, what, and the line of code.

    A second one with all the same has a number, in the order of the text."""
    files, names, times = {f.path: f for f in project.files}, [], collections.Counter()
    for path, line, what in places:
        file = files.get(path)
        above = file.bytes.decode(errors="replace").splitlines()[:line] if file else []
        # The same line in different mutations can fail independently.
        source = file.source.removesuffix(".pet") if file else path
        title = next((m[1] for l in reversed(above) if (m := re.fullmatch(rf"#> (?:(?:{index.ADDRESS} ?)+|{index.GODOT}): (.+)", l))), "")
        name = f"{source}{': ' + title if title else ''} | {what} | {above[-1].strip() if above else ''}"
        times[name] += 1
        names.append(name + (f" ({times[name]})" if times[name] > 1 else ""))
    return names


def compare(project, reports, parts, r_count, r_wrong, r_states):
    """Counts by (part, state), and puts what is wrong into r_wrong as (source:line, mark, reports, name).

    r_states gets how each mark has come out, by its name, and each error without a mark."""
    where = lambda path, line: next((f"{f.source}:{f.line + line - 1}" if line else f.source for f in project.files if f.path == path), path)
    left = list(reports)

    def add(kind, at, mark, near, name):
        r_wrong[kind].append((at, mark, near, name))
        if kind != "waiting" or r_states.get(name, "found") == "found":
            r_states[name] = kind

    def fits(m, r):
        at = m.recorded == (r.severity, r.span) if m.recorded else m.begin <= r.column < m.end
        return answers(r) and m.path == r.path and m.line == r.line and at and m.code == r.code

    full = parts.runs != {"parser"}
    syntax = {r.path for r in reports if r.code == "syntax"}
    broken = syntax | {r.path for r in reports if r.severity == "gap"}
    unsupported = any(r.severity == "error" and not answers(r) for r in reports)
    refuses = lambda m, r: full and r.code == "syntax" and "parser" in parts.finders.get(m.code, ()) and m.path == r.path and 0 <= r.line - m.line <= 1
    missing = []
    for mark, name in zip(project.marks, names_of(project, [(m.path, m.line, m.code) for m in project.marks])):
        report = next((r for r in left if fits(mark, r) or refuses(mark, r)), None)
        if report:
            left.remove(report)
            r_count[name_of(parts.of(mark)), "found"] += 1
            r_states.setdefault(name, "found")
        else:
            missing.append((mark, name))
    for mark in project.other:
        if report := next((r for r in left if fits(mark, r)), None):
            left.remove(report)
    for mark, name in missing:
        near = [r for r in left if answers(r) and (r.path, r.line) == (mark.path, mark.line) and r.severity == "error"]
        near = [r for r in near if r.code == mark.code] or [r for r in near if mark.begin <= r.column < mark.end] or near
        answer = parts.of(mark)
        scene = mark.path.endswith((".tscn", ".tres", ".godot"))
        waits = "scenes" not in parts.runs if scene else not full and answer != {"parser"}
        hidden = full and (mark.path in broken or unsupported)
        state = "elsewhere" if near else "waiting" if waits else "hidden" if hidden else "missed"
        r_count[name_of(answer), state] += 1
        if near:
            left.remove(near[0])
        add(state, where(mark.path, mark.line), f"{mark.code} at `{mark.piece}`", near[:1], name)
        if state == "hidden":
            r_wrong["hidden_gap"].append(f"marks behind a syntax error in {project.name.split(':')[0]}" if mark.path in syntax else f"hidden: {name}")
    errors = [r for r in left if r.severity == "error"]
    for r, name in zip(errors, names_of(project, [(r.path, r.line, f"{r.code or 'no code'} without a mark") for r in errors])):
        add("too much" if answers(r) else "gap", where(r.path, r.line), "", [r], name)
    for r in left:
        if r not in errors:
            r_wrong["without a mark" if answers(r) else "not looked at"].append((where(r.path, r.line), "", [r], ""))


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
    options.add_argument("--full", action="store_true")
    options.add_argument("--write", type=pathlib.Path)
    options.add_argument("--against", type=pathlib.Path)
    options.add_argument("--accept", action="store_true")
    given = options.parse_args()
    if not given.parser and not given.library.is_file():
        print(f"{given.library} is not there: build it with `scons lean_library`, or give --parser to try the parser alone")
        return 1
    global index
    sys.path.insert(0, str(given.cases.resolve()))
    import index

    if given.pairs:
        made = paired(given.pairs)
    elif given.mutants is not None:
        made = mutated(given.mutants)
    else:
        made = list(cases())
        made += [] if given.parser else recovered(made)
    projects = [p for p in made if not given.only or given.only in p.name]
    if not projects:
        print("no such program")
        return 1
    count, wrong, ended = collections.Counter(), collections.defaultdict(list), []
    command = [given.program.resolve()]
    if not given.parser:
        command.append(given.library.resolve())
    reports, runs = reports_of(projects, command, ended)
    if given.pairs:
        reports = {p.name: [r for r in reports[p.name] if not refused(p, r)] for p in projects if p.name in reports}
    parts, came_out = Parts(given.front, runs), {}
    for project in projects:
        if project.name in reports:
            compare(project, reports[project.name], parts, count, wrong, came_out)
            for r in reports[project.name] if given.only else []:
                print(f"{project.name} {r.path}:{r.line}:{r.column + 1} {r.severity} {r.code}: {r.text}")

    for kind, what in (("elsewhere", "a report at another place or of another code"), ("missed", "no report"),
                       ("too much", "an error without a mark"), ("hidden", "not looked at"), ("gap", "not supported"),
                       ("not looked at", "in a scene"), ("without a mark", "warnings and hints")):
        if kind == "without a mark" and not given.warnings:
            continue
        lines = [f"{at}" + (f" {mark}" if mark else "") + "".join(f"{', but' if mark else ''} {r.code or 'no code'} at column {r.column + 1}: {r.text}" for r in near) for at, mark, near, _ in wrong[kind]]
        states.show(f"{kind}: {what}", lines, full=given.full)
    for project, why in ended:
        print(f"\nthe program ended in {project.name}: {why}")
    if recorded := sum(len(p.marks) for p in projects if p.name.startswith("recovery/")):
        states_of = collections.Counter(state for name, state in came_out.items() if name.startswith("recovery/"))
        print(f"\nrecovery.txt: {states_of['found']} of {recorded} recorded reports are the same, {states_of['too much']} errors too much")

    print(f"\n{'':14}" + "".join(f"{s:>10}" for s in STATES))
    for part in sorted({p for p, _ in count}, key=lambda p: (p != "parser", p)):
        print(f"{part:14}" + "".join(f"{count[part, s] or '-':>10}" for s in STATES))
    total = {s: sum(n for (_, state), n in count.items() if state == s) for s in STATES}
    print(f"{'all':14}" + "".join(f"{total[s]:>10}" for s in STATES))
    unmarked = sum(not p.marks for p in projects)
    if len(reports) + len(ended) < len(projects):
        print(f"{len(projects) - len(reports) - len(ended)} programs were not run, as the program ended {len(ended)} times")
    much = len(wrong["too much"])
    lacking = collections.Counter(near[0].text for _, _, near, _ in wrong["gap"])
    print(f"{len(projects)} programs, {unmarked} without marks; {much} errors too much, {lacking.total()} gaps")
    if given.write:
        states.write(given.write, came_out)
    if given.against:
        states.against(given.against, came_out)
    failed = ended or much or total["elsewhere"] or total["missed"] or (total["waiting"] and not given.parser)
    if not given.only and not given.parser:
        kind = f"pairs {given.pairs}" if given.pairs else f"mutants {given.mutants}" if given.mutants is not None else "cases"
        failed |= not states.gaps(kind, lacking + collections.Counter(wrong["hidden_gap"]), given.accept)
    return int(bool(failed) or len(reports) != len(projects))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
