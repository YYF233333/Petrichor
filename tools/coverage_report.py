"""Lists the code under a directory that no test reaches, from the coverage
that `llvm-cov export -format=text` writes: measurement I of the compiler's
rewrite, which Nightly's coverage job makes (.github/workflows/nightly.yml).

Usage:
    python tools/coverage_report.py <export.json> --root <directory> --out <report.md> [--profiles <directory>]

For each file under --root, the report lists the functions never entered, by
line and demangled name (llvm-cxxfilt, which must be on PATH), and the
branches of which one side ran and the other never did, by line and column,
the text there and the side. A function's template instantiations, and the
copies that several binaries of the export hold, count as one; so does each
branch in them. Not listed:
- a branch in code that never ran, as what kept that code from running is;
- a condition that is the literal true or false, which clang folds: its
  other side counts nothing;
- a case that every run of its switch took, and the implicit default of a
  switch without one, as no code of their own lies behind those sides;
- a branch in a macro's expansion, which the job leaves out of the export
  (-skip-expansions).
A case and a switch's implicit default are told by the text at the branch,
so the files must be those that were built.

--profiles names the directory of the raw profiles, a directory for each run
of tests. Its files are named <process id>-<module>_<n>.profraw, as
LLVM_PROFILE_FILE=<run>/%c%p-%m.profraw names them, and where Godot ran, the
job's godot/launch wrote launches.txt, a line for each launch with its
process id and arguments. The report counts each run's profiles by module
and lists the launches that left none: a launch that never loaded an
instrumented binary, as --version, or whose profile could not be made. Without
continuous mode (%c), a process that crashes or is killed writes none, and the
code it ran counts as never run. Beside the
runs, crashes.txt, where the kernel's core pattern of the job writes a line
for each process that ended on a signal that dumps core, with its process
id, the signal and the executable's name, gives the runs that ended so.
"""

import argparse
import json
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

# A case label's branch spans `case <value>` or `default`; a switch without a
# default has one more, on its condition, for the values it lists no case of.
CASE = re.compile(r"(case|default)\b")
SWITCH = re.compile(r"\bswitch\s*\(\s*$")
PROFILE = re.compile(r"^(\d+)-(.+?)(?:_\d+)?\.profraw$")
LONGEST = 100


class Sources:
    """The lines of the files the export names, as bytes, since clang counts
    columns in bytes."""

    def __init__(self):
        self.files = {}

    def lines(self, path):
        if path not in self.files:
            try:
                self.files[path] = path.read_bytes().split(b"\n")
            except OSError:
                self.files[path] = []
        return self.files[path]

    def at(self, path, line_start, column_start, line_end, column_end):
        """The text of a region, its spaces collapsed, and the text before it
        on its first line. A region with no word in it, such as the colon of
        a range-based for, gives its whole line."""
        lines = self.lines(path)
        if line_end > len(lines):
            return "", ""
        first = lines[line_start - 1]
        if line_start == line_end:
            text = first[column_start - 1 : column_end - 1]
        else:
            text = b" ".join([first[column_start - 1 :], *lines[line_start : line_end - 1], lines[line_end - 1][: column_end - 1]])
        if not re.search(rb"\w", text):
            text = first
        text = " ".join(text.decode("utf-8", "replace").split())
        return (text if len(text) <= LONGEST else text[: LONGEST - 1] + "…"), first[: column_start - 1].decode("utf-8", "replace")


def side(text, before, true, false):
    """What the report says of a branch whose sides ran `true` and `false`
    times, or None when it does not list it."""
    if (true == 0) == (false == 0) or text in ("true", "false") or SWITCH.search(before):
        return None
    if CASE.match(text):
        return "never taken" if true == 0 else None
    return "never true" if true == 0 else "never false"


def demangled(names):
    tool = shutil.which("llvm-cxxfilt")
    if tool is None:
        sys.exit("llvm-cxxfilt, which demangles the functions' names, is not on PATH.")
    lines = subprocess.run([tool], input="".join(name + "\n" for name in names), capture_output=True, text=True, check=True).stdout.splitlines()
    if len(lines) != len(names):
        sys.exit(f"llvm-cxxfilt gave {len(lines)} lines for {len(names)} names.")
    return dict(zip(names, lines))


def code(text):
    return f"`` {text} ``" if "`" in text else f"`{text}`"


def table(header, rows):
    lines = ["| " + " | ".join(header) + " |", "|" + "|".join(["---"] + ["--:"] * (len(header) - 1)) + "|"]
    return lines + ["| " + " | ".join(str(cell) for cell in row) + " |" for row in rows]


def coverage(export, root):
    """Of the files under `root`: the functions, by where each starts, with
    each record's name and count; the branches, by their region, with the
    counts of their sides; and every file that the export measured."""
    located = {}

    def under_root(filename):
        if filename not in located:
            path = Path(filename).resolve()
            located[filename] = path if path.is_relative_to(root) else None
        return located[filename]

    functions = defaultdict(list)
    branches = defaultdict(lambda: [0, 0])
    measured = set()
    for data in export["data"]:
        for function in data["functions"]:
            regions = function["regions"]
            path = regions and under_root(function["filenames"][regions[0][5]])
            if path:
                # A function of internal linkage is named with its source
                # file before ':' or ';'.
                functions[(path, regions[0][0], regions[0][1])].append((re.split(r"[:;]", function["name"])[-1], function["count"]))
                measured.add(path)
        for file in data["files"]:
            path = under_root(file["filename"])
            if path:
                measured.add(path)
                for line_start, column_start, line_end, column_end, true, false, *_ in file["branches"]:
                    counts = branches[(path, line_start, column_start, line_end, column_end)]
                    counts[0] += true
                    counts[1] += false
    return functions, branches, measured


def unreached(functions, branches):
    """The entries of the report by file, each with its key of order: its
    line, its column, and 0 for a function or 1 for a branch."""
    never = {key: records for key, records in functions.items() if not any(count for _, count in records)}
    names = demangled(sorted({name for records in never.values() for name, _ in records}))
    entries = defaultdict(list)
    for (path, line, column), records in never.items():
        shown = sorted({names[name] for name, _ in records}, key=lambda name: (len(name), name))
        more = f", {len(shown)} instantiations" if len(shown) > 1 else ""
        entries[path].append(((line, column, 0), f"{line} {code(shown[0])}{more}"))
    sources = Sources()
    for (path, *region), (true, false) in branches.items():
        text, before = sources.at(path, *region)
        said = side(text, before, true, false)
        if said:
            entries[path].append(((region[0], region[1], 1), f"{region[0]}:{region[1]} {code(text) + ' ' if text else ''}{said}"))
    return entries


def lines(path):
    return [line for line in path.read_text(encoding="utf-8", errors="replace").splitlines() if line] if path.is_file() else None


def profile_runs(directory):
    """The tables of each run's profiles, the launches that left none, and
    the processes that ended on a signal, each with its run, process id,
    arguments if Godot's, and signal."""
    crashed = lines(Path(directory) / "crashes.txt")
    signals = {}
    for line in crashed or []:
        pid, signal, name = (line.split(" ", 2) + ["", ""])[:3]
        signals[pid] = f"{signal} ({name})" if name else signal
    counts, modules, lost, ended = [], [], [], []
    for run in sorted(path for path in Path(directory).iterdir() if path.is_dir()):
        by_module = defaultdict(list)
        for profile in run.glob("*.profraw"):
            found = PROFILE.match(profile.name)
            by_module[found[2] if found else profile.name].append(found[1] if found else "")
        launched = lines(run / "launches.txt")
        arguments = dict(line.partition(" ")[::2] for line in launched or [])
        profiled = {pid for pids in by_module.values() for pid in pids}
        without = [(run.name, pid, arguments[pid], signals.get(pid)) for pid in arguments if pid not in profiled]
        here = [(run.name, pid, arguments.get(pid), signals[pid]) for pid in sorted((profiled | arguments.keys()) & signals.keys(), key=lambda pid: (len(pid), pid))]
        row = [run.name, sum(map(len, by_module.values())), "" if launched is None else len(launched), "" if launched is None else len(without)]
        counts.append(row + ([len(here)] if crashed is not None else []))
        for module, pids in sorted(by_module.items(), key=lambda item: (-len(item[1]), item[0])):
            modules.append((run.name, module, len(pids), "" if launched is None else sum(pid in arguments for pid in pids)))
        lost += without
        ended += here
    placed = {pid for _, pid, _, _ in ended}
    ended += [("", pid, None, signal) for pid, signal in signals.items() if pid not in placed]
    return counts, modules, lost, ended, crashed is not None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("export")
    parser.add_argument("--root", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--profiles")
    args = parser.parse_args()

    with open(args.export, encoding="utf-8") as file:
        export = json.load(file)
    if export.get("type") != "llvm.coverage.json.export":
        sys.exit(f"{args.export} is not the JSON of llvm-cov export.")
    root = Path(args.root).resolve()
    functions, branches, measured = coverage(export, root)
    if not measured:
        sys.exit(f"No file in {args.export} is under {root}.")
    entries = unreached(functions, branches)

    def shown(path):
        return path.relative_to(root.parent).as_posix()

    directories = defaultdict(lambda: [0, 0])
    for path in measured:
        counts = directories[shown(path.parent)]
        for (_, _, kind), _ in entries.get(path, []):
            counts[kind] += 1
    head = []
    lost, ended = [], []
    if args.profiles:
        runs, modules, lost, ended, logged = profile_runs(args.profiles)
        header = ["Run", "Profiles", "Godot launches", "Launches without one"] + (["Ended on a signal"] if logged else [])
        head += ["## Profiles", "", *table(header, runs), "", *table(["Run", "Module", "Profiles", "Of Godot launches"], modules), ""]
    rows = [(name, *counts) for name, counts in sorted(directories.items())]
    head += ["## By directory", "", *table(["Directory", "Functions", "Branches"], rows + [("all", *map(sum, zip(*directories.values())))])]

    report = [
        "# Code that no test reaches",
        "",
        f"In {shown(root)}/, from {Path(args.export).name} (llvm-cov export {export.get('version', '?')}): the functions never entered, and the branches of which one side never ran while the other did. What it leaves out: tools/coverage_report.py.",
        "",
        *head,
    ]
    for path in sorted(entries, key=shown):
        report += ["", f"## {shown(path)}", ""] + [f"- {text}" for _, text in sorted(entries[path])]
    if lost:
        report += ["", "## Launches without a profile", ""] + [f"- {run} {pid}: {code(arguments)}{f', signal {signal}' if signal else ''}" for run, pid, arguments, signal in lost]
    if ended:
        report += ["", "## Processes that ended on a signal", ""] + [f"- {run or '?'} {pid}, signal {signal}{f': {code(arguments)}' if arguments is not None else ''}" for run, pid, arguments, signal in ended]
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(report) + "\n", encoding="utf-8", newline="\n")
    print("\n".join(head))
    print(f"\n{sum(map(len, entries.values()))} listed in {len(entries)} file(s): {out}")


if __name__ == "__main__":
    sys.exit(main())
