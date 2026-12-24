"""The programs of tests/cases as checks of the rules, for run.py: what the meaning in Lean says of each, and where that is something else."""

import collections
import functools
import json
import pathlib
import re
import sys

from declarations import sha

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "cases"))
import entry  # noqa: E402
import index  # noqa: E402

READINGS = ROOT / "tests" / "readings"
# Reads them and says what becomes of each. Where it or what it imports is not built, no program says anything.
MAIN = "Meaning/EntryMain.lean"
TITLE = re.compile(rf"#> ((?:{index.ADDRESS} ?)+): (.+)")


def title(file, line):
    """The case that a line of a file belongs to, as seen.txt names it."""
    for text in reversed(file.bytes.decode("utf-8", "replace").splitlines()[:line]):
        if found := TITLE.fullmatch(text):
            return f"{file.source} | {found[1]}: {found[2]}"
    return file.source


class Programs:
    def __init__(self):
        self.all = [(project, files) for project in entry.run.cases() if (files := entry.files_of(project))]

    def write(self, path):
        path.write_bytes(b"".join(entry.handed(project, files, READINGS) for project, files in self.all))

    def read(self, said):
        """What was said of each program, held against its marks. None where Lean did not come to the end of them."""
        found = {}
        for line in said.splitlines():
            if line.startswith("{"):
                answer = json.loads(line)
                found[answer["name"]] = answer
        if found.keys() != {project.name for project, _ in self.all}:
            return None
        return [entry.Said(project, files, found[project.name]) for project, files in self.all]

    @functools.cached_property
    def texts(self):
        """The programs that a case stands in, with their readings, by the name of the case."""
        found = collections.defaultdict(bytes)
        for project, files in self.all:
            text = entry.handed(project, files, READINGS)
            for file in files:
                for line in range(1, file.bytes.count(b"\n") + 2):
                    name = title(file, line)
                    if not found[name].endswith(text):
                        found[name] += text
        return found

    def print(self, name, lean):
        """The fingerprint of a case: its program, and all rules that can have a say in it, which are those behind MAIN."""
        return sha(self.texts[name].hex() + lean.all_behind(MAIN)) if name in self.texts else None

    def differ(self, base, now, lean):
        """The cases that do not fit now and did before, how, and their fingerprints. And those with a mark that was found and is neither
        found nor taken now, as something in it has no rule any more: entry.py counts them and does not fail."""
        found, lost = {}, {}
        for was, is_ in zip(base, now):
            old = {(w.what, w.file, w.line) for w in was.wrong}
            found |= {(title(w.file, w.line), w.what): None for w in is_.wrong if (w.what, w.file, w.line) not in old}
            files = {file.path: file for file in was.files}
            for m in sorted(was.found - is_.found):
                if is_.takes(m):
                    found[title(files[m.path], m.line), "taken"] = None
                else:
                    lost[title(files[m.path], m.line)] = None
        return [[name, what, self.print(name, lean)] for name, what in found], list(lost)

    def about(self, rule, said):
        """How much of the cases that cite a rule says something of it: how many there are, how many marks of them are found, and how many
        run."""
        cases = marks = found = runs = steps = 0
        for s in said:
            gave = {c["line"]: c["gave"] for part in (s.answer, s.cut or {}) for c in part.get("cases", [])}
            for file in s.files:
                if file.source.startswith("lib/"):
                    continue
                for line, text in enumerate(file.bytes.decode("utf-8", "replace").splitlines(), 1):
                    if (head := TITLE.fullmatch(text)) and rule in head[1].split():
                        name = title(file, line)
                        own = [m for m in s.scripts if m.path == file.path and title(file, m.line) == name]
                        cases, marks, found = cases + 1, marks + len(own), found + sum(m in s.found for m in own)
                        if file is s.files[0] and line in gave:
                            steps, runs = steps + 1, runs + (gave[line] in ("same", "different"))
        return f"{cases} cases cite {rule}: {found} of {marks} marks are found, {runs} of {steps} with steps run"
