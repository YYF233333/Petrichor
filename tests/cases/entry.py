"""Puts the cases through the meaning in Lean, without the compiler: which programs it accepts, which it refuses, and what they give.

    python tests/cases/entry.py [PROGRAM ...] [--readings DIR] [--list] [--write FILE]

- PROGRAM is the name of one of the cases (`ch3/calls`, a folder as `ch2/by-path`) or the path of a `.pet` file. Without it all cases.
- --readings is where `ch3/calls.reading` stands for `ch3/calls.pet`, tests/readings without it. That of a file which is given by
  its path stands beside it. A program without a reading is filled in from its source alone.
- --list says what became of each program, and --write writes all of it as JSON lines.

Every program goes through `entry` of lean/Meaning/Entry.lean, which gives one of these:

- accepted: the verifier takes the program, and its cases are run. Each gives the same as its comment, something different, or is not
  run, with why;
- illegal: the language refuses it, by a clause at a place;
- rejected: the same, but it is not proved that no other program could be meant;
- unsettled: it has a form that has no rule yet;
- misread: its reading is wrong.

A program that is not accepted is tried again without the members that have something unsettled or refused in them. What is left is counted
by itself, as `cut`. Programs that are filled in from the source alone are counted apart from those with a reading.

All that is not marked in the cases (README.md) is legal, and all that is marked is not. So the run fails where

- something is refused that has no mark at this place with this clause, whether it is `illegal` or `rejected`;
- a program is accepted that still has a mark in it;
- a case gives something different, or a reading is wrong.

That a mark is not found is no failure while the forms around it have no rules: it is counted.
"""

import argparse
import bisect
import collections
import json
import pathlib
import re
import subprocess
import sys
import tempfile

import index
import run

run.index = index   # Its command sets this from its arguments.
LEAN = run.ROOT / "lean"
# Refusals that do not fit the cases, each read by hand: the program, the line of its file, the clause, and why.
KNOWN = {}
SAYS = "accepted", "illegal", "rejected", "unsettled", "misread"


def reading_of(folder, project, file):
    """The reading of a file, or None."""
    names = [f"{project.name}.reading", f"{project.name}/{file.path.removesuffix('.pet')}.reading"]
    return next((path.read_bytes() for name in names if (path := folder / name).is_file()), None)


def of_path(path):
    text = path.read_text(encoding="utf-8")
    file, marks = run.script(path.name, text, 1, path.as_posix())
    return run.Project(path.with_suffix("").as_posix(), [file], marks)


def files_of(project):
    """The scripts of a program, the one with steps first, and those of lib that it names."""
    own = [f for f in project.files if f.path.endswith(".pet") and not f.path.startswith("lib/")]
    own.sort(key=lambda f: not re.search(rb"^#> (?:new|call |frame)", f.bytes, re.M))
    todo, named = list(own), []
    lib = {f: re.search(rb"^class_name (\w+)", f.bytes, re.M)[1] for f in project.files if f.path.startswith("lib/")}
    while todo:
        words = set(re.findall(rb"\w+", re.sub(rb"#.*", b"", todo.pop().bytes)))
        for f, name in lib.items():
            if name in words and f not in named:
                named.append(f)
                todo.append(f)
    return own + named


def handed(project, files, folder):
    """A program with its readings, as EntryMain.lean reads it."""
    parts = [f"project {project.name}\n".encode()]
    for f in files:
        parts.append(f"file {len(f.bytes)} {f.path}\n".encode() + f.bytes + b"\n")
        if (text := reading_of(folder, project, f)) is not None:
            parts.append(f"reading {len(text)} {f.path}\n".encode() + text + b"\n")
    return b"".join(parts)


def answers(programs, folder):
    """name -> what EntryMain.lean says."""
    with tempfile.TemporaryDirectory() as work:
        path = pathlib.Path(work, "programs")
        path.write_bytes(b"".join(handed(project, files, folder) for project, files in programs))
        said = subprocess.run(["lake", "env", "lean", "--run", "Meaning/EntryMain.lean", path], cwd=LEAN, capture_output=True, encoding="utf-8")
    if said.returncode:
        sys.exit(said.stderr or said.stdout[-2000:])
    return {a["name"]: a for a in map(json.loads, said.stdout.splitlines())}


def place(file, byte):
    """The line, from 1, and the column in bytes."""
    starts = [0, *(i + 1 for i, b in enumerate(file.bytes) if b == 10)]
    line = bisect.bisect_right(starts, byte)
    return line, byte - starts[line - 1]


def akin(rule, rules):
    """Whether one of the clauses that a title names is this one, or one is a part of the other."""
    return not rules or any(rule == r or r.startswith(rule) or rule.startswith(r) for r in rules)


# What does not fit a program: `refused` though it has no such mark, `taken` though it has one, `misread`, or a case gives something
# `else`; the file, the line in it, and the whole in words.
Wrong = collections.namedtuple("Wrong", "what file line text")


class Said:
    """What was said of one program, held against its marks."""

    def __init__(self, project, files, answer):
        self.project, self.files, self.answer = project, files, answer
        self.scripts = [m for m in project.marks if m.path.endswith(".pet")]
        self.cut = answer.get("cut")
        self.found, self.wrong = set(), []
        refused = [("illegal" if answer["says"] == "illegal" else "rejected", s) for s in answer["why"]] if answer["says"] in ("illegal", "rejected") else []
        seen = {tuple(s) for _, s in refused}
        if self.cut:
            refused += [("in what was cut", s) for s in self.cut["refused"] + (self.cut["why"] if self.cut["says"] in ("illegal", "rejected") else []) if tuple(s) not in seen]
        for how, (rule, number, byte, stop) in refused:
            file = files[number]
            line, column = place(file, byte)
            if not answer["reads"]:
                # Chapter 1 refuses a file at the first word behind which no program can go on. tests/grammar/cases.py knows where that is.
                self.found.update(m for m in self.scripts if m.path == file.path and m.line == line)
                if any(m.path == file.path for m in self.scripts):
                    continue
            here = [m for m in self.scripts if m.path == file.path and m.line == line]
            # A mark can quote a part of a node, as the name in `var a := 1`. The node has to begin in the same line.
            near = [m for m in here if m.begin <= column < max(m.end, m.begin + 1) or column <= m.begin and m.end <= column + stop - byte]
            right = [m for m in near if akin(rule, m.rules)]
            self.found.update(right)
            if not right and (project.name, line, rule) not in KNOWN:
                code = file.bytes.split(b"\n")[line - 1].decode(errors="replace").strip()
                why = "with another clause than " + " ".join(near[0].rules) if near else "beside the mark" if here else "without a mark"
                self.wrong.append(Wrong("refused", file, line, f"{project.name}: {file.path}:{line}:{column + 1} is refused by §{rule} {why} ({how}): {code}"))
        # What is left of a program that was cut shows nothing here: a mark can stand at one of two members, and the other was cut.
        if answer["says"] == "accepted" and self.scripts:
            self.wrong.append(Wrong("taken", files[0], self.scripts[0].line, f"{project.name}: accepted, with {len(self.scripts)} marks"))
        if answer["says"] == "misread":
            file = files[answer["file"]]
            self.wrong.append(Wrong("misread", file, 0, f"{project.name}: {answer['why']}, {file.path}, lines {answer['lines']} of its reading"))
        for c in answer.get("cases", []) + (self.cut or {}).get("cases", []):
            if c["gave"] == "different":
                self.wrong.append(Wrong("else", files[0], c["line"], f"{project.name}:{c['line']} {c['title']}\n  want {c['want']}\n  got  {c['got']}"))

    def takes(self, mark):
        """Whether what is marked stands in a program that was accepted. What was cut out of it has only blanks there."""
        if (self.cut or self.answer)["says"] != "accepted":
            return False
        if not self.cut:
            return True
        text = self.cut["left"][[f.path for f in self.files].index(mark.path)]
        return bool(text.encode().split(b"\n")[mark.line - 1][mark.begin:mark.end].strip())


def count(title, all_):
    """What became of the programs that were filled in in one way."""
    if not all_:
        return
    says = collections.Counter(s.answer["says"] for s in all_)
    print(f"{title}: {len(all_)} programs, " + ", ".join(f"{says[k]} {k}" for k in SAYS if says[k]))
    marks = [m for s in all_ for m in s.scripts]
    print(f"  marks: {sum(len(s.found) for s in all_)} of {len(marks)} found")
    for name, part in ("whole programs", [s.answer for s in all_]), ("cut", [s.cut for s in all_ if s.cut]):
        cases = [c for a in part for c in a.get("cases", [])]
        gave = collections.Counter(c["gave"] for c in cases)
        taken = [a for a in part if a["says"] == "accepted"]
        print(f"  {name}: {len(taken)} accepted with {sum(a['functions'] for a in taken)} functions; cases: " +
              ", ".join(f"{gave[k]} {k}" for k in ("same", "different", "not run")))
        for why, n in collections.Counter("its function was cut" if c["why"].startswith("no tree of") else c["why"] for c in cases if c["gave"] == "not run").most_common(8):
            print(f"    not run {n}: {why}")
    forms = collections.Counter(w for s in all_ if s.answer["says"] == "unsettled" for w in {re.sub(r"^(the (?:name|type|member|function|result|type of)) .*", r"\1 ...", w[0]) for w in s.answer["why"]})
    if forms:
        print("  unsettled for: " + ", ".join(f"{k} {n}" for k, n in forms.most_common(12)))


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("which", nargs="*", metavar="PROGRAM")
    args.add_argument("--readings", type=pathlib.Path, default=run.ROOT / "tests" / "readings")
    args.add_argument("--list", action="store_true")
    args.add_argument("--write", type=pathlib.Path)
    args = args.parse_args()
    paths = [pathlib.Path(w) for w in args.which if w.endswith(".pet")]
    names = {w for w in args.which if not w.endswith(".pet")}
    chosen = [of_path(p) for p in paths]
    if names or not paths:
        listed = list(run.cases())
        chosen += [p for p in listed if not names or p.name in names or p.name.split("#")[0] in names]
        if lost := names - {n for p in listed for n in (p.name, p.name.split("#")[0])}:
            sys.exit(f"no case is called {', '.join(sorted(lost))}")
    programs = [(p, files) for p in chosen if (files := files_of(p))]
    said = answers(programs, args.readings if not paths else pathlib.Path("/"))
    if args.write:
        args.write.write_text("".join(json.dumps(a, ensure_ascii=False) + "\n" for a in said.values()), encoding="utf-8")
    all_ = [Said(p, files, said[p.name]) for p, files in programs]
    if args.list:
        for s in all_:
            print(f"{s.project.name}: {s.answer['says']}" + (f", cut {s.cut['says']} with {s.cut['functions']} of {s.answer['functions']} functions" if s.cut else ""))
    count("filled in from the source alone", [s for s in all_ if not s.answer["reading"]])
    count("with a reading", [s for s in all_ if s.answer["reading"]])
    wrong = [w for s in all_ for w in s.wrong]
    print(f"{len(wrong)} wrong" if wrong else "nothing wrong")
    for w in wrong:
        print(f"WRONG {w.text}")
    return bool(wrong)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
