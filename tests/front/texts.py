"""Makes the page of every text that a user reads of an error, a warning or a hint, and
compares it with tests/front/texts.txt.

    python tests/front/texts.py [--accept | --recovery] [--program EXE] [--library LIB]

Each text is there once, with the line of code that gets it and the mark under it. So
whoever changes a text sees it in the diff, as its reader will. Two texts that differ only
in names, types and numbers are one.

They come from the programs in tests/front/texts, through the check that the editor asks for
(`case_reports`, which `scons case_reports` builds, with the library of `scons lean_library`).
In a file, a line `#---` ends a program, and `=== PATH` begins a further file of it. Every
text on this page comes from one of these programs.

--accept writes the page anew. Each script diagnostic needs a real example.
Internal compiler errors and what the compiler does not support fail the run separately
and cannot supply examples.

--recovery compares the page with what the parser in C++ and the solver say, which go on
behind a syntax error (tests/cases/run.py). It cannot write the page.
"""

import argparse
import difflib
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cases"))
import run

HEAD = """\
# What a user reads of each error, warning and hint: the line of code, the mark under it, and
# the text. Each text is here once. Made by `python tests/front/texts.py --accept`.
#
# The words behind a `#` in a line of code are for the reader of this page.
"""


def programs():
    made = lambda name, files: run.Project(name, [run.File(path, data, 1, path) for path, data in files.items()], [])
    for file in sorted((HERE / "texts").glob("*.pet")):
        for n, text in enumerate(re.split(r"^#---\n", file.read_text(encoding="utf-8"), flags=re.M), 1):
            first, *others = re.split(r"^=== (.+)\n", text, flags=re.M)
            files = {"main.pet": first, **dict(zip(others[::2], others[1::2]))}
            yield made(f"{file.stem}#{n}", {path: text.encode() for path, text in files.items()})
    yield made("encoding", {"main.pet": "# für\n".encode("latin-1")})
    yield made("nesting", {"main.pet": b"var deep := " + b"[" * 300 + b"]" * 300 + b"\n"})


def reported(command):
    """(report, line, begin, end) of each report, in the order of the programs."""
    projects, ended = list(programs()), []
    reports, _ = run.reports_of(projects, command, ended)
    if ended:
        raise SystemExit("\n".join(f"the program ended in {project.name}: {why}" for project, why in ended))
    for project in projects:
        files = {f.path: f.bytes for f in project.files}
        for report in reports[project.name]:
            # What has no place shows no line.
            data, (begin, end) = (files[report.path], report.span) if report.span else (b"", (0, 0))
            if not data[data.rfind(b"\n", 0, begin) + 1:].split(b"\n", 1)[0].strip():
                begin = end = len(data[:begin].rstrip())
            start = data.rfind(b"\n", 0, begin) + 1
            line = data[start:].split(b"\n", 1)[0]
            column = lambda at: len(line[: at - start].decode(errors="replace"))
            yield report, line.decode(errors="replace"), column(begin), column(end)


def shape(text):
    return re.sub(r"\d+", "0", re.sub(r'"(?:[^"]|"(?=\w))*"', '"…"', re.sub(r"@\w+", "@…", text)))


def page(rows):
    seen, lines, code_before = set(), [HEAD], None
    for report, line, begin, end in rows:
        code, text = report.code, report.text
        if (code, shape(text)) in seen:
            continue
        seen.add((code, shape(text)))
        if code != code_before:
            lines.append(f"## {code}\n")
            code_before = code
        shown = line.expandtabs(4)
        at, to = len(line[:begin].expandtabs(4)), len(line[:end].expandtabs(4))
        indent = min(at, len(shown) - len(shown.lstrip()))
        code, cut = shown[indent:].rstrip(), max(at - indent - 60, 0)
        code = "..." + code[cut + 3 :] if cut else code
        lines.append(f"    {code[:100]}\n    {' ' * (at - indent - cut)}{'^' * min(max(to - at, 1), 60)}\n{text}\n")
    return "\n".join(lines)


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    way = options.add_mutually_exclusive_group()
    way.add_argument("--accept", action="store_true")
    way.add_argument("--recovery", action="store_true")
    options.add_argument("--program", type=pathlib.Path, default=run.PROGRAM)
    options.add_argument("--library", type=pathlib.Path, default=run.LIBRARY)
    given = options.parse_args()
    table = (HERE / "diagnostics.txt").read_text(encoding="utf-8").split("## Rules")[0]
    codes = [line.split(" | ")[0] for line in table.splitlines() if line.count(" | ") == 5 and not line.startswith("#")]
    found = list(reported([given.program.resolve(), given.library.resolve(), *(["--recovery"] if given.recovery else [])]))
    unsupported = [row for row in found if not run.answers(row[0])]
    faults = [row for row in found if run.answers(row[0]) and row[0].code == "internal"]
    for title, rows in (("not supported or not checked, so without a text on the page:", unsupported),
                        (f"{len(faults)} internal errors in the programs for the diagnostic texts", faults)):
        if rows:
            print(title)
        for report, line, begin, _ in rows:
            print(f"  {line.strip()} at column {begin + 1}: {report.code or 'no code'}: {report.text}")
    rows = [row for row in found if row not in unsupported + faults]
    order = {code: n for n, code in enumerate(codes)}
    made = page(sorted(rows, key=lambda row: order.get(row[0].code, len(codes))))
    file = HERE / "texts.txt"
    if given.accept:
        file.write_text(made, encoding="utf-8", newline="\n")
    shown = {row[0].code for row in rows}
    lacking = [code for code in codes if code != "internal" and code not in shown]
    if lacking:
        print("no text for", ", ".join(lacking))
    written = file.read_text(encoding="utf-8") if file.exists() else ""
    if written != made:
        # Without the numbers of the lines, which tools/check_all.py would take for a difference.
        changes = difflib.unified_diff(written.splitlines(), made.splitlines(), "tests/front/texts.txt", "these texts", lineterm="", n=0)
        print(*(line for line in changes if not line.startswith("@@")), sep="\n")
        print("tests/front/texts.txt does not have these texts." + ("" if given.recovery else " Read them, and run it again with --accept."))
    print(f"{made.count(chr(10) + '    ') // 2} texts of {len(shown)} codes")
    return 1 if unsupported or faults or lacking or written != made else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
