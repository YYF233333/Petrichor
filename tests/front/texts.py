"""Makes the page of every text that a user reads of an error, a warning or a hint, and
compares it with tests/front/texts.txt.

    python tests/front/texts.py [--accept] [--program EXE] [--library LIB]

Each text is there once, with the line of code that gets it and the mark under it. So
whoever changes a text sees it in the diff, as its reader will. Two texts that differ only
in names, types and numbers are one.

They come from the programs in tests/front/texts, through the parser, the front end in
Lean and `reports_of` (`case_reports`, which `scons case_reports` builds, with the library
of `scons lean_library`). In a file, a line `#---` ends a program, and `=== PATH` begins a
further file of it. What no program can bring yet has a sample in lean/DeclTest.lean
(`lake exe decl-test --samples`), which goes once a program brings its text.

--accept writes the page anew. A code of diagnostics.txt without any text fails the run.
"""

import argparse
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXE = ".exe" if sys.platform == "win32" else ""
LIBRARY = {"win32": "petrichor_admit.windows.x86_64.dll"}.get(sys.platform, "libpetrichor_admit.linux.x86_64.so")
UNWRITTEN = ": not written yet"
# `reports_of` holds it back while something of the file is not checked.
LATER = {"unused_ignore"}
HEAD = """\
# What a user reads of each error, warning and hint: the line of code, the mark under it, and
# the text. Each text is here once. Made by `python tests/front/texts.py --accept`.
#
# The words behind a `#` in a line of code are for the reader of this page.
"""


def programs():
    """[name, {path: bytes}] of each program."""
    for file in sorted((HERE / "texts").glob("*.pet")):
        for n, text in enumerate(re.split(r"^#---\n", file.read_text(encoding="utf-8"), flags=re.M), 1):
            first, *others = re.split(r"^=== (.+)\n", text, flags=re.M)
            files = {"main.pet": first, **dict(zip(others[::2], others[1::2]))}
            yield f"{file.stem}#{n}", {path: text.encode() for path, text in files.items()}
    yield "encoding", {"main.pet": "# für\n".encode("latin-1")}
    yield "nesting", {"main.pet": b"var deep := " + b"[" * 300 + b"]" * 300 + b"\n"}


def reported(program, library):
    """(code, line, begin, end, text) of each report, in the order of the programs."""
    all_ = dict(programs())
    with tempfile.TemporaryDirectory() as folder:
        into = pathlib.Path(folder, "projects")
        with into.open("wb") as f:
            for name, files in all_.items():
                f.write(f"project {name}\n".encode())
                for path, text in files.items():
                    f.write(f"file {len(text)} {path}\n".encode() + text + b"\n")
        out = subprocess.run([program.resolve(), into, library.resolve()], capture_output=True, cwd=ROOT)
    if out.returncode:
        raise SystemExit(f"{program}: exit code {out.returncode} {out.stderr.decode(errors='replace')}")
    for row in out.stdout.decode().split("\n"):
        kind, *cells = row.split("\t")
        if kind != "report" or cells[1] not in all_[cells[0]] or UNWRITTEN in cells[6]:
            continue
        name, path, begin, end, _, code, text = cells
        data, begin, end = all_[name][path], int(begin), int(end)
        if not data[data.rfind(b"\n", 0, begin) + 1:].split(b"\n", 1)[0].strip():
            begin = end = len(data[:begin].rstrip())
        start = data.rfind(b"\n", 0, begin) + 1
        line = data[start:].split(b"\n", 1)[0]
        column = lambda at: len(line[: at - start].decode(errors="replace"))
        yield code, line.decode(errors="replace"), column(begin), column(end), text


def samples():
    lake = subprocess.run(["lake", "exe", "decl-test", "--samples"], cwd=ROOT / "lean", capture_output=True)
    if lake.returncode:
        raise SystemExit(lake.stderr.decode(errors="replace"))
    for row in lake.stdout.decode().replace("\r", "").split("\n"):
        if row:
            code, line, text = row.split("\x1f")
            begin, end = line.index("«"), line.index("»") - 1
            yield code, line.replace("«", "").replace("»", ""), begin, end, text


def shape(text):
    return re.sub(r"\d+", "0", re.sub(r'"(?:[^"]|"(?=\w))*"', '"…"', re.sub(r"@\w+", "@…", text)))


def page(rows):
    seen, lines, code_before = set(), [HEAD], None
    for code, line, begin, end, text in rows:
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
    options.add_argument("--accept", action="store_true")
    options.add_argument("--program", type=pathlib.Path, default=ROOT / "tests" / "compiler" / "bin" / f"case_reports{EXE}")
    options.add_argument("--library", type=pathlib.Path, default=ROOT / "tests" / "exec" / "project" / "bin" / LIBRARY)
    given = options.parse_args()
    table = (HERE / "diagnostics.txt").read_text(encoding="utf-8").split("## Rules")[0]
    codes = [line.split(" | ")[0] for line in table.splitlines() if line.count(" | ") == 5 and not line.startswith("#")]
    rows = [*reported(given.program, given.library), *samples()]
    order = {code: n for n, code in enumerate(codes)}
    made = page(sorted(rows, key=lambda row: order.get(row[0], len(codes))))
    file = HERE / "texts.txt"
    if given.accept:
        file.write_text(made, encoding="utf-8", newline="\n")
    shown = {row[0] for row in rows}
    lacking = [code for code in codes if code not in shown | LATER]
    if lacking:
        print("no text for", ", ".join(lacking))
    same = file.exists() and file.read_text(encoding="utf-8") == made
    if not same:
        print("tests/front/texts.txt does not have these texts. Read them, and run it again with --accept.")
    print(f"{made.count(chr(10) + '    ') // 2} texts of {len(shown)} codes")
    return 1 if lacking or not same else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
