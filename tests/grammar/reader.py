"""Runs the program `grammar` (lean/GrammarMain.lean) on sources, for the trials here."""

import os
import pathlib
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
PROGRAM = ROOT / "lean" / ".lake" / "build" / "bin" / ("grammar.exe" if os.name == "nt" else "grammar")


def paths(files, how="trees"):
    """For each path what the function gives: a tree as text, or `! BYTE LINE:COLUMN CLAUSE WHY`.
    With `places` as `how`, each node has the bytes `@FIRST-LAST` where it stands."""
    listed = [str(f) for f in files]
    found = subprocess.run([PROGRAM, how], input="\n".join(listed), capture_output=True, encoding="utf-8", check=True)
    lines = found.stdout.split("\n")[:-1]
    assert len(lines) == len(listed), (len(lines), len(listed), found.stderr)
    return [line.split("\t", 1)[1] for line in lines]


def sources(texts, how="trees"):
    """The same for sources, given as bytes or text."""
    with tempfile.TemporaryDirectory() as folder:
        files = []
        for n, text in enumerate(texts):
            files.append(pathlib.Path(folder) / f"{n}.pet")
            files[-1].write_bytes(text if isinstance(text, bytes) else text.encode())
        return paths(files, how)


def refused(result):
    """The byte and the clause of a refusal, or None for a tree."""
    if not result.startswith("!"):
        return None
    _, place, _, clause, _ = result.split(" ", 4)
    return int(place), clause
