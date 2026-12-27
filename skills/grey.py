"""Allocate Grey numbers across local Petrichor clones, and check the README layout and relative links."""

import argparse
import re
import sqlite3
import sys
from contextlib import closing
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GREY = ROOT / "grey"
INDEX = "材料索引"
SECTIONS = ("处置", "边界", INDEX, "本号入口")


def reserve():
    # Independent clones have different .git directories. Only the sequence is shared.
    path = Path.home() / ".petrichor" / "grey.sqlite3"
    path.parent.mkdir(exist_ok=True)
    with closing(sqlite3.connect(path, timeout=60)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE IF NOT EXISTS issued (number INTEGER PRIMARY KEY)")
        (last,) = db.execute("SELECT coalesce(max(number), 0) FROM issued").fetchone()
        for entry in GREY.glob("GREY-*"):
            if match := re.fullmatch(r"GREY-([0-9]+)", entry.name):
                last = max(last, int(match[1]))
        db.execute("INSERT INTO issued VALUES (?)", (last + 1,))
        return f"GREY-{last + 1:04d}"


def new(title):
    folder = GREY / reserve()
    folder.mkdir(parents=True)
    path = folder / "README.md"
    parts = [f"# {folder.name} · {title}", *(f"## {section}" for section in SECTIONS)]
    path.write_text("\n\n".join(parts) + "\n", encoding="utf-8", newline="\n")
    print(path)


def links(text):
    prose = re.sub(r'(`+).+?\1', '', text)
    return re.findall(r'\]\((?![a-z]{2,}:|#)([^)#?\s]+)', prose)


def check(paths, read=lambda path: path.read_text(encoding='utf-8'), exists=Path.exists):
    failed = False
    for path in map(Path.resolve, paths):
        text = read(path)
        # Code examples can contain Markdown headings and links.
        text = re.sub(r"^(`{3,}|~{3,})[^\n]*\n.*?^\1[ \t]*$", "<code>", text, flags=re.M | re.S)
        for link in links(text):
            target = (path.parent / link).resolve()
            if not (target.is_relative_to(ROOT) and exists(target)):
                print(f"{path}: {link} is not in this repository. Link removed material at a commit that has it.", file=sys.stderr)
                failed = True
        if path.name != "README.md" or not path.parent.name.startswith("GREY-"):
            continue
        title = f"# {path.parent.name} · "
        first, _, body = text.partition("\n")
        if not first.startswith(title) or not first[len(title):].strip():
            print(f"{path}: expected {title}<title>", file=sys.stderr)
            failed = True
        sections = re.split(r"^(#{1,6}[ \t]+.*)$", body, flags=re.M)
        headings = sections[1::2]
        expected = [f"## {name}" for name in SECTIONS]
        if headings != expected:
            print(f"{path}: expected {', '.join(expected)} (skills/grey.md), got {', '.join(headings)}", file=sys.stderr)
            failed = True
            continue
        index = dict(zip(headings, sections[2::2]))[f"## {INDEX}"]
        for line in index.splitlines():
            if line.strip() and not re.match(r"- \[[^\]]+\]\([^)]+\)", line):
                print(f"{path}: {INDEX} uses '- [source](path) contents'. Keep the source text in the linked file.", file=sys.stderr)
                failed = True
                break
    return int(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True, dest="command")
    commands.add_parser("new").add_argument("title")
    commands.add_parser("check").add_argument("paths", type=Path, nargs="*")
    args = parser.parse_args()
    if args.command == "check":
        return check(args.paths or sorted(GREY.rglob("*.md")))
    title = args.title.strip()
    if not title or len(title.splitlines()) != 1:
        parser.error("supply a one-line title")
    new(title)


if __name__ == "__main__":
    sys.exit(main())
