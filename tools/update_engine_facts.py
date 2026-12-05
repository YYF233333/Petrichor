"""Move docs/engine-facts.md to a new Godot baseline.

Usage: python tools/update_engine_facts.py <Godot repository> <new baseline tag>

Citations whose lines the engine left alone get their new line numbers. The
rest keep their lines and name the commit those lines hold at, as in
`path:12`（`ed1daf0`）. Every run lists such citations: read each fact again,
then give the citation the baseline's lines without the commit. Neither
outcome says whether a fact, or a choice resting on it, still holds.
"""

import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

FACTS = Path(__file__).resolve().parent.parent / "docs" / "engine-facts.md"
BASELINE = re.compile(r"Godot (\S+?)（提交 `([0-9a-f]+)`）")
# A citation followed by （`tag`） names its own engine version and stays as it is.
CITE = re.compile(r"`([^`:\s]*):(\d[\d, -]*)`(?!（`)")
PENDING = re.compile(r"`[^`:\s]*:\d[\d, -]*`（`[0-9a-f]{7,}`）")
HUNK = re.compile(r"@@ -(\d+)(?:,(\d+))? \+\d+(?:,(\d+))? @@")


def git(repo, *args):
    return subprocess.run(
        ["git", "-C", repo, *args], capture_output=True, check=True, text=True, encoding="utf-8"
    ).stdout


def changes(repo, old, new, paths):
    # (start, removed, added) per hunk; a hunk that removes nothing inserts after line `start`.
    hunks = defaultdict(list)
    path = None
    for line in git(repo, "diff", "-U0", "--no-renames", old, new, "--", *paths).splitlines():
        if line.startswith("--- a/"):
            path = line[6:]
        elif match := HUNK.match(line):
            start, removed, added = (int(g) if g is not None else 1 for g in match.groups())
            hunks[path].append((start, removed, added))
    return hunks


def relocate(hunks, first, last):
    shift = 0
    for start, removed, added in hunks:
        if start + max(removed, 1) <= first:
            shift += added - removed
        elif start <= last if removed else start < last:
            return None
    return shift


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__.strip())
    repo, tag = sys.argv[1:]
    text = FACTS.read_text(encoding="utf-8")
    table, marker, rest = text.partition("\n## 旧引擎版本")
    baseline = BASELINE.search(table)
    old = baseline[2]
    new = git(repo, "rev-parse", "--short=7", f"{tag}^{{commit}}").strip()

    lines = table.split("\n")
    rows = []
    for number, line in enumerate(lines, 1):
        if line.startswith("| "):
            rows.append((number, line.split(" | ")))
            if len(rows[-1][1]) != 3:
                sys.exit(f"docs/engine-facts.md:{number}: a row needs three cells")
    paths = {path for _, cells in rows for path, _ in CITE.findall(cells[1]) if path}
    hunks = changes(repo, old, new, sorted(paths))

    for number, cells in rows:
        path = None

        def move(match):
            nonlocal path
            path = match[1] or path
            spans = []
            for span in match[2].split(","):
                first, _, last = span.strip().partition("-")
                first, last = int(first), int(last or first)
                shift = relocate(hunks[path], first, last)
                if shift is None:
                    return f"{match[0]}（`{old}`）"
                spans.append(f"{first + shift}-{last + shift}" if last != first else f"{first + shift}")
            return f"`{match[1]}:{', '.join(spans)}`"

        cells[1] = CITE.sub(move, cells[1])
        lines[number - 1] = " | ".join(cells)

    table = BASELINE.sub(f"Godot {tag}（提交 `{new}`）", "\n".join(lines), count=1)
    FACTS.write_text(table + marker + rest, encoding="utf-8", newline="\n")
    pending = [(number, cells, PENDING.findall(cells[1])) for number, cells in rows]
    pending = [row for row in pending if row[2]]
    sys.stdout.reconfigure(encoding="utf-8")
    print(f"{baseline[1]} ({old}) -> {tag} ({new}): {len(pending)} facts to read again.")
    for number, cells, cites in pending:
        print(f"  docs/engine-facts.md:{number} {cells[2].rstrip(' |')}  {cells[0].lstrip('| ')[:40]}")
        for cite in cites:
            print(f"      {cite}")


if __name__ == "__main__":
    main()
