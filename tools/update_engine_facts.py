"""Move the engine citations of docs/engine-facts.md and docs/architecture.md to a new Godot baseline.

Usage: python tools/update_engine_facts.py <Godot repository> <new baseline tag or commit>

Each document cites the engine at the commit its first `Godot <version>（提交 `<commit>`）`
names, engine-facts above its table of older versions. A citation without a path continues the
one before it. A citation followed by （`<tag>`）, or in a parenthesis closed by `<tag>`）, names
its own engine version and stays as it is.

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

DOCS = [Path(__file__).resolve().parent.parent / "docs" / name for name in ("engine-facts.md", "architecture.md")]
BASELINE = re.compile(r"Godot (\S+?)（提交 `([0-9a-f]+)`）")
TAG = r"`\d[\d.]*-\w+`"
CITE = re.compile(rf"`([^`:\s]*):(\d[\d, -]*)`(?=(（`|[^（）\n]*{TAG}）)?)")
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


def update(doc, repo, tag, new):
    text = doc.read_text(encoding="utf-8")
    cited, marker, rest = text.partition("\n## 旧引擎版本")
    baseline = BASELINE.search(cited)
    old = baseline[2]
    hunks = changes(repo, old, new, sorted({match[1] for match in CITE.finditer(cited) if match[1]}))
    path = None

    def move(match):
        nonlocal path
        path = match[1] or path
        if match[3]:
            return match[0]
        spans = []
        for span in match[2].split(","):
            first, _, last = span.strip().partition("-")
            first, last = int(first), int(last or first)
            shift = relocate(hunks[path], first, last)
            if shift is None:
                return f"{match[0]}（`{old}`）"
            spans.append(f"{first + shift}-{last + shift}" if last != first else f"{first + shift}")
        return f"`{match[1]}:{', '.join(spans)}`"

    cited = BASELINE.sub(f"Godot {tag}（提交 `{new}`）", CITE.sub(move, cited), count=1)
    doc.write_text(cited + marker + rest, encoding="utf-8", newline="\n")
    pending = [(number, cites) for number, line in enumerate(cited.split("\n"), 1) if (cites := PENDING.findall(line))]
    print(f"docs/{doc.name}: {baseline[1]} ({old}) -> {tag} ({new}): {len(pending)} lines to read again.")
    for number, cites in pending:
        print(f"  docs/{doc.name}:{number}")
        for cite in cites:
            print(f"      {cite}")


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__.strip())
    repo, tag = sys.argv[1:]
    new = git(repo, "rev-parse", "--short=7", f"{tag}^{{commit}}").strip()
    sys.stdout.reconfigure(encoding="utf-8")
    for doc in DOCS:
        update(doc, repo, tag, new)


if __name__ == "__main__":
    main()
