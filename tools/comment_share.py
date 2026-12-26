import io
import re
import subprocess
import sys
import tokenize
from pathlib import Path

from check_doc_style import HUNK, git

SOURCE = re.compile(r"^(?:lean/.*\.lean|(?:src|tools)/.*\.(?:cpp|h|hpp|c|py))$")
STRING = r'"(?:\\.|[^"\\])*"'
CPP = re.compile(STRING + r"""|'(?:\\.|[^'\\])'|//[^\n]*|/\*.*?\*/""", re.S)
LEAN = re.compile(STRING + r"|--[^\n]*|/-", re.S)
DELIM = re.compile(r"/-|-/")
GUARD = re.compile(r"\s*#guard_msgs\b")


def staged():
    files = {}
    diff = git("-c", "core.quotePath=false", "diff", "--cached", "--no-color", "--no-ext-diff",
               "--diff-filter=ACMR", "-M", "-U0", "--src-prefix=a/", "--dst-prefix=b/", "--", "lean", "src", "tools")
    path = None
    for line in diff.splitlines():
        if line.startswith("diff --git "):
            path = None
        elif path is None and line.startswith("+++ b/"):
            path = line[6:].rstrip("\t")
        elif path and SOURCE.fullmatch(path) and (match := HUNK.match(line)):
            start, count = int(match[1]), int(match[2] or 1)
            if count:
                files.setdefault(path, set()).update(range(start, start + count))
    return files


def blocks(text, lean):
    pattern = LEAN if lean else CPP
    pos = 0
    while match := pattern.search(text, pos):
        start, pos = match.span()
        if text[start] in "\"'":
            continue
        if lean and match[0] == "/-":
            depth = 1
            while depth and (marker := DELIM.search(text, pos)):
                depth += 1 if marker[0] == "/-" else -1
                pos = marker.end()
        yield start, pos


def marks(path, text):
    if path.endswith(".py"):
        for t in tokenize.generate_tokens(io.StringIO(text).readline):
            if t.type == tokenize.COMMENT:
                yield t.start[0], bool(re.match(r"#(?:!|\s*(?:noqa|type:|fmt:|ruff:|coding[:=]))", t.string))
        return
    number, prev = 1, 0
    for start, end in blocks(text, path.endswith(".lean")):
        number += text.count("\n", prev, start)
        prev = start
        body = text[start:end]
        exempt = ("Copyright" in body or body.startswith(("// namespace", "// clang-format"))
                  or (body.startswith("/--") and (GUARD.match(text, end)
                      or (path.startswith("lean/Meaning/") and "§" in body))))
        for i in range(number, number + body.count("\n") + 1):
            yield i, exempt


def count(path, changed):
    text = Path(path).read_text(encoding="utf-8") if changed is None else git("show", ":" + path)
    lines = {n for n, line in enumerate(text.split("\n"), 1) if line.strip()}
    if changed is not None:
        lines &= changed
    comments = set()
    for n, exempt in marks(path, text):
        if exempt:
            lines.discard(n)
        elif n in lines:
            comments.add(n)
    return len(lines & comments), len(lines)


def main(everything):
    if everything:
        paths = {p: None for p in git("ls-files", "-z", "--", "lean", "src", "tools").split("\0") if SOURCE.fullmatch(p)}
    else:
        paths = staged()
    seen = {}
    for path, wanted in paths.items():
        try:
            seen[path] = count(path, wanted)
        except (OSError, ValueError, tokenize.TokenError, SyntaxError, subprocess.CalledProcessError) as err:
            print(f"comment share skipped {path}: {err}")
    comments = sum(a for a, _ in seen.values())
    lines = sum(b for _, b in seen.values())
    if lines and (everything or comments * 10 >= lines):
        print(f"Comment share {comments}/{lines} nonblank {'working tree' if everything else 'staged new'} lines ({comments/lines:.1%}). "
              "Aim below 10%. Prefer a type, proof or check to a reminder. See skills/implementation.md.")
        for path, (a, b) in sorted(seen.items(), key=lambda r: -r[1][0])[:5]:
            if a and a * 10 >= b:
                print(f"  {path}  {a}/{b}")


if __name__ == "__main__":
    main("--all" in sys.argv)
