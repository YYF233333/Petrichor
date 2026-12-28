import difflib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 72
FOUND_BY = (
    "review",
    "reading",
    "hand-try",
    "tests",
    "ci",
    "fuzz",
    "differential",
    "sanitizer",
    "real-project",
    "user",
)
FOUND_BY_LINE = re.compile(r"Found-by: (\S+)( \(\S(?:.*\S)?\))?")
SETTLED_LINE = re.compile(r"Settled: (owner (?:\d{4}-)?\d{2}-\d{2}|[0-9a-fA-F]{7,40}|[A-Za-z0-9_./-]+) \(\S(?:.*\S)?\)")
BODY_LINE = re.compile(
    r"(?:Why|Break): \S.*"
    r"|Cite: (?:spec §\d+(?:\.\d+)*|(?:engine )?[0-9a-fA-F]{7,40} [^\s:]+:[1-9]\d*)"
    r"|Perf: \S.*? \S.*? -> \S.*? \([^()]+\)"
    r"|Fixes: [0-9a-fA-F]{7,40}"
)
BULLET = re.compile(r"^([+-])(\s*)-\s+(\S.*)$")
WORDS = re.compile(r"[A-Za-z0-9_./§#-]{4,}")
EXAMPLE = """Example (the subject alone is sufficient):

Tools: Validate release inputs

Why: The tag supplies the files consumed by the documentation site.
Cite: spec §13.2
Cite: engine 6b1d992 core/io/resource_loader.cpp:622
Perf: clean build 12 s -> 8 s (same runner)
Break: Older archives must be regenerated.
Fixes: abc1234
Found-by: tests (release archive)
Settled: 75334b56 (bound property accessors)

Found-by values: """ + ", ".join(FOUND_BY)
AREAS = (
    "Spec",
    "Arch",
    "Survey",
    "Compiler",
    "Bytecode",
    "Runtime",
    "Adapter",
    "Editor",
    "Tests",
    "Bench",
    "Tools",
    "Docs",
    "Backlog",
)


def similarity(old, new):
    ratio = difflib.SequenceMatcher(None, old, new).ratio()
    left, right = set(WORDS.findall(old.lower())), set(WORDS.findall(new.lower()))
    overlap = len(left & right) / min(len(left), len(right)) if left and right else 0.0
    return max(ratio, overlap)


def retired_backlog_items(diff_text):
    removed, added, root_indent = [], [], None
    for line in diff_text.splitlines():
        if line.startswith(("+++", "---", "@@")):
            if line.startswith("@@"):
                root_indent = None
            continue
        match = BULLET.match(line)
        if not match:
            if line.startswith(" "):
                root_indent = None
            continue
        sign, indent, text = match[1], len(match[2]), match[3].strip()
        if sign == "-":
            if root_indent is not None and indent > root_indent:
                continue
            root_indent = indent
            removed.append(text)
        else:
            added.append(text)
    pool = list(added)
    retired = []
    for old in removed:
        best = max(range(len(pool)), key=lambda i: similarity(old, pool[i]), default=None)
        if best is not None and similarity(old, pool[best]) >= 0.55:
            pool.pop(best)
        else:
            retired.append(old)
    return retired


def git_ok(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True).returncode == 0


def valid_settled(repo, target):
    if target.startswith("owner ") or repo is None:
        return True
    if subprocess.run(["git", "-C", str(repo), "ls-files", "--error-unmatch", "--", target], capture_output=True).returncode == 0:
        return True
    return bool(re.fullmatch(r"[0-9a-fA-F]{7,40}", target)) and git_ok(repo, "cat-file", "-e", f"{target}^{{commit}}")


def staged_backlog_diff(repo):
    if repo is None:
        return ""
    out = subprocess.run(["git", "-C", str(repo), "diff", "--cached", "-U0", "--no-color", "--", "BACKLOG.md"], capture_output=True, text=True, encoding="utf-8")
    return out.stdout if out.returncode == 0 else ""


def check(lines, repo=None, backlog_diff=None):
    lines = list(lines)
    while lines and not lines[0]:
        lines.pop(0)
    while lines and not lines[-1]:
        lines.pop()
    if not lines:
        return ["a subject is required."]
    if re.fullmatch(r'Revert ".+"', lines[0]):
        return []

    errors = []
    subject = lines[0]
    if len(subject) > LIMIT:
        errors.append(f"the subject has {len(subject)} characters; keep it within {LIMIT}.")
    area, sep, summary = subject.partition(": ")
    if not sep or area not in AREAS:
        errors.append(f"start the subject with '<Area>: ', where Area is one of {', '.join(AREAS)}.")
    elif not summary or not summary[0].isupper():
        errors.append("capitalize the summary after '<Area>: '.")
    if subject.endswith("."):
        errors.append("leave off the full stop at the end of the subject.")

    if len(lines) > 1 and lines[1]:
        errors.append("the subject runs on to a second line; leave a blank line before the body.")
    body = [line for line in lines[2:] if line.strip()]
    settled = []
    prose = 0
    for number, line in enumerate(lines[2:], 3):
        if not line.strip():
            continue
        if match := SETTLED_LINE.fullmatch(line):
            settled.append(match[1])
            if not valid_settled(repo, match[1]):
                errors.append(f"line {number}: Settled target '{match[1]}' is neither a commit, a tracked path nor 'owner MM-DD'.")
            continue
        prose += 1
        if BODY_LINE.fullmatch(line):
            continue
        found = FOUND_BY_LINE.fullmatch(line)
        if not found or found[1] not in FOUND_BY:
            errors.append(f"line {number} does not match a structured body field.")
    if prose > 8:
        errors.append("keep at most eight nonempty body lines (excluding Settled lines).")
    if any(line.startswith("Fixes:") for line in body) and not any(line.startswith("Found-by:") for line in body):
        errors.append("a Fixes field requires Found-by.")
    diff_text = staged_backlog_diff(repo) if backlog_diff is None else backlog_diff
    retired = retired_backlog_items(diff_text) if diff_text else []
    if len(settled) < len(retired):
        sample = retired[len(settled)][:48]
        errors.append(f"BACKLOG.md retires {len(retired)} item(s) ('{sample}…'); record each with 'Settled: <commit|path|owner MM-DD> (<item>)'.")
    return errors


def main():
    lines = []
    with open(sys.argv[1], encoding="utf-8", errors="replace") as file:
        for line in file.read().split("\n"):
            if line.startswith("# ------------------------ >8"):
                break
            if not line.startswith("#"):
                lines.append(line.rstrip())
    errors = check(lines, repo=ROOT)
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print(EXAMPLE, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
