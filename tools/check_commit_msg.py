import re
import sys

LIMIT = 72
# How a fixed defect was found, so that what each check catches can be counted.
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
FOUND_BY_LINE = re.compile(r"Found-by: (\S+)( \(.+\))?")
FIXES_LINE = re.compile(r"Fixes: [0-9a-f]{7,40}")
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


def check(lines):
    while lines and not lines[0]:
        lines.pop(0)
    while lines and not lines[-1]:
        lines.pop()
    if not lines or lines[0].startswith('Revert "'):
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
    for number, line in enumerate(lines[2:], 3):
        if len(line) > LIMIT and "http://" not in line and "https://" not in line and " " in line.lstrip(" -*"):
            errors.append(f"line {number} has {len(line)} characters; wrap the body at {LIMIT} columns.")
        if line.startswith("Found-by:"):
            match = FOUND_BY_LINE.fullmatch(line)
            if not match or match.group(1) not in FOUND_BY:
                errors.append(f"line {number}: write 'Found-by: <how>', optionally followed by ' (detail)', where how is one of {', '.join(FOUND_BY)}.")
        if line.startswith("Fixes:") and not FIXES_LINE.fullmatch(line):
            errors.append(f"line {number}: write 'Fixes: <hash>', the commit that brought the defect.")
    if any(line.startswith("Fixes:") for line in lines) and not any(line.startswith("Found-by:") for line in lines):
        errors.append(f"a fix says how its defect was found: add 'Found-by: <how>', where how is one of {', '.join(FOUND_BY)}.")
    return errors


def main():
    lines = []
    with open(sys.argv[1], encoding="utf-8", errors="replace") as file:
        for line in file.read().split("\n"):
            if line.startswith("# ------------------------ >8"):
                break
            if not line.startswith("#"):
                lines.append(line.rstrip())
    errors = check(lines)
    for error in errors:
        print(error, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
