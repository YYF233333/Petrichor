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
FOUND_BY_LINE = re.compile(r"Found-by: (\S+)( \(\S(?:.*\S)?\))?")
BODY_LINE = re.compile(
    r"(?:Why|Break): \S.*"
    r"|Cite: (?:spec §\d+(?:\.\d+)*|(?:engine )?[0-9a-fA-F]{7,40} [^\s:]+:[1-9]\d*)"
    r"|Perf: \S.*? \S.*? -> \S.*? \([^()]+\)"
    r"|Fixes: [0-9a-fA-F]{7,40}"
)
EXAMPLE = """Example (the subject alone is sufficient):

Tools: Validate release inputs

Why: The tag supplies the files consumed by the documentation site.
Cite: spec §13.2
Cite: engine 6b1d992 core/io/resource_loader.cpp:622
Perf: clean build 12 s -> 8 s (same runner)
Break: Older archives must be regenerated.
Fixes: abc1234
Found-by: tests (release archive)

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


def check(lines):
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
    if len(body) > 8:
        errors.append("keep at most eight nonempty body lines.")
    for number, line in enumerate(lines[2:], 3):
        if not line.strip() or BODY_LINE.fullmatch(line):
            continue
        found = FOUND_BY_LINE.fullmatch(line)
        if not found or found[1] not in FOUND_BY:
            errors.append(f"line {number} does not match a structured body field.")
    if any(line.startswith("Fixes:") for line in body) and not any(line.startswith("Found-by:") for line in body):
        errors.append("a Fixes field requires Found-by.")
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
    if errors:
        print(EXAMPLE, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
