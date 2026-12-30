"""Check every portable entry and Grey reference, also in code, including when only its target moved."""

import argparse
import io
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "skills"))
import grey

ENTRIES = {"AGENTS.md", "CLAUDE.md", "GEMINI.md"}


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, input=data)


def pages(names, staged):
    if not staged:
        return {name: (ROOT / name).read_text(encoding="utf-8") for name in names}
    requests = "".join(f":{name}\n" for name in names).encode()
    stream = io.BytesIO(git("cat-file", "--batch", data=requests))
    result = {}
    for name in names:
        _, kind, size = stream.readline().split()
        if kind != b"blob":
            raise ValueError(f"{name}: expected staged file")
        result[name] = stream.read(int(size)).decode("utf-8")
        stream.read(1)
    return result


def named(staged):
    """The Grey records whose paths stand in other files, each with the file."""
    found = subprocess.run(["git", "grep", "-zIoE", "--no-color", "--no-line-number", "--no-column", *(["--cached"] if staged else []), "grey/GREY-[0-9]{4,}",
                            "--", ".", ":(exclude)grey/", ":(exclude)thirdparty/"], cwd=ROOT, capture_output=True)
    if found.returncode not in (0, 1):  # 1 is no match.
        raise subprocess.CalledProcessError(found.returncode, found.args, found.stdout, found.stderr)
    return sorted({tuple(line.split("\0")) for line in found.stdout.decode("utf-8").splitlines()})


def check(staged):
    files = set(git("ls-files", "-z").decode().split("\0")[:-1])
    if not staged:
        files = {p for p in files if (ROOT / p).exists()}
    missing = ENTRIES - files
    if missing:
        sys.exit(f"Missing agent entry: {sorted(missing)}")
    guides = {p for p in files if p.startswith("skills/") and p.endswith(".md")}
    archive = {p for p in files if p.startswith("grey/") and p.endswith(".md")}
    docs = pages(sorted(ENTRIES | guides | archive), staged)
    paths = {ROOT / p for p in files}
    for file in list(paths):
        parent = file.parent
        while parent != ROOT and parent not in paths:
            paths.add(parent)
            parent = parent.parent
    failed = grey.check([ROOT / p for p in sorted(archive)], lambda p: docs[p.relative_to(ROOT).as_posix()], paths.__contains__)
    for entry in git("ls-files", "--stage", "-z", "--", "tools/hooks").decode().split("\0")[:-1]:
        meta, hook = entry.split("\t", 1)
        if hook in files and not meta.startswith("100755 "):
            print(f"Stage hooks as executable: git add --chmod=+x {hook}", file=sys.stderr)
            failed = True
    for source, record in named(staged):
        if f"{record}/README.md" not in files:
            print(f"{source}: missing {record}/README.md. Name the record that covers this now, or restore it.", file=sys.stderr)
            failed = True
    if "@AGENTS.md" not in docs["CLAUDE.md"].splitlines() or "AGENTS.md" not in grey.links(docs["GEMINI.md"]):
        sys.exit("Route CLAUDE.md and GEMINI.md to AGENTS.md")
    seen, pending = set(), ["AGENTS.md"]
    while pending:
        source = pending.pop()
        if source in seen:
            continue
        seen.add(source)
        for link in grey.links(docs[source]):
            target = (ROOT / source).parent.joinpath(link).resolve()
            if target not in paths:
                print(f"{source}: missing {link}. Update the route or restore its target.", file=sys.stderr)
                failed = True
            elif (name := target.relative_to(ROOT).as_posix()) in guides:
                pending.append(name)
    for guide in sorted(guides - seen):
        print(f"{guide}: add a link where its task first occurs, reachable from AGENTS.md", file=sys.stderr)
        failed = True
    return int(failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="read the commit index, including deleted targets")
    sys.exit(check(parser.parse_args().staged))
