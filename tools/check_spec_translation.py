"""Verify the English documentation in a frozen release snapshot."""

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAIRS = (
    ("README.zh.md", "README.md"),
    ("docs/getting-started.zh.md", "docs/getting-started.md"),
    ("docs/tour.zh.md", "docs/tour.md"),
    ("docs/for-gdscript-users.zh.md", "docs/for-gdscript-users.md"),
    ("docs/status.zh.md", "docs/status.md"),
    ("docs/how-it-is-built.zh.md", "docs/how-it-is-built.md"),
    ("docs/language-spec.zh.md", "docs/language-spec.md"),
)


def verify(directory, source_ref):
    yield "Off on rebuild-0.6: PAIRS holds the old spec, docs/language-spec.zh.md, which docs/spec/ replaced, and which English editions a release of the new spec ships is not decided."
    return
    for source, translation in PAIRS:
        output = directory / translation
        source_path = directory / source
        if not source_path.is_file() or not output.is_file():
            yield f"Missing release pair: {source} and {translation} in {directory}"
            continue
        ref_source = "README.md" if source == "README.zh.md" and subprocess.run(["git", "rev-parse", "--verify", f"{source_ref}:{source}"], cwd=ROOT, capture_output=True).returncode else source
        blob = subprocess.run(["git", "rev-parse", "--verify", f"{source_ref}:{ref_source}"], cwd=ROOT, capture_output=True, text=True)
        if blob.returncode:
            yield f"Missing source {source_ref}:{source}"
            continue
        expected = blob.stdout.strip()
        actual = subprocess.check_output(["git", "hash-object", f"--path={source}", str(source_path.resolve())], cwd=ROOT, text=True).strip()
        if actual != expected:
            yield f"{source} differs from {source_ref}:{source}"
        marker = f"<!-- Generated from {source}, git blob {expected} -->"
        with output.open(encoding="utf-8") as file:
            if file.readline().rstrip("\r\n") != marker:
                yield f"{translation}: expected first line {marker}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-ref", default="HEAD")
    parser.add_argument("--directory", type=Path, default=ROOT)
    args = parser.parse_args()
    errors = list(verify(args.directory, args.source_ref))
    for error in errors:
        print(error, file=sys.stderr)
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
