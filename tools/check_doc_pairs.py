import sys

import check_spec_translation

PAIRS = (
    ("README.zh.md", "README.md"),
    ("docs/getting-started.zh.md", "docs/getting-started.md"),
    ("docs/tour.zh.md", "docs/tour.md"),
    ("docs/for-gdscript-users.zh.md", "docs/for-gdscript-users.md"),
    ("docs/status.zh.md", "docs/status.md"),
    ("docs/how-it-is-built.zh.md", "docs/how-it-is-built.md"),
)


def main():
    staged = set(check_spec_translation.git("diff", "--cached", "--name-only", "-z").split("\0")) - {""}
    errors = []
    for pair in PAIRS:
        for path in sorted(staged & set(pair)):
            other = pair[1 - pair.index(path)]
            if other not in staged:
                errors.append(f"{path} is staged without {other}: the two versions state the same facts, scope and commitments, so change both in the same commit.")
    for error in errors:
        print(error, file=sys.stderr)
    spec_stale = check_spec_translation.SOURCE in staged and check_spec_translation.main()
    return 1 if errors or spec_stale else 0


if __name__ == "__main__":
    sys.exit(main())
