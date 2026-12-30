import sys


def load_gaps(path):
    result = {}
    section = ""
    for raw_line in open(path, encoding="utf-8"):
        line = raw_line.strip()
        if line == "" or line.startswith("# "):
            continue
        if line.startswith("## "):
            section = line
            continue
        assert section != ""
        words = line.split()
        count = int(words[0])
        label = " ".join(words[1:])
        key = section + " | " + label
        result[key] = count
    return result


before = load_gaps(sys.argv[1])
after = load_gaps(sys.argv[2])

for key in after:
    old_count = before[key] if key in before else 0
    new_count = after[key]
    if new_count > old_count:
        sys.exit(f"gap increased ({old_count} -> {new_count}): {key}")
