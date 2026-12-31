import argparse
import collections
import json
import pathlib
import subprocess
import sys

import index
import run
import steps

PROGRAM = run.ROOT / "lean/.lake/build/bin" / ("spec-cases.exe" if sys.platform == "win32" else "spec-cases")


def encode(requests):
    return b"".join((json.dumps(r, ensure_ascii=False) + "\n").encode() for r in requests)


def compare(trees, folder):
    def inputs(line):
        path = folder / json.loads(line)["files"][0]["path"]
        return [dict(line=n, rules=" ".join(rules), title=title, steps=steps.steps_of(lines))
                for _, n, rules, title, lines, _ in index.cases([path]) if lines]

    with trees.open(encoding="utf-8") as f:
        data = encode(inputs(line) for line in f)
    return subprocess.run([PROGRAM, trees, folder], input=data).returncode


def check(only):
    run.index = index
    projects = {p.name: p for p in run.cases()}
    cases = collections.defaultdict(list)
    for c in steps.cases(projects):
        cases[c.program].append(c)
    counts = collections.Counter()
    skipped = collections.Counter()

    def record(kind, where, result, why):
        counts[kind, result] += 1
        if result == "skip":
            skipped[kind, why] += 1
        if only or result != "skip":
            print(f"{result} {where} {why}".rstrip())

    requests, groups = [], []
    for name, p in projects.items():
        if only and only not in name:
            continue
        many = steps.several(p)
        labels, inputs, marks = [], [], []
        for c in cases[name]:
            where = f"{c.source}:{c.line} {c.key.partition(' | ')[2]}"
            if index.GODOT in c.rules or c.needs_godot or many:
                why = "Godot observation" if index.GODOT in c.rules else "needs Godot" if c.needs_godot else "project"
                record("case", where, "skip", why)
            else:
                inputs.append(dict(line=c.line, rules=" ".join(c.rules), title=c.key, steps=c.steps))
                labels.append(("case", where))
        for m in p.marks:
            f = next(f for f in p.files if f.path == m.path)
            where = f"{f.source}:{f.line + m.line - 1} {m.code} {m.piece}"
            if many or m.code not in ("no_operator", "no_unary"):
                record("mark", where, "skip", "project" if many else "other rules")
            else:
                first, stop = run.marked_bytes(f, m)
                marks.append(dict(code=m.code, first=first, stop=stop, rules=m.rules))
                labels.append(("mark", where))
        if labels:
            f, = [f for f in p.files if not f.path.startswith("lib/")]
            requests.append(dict(path="res://" + f.path, text=f.bytes.decode(), cases=inputs, marks=marks))
            groups.append(labels)

    if requests:
        result = subprocess.run([PROGRAM], input=encode(requests), stdout=subprocess.PIPE, check=True)
        for labels, row in zip(groups, result.stdout.splitlines(), strict=True):
            for (kind, where), (status, why) in zip(labels, json.loads(row), strict=True):
                record(kind, where, status, why)
    for (kind, why), count in skipped.most_common():
        print(f"  {count} {kind}s not checked: {why}")
    print(f"Execution: {counts['case', 'same']} whole, {counts['case', 'partial']} functions only, "
          f"{counts['case', 'skip']} not checked, {counts['case', 'fail']} failed")
    print(f"Refusal: {counts['mark', 'refused']} decided, {counts['mark', 'skip']} not checked, {counts['mark', 'fail']} failed")
    if counts["case", "fail"] or counts["mark", "fail"]:
        return 1
    if only:
        return int(not (counts["case", "same"] or counts["case", "partial"] or counts["mark", "refused"]))
    return int(not (counts["case", "same"] and counts["mark", "refused"]))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--only")
    group.add_argument("--compare", nargs=2, type=pathlib.Path, metavar=("TREES", "CASES"))
    args = parser.parse_args()
    sys.exit(compare(*args.compare) if args.compare else check(args.only))
