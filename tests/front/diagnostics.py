"""Checks tests/front/diagnostics.txt, which says what each rule of chapters 1
to 7 of the spec makes an error, a warning or a hint, and which of the rules
make none.

    python tests/front/diagnostics.py

A sentence of the spec that forbids or demands something has a word such as
"必须" in it (WORDS). Each such sentence has to hold the words of a line of the
table. So a rule without a line shows, and so does a line whose rule was
reworded: its words are no longer found, or found twice. A line for all the rest
of a section or item has their number for its words (`*12`), so that one more
shows. A sentence with a word of STRONG in it always needs a line of its own.

A code that no rule leads to, such as a defect that the compiler finds in
itself, is listed under "Without a rule". A rule that names it then shows.

What the script cannot see: a second rule in a sentence that has a line, and a
rule without any of the words. tests/front/diagnostics.txt was made by reading
the chapters in full.
"""

import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
TABLE = ROOT / "tests" / "front" / "diagnostics.txt"
ISSUE = ROOT / "lean" / "Front" / "Issue.lean"
STRONG = ("编译错误", "报错", "警告", "提示", "禁止", "严禁", "不允许", "仅允许", "只允许", "不支持", "不接受")
WORDS = STRONG + ("必须", "不得", "须", "只能", "唯一", "不可", "不能", "至多", "拒绝", "拒收", "非法", "歧义", "互斥", "冲突", "仅限", "仅适用", "要求")
# Who finds it: the parser, in Lean the call for an item, the check of a
# declaration, of a body, of a file or of a scene, or C++ when it shows reports.
FINDERS = ("parser", "item", "decl", "body", "file", "scene", "show")
IN_LEAN = ("item", "decl", "body", "file", "scene")
# The parser answers for these, and the check of a body has one of them too: the parser in Lean takes `super()` anywhere.
AGAIN = {"misplaced"}
NONE = ("runs", "tool", "says", "same")


def sentences():
    """(chapter, rule, text) of every sentence, cell and line of an example."""
    for path in sorted((ROOT / "docs" / "spec").glob("0[1-7]-*.md")):
        rule, section = None, None
        for line in path.read_text(encoding="utf-8").splitlines():
            heading = re.match(r"#{2,4} (\d+(?:\.\d+)+)\s", line)
            item = re.match(r"(\d+)\. ", line)
            if heading:
                rule = section = heading[1]
            elif item and section:
                rule = f"{section}.{item[1]}"
            for text in re.split(r"(?<=[。；])|(?<!\\)\|", line):
                if text.strip():
                    yield path.name[:2], rule, text.strip()


def lean_codes():
    """What `Issue.code` and `Issue.severity` say, by code."""
    text = ISSUE.read_text(encoding="utf-8")
    arms = re.findall(r'^  ((?:\| \.\w+(?: (?:_|\.\.))? )+)=> "(\w+)"', text, re.M)
    names = {name: code for arm, code in arms for name in re.findall(r"\| \.(\w+)", arm)}
    severity = text[text.index("def severity"):text.index("def stands")]
    stands = text[text.index("def stands"):text.index("def fits")]
    of = {}
    for name, code in names.items():
        level = next((l.rsplit(".", 1)[1].strip() for l in severity.splitlines() if re.search(rf"\.{name}\b", l) and "=>" in l), "error")
        place = "node"
        for arm in re.findall(r"((?:\s*\| \.[^=]*)+)=> \.(\w+)", stands):
            if re.search(rf"\.{name}\b", arm[0]):
                place = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", arm[1]).lower()
        of[code] = (level, place)
    return of


def main():
    errors = []
    codes, alone, rules, exempt = {}, set(), [], []
    part = None
    for number, line in enumerate(TABLE.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("## "):
            part = line[3:].split(":")[0]
        if not line.strip() or line.startswith("#"):
            continue
        cells = [c.strip() for c in line.split(" | ")]
        want = {"Codes": 6, "Without a rule": 2, "Rules": 4, "No diagnostic": 3}[part]
        if len(cells) != want:
            errors.append(f"line {number}: {len(cells)} cells instead of {want}")
        elif part == "Codes":
            codes[cells[0]] = cells
        elif part == "Without a rule":
            alone.add(cells[0])
        elif part == "Rules":
            rules.append((number, cells))
        else:
            exempt.append((number, cells))

    lean = lean_codes()
    for code, cells in codes.items():
        level, finder, place = cells[1], cells[2], cells[3]
        for f in finder.split(", "):
            if f not in FINDERS:
                errors.append(f"{code}: no finder {f}")
        in_lean = any(f in IN_LEAN for f in finder.split(", "))
        if code in AGAIN and code in lean:
            continue
        if in_lean != (code in lean):
            errors.append(f"{code}: found by {finder}, and Issue.lean " + ("has it" if code in lean else "does not have it"))
        elif in_lean and lean[code] != (level, place):
            errors.append(f"{code}: {level} at {place}, in Issue.lean {lean[code][0]} at {lean[code][1]}")
    errors += [f"{code}: in Issue.lean and not in the table" for code in lean if code not in codes]
    used = {c for _, cells in rules for c in cells[2].split(", ")}
    errors += [f"{code}: no rule names it" for code in codes if code not in used | alone]
    errors += [f"{code}: listed without a rule, and is no code" for code in alone - codes.keys()]
    errors += [f"{code}: listed without a rule, and a rule names it" for code in alone & used]
    errors += [f"line {n}: no code {c}" for n, cells in rules for c in cells[2].split(", ") if c not in codes]
    errors += [f"line {n}: no reason {cells[2]}" for n, cells in exempt if cells[2].split(":")[0] not in NONE]

    said = list(sentences())
    covered = collections.Counter()
    rest = {cells[0]: (n, int(cells[1][1:])) for n, cells in exempt if re.fullmatch(r"\*\d+", cells[1])}
    for number, (rule, words, *_) in rules + exempt:
        if re.fullmatch(r"\*\d+", words):
            continue
        found = [i for i, (chapter, r, text) in enumerate(said) if chapter == f"{int(rule.split('.')[0]):02}" and words in text]
        if len(found) != 1:
            errors.append(f"line {number}: {len(found)} sentences with: {words}")
        elif said[found[0]][1] != rule:
            errors.append(f"line {number}: {rule} should be {said[found[0]][1]}: {words}")
        covered.update(found)
    open_, under = 0, collections.defaultdict(list)
    for i, (chapter, rule, text) in enumerate(said):
        strong = any(w in text for w in STRONG)
        if covered[i] or not (strong or any(w in text.replace("无须", "") for w in WORDS)):
            continue
        over = max((r for r in rest if (rule + ".").startswith(r + ".")), key=len, default=None)
        if over and not strong:
            under[over].append(text)
            continue
        open_ += 1
        errors.append(f"no line: {rule}{' !' if strong else ''}: {text}")
    for rule, (number, count) in rest.items():
        if len(under[rule]) != count:
            errors.append(f"line {number}: {rule} has {len(under[rule])} sentences more, not {count}:")
            errors += ["    " + t for t in under[rule]]

    levels = collections.Counter(c[1] for c in codes.values())
    print(f"{len(codes)} codes ({', '.join(f'{n} {l}' for l, n in levels.items())}), {len(alone)} without a rule, "
          f"{len(rules)} rules, "
          f"{len(exempt)} lines without a diagnostic, {open_} sentences without a line")
    print("\n".join(errors) or "no errors")
    return bool(errors)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
