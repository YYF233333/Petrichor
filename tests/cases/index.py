"""Names the rules of the spec's chapters 1 to 7 that no case here is for.

    python tests/cases/index.py [--accept [RULE WHY]]

A rule is a leaf of the text's lists and tables, or what a section says beside them.
Its address is the section, the number of the item, and then letters and
digits in turn for what is nested in it, in the order of the text: 4.3.2.2c is
the third point of item 2 of §4.3.2, and 4.5.2e the fifth row of its table. A
case that names an item with points counts for the item only.

rules.txt has every address with the fingerprint of its text, as the cases
were last checked against it. When the text has changed, this lists what is
new, gone, moved or reads differently, and each case that names a rule which
reads differently, so that it can be worked out again.

- `--accept` alone takes the rules that only moved: their text is the same. It
  renames them in the cases, in none.txt and in the lists of names. So do this first, and write new
  cases with the new numbers afterwards.
- `--accept RULE WHY` takes one rule that is new, gone or reads differently. WHY
  says which cases were worked out anew, or that only the wording has changed.
  It stands behind the rule in rules.txt until the next change.

There is no way to take several at once: a rule can change what a case gives
without anything else that shows it.

A program is a file or a folder of files. Also checks the form of the cases
(README.md). Exits with 1 if a case is malformed or rules.txt is not for the
present text.
"""

import collections
import hashlib
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KINDS = re.compile(r"^fault (\w+)", re.M).findall((ROOT / "src" / "ops" / "methods.txt").read_text(encoding="utf-8"))
STEPS = re.compile(r"release build|new|frame|call \w+\(.*\)")
NEEDS = " needs Godot"
WRITTEN = (" written with CR LF", " written in Latin-1")
APART = "#> each case is a program"
ADDRESS = r"\d(?:\.\d+)+(?:[a-z]\d*)*"
GODOT = "Godot 4.8"
FAILURE = re.compile(r"! (\w+|\?) at `([^`]+)`")
REFUSAL = re.compile(r"([a-z_]+) at `([^`]+)`")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()[:12]


def brief(text):
    return re.sub(r"[*`|]|\s+", " ", text).strip()[:60].strip()


def label(depth, n):
    """The nth thing nested at a depth: a letter, a digit, a letter, ..."""
    return str(n) if depth % 2 else (chr(96 + n) if n <= 26 else "z" + chr(70 + n))


def rules():
    """Address -> (text, whether it is a rule to find a case for), in order."""
    found, sections, nested, plain = {}, set(), set(), set()
    for path in sorted((ROOT / "docs" / "spec").glob("0[1-7]-*.md")):
        stack, counts, fenced, row = [], {}, False, 0
        for line in path.read_text(encoding="utf-8").splitlines():
            text = line.strip()
            fence = text.startswith("```")
            heading = re.match(r"#{2,4} (\d+(?:\.\d+)+)\s+(.*)", line)
            if heading and not fenced:
                stack, counts, row = [(-1, heading[1], -1)], {}, 0
                found[heading[1]] = heading[2]
                sections.add(heading[1])
                continue
            if not stack or text in ("", "---"):
                row = 0
                continue
            indent = len(line) - len(line.lstrip())
            if not fenced:
                while stack[-1][0] >= indent:
                    stack.pop()
            item = re.match(r"(?:(\d+)\.|-)\s+(.*)", text)
            row = row + 1 if text.startswith("|") else 0
            _, parent, depth = stack[-1]
            if fenced or fence or row in (1, 2) or not (row or item):
                found[parent] += "\n" + text
                if not (fenced or fence or row):
                    plain.add(parent)
            else:
                if item and item[1] and depth < 0:
                    address = f"{parent}.{item[1]}"
                else:
                    depth += 1
                    counts[parent] = counts.get(parent, 0) + 1
                    address = parent + label(depth, counts[parent])
                nested.add(parent)
                found[address] = item[2] if item else text
                if item:
                    stack.append((indent, address, depth))
            fenced ^= fence
    # A section without a paragraph of its own is no rule, nor is what introduces the points of an item.
    return {a: (text, a in sections or a not in nested) for a, text in found.items() if a not in sections or a in plain}


def files():
    return sorted([*HERE.glob("*/*.pet"), *HERE.glob("*/*/*.pet")])


def scenes():
    """The files of the programs that are Godot's, whose comments start with `;`."""
    return sorted([*HERE.glob("*/*/*.tscn"), *HERE.glob("*/*/*.tres"), *HERE.glob("*/*/project.godot")])


def program(path):
    """What a file belongs to: its folder below that of the chapter, or itself."""
    return path if path.parent.parent == HERE else path.parent


def parts(path):
    """[program, text] of a file: one, or one for each case if its first line says so."""
    text = path.read_text(encoding="utf-8")
    if not text.startswith(APART + "\n"):
        return [(program(path), text)]
    return [((path, n), part) for n, part in enumerate(re.split(r"^(?=#> \d)", text, flags=re.M)[1:], 1)]


def cases():
    """[file, line, rules, title, lines, program] of every case."""
    found = []
    for path in files():
        case, whole = None, [key for key, _ in parts(path)]
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if line == APART and number == 1:
                continue
            if line.startswith("#>"):
                body = line[2:]
                head = re.fullmatch(rf" ((?:{ADDRESS} ?)+|{GODOT}): (.+)", body)
                if head or not case:
                    case = [path, number, [head[1]] if head and head[1] == GODOT else head[1].split() if head else [], head[2] if head else "", [], whole[0]]
                    if head and len(whole) > 1:
                        whole.pop(0)
                    found.append(case)
                else:
                    case[4].append((number, body))
            elif line and not line.startswith("#"):
                case = None
    return found


def name_of(case):
    """How runs.txt and seen.txt name it."""
    return f"{case[0].relative_to(HERE).as_posix()} | {' '.join(case[2])}: {case[3]}"


def malformed(case, code, refused):
    """What is wrong with the form of a case; `code` is its program without
    comments, and `refused` whether that has marked errors."""
    path, number, named, _, lines, _ = case
    where = f"{path.relative_to(HERE).as_posix()}:"
    if not named:
        yield f"{where}{number}: no line with rules above this one"
    if lines and lines[0][1] in (NEEDS, *WRITTEN):
        lines = lines[1:]
    if bool(lines) == refused:
        yield f"{where}{number}: " + ("a step in a program with errors" if lines else "no step")
    for number, body in lines:
        if not body.startswith("   "):
            if not STEPS.fullmatch(body[1:]):
                yield f"{where}{number}: no such step"
            called = re.match(r" call (\w+)", body)
            if called and not re.search(rf"@reflect (?:async )?func {called[1]}\(", code):
                yield f"{where}{number}: no method {called[1]} marked @reflect"
        elif body[3:].startswith("!"):
            failure = FAILURE.fullmatch(body[3:])
            if not failure:
                yield f"{where}{number}: not `! KIND at` and a piece in backquotes"
                continue
            if failure[1] not in [*KINDS, "?"]:
                yield f"{where}{number}: methods.txt lists no program error {failure[1]}"
            here = times(failure[2], code) - times("func " + failure[2], code)
            if here != 1:
                yield f"{where}{number}: `{failure[2]}` stands {here} times in the program"


def times(piece, code):
    """How often a piece stands in the code, as whole words."""
    before = r"(?<!\w)" if re.match(r"\w", piece) else ""
    after = r"(?!\w)" if re.search(r"\w$", piece) else ""
    return len(re.findall(before + re.escape(piece) + after, code))


def misplaced(path, text, sign):
    """What is wrong with the marks of refused code in a file."""
    for number, line in enumerate(text.splitlines(), 1):
        if sign in line:
            where = f"{path.relative_to(HERE).as_posix()}:{number}"
            code, *marks = line.split(sign)
            for mark in marks:
                refusal = REFUSAL.fullmatch(mark.strip())
                if not refusal:
                    yield f"{where}: not `{sign} CODE at` and a piece in backquotes"
                elif times(refusal[2], code) != 1:
                    yield f"{where}: `{refusal[2]}` does not stand once in the line"


def table(name):
    """The lines of a file here that start with an address, split after it."""
    path = HERE / name
    lines = path.read_text(encoding="utf-8").splitlines() if path.exists() else []
    return dict(line.split(maxsplit=1) for line in lines if re.match(ADDRESS + " ", line))


def written(listed):
    """rules.txt: each rule with its fingerprint, the start of its text and, behind `|`, why its last change was taken."""
    first = f"# docs/spec, chapters 1 to 7, fingerprint {sha(''.join(l.split()[0] for l in listed.values()))}. Made by index.py --accept."
    (HERE / "rules.txt").write_text("\n".join([first, *(f"{a} {line}" for a, line in listed.items())]) + "\n", encoding="utf-8", newline="\n")


def take(rule, why, spec, moved):
    """Takes one rule into rules.txt, in the order of the text."""
    listed = table("rules.txt")
    if len(why.split()) < 3:
        return f"say why {rule} can be taken: which cases were worked out anew, or that only the wording has changed"
    if moved:
        return "take the rules that only moved first: --accept alone"
    text = spec[rule][0] if rule in spec else None
    if text is None and rule not in listed:
        return f"neither the spec nor rules.txt has a rule {rule}"
    if text is not None and listed.get(rule, "-").split()[0] == sha(text):
        return f"{rule} is taken already"
    if text is None:
        del listed[rule]
    else:
        listed[rule] = f"{sha(text)} {brief(text)} | {why.strip()}"
    order = {a: n for n, a in enumerate(spec)}
    written(dict(sorted(listed.items(), key=lambda l: order.get(l[0], len(order)))))
    return None


def clauses(spec):
    """The addresses that a case should cite: those with a rule of their own and not a heading alone."""
    return [a for a, (_, rule) in spec.items() if rule]


def main(arguments):
    spec, errors, count = rules(), [], collections.Counter()
    now = {a: sha(text) for a, (text, _) in spec.items()}
    listed = table("rules.txt")
    then = {a: line.split()[0] for a, line in listed.items()}
    place = {h: a for a, h in now.items()}
    moved = {a: place[h] for a, h in then.items() if now.get(a) != h and h in place and then.get(place[h]) != h}
    new = [a for a in now if a not in then and a not in moved.values()]
    changed = [a for a in then if a in now and now[a] != then[a] and a not in moved and a not in moved.values()]
    gone = [a for a in then if a not in now and a not in moved]
    if arguments[:1] == ["--accept"] and len(arguments) == 3:
        if refused := take(*arguments[1:], spec, moved):
            print(refused)
            return 1
        print(f"{arguments[1]} is taken")
        return 0
    if arguments == ["--accept"]:
        if not moved:
            print("no rule has only moved; take one that reads differently by --accept RULE WHY")
            return 1
        head = re.compile(rf"^#> (?:{ADDRESS} ?)+:", re.M)
        swap = lambda m: re.sub(ADDRESS, lambda a: moved.get(a[0], a[0]), m[0])
        for path in files():
            text = path.read_text(encoding="utf-8")
            if (moved_to := head.sub(swap, text)) != text:
                path.write_text(moved_to, encoding="utf-8", newline="\n")
                # A title written after the text had changed has the new numbers already.
                print(f"{path.relative_to(HERE).as_posix()}: renamed", ", ".join(sorted({a for l in head.findall(text) for a in re.findall(ADDRESS, l) if a in moved})))
        reasons = (HERE / "none.txt").read_text(encoding="utf-8")
        reasons = re.sub(rf"^{ADDRESS}(?= )", lambda a: moved.get(a[0], a[0]), reasons, flags=re.M)
        (HERE / "none.txt").write_text(reasons, encoding="utf-8", newline="\n")
        for name in "seen.txt", "runs.txt":
            lists = (HERE / name).read_text(encoding="utf-8")
            (HERE / name).write_text(re.sub(rf"(?<= \| )(?:{ADDRESS} ?)+(?=: )", swap, lists), encoding="utf-8", newline="\n")
        order = {a: n for n, a in enumerate(spec)}
        renamed = {moved.get(a, a): line for a, line in listed.items() if a in moved or a not in moved.values()}
        written(dict(sorted(renamed.items(), key=lambda l: order.get(l[0], len(order)))))
        return 0
    if arguments:
        print("python tests/cases/index.py [--accept [RULE WHY]]")
        return 1
    for name, some in ("new", new), ("reads differently", changed), ("gone", gone), ("moved", [f"{a} to {b}" for a, b in moved.items()]):
        if some:
            errors.append(f"since rules.txt was made, {name}: " + ", ".join(some))

    code, refused, found = collections.defaultdict(str), collections.defaultdict(bool), cases()
    for path in files():
        text = path.read_text(encoding="utf-8")
        errors += misplaced(path, text, "#!")
        for key, part in parts(path):
            refused[key] |= "#!" in part
            code[key] += "".join(l + "\n" for l in part.splitlines() if not l.lstrip().startswith("#"))
    for path in scenes():
        text = path.read_text(encoding="utf-8")
        errors += misplaced(path, text, ";!")
        refused[program(path)] |= ";!" in text
    names, known = set(), {l.partition(" | ")[2] for l in (HERE / "seen.txt").read_text(encoding="utf-8").splitlines() if l[:1] != "#"}
    errors += [f"seen.txt: there is no case {name}" for name in sorted(known - {name_of(case) for case in found})]
    for case in found:
        path = case[0]
        # runs.txt, open.txt and seen.txt have a case by its file and title.
        if (path, case[3]) in names:
            errors.append(f"{path.relative_to(HERE).as_posix()}:{case[1]}: another case of this file has the same title")
        names.add((path, case[3]))
        errors += malformed(case, code[case[5]], refused[case[5]])
        for a in case[2]:
            count[a] += 1
            if a in changed:
                errors.append(f"  {a} reads differently: {path.relative_to(HERE).as_posix()}:{case[1]} {case[3]}")
            if a not in spec and a != GODOT:
                errors.append(f"{path.relative_to(HERE).as_posix()}:{case[1]}: the spec has no rule {a}")
    reasons = table("none.txt")
    errors += [f"none.txt: the spec has no rule {a}" for a in reasons if a not in spec]
    errors += [f"none.txt: {a} has a case" for a in reasons if count[a]]
    wanted = clauses(spec)
    for chapter in "1234567":
        mine = [a for a in wanted if a[0] == chapter]
        bare = [a for a in mine if not count[a]]
        print(f"chapter {chapter}: {len(mine)} rules, {len(mine) - len(bare)} with a case, "
              f"{sum(a in reasons for a in bare)} that none.txt says why not")
        for a in bare:
            if a not in reasons:
                print(f"  {a} {brief(spec[a][0])}")
    godot = sum(bool(case[4]) and case[4][0][1] == NEEDS for case in found)
    print(f"{len(found)} cases in {len({case[5] for case in found})} programs, {godot} that need Godot")
    print("\n".join(errors) or "no errors")
    return bool(errors)

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(sys.argv[1:]))
