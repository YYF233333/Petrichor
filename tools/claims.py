"""Holds the reasons in lean/Basis/Claims to the text of the spec, and counts them.

    python tools/claims.py [--list KIND]... [--clause ADDRESS]

Each claim there names the words it starts with, and goes to where the next one
starts. This checks that the first begins with the clause and that the others
follow in the order of the text, so that no part of a clause is without a
reason. Lean checks the rest: that every clause is there, for the text as it
is, and that what a claim names is a theorem, a choice or an answer of Godot.

Prints a table of the claims by section and kind, and how many of them say that
GDScript does otherwise (`unlike`), and what a person has to read of the questions
to Godot. `--list` prints the claims of a kind, or
those `unlike`, with their text, and `--clause` those of one clause. Exits with 1 if a
claim does not stand in its clause.
"""

import collections
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests" / "cases"))
import index  # noqa: E402

SECTIONS = re.findall(r'"([^"]+)"', re.search(r"^#audit (.*)", (ROOT / "lean" / "Basis.lean").read_text(encoding="utf-8"), re.M)[1])
UNLIKE = "unlike"
KINDS = ["fact", "follows", "choice", "given", "worded", "principle", "assumed", "pending", "unreasoned", "contradicts", "names"]
TEXT = r'"(?:\\.|[^"\\])*"'


def read():
    """[address, start, kind, what it names, sentences] of every claim, in order."""
    for path in sorted((ROOT / "lean" / "Basis" / "Claims").glob("*.lean")):
        address = None
        for line in path.read_text(encoding="utf-8").splitlines():
            if clause := re.match(r'clause "([^"]+)"', line):
                address = clause[1]
            elif claim := re.match(rf"\| ({TEXT}) : (\w+)(.*)", line):
                said = [json.loads(t) for t in re.findall(TEXT, claim[3])]
                yield address, json.loads(claim[1]), claim[2], re.sub(TEXT, "", claim[3]).split(), said


def section(address):
    return next(s for s in SECTIONS if re.match(re.escape(s) + r"(?!\d)", address))


def asked():
    """What a person has to read of the questions to Godot: scripts with a gap that is filled from a list, single scripts, and what is supposed."""
    text = "\n".join(p.read_text(encoding="utf-8") for p in sorted((ROOT / "lean" / "Basis").glob("Engine*.lean")))
    all_, many = re.findall(r"^asked (\w+) : ", text, re.M), re.findall(r"^asked (\w+) : \(\w+ ∈ ", text, re.M)
    return len(many), len(all_) - len(many), len(re.findall(r"^suppose ", text, re.M))


def main(arguments):
    spec, wrong = index.rules(), []
    claims, places = list(read()), collections.defaultdict(list)
    for address, start, *rest in claims:
        text = re.sub(r"\s+", " ", spec.get(address, ("",))[0])
        after = places[address][-1][0] + 1 if places[address] else 0
        at = text.find(start, after)
        if at < 0 or (not places[address] and at > 0):
            wrong.append(f"{address}: `{start}` " + ("does not stand there, behind the claim before it" if at < 0 else "is not how the clause begins"))
            at = max(after, at)
        places[address].append([at, start, *rest])
    parts = {}
    for address, found in places.items():
        text = re.sub(r"\s+", " ", spec.get(address, ("",))[0])
        ends = [f[0] for f in found[1:]] + [len(text)]
        parts[address] = [(text[f[0]:end].strip(), *f[2:]) for f, end in zip(found, ends)]
    wanted, one = [b for a, b in zip(arguments, arguments[1:]) if a == "--list"], [b for a, b in zip(arguments, arguments[1:]) if a == "--clause"]
    for address, found in parts.items():
        for text, kind, named, said in found:
            if kind in wanted or address in one or (UNLIKE in wanted and UNLIKE in named):
                print(f"{address} [{kind} {' '.join(named)}] {text}\n" + "".join(f"    {s}\n" for s in said))
    if not wanted and not one:
        rows = collections.defaultdict(collections.Counter)
        for address, found in parts.items():
            rows[section(address)]["clauses"] += 1
            for _, kind, named, _ in found:
                rows[section(address)][kind] += 1
                rows[section(address)][UNLIKE] += UNLIKE in named
        shown = [s for s in SECTIONS if s in rows]
        rows["all"] = sum((rows[s] for s in shown), collections.Counter())
        print("section  clauses  claims  " + "  ".join([*KINDS, UNLIKE]))
        for s in [*shown, "all"]:
            print(f"{s:7}  {rows[s]['clauses']:7}  {sum(rows[s][k] for k in KINDS):6}  " + "  ".join(f"{rows[s][k]:{len(k)}}" for k in [*KINDS, UNLIKE]))
        print("asked of Godot: %d scripts with a gap, each for a list of cases, and %d single ones; supposed for all inputs: %d" % asked())
        print("\n".join(wrong) or "each claim stands in its clause")
    return bool(wrong)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(sys.argv[1:]))
