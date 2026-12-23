"""Which words touch: what becomes of any two words of spec 01 §1.3 without a blank between them.

    python tests/grammar/touching.py

Two words that are the same two words when they touch are nothing to say. For any others the rule of the longest word
([1.3]) decides, or one of those about numbers and prefixes. They are counted by what stands before and behind, with
an example. The words are all signs of the function's own table, and names, numbers and texts of each kind; three words
are not tried, but for the points behind a number.
"""

import collections
import re
import sys

import reader

OTHERS = {"a name": ["x", "r", "e5", "_", "if", "é"], "a whole number": ["1", "10", "0"], "a number with a point": ["1.5", "1.", ".5"],
          "a number with an exponent": ["1e3"], "a number of another base": ["0xF", "0b1"],
          "a text": ['"s"', "''", 'r"s"'], "a name or path as text": ['&"s"', "^'s'"]}


def signs():
    """The signs, as lean/Grammar/Words.lean lists them."""
    source = (reader.ROOT / "lean" / "Grammar" / "Words.lean").read_text(encoding="utf-8")
    return re.findall(r'"([^"]+)"', source[source.index("def signs") : source.index("]", source.index('"<", ">"'))])


def main():
    kinds = dict.fromkeys(signs(), "a sign") | {w: kind for kind, words in OTHERS.items() for w in words}
    pairs = [(a, b) for a in kinds for b in kinds] + [(f"1 {a}", b) for a in ("..", "...", ".") for b in kinds]
    apart = reader.lines([f"{a} {b}" for a, b in pairs], "words")
    touching = reader.lines([a.replace(" ", "") + b for a, b in pairs], "words")
    groups, same = collections.defaultdict(list), 0
    for (a, b), one, other in zip(pairs, apart, touching):
        if one == other:
            same += 1
            continue
        refused = re.search(r"! \d+ (\S+) ", other)
        what = f"refused by {refused[1]}" if refused else "other words"
        groups[kinds.get(a, "1 and a sign"), kinds[b], what].append((a.replace(" ", "") + b, other.replace("\t", ", ").strip(", ")))
    print(f"{len(pairs)} pairs of {len(kinds)} words, {same} the same")
    for (first, second, what), found in sorted(groups.items()):
        some = "; ".join(f"{text} is {got}" if what[0] == "o" else text for text, got in found[:4])
        print(f"{first}, {second}: {what}, {len(found)}: {some}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
