"""Counts the levels of spec 01 §1.1 item 5 by the tree, and tries the limit of the function against it.

    python tests/grammar/levels.py [COUNT [SEED]]

`below` states the rule once more, over the tree that a source gives. COUNT (400) expressions, types, patterns and lines
of statements of back.py, and chains that are long in one operator, are put into as many brackets or blocks as leave them
exactly 256 levels, and into one more: the first has to be read, the second refused.
"""

import random
import re
import sys

import back
import reader

LIMIT = 256
EXPRESSIONS = {"name", "literal", "self", "super", "getNode", "paren", "arrayLiteral", "dictLiteral", "lambda", "postfixChain", "await", "unary", "binary",
               "cast", "typeTest", "ternaryChain", "typeOperand"}
TYPES = {"typeName", "parenType", "funcType"}


def below(node):
    """How many levels a tree has."""
    if isinstance(node, str):
        return 0
    kind, parts = node[0], [below(part) for part in node[1:]]
    deepest = max(parts, default=0)
    if kind == "postfixChain" or kind == "binary" and node[2] == "power":
        # Each link and each `**` puts all before it a level lower.
        height, *rest = (p for p, part in zip(parts, node[1:]) if isinstance(part, list))
        for part in rest:
            height = 1 + max(height, part)
        return height
    if kind == "ternaryChain":
        *branches, height = parts
        for n in range(len(branches) - 2, -1, -2):
            height = 1 + max(height, *branches[n : n + 2])
        return height
    if kind == "block":
        return 1 + deepest
    if kind == "constructorPattern":
        # What its path says belongs to the pattern itself.
        path = next(part for part in node[1:] if part[0] == "typeName")
        return 1 + max(below(path) - 1, *(p for p, part in zip(parts, node[1:]) if part is not path))
    if kind in EXPRESSIONS or kind in TYPES or kind.endswith("Pattern") and kind not in ("restPattern", "fieldPattern"):
        return 1 + deepest
    return deepest


def blocks(line, n):
    return "func f ( ) :\n" + "".join("\t" * (k + 1) + "if x :\n" for k in range(n)) + "\t" * (n + 1) + line


# How each kind of tree is put `n` levels lower.
LOWER = {
    back.exprs: lambda t, n: "var v = " + "( " * n + t + " )" * n,
    back.types: lambda t, n: "var v : " + "T [ " * n + t + " ]" * n,
    back.patterns: lambda t, n: "func f ( ) :\n\tmatch x :\n\t\t" + "[ " * (n - 1) + t + " ]" * (n - 1) + " : pass",
    back.simple: blocks,
}


def main(count=400, seed=1):
    pick, failed = random.Random(seed), 0
    tried = []
    for make in LOWER:
        for size in 1, 2, 3, 4:
            tried += [(make, t) for t, _ in pick.sample(make(size), min(count, len(make(size))))]
    for chain in ". m", "( )", "[ 1 ]", "as T", "is T", "** x", "- x", "== x", "and x", "if c else x", "* x + x", "- x ** x":
        base = "x" if chain != "( )" else "x ( ) . m"
        tried += [(back.exprs, f"{base} {' '.join([chain if chain != '( )' else '( ) . m'] * n)}") for n in (1, 2, 5, 60, 127)]
    read, places = [], []
    for (make, text), got in zip(tried, reader.lines([LOWER[make](t, 1) + "\n" for make, t in tried])):
        if not got.startswith("!"):
            read.append((make, text, below(back.nested(got)) - 1))
    for more, wanted in (0, False), (1, True):
        texts = [LOWER[make](text, LIMIT - own + more) + "\n" for make, text, own in read]
        for (make, text, own), got in zip(read, reader.lines(texts)):
            if (reader.refused(got) is not None) != wanted:
                failed += 1
                if failed <= 10:
                    print(f"{make.__name__ if hasattr(make, '__name__') else make}: {text[:80]!r} has {own} levels, in {LIMIT - own + more} more: {got[:80]}")
    print(f"{len(read)} trees of {len(tried)}, {failed} whose levels the function counts in another way")
    return failed > 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(*map(int, sys.argv[1:])))
