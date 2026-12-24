"""Finds where two readings of spec 01 compete for one text, by going from trees to words and back.

    python tests/grammar/back.py [SIZE]

Each form of a tree (lean/Front/Syntax.lean) is written down here with its words, and with no parentheses but
those that are a node themselves. Every tree of up to SIZE nodes (4) is made, for expressions, types, patterns and simple
statements, out of the words of `LEAVES` and one operator of each rank and role, and up to 3 nodes out of `WORDS`. bodies.py
makes larger ones with bodies. Each is read again:

- the same tree: nothing to say;
- another tree: its text has two readings, and the function decides;
- refused: nothing can be written for this tree.

`DECIDED` has the clauses that decide, each with a test for the trees that it is about. Each is a decision of the language
and stands among the claims of lean/Basis/Claims/S1.lean. A tree that none of them is about is a decision that nobody
has seen: it is listed, and the run fails.

What it leaves out: words that the lists here do not have, and more than one operator of a rank; which words a run of
characters is (touching.py looks at any two); declarations but for the ones in `members`.
"""

import collections
import re
import sys

import reader

# Each of these is a list of (text, tree as `grammar trees` writes it).
LEAVES = [("x", "(name x)"), ("1", "(literal int 1)"), ('"s"', '(literal string "s")'), ("$A", '(getNode "A")'), ("%B", '(getNode "%B")'),
          ("super ( )", "(postfixChain (name super) (callLink))"), ("super . m ( )", "(postfixChain (name super) (memberLink m) (callLink))")]
# Words that mean something in some places, and two that are no operand.
WORDS = [(w, f"(name {w})") for w in ("match", "get", "when", "async", "struct", "_", "super")] + [("None", "(literal None)")]
BINARY = {"**": "power", "%": "modulo", "-": "subtract", "<<": "shiftLeft", "&": "bitAnd", "^": "bitXor", "|": "bitOr", "==": "equal", "in": "in_",
          "not in": "notIn", "and": "and", "or": "or"}
UNARY = {"-": "negate", "not": "not"}
OPERATORS = {"binary", "unary", "await", "cast", "typeTest", "ternaryChain", "postfixChain"}


def sums(total, parts):
    """The ways to give so many nodes to so many parts, one each at least."""
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in sums(total - first, parts - 1):
            yield (first, *rest)


def products(sizes, *kinds):
    """The parts of each kind with these sizes."""
    if not sizes:
        yield ()
        return
    for one in kinds[0](sizes[0]):
        for rest in products(sizes[1:], *kinds[1:]):
            yield (one, *rest)


def parts(size, *kinds):
    for sizes in sums(size, len(kinds)):
        yield from products(sizes, *kinds)


KEPT = {}


def kept(make):
    def of(size):
        if (make.__name__, size) not in KEPT:
            KEPT[make.__name__, size] = list(make(size)) if size > 0 else []
        return KEPT[make.__name__, size]
    return of


@kept
def types(n):
    if n == 1:
        yield "T", "(typeName (typeSegment T))"
        yield "T . U", "(typeName (typeSegment T) (typeSegment U))"
        yield "T ?", "(typeName #1 (typeSegment T))"
        yield "func ( )", "(funcType 0:(list))"
        yield "async func ( )", "(funcType #4 0:(list))"
    for (t, s), in parts(n - 1, types):
        yield f"T [ {t} ]", f"(typeName (typeSegment T {s}))"
        yield f"T [ {t} ] ?", f"(typeName #1 (typeSegment T {s}))"
        yield f"T [ {t} ] . U", f"(typeName (typeSegment T {s}) (typeSegment U))"
        yield f"( {t} )", f"(parenType 0:{s})"
        yield f"( {t} ) ?", f"(parenType #1 0:{s})"
        yield f"func ( ) -> {t}", f"(funcType 0:(list) 1:{s})"
        yield f"func ( {t} )", f"(funcType 0:(list (funcTypeParam 0:{s})))"
        yield f"func ( ... {t} )", f"(funcType 0:(list (funcTypeParam #16 0:{s})))"
        yield f"func ( {t} = ... )", f"(funcType 0:(list (funcTypeParam #32 0:{s})))"
    for (t, s), (u, v) in parts(n - 1, types, types):
        yield f"T [ {t} , {u} ]", f"(typeName (typeSegment T {s} {v}))"
        yield f"func ( {t} ) -> {u}", f"(funcType 0:(list (funcTypeParam 0:{s})) 1:{v})"


@kept
def links(n):
    if n == 1:
        yield ". m", "(memberLink m)"
        yield "( )", "(callLink)"
        yield "?", "(tryLink)"
    for (t, s), in parts(n - 1, exprs):
        yield f"( {t} )", f"(callLink {s})"
        yield f"( n = {t} )", f"(callLink (namedArg n 0:{s}))"
        yield f"[ {t} ]", f"(subscriptLink 0:{s})"
    for (t, s), in parts(n - 1, types):
        yield f"[ {t} ]", f"(typeArgsLink {s})"
    for (t, s), (u, v) in parts(n - 1, exprs, exprs):
        yield f"( {t} , {u} )", f"(callLink {s} {v})"
    for (t, s), (u, v) in parts(n - 1, types, types):
        yield f"[ {t} , {u} ]", f"(typeArgsLink {s} {v})"


@kept
def simple(n):
    """The statements that can stand in the line of a lambda."""
    if n == 1:
        for word in "return", "pass", "break":
            yield word, f"({word}Stmt)"
        yield "var x", "(varDecl x)"
    for (t, s), in parts(n - 1, exprs):
        yield t, f"(exprStmt 0:{s})"
        yield f"return {t}", f"(returnStmt 0:{s})"
        yield f"var x = {t}", f"(varDecl x 2:{s})"
        yield f"var x := {t}", f"(varDecl #8 x 2:{s})"
        yield f"const x = {t}", f"(constDecl x 2:{s})"
        yield f"assert ( {t} )", f"(assertStmt {s})"
    for (t, s), in parts(n - 1, types):
        yield f"var x : {t}", f"(varDecl x 1:{s})"
    for (t, s), (u, v) in parts(n - 1, exprs, exprs):
        yield f"{t} = {u}", f"(assignStmt equal 0:{s} 1:{v})"
        yield f"{t} -= {u}", f"(assignStmt minusEqual 0:{s} 1:{v})"
        yield f"assert ( {t} , {u} )", f"(assertStmt {s} {v})"
    for (t, s), (u, v) in parts(n - 1, types, exprs):
        yield f"var x : {t} = {u}", f"(varDecl x 1:{s} 2:{v})"


@kept
def exprs(n):
    if n == 1:
        yield from LEAVES
        yield "[ ]", "(arrayLiteral)"
        yield "{ }", "(dictLiteral)"
    for (t, s), in parts(n - 1, exprs):
        yield f"( {t} )", f"(paren 0:{s})"
        yield f"[ {t} ]", f"(arrayLiteral {s})"
        yield f"{{ k = {t} }}", f"(dictLiteral (namedEntry \"k\" 0:{s}))"
        yield f"await {t}", f"(await 0:{s})"
        for sign, name in UNARY.items():
            yield f"{sign} {t}", f"(unary {name} 0:{s})"
    for (t, s), in parts(n - 1, simple):
        yield f"func ( ) : {t}", f"(lambda - 2:(list) 4:(block {s}))"
        yield f"func n ( ) : {t}", f"(lambda n 2:(list) 4:(block {s}))"
    for (t, s), in parts(n - 1, types):
        yield t, f"(typeOperand 0:{s})"
        yield f"async func ( y ) -> {t} : pass", f"(lambda #4 - 2:(list (param y)) 3:{s} 4:(block (passStmt)))"
    for (t, s), (u, v) in parts(n - 1, exprs, links):
        yield f"{t} {u}", f"(postfixChain {s} {v})"
    for (t, s), (u, v), (w, z) in parts(n - 1, exprs, links, links):
        yield f"{t} {u} {w}", f"(postfixChain {s} {v} {z})"
    for (t, s), (u, v) in parts(n - 1, exprs, exprs):
        yield f"[ {t} , {u} ]", f"(arrayLiteral {s} {v})"
        yield f"{{ {t} : {u} }}", f"(dictLiteral (dictEntry 0:{s} 1:{v}))"
        for sign, name in BINARY.items():
            yield f"{t} {sign} {u}", f"(binary {s} {name} {v})"
    for (t, s), (u, v) in parts(n - 1, exprs, types):
        yield f"{t} as {u}", f"(cast 0:{s} 1:{v})"
        yield f"{t} is {u}", f"(typeTest 0:{s} 1:{v})"
        yield f"{t} is not {u}", f"(typeTest #64 0:{s} 1:{v})"
    for (t, s), (u, v) in parts(n - 1, simple, simple):
        yield f"func ( ) : {t} ; {u}", f"(lambda - 2:(list) 4:(block {s} {v}))"
    for (t, s), (u, v), (w, z) in parts(n - 1, exprs, exprs, exprs):
        yield f"{t} if {u} else {w}", f"(ternaryChain {s} {v} {z})"
        yield f"{t} - {u} - {w}", f"(binary {s} subtract {v} subtract {z})"


@kept
def patterns(n):
    if n == 1:
        yield "_", "(wildcardPattern)"
        yield "var x", "(bindPattern x)"
        yield "[ ]", "(arrayPattern)"
        yield "[ .. ]", "(arrayPattern (restPattern))"
        yield "{ }", "(dictPattern)"
        yield "{ .. }", "(dictPattern (restPattern))"
        yield "T ( )", "(constructorPattern 0:(typeName (typeSegment T)) 1:(list))"
        yield "T ( .. )", "(constructorPattern 0:(typeName (typeSegment T)) 1:(list (restPattern)))"
    for (t, s), in parts(n - 1, exprs):
        yield t, f"(valuePattern 0:{s})"
        yield f"{{ {t} }}", f"(dictPattern (dictPatternEntry 0:{s}))"
    for (t, s), in parts(n - 1, patterns):
        yield f"[ {t} ]", f"(arrayPattern {s})"
        yield f"[ {t} , .. ]", f"(arrayPattern {s} (restPattern))"
        yield f"T ( {t} )", f"(constructorPattern 0:(typeName (typeSegment T)) 1:(list {s}))"
        yield f"T ( n = {t} )", f"(constructorPattern 0:(typeName (typeSegment T)) 1:(list (fieldPattern n 0:{s})))"
    for (t, s), (u, v) in parts(n - 1, exprs, patterns):
        yield f"{{ {t} : {u} }}", f"(dictPattern (dictPatternEntry 0:{s} 1:{v}))"
    for (t, s), (u, v) in parts(n - 1, types, patterns):
        if s.startswith("(typeName (") and v:
            yield f"{t} ( {u} )", f"(constructorPattern 0:{s} 1:(list {v}))"


@kept
def members(n):
    """Variables of a class with what can stand behind them, and arguments of annotations."""
    if n == 1:
        yield "var x : get", "(varDecl x 1:(typeName (typeSegment get)))"
        yield "var x : get = f", "(varDecl x 3:(accessorList (namedAccessor f)))"
        yield "var x : get = f , set = g", "(varDecl x 3:(accessorList (namedAccessor f) (namedAccessor #1 g)))"
        yield "class C : pass", "(classDecl C 4:(block (passStmt)))"
        yield "struct C : var y", "(structDecl C 2:(block (varDecl y)))"
        yield "interface C : func f ( )", "(interfaceDecl C 3:(block (funcDecl f 2:(list))))"
        yield "enum E { }", "(enumDecl E 2:(list))"
    for (t, s), in parts(n - 1, exprs):
        yield f"var x = {t}", f"(varDecl x 2:{s})"
        yield f"var x : get = {t}", f"(varDecl x 1:(typeName (typeSegment get)) 2:{s})"
        yield f"var x = {t} : get = f", f"(varDecl x 2:{s} 3:(accessorList (namedAccessor f)))"
        yield f"@ a ( {t} ) var x", f"(varDecl x 0:(list (annotation #128 a {s})))"
        yield f"@ icon ( {t} )", f"(annotation #128 icon {s})"
        yield f"class C : var x = {t}", f"(classDecl C 4:(block (varDecl x 2:{s})))"
        yield f"class C : class D : const x = {t}", f"(classDecl C 4:(block (classDecl D 4:(block (constDecl x 2:{s})))))"
        yield f"func f ( ) : {t}", f"(funcDecl f 2:(list) 4:(block (exprStmt 0:{s})))"
    for (t, s), in parts(n - 1, types):
        yield f"@ parent ( {t} )", f"(annotation #128 parent (typeOperand 0:{s}))"
        yield f"var x : {t}", f"(varDecl x 1:{s})"
        yield f"var x : {t} : get = f", f"(varDecl x 1:{s} 3:(accessorList (namedAccessor f)))"


# Where a tree stands: the words around it, and the tree around it.
PLACES = {
    exprs: ("var v = {}\n", "(file (varDecl v 2:{}))"),
    types: ("var v : {}\n", "(file (varDecl v 1:{}))"),
    simple: ("func f ( ) :\n\t{}\n\tx\n", "(file (funcDecl f 2:(list) 4:(block {} (exprStmt 0:(name x)))))"),
    patterns: ("func f ( ) :\n\tmatch x :\n\t\t{} : x\n", "(file (funcDecl f 2:(list) 4:(block (matchStmt 0:(name x) 1:(list (matchBranch 0:(list {}) 2:(block (exprStmt 0:(name x)))))))))"),
    members: ("{}\n", "(file {})"),
}

TREE = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')


def nested(shown):
    """A tree as lists: the kind, then words and parts."""
    stack = [[]]
    for token in TREE.findall(shown):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        elif not re.fullmatch(r"\d:", token):
            stack[-1].append(token)
        else:
            stack[-1].append(token)
    return stack[0][0]


def form(node):
    """How a node is named in the list: its kind, and for an operator which."""
    if isinstance(node, str):
        return node
    if node[0] == "postfixChain":
        return "postfixChain " + " ".join(part[0].removesuffix("Link") for part in node[2:])
    if node[0] == "binary":
        return "binary " + node[2]
    if node[0] in ("unary", "name", "literal") and len(node) > 1 and isinstance(node[1], str):
        return f"{node[0]} {node[1]}"
    return node[0]


def differ(one, other):
    """The pairs of forms where two trees begin to differ, from the root on."""
    if isinstance(one, list) and isinstance(other, list) and one[0] == other[0] and len(one) == len(other):
        parts = [(a, b) for a, b in zip(one, other) if a != b]
        if all(isinstance(a, list) and isinstance(b, list) for a, b in parts):
            return [pair for a, b in parts for pair in differ(a, b)]
    return [(one, other)]


def short(node):
    return form(node).split(" ")[0]


def rank(node):
    """The rank of the operator at a node, by the tables here and in 1.5."""
    kind = short(node)
    if kind == "binary":
        return {"power": 4, "modulo": 6, "subtract": 7, "shiftLeft": 8, "bitAnd": 9, "bitXor": 10, "bitOr": 11, "equal": 12, "in_": 13, "notIn": 13,
                "and": 15, "or": 16}[node[2]]
    if kind == "unary":
        return {"negate": 5, "not": 14}[node[1]]
    if kind == "postfixChain":
        return 2 if any(part[0] == "tryLink" for part in node[2:]) else 1
    return {"await": 2, "typeTest": 3, "ternaryChain": 17, "cast": 18}[kind]


def by_rank(one, other):
    """Whether the ranks alone decide between what was written and what was read: the looser operator stands at the root.
    Of two that are as loose, one takes the other in as a part of the same chain."""
    if short(one) not in OPERATORS or short(other) not in OPERATORS:
        return False
    if rank(one) <= rank(other):
        return True
    # An operator that begins the operand of another one takes by a rank of its own what stands behind it.
    while short(other) in ("unary", "await"):
        if rank(one) <= rank(other):
            return True
        other = other[-1]
    return False


def nodes(tree):
    """The text of each node of a tree, without itself."""
    opened = []
    for found in re.finditer(r'"(?:[^"\\]|\\.)*"|[()]', tree):
        if found[0] == "(":
            opened.append(found.start())
        elif found[0] == ")":
            first = opened.pop()
            if opened:
                yield tree[first : found.end()]


# The kinds of node that begin with their first part.
BEGINS = r"(\((postfixChain|binary|ternaryChain|cast 0:|typeTest (#64 )?0:) ?)*"
# A lambda that is a whole statement, also in parentheses.
ALONE = re.compile(r"\(exprStmt 0:(\(paren (0:)?)*\(lambda")
# [clause, what it decides, which it is about]: `one` and `other` are the forms where the trees differ, or `one` is the refusal.
DECIDED = [
    ("1.5d", "one `**` does not follow another", lambda text, tree, one, other: one.startswith("1.5d ")),
    ("1.4.2", "a lambda alone is no statement", lambda text, tree, one, other: one.startswith("1.4.2 ") and ALONE.search(tree)),
    ("1.4.2a", "`super` stands before a call only",
     lambda text, tree, one, other: "(name super)" in re.sub(r"\(name super\)( \(memberLink m\))? \(callLink", "", tree)),
    ("1.4.1.2e", "`get =` behind the `:` of a member opens accessors", lambda text, tree, one, other: text.startswith("var x : get =")),
    ("1.6.3", "a path with parentheses is a constructor", lambda text, tree, one, other: other == "constructorPattern"),
    ("1.6.1", "`_`, `[` and `{` begin a pattern of their own",
     lambda text, tree, one, other: re.search(r"\(valuePattern 0:" + BEGINS + r"\((arrayLiteral|dictLiteral|name _)", tree)),
    ("1.2.4a", "the body of a lambda takes the rest of its line", lambda text, tree, one, other: "(lambda" in tree),
    ("1.4.2f5", "one type in brackets that can be a value stays one until names tell",
     lambda text, tree, one, other: (one, other) == ("typeArgsLink", "subscriptLink")),
    ("1.4.2f1", "type arguments stand behind a name", lambda text, tree, one, other: "(typeArgsLink" in tree and other == ""),
    ("1.5zb", "what follows a type behind `as` or `is` belongs to it", lambda text, tree, one, other: re.search(r"\(postfixChain \((cast|typeTest)", tree)),
    ("1.4.2d", "only what has a name can be called", lambda text, tree, one, other: one.startswith("1.4.2d")),
    ("1.4.2f3", "a type stands for a value only as that of a function before `.try_from`", lambda text, tree, one, other: "(typeOperand" in tree),
]


class Seen:
    """What came of the trees, and those that did not come back. A tree counts for the lists only if none of its
    parts is there already: so each decision stands there in its smallest form."""

    def __init__(self):
        self.counted, self.groups, self.odd = collections.Counter(), collections.defaultdict(list), set()

    def compare(self, size, cases, whole):
        """`cases`: the text and the tree of each, and the part of the tree that was made. `whole`: its parts were tried before."""
        fresh = set()
        for (text, tree, made), got in zip(cases, reader.lines([text for text, _, _ in cases])):
            if got == tree:
                self.counted[size, "the same"] += 1
                continue
            kind, pair = "refused", (" ".join(got.split(" ")[3:]), "")
            if not got.startswith("!"):
                pairs = differ(nested(tree), nested(got))
                others = [pair for pair in pairs if not by_rank(*pair)]
                kind = "another" if others else "ranks"
                pair = tuple(map(short, (others or pairs)[0]))
            self.counted[size, kind] += 1
            fresh.add(made)
            if whole and any(part in self.odd for part in nodes(made)):
                self.counted[size, kind + " by a part"] += 1
            elif kind == "ranks":
                self.groups["1.5", "the ranks of the operators"].append(text)
            else:
                found = next(((clause, what) for clause, what, about in DECIDED if about(text, made, *pair)), None)
                self.groups[found or ("nothing", f"{kind}, {pair}")].append(text)
        self.odd |= fresh

    def report(self):
        """Whether a clause decides each."""
        for size in dict.fromkeys(size for size, _ in self.counted):
            print(f"{size}: " + ", ".join(f"{k} {n}" for (s, k), n in self.counted.items() if s == size))
        for (clause, what), found in sorted(self.groups.items(), key=lambda g: -len(g[1])):
            print(f"  {clause} {what}: {len(found)}, as {min(found, key=len).strip()!r}")
        return not any(clause == "nothing" for clause, _ in self.groups)


def main(size=4):
    known = True
    for leaves, up in (LEAVES, size), (WORDS, min(size, 3)):
        seen = Seen()
        globals()["LEAVES"] = leaves
        KEPT.clear()
        for n in range(1, up + 1):
            for make, (words, around) in PLACES.items():
                seen.compare(f"{n} nodes", [(words.replace("{}", t), around.replace("{}", s), s) for t, s in make(n)], True)
        known &= seen.report()
    return not known


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(*map(int, sys.argv[1:])))
