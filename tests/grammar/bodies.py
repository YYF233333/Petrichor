"""Random trees with bodies, written over lines, and read again: the part of back.py that needs line breaks.

    python tests/grammar/bodies.py [COUNT [SEED]]

A body is written behind its `:` or as a block, whichever comes out, and behind a lambda in brackets the rest of the
line goes on in the next one. `Text` states §1.2 a second time, for writing: where no layout of the chosen kind can say what the
tree says, it names the clause (`stuck`) and writes on as if it could. So

- each source that it can write has to come back as the same tree, but for operators, whose ranks are the matter of
  back.py; parentheses stand around most operands with an operator;
- none of the others may come back as its tree.
"""

import collections
import random
import sys

import back
import reader


class Text:
    """What is written so far, and what the next word has to know."""

    def __init__(self, rng):
        self.rng, self.out, self.width, self.brackets = rng, [], 0, False
        # What ended just now: a block, or a body in the line of its lambda.
        self.ended = None
        # Whether an `if` of this line that could take an `else` ended just now, and whether one is around this place.
        self.open, self.around = False, False
        # The first clause by which no source with this layout has the tree.
        self.stuck = None

    def stop(self, why):
        self.stuck = self.stuck or why

    def line(self, width):
        self.out.append("\n" + "\t" * width)
        self.ended, self.open = None, False

    def word(self, *words):
        for word in words:
            outer = word in (")", "]", "}", ",")
            if self.ended and not self.brackets:
                self.stop("1.2.4f nothing follows the block of a lambda" if self.ended == "block" else "1.2.4a the line belongs to the lambda")
            elif self.ended == "body" and not outer and self.rng.random() < 0.1:
                self.stop("1.2.4a the line belongs to the lambda")
            elif self.ended and not (outer and self.rng.random() < 0.7):
                # Behind a block a line that stands no deeper than the statement, but for one that begins with a bracket or a comma.
                # An `else` of the same width would belong to an `if` at the end of the body (1.2.4a4).
                widths = range(self.width + 1) if self.ended == "block" and not outer else range(6)
                free = [w for w in widths if word != "else" or w != self.width or not self.open]
                if not free:
                    self.stop("1.2.3b an `else` that an `if` would take")
                self.line(self.rng.choice(free or [0]))
            elif not self.ended and self.brackets and self.rng.random() < 0.05:
                self.line(self.rng.randrange(6))
            self.ended, self.open = None, False
            self.out.append(word + " ")

    def inside(self, write):
        """In brackets."""
        before, self.brackets = self.brackets, True
        write(self)
        self.brackets = before

    def branch(self, word):
        """`elif` or `else` in a line of its own."""
        if self.open or self.around:
            self.stop("1.2.3b two could take the `else`")
        self.line(self.width)
        self.word(word)

    def body(self, statements, around=False):
        """[write, whether it is compound] of each statement. `around`: the body is that of an `if` that could take an `else`."""
        before = self.width, self.brackets, self.around
        self.around, self.brackets = around or self.around and not self.brackets, False
        if not any(compound for _, compound in statements[:-1]) and self.rng.random() < 0.5:
            for n, (write, _) in enumerate(statements):
                if n:
                    self.word(";")
                write(self)
            ended, opened = self.ended or "body", self.open
        else:
            self.width, self.around = self.width + self.rng.choice((1, 1, 1, 2)), False
            for write, _ in statements:
                self.line(self.width)
                write(self)
            ended, opened = "block", False
        self.width, self.brackets, self.around = before
        self.ended, self.open = ended, opened


class Trees:
    """Makes [write, tree as `grammar trees` writes it]."""

    def __init__(self, rng):
        self.rng = rng

    def operand(self, size):
        write, shown = self.expr(size)
        if shown[1:].split(" ")[0].rstrip(")") in back.OPERATORS | {"lambda"} and self.rng.random() < 0.8:
            return self.within("(", [write], ")"), f"(paren 0:{shown})"
        return write, shown

    def within(self, first, writes, last):
        def write(text):
            def inner(text):
                for n, one in enumerate(writes):
                    if n:
                        text.word(",")
                    one(text)
                text.word(last)
            text.word(*first.split())
            text.inside(inner)
        return write

    def expr(self, size):
        rng = self.rng
        if size <= 1:
            word, shown = rng.choice([("x", "(name x)"), ("1", "(literal int 1)"), ("$A", '(getNode "A")'), ("y", "(name y)")])
            return (lambda text: text.word(word)), shown
        kind = rng.choice(["binary", "unary", "call", "array", "lambda", "lambda", "lambda", "member", "ternary", "dict", "test"])
        if kind == "lambda":
            write, shown = self.body(size - 1)
            return (lambda text: (text.word("func", "(", ")", ":"), text.body(write))), f"(lambda - 2:(list) 4:(block {shown}))"
        if kind == "unary":
            write, shown = self.operand(size - 1)
            return (lambda text: (text.word("not"), write(text))), f"(unary not 0:{shown})"
        if kind == "member":
            write, shown = self.operand(size - 1)
            if shown.startswith("(postfixChain"):
                return self.expr(1)
            return (lambda text: (write(text), text.word(".", "m"))), f"(postfixChain {shown} (memberLink m))"
        if kind == "test":
            write, shown = self.operand(size - 1)
            return (lambda text: (write(text), text.word("is", "T"))), f"(typeTest 0:{shown} 1:(typeName (typeSegment T)))"
        if kind in ("call", "array"):
            items = [self.expr(n) for n in self.split(size - 1, rng.choice((1, 2, 3)))]
            shown = " ".join(s for _, s in items)
            inner = self.within("(" if kind == "call" else "[", [w for w, _ in items], ")" if kind == "call" else "]")
            if kind == "array":
                return inner, f"(arrayLiteral {shown})"
            return (lambda text: (text.word("f"), inner(text))), f"(postfixChain (name f) (callLink {shown}))"
        if kind == "ternary":
            (a, s), (b, t), (c, u) = (self.operand(n) for n in self.split(size - 1, 3))
            return (lambda text: (a(text), text.word("if"), b(text), text.word("else"), c(text))), f"(ternaryChain {s} {t} {u})"
        (a, s), (b, t) = (self.operand(n) for n in self.split(size - 1, 2))
        if kind == "dict":
            pair = lambda text: (a(text), text.word(":"), b(text))
            return self.within("{", [pair], "}"), f"(dictLiteral (dictEntry 0:{s} 1:{t}))"
        sign, name = rng.choice(list(back.BINARY.items()))
        return (lambda text: (a(text), text.word(*sign.split()), b(text))), f"(binary {s} {name} {t})"

    def split(self, size, count):
        cuts = sorted(self.rng.randrange(size + 1) for _ in range(count - 1))
        return [b - a for a, b in zip([0, *cuts], [*cuts, size])]

    def body(self, size):
        made = [self.statement(n) for n in self.split(size, self.rng.choice((1, 1, 2, 3)))]
        return [(w, c) for w, c, _ in made], " ".join(s for *_, s in made)

    def statement(self, size):
        """[write, whether it is compound, tree]"""
        rng = self.rng
        if size <= 1:
            word = rng.choice(["pass", "return", "break"])
            return (lambda text: text.word(word)), False, f"({word}Stmt)"
        kind = rng.choice(["if", "if", "if", "while", "for", "match", "expr", "return", "var", "assign"])
        if kind == "if":
            count = rng.choice((1, 1, 2))
            shares = self.split(size - 1, count + 1)
            branches = [(self.expr(max(1, n // 3)), self.body(max(1, n - n // 3))) for n in shares[:count]]
            last = self.body(max(1, shares[count])) if rng.random() < 0.6 else None

            def write(text):
                for n, ((condition, _), (body, _)) in enumerate(branches):
                    text.branch("elif") if n else text.word("if")
                    condition(text)
                    text.word(":")
                    text.body(body, True)
                if last:
                    text.branch("else")
                    text.word(":")
                    text.body(last[0])
                else:
                    text.open = True
            shown = " ".join(f"(ifBranch 0:{c} 1:(block {b}))" for (_, c), (_, b) in branches)
            return write, True, f"(ifStmt {shown}" + (f" (elseBranch 0:(block {last[1]})))" if last else ")")
        if kind in ("while", "for", "match"):
            (head, c), (body, b) = self.expr(max(1, (size - 1) // 3)), self.body(max(1, size - 1 - (size - 1) // 3))
            if kind == "while":
                return (lambda text: (text.word("while"), head(text), text.word(":"), text.body(body))), True, f"(whileStmt 0:{c} 1:(block {b}))"
            if kind == "for":
                return ((lambda text: (text.word("for", "i", "in"), head(text), text.word(":"), text.body(body))), True,
                        f"(forStmt i 1:{c} 2:(block {b}))")

            def write(text):
                text.word("match")
                head(text)
                text.word(":")
                before = text.width, text.around
                text.width, text.around = text.width + 1, False
                for pattern in "1 , 2", "_":
                    text.line(text.width)
                    text.word(*pattern.split(), ":")
                    text.body(body)
                text.width, text.around = before
                text.ended, text.open = "block", False
            values = "(valuePattern 0:(literal int 1)) (valuePattern 0:(literal int 2))"
            shown = f"(matchBranch 0:(list {values}) 2:(block {b})) (matchBranch 0:(list (wildcardPattern)) 2:(block {b}))"
            return write, True, f"(matchStmt 0:{c} 1:(list {shown}))"
        value, shown = self.expr(size - 1)
        if kind == "expr":
            return value, False, f"(exprStmt 0:{shown})"
        if kind == "return":
            return (lambda text: (text.word("return"), value(text))), False, f"(returnStmt 0:{shown})"
        if kind == "var":
            return (lambda text: (text.word("var", "x", "="), value(text))), False, f"(varDecl x 2:{shown})"
        target, left = self.expr(1)
        return (lambda text: (target(text), text.word("+="), value(text))), False, f"(assignStmt plusEqual 0:{left} 1:{shown})"


def main(count=100000, seed=1):
    rng = random.Random(seed)
    seen, cases, stuck = back.Seen(), [], collections.defaultdict(list)
    for _ in range(count):
        write, shown = Trees(rng).body(rng.randrange(2, 16))
        text = Text(rng)
        text.word("func", "f", "(", ")", ":")
        text.body(write)
        case = "".join(text.out) + "\n", f"(file (funcDecl f 2:(list) 4:(block {shown})))", shown
        if text.stuck or back.ALONE.search(shown):
            stuck[text.stuck or "1.4.2 a lambda alone is no statement"].append(case)
        else:
            cases.append(case)
    seen.compare("random", cases, False)
    known = seen.report() and all(clause in ("1.5", "1.5d") for clause, _ in seen.groups)
    for why, some in stuck.items():
        got = reader.lines([text for text, _, _ in some])
        read = [text for (text, tree, _), result in zip(some, got) if result == tree]
        known &= not read
        print(f"  no source by {why}: {len(some)}, {len(read)} read" + (f", as {min(read, key=len)!r}" if read else ""))
    lines = collections.Counter(min(text.count("\n"), 12) for text, *_ in cases)
    print("line breaks:", dict(sorted(lines.items())), " nodes:", max(shown.count("(") for *_, shown in cases))
    return not known


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(*map(int, sys.argv[1:])))
