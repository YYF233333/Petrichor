"""Reads Lean files as text, for the scripts that take types and modules from them."""

import re

NAME = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
# Lean v4.34.1, src/Lean/Parser/Command.lean:114-121, without `private`.
MODIFIER = r"(?:public|protected|meta|noncomputable|unsafe|partial|nonrec)"
# What can stand before a declaration that is not private.
SEEN = rf"(?:@\[[^\]]*\]\s*)*(?:{MODIFIER}\s+)*"

_MARK = re.compile(r"""--[^\n]*|/-|(?<![\w'])r(?P<hash>#*)".*?"(?P=hash)|"|(?<![\w'!?])'(?:\\(?:x..|u....|.)|[^\\'\n])'|[{}]""", re.S)
_START = re.compile(r"\s*(?:module\b\s*)?(?:prelude\b)?")
_IMPORT = re.compile(rf"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?({NAME})")
_UNREAD = re.compile(r"\s*(?:(?:public|meta)\s+)*import\b[^\n]*")


def plain(text):
    """The text with a space for each character of a comment and \\0 for each one of a string, and line breaks kept."""
    out = list(text)

    def blank(start, end, with_):
        out[start:end] = [c if c == "\n" else with_ for c in text[start:end]]
        return end

    def code(at, inside):
        """Goes to the end, or to the brace that ends a piece of code `inside` a string."""
        depth = 0
        while mark := _MARK.search(text, at):
            at = mark.end()
            if mark[0].startswith("--"):
                blank(mark.start(), at, " ")
            elif mark[0] == "/-":
                level = 1
                while level:
                    edge = re.compile(r"/-|-/").search(text, at)
                    level, at = level + (1 if edge[0] == "/-" else -1), edge.end()
                blank(mark.start(), at, " ")
            elif mark[0] == '"':
                at = string(at, text[at - 2:at - 1] == "!")
            elif mark[0] not in "{}":
                blank(mark.start(), at, "\0")
            elif mark[0] == "}" and inside and not depth:
                return mark.start()
            else:
                depth += 1 if mark[0] == "{" else -1
        return len(text)

    def string(at, holds_code):
        start = at - 1
        while True:
            edge = re.compile(r'\\.|"|\{' if holds_code else r'\\.|"', re.S).search(text, at)
            at = edge.end()
            if edge[0] == '"':
                return blank(start, at, "\0")
            if edge[0] == "{":
                blank(start, at, "\0")
                start = code(at, True)
                at = start + 1

    code(0, False)
    return "".join(out)


def imports(path):
    """The modules that the header of a file imports, in order, with whatever modifiers
    (Lean v4.34.1, src/Lean/Parser/Module/Syntax.lean:18-30)."""
    with open(path, encoding="utf-8") as file:
        text = plain(file.read())
    at, found = _START.match(text).end(), []
    while line := _IMPORT.match(text, at):
        found.append(line[1])
        at = line.end()
    if line := _UNREAD.match(text, at):
        raise ValueError(f"{path}: src/lean_source.py cannot read `{line[0].strip()}`")
    return found
