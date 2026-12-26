"""Reads Lean files as text, for the scripts that take types and modules from them."""

import itertools
import re
import typing

# Lean v4.34.1, src/Init/Meta/Defs.lean:101-142.
_LETTER = "A-Za-z_À-ÖØ-öø-ÿĀ-ſ\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
_REST = _LETTER + "0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
_PART = rf"(?:[{_LETTER}][{_REST}]*|«[^»]*»)"
_END = rf"(?![{_REST}])"
NAME = rf"{_PART}(?:\.{_PART})*"

ATTRIBUTES = r"@\[(?:[^\[\]]|\[[^\[\]]*\])*\]"
# Lean v4.34.1, src/Lean/Parser/Command.lean:114-121, and what stands before an instance or a notation.
MODIFIERS = rf"(?:(?:{ATTRIBUTES}|(?:private|public|protected|meta|noncomputable|unsafe|partial|nonrec|local|scoped){_END})\s*)*"

_MARK = re.compile(rf"""--[^\n]*|/-|r\#*"|{NAME}|[\]\#]'|'(?:\\(?:x..|u....|.)|[^\\'])'|["{{}}]""", re.S)
_COMMENT = re.compile(r"/-|-/")
_STRING = re.compile(r'\\.|"', re.S)
_PIECES = re.compile(r'\\.|"|\{', re.S)
# What takes the string after it for an interpolated one: each `interpolatedStr` of Lean v4.34.1, src/Init, src/Lean and src/Lake.
_ARGUMENT = r"\s+(?:\([^()]*\)|[^\s()]+)"
_INTERPOLATES = re.compile(
    rf"(?<![{_REST}.»])(?:[sfmv]!|println!|report(?:Dbg|EMatch)?Issue!|dbg_trace|throwError|throwErrorAt{_ARGUMENT}"
    rf"|(?:throw|log)Named(?:Error|Warning)(?:At{_ARGUMENT})?\s+{NAME}|(?:Macro\.)?trace(?:_goal)?\[{NAME}\])\s*\Z"
)

_START = re.compile(rf"\s*(?P<module>module{_END}\s*)?(?:prelude{_END})?")
_IMPORT = re.compile(rf"\s*(?:public{_END}\s*)?(?:meta{_END}\s*)?import{_END}\s*(?:all{_END}\s*)?({NAME})(?=\s|\Z)")
_UNREAD = re.compile(rf"\s*(?:(?:public|meta)\s+)*import{_END}[^\n]*")
_COMMAND = re.compile(rf"(?<![.`])(?P<in>in{_END}\s*)?(?P<said>{MODIFIERS})(?P<word>section|namespace|mutual|end|abbrev|def|inductive|structure|theorem|instance|class|opaque|axiom|example){_END}|{NAME}|\S")
_LABEL = re.compile(rf"\s+(?<!\n)({NAME})")
_IN = re.compile(rf"\s+in{_END}")


def plain(text):
    """The text with a space for each character of a comment and \\0 for each one of a string, and line breaks kept."""
    out = list(text)

    def blank(start, end, with_):
        out[start:end] = [c if c == "\n" else with_ for c in text[start:end]]
        return end

    def unended(what, start):
        return ValueError(f"line {text.count(chr(10), 0, start) + 1}: a {what} that does not end")

    def code(at, inside):
        """Goes to the end, or to the brace that ends a piece of code `inside` a string."""
        depth = 0
        while mark := _MARK.search(text, at):
            start, at = mark.span()
            if mark[0].startswith("--"):
                blank(start, at, " ")
            elif mark[0] == "/-":
                at, level = start + 3, 1  # The character behind it belongs to it: `/-/-/` is a whole comment.
                while level:
                    edge = _COMMENT.search(text, at)
                    if not edge:
                        raise unended("comment", start)
                    level, at = level + (1 if edge[0] == "/-" else -1), edge.end()
                blank(start, at, " ")
            elif mark[0] == '"':
                at = string(start, _INTERPOLATES.search("".join(out[max(0, start - 200):start])))
            elif mark[0].startswith("r") and mark[0].endswith('"'):
                at = text.find('"' + mark[0][1:-1], at) + len(mark[0]) - 1
                if at < start + len(mark[0]):
                    raise unended("string", start)
                blank(start, at, "\0")
            elif mark[0].startswith("'"):
                blank(start, at, "\0")
            elif mark[0] == "}" and inside and not depth:
                return start
            elif mark[0] in "{}":
                depth += 1 if mark[0] == "{" else -1
        if inside:
            raise unended("string", inside)
        return len(text)

    def string(first, holds_code):
        start, at = first, first + 1
        while edge := (_PIECES if holds_code else _STRING).search(text, at):
            at = edge.end()
            if edge[0] == '"':
                return blank(start, at, "\0")
            if edge[0] == "{":
                blank(start, at, "\0")
                start = code(at, first or True)
                at = start + 1
        raise unended("string", first)

    code(0, False)
    return "".join(out)


def read(path):
    """The text of a file, as `plain` gives it."""
    with open(path, encoding="utf-8") as file:
        try:
            return plain(file.read())
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error


def imports(path):
    """The modules that the header of a file imports, in order, with whatever modifiers
    (Lean v4.34.1, src/Lean/Parser/Module/Syntax.lean:18-30)."""
    text = read(path)
    at, found = _START.match(text).end(), []
    while line := _IMPORT.match(text, at):
        parts = [part.strip("«»") for part in re.findall(_PART, line[1])]
        if any("." in part for part in parts):  # Between the names of folders a dot could not be told from it.
            break
        found.append(".".join(parts))
        at = line.end()
    if line := _UNREAD.match(text, at):
        raise ValueError(f"{path}: src/lean_source.py cannot read `{line[0].strip()}`")
    return found


class Declaration(typing.NamedTuple):
    seen: bool  # By a file that imports it.
    line: int
    head: str  # The rest of its line, from the keyword on.
    body: list  # (line, text) of the indented lines below it.


def declarations(text):
    """Each `abbrev`, `def`, `inductive` and `structure` of a text that `plain` gave. In a `module` the ones without `public`
    outside a `public section` are private (Lean v4.34.1, src/Lean/Elab/DeclModifiers.lean:83-87)."""
    scopes, lent, mutual = [not _START.match(text)["module"]], None, False
    found, commands, depth = [], [], 0
    for token in _COMMAND.finditer(text):
        if token["word"] and not depth:
            commands.append(token)
        depth += (token[0] in "([{⟨") - (token[0] in ")]}⟩")
        if depth < 0:
            raise ValueError(f"line {text.count(chr(10), 0, token.start()) + 1}: `{token[0]}` closes nothing")
    for command, below in zip(commands, [*(c.start() for c in commands[1:]), len(text)]):
        word, at = command["word"], command.start("word")
        number = text.count("\n", 0, at) + 1
        said = re.sub(ATTRIBUTES, " ", command["said"]).split()
        if not command["in"] and not mutual:
            lent = None
        public = scopes[-1] or "public" in said or bool(lent)
        label = _LABEL.match(text, command.end())
        size = len(re.findall(_PART, label[1])) if label else 1
        single = word == "section" and _IN.match(text, command.end())
        if command["in"] and word in ("section", "namespace", "end") and not (single and lent is None):
            raise ValueError(f"line {number}: src/lean_source.py cannot read `in {word}`")
        if word == "mutual":
            mutual = True
        elif word == "end" and mutual:
            mutual = False
        elif single:
            # Lean leaves a section open behind it (v4.34.1, src/Lean/Elab/BuiltinCommand.lean:529-534).
            scopes.append(scopes[-1])
            lent = public
        elif word in ("section", "namespace"):
            scopes += [public] * size
        elif word == "end":
            if size >= len(scopes):
                raise ValueError(f"line {number}: an `end` with nothing to end")
            del scopes[-size:]
        elif word in ("abbrev", "def", "inductive", "structure"):
            head, *lines = text[at:below].split("\n")
            indented = itertools.takewhile(lambda row: not row[1] or row[1][0].isspace(), enumerate(lines, number + 1))
            body = [(line, row.strip()) for line, row in indented if row.strip()]
            found.append(Declaration(public and "private" not in said, number, " ".join(head.split()), body))
    return found
