"""The part of a program that one case needs, for steps.py.

A file is one program, so one function that cannot be lowered yet would keep all of its cases from
running. This leaves out each declaration of the file that the case does not reach by any name,
and adds nothing. What runs by itself stays: a variable whose first value calls something, and each
function whose name begins with `_`.
"""

import collections
import re

TOKEN = re.compile(r'"""(?:\\.|[^\\])*?"""|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|#[^\n]*|[()\[\]{}]|\\\n|\n', re.S)
DECLARED = re.compile(r"\s*(?:@\w+(?:\([^\n]*?\))?\s*)*(?:(?:static|async|abstract)\s+)*(func|var|const|enum|struct|class|interface|signal|type)\s+(\w+)")


def lines(text):
    """The lines of the text, where a string, a bracket or a `\\` that is open at the end of one goes on."""
    start, depth = 0, 0
    for token in TOKEN.finditer(text):
        if token[0] in "([{":
            depth += 1
        elif token[0] in ")]}":
            depth -= 1
        elif token[0] == "\n" and depth == 0:
            yield text[start : token.end()]
            start = token.end()
    yield text[start:]


def declarations(text):
    """A piece of the text for each declaration at the left margin, with its annotations and its body."""
    pieces, waits = [], False
    for line in lines(text):
        if not line.strip() or line[0] == "#":
            continue
        if pieces and (line[0] in " \t" or waits):
            pieces[-1] += line
        else:
            pieces.append(line)
        # Annotations on a line of their own belong to what is below them.
        waits = bool(re.fullmatch(r"(@\w+(\(.*\))?\s*)+(#.*)?", line.strip())) and not line.startswith("@tool")
    return pieces


def runs(kind, name, piece):
    """Whether something of it happens when the class or an object of it is made."""
    if kind == "func":
        return bool(re.match(r"_\w", name))
    first = re.split(r":\s*\n\s+(?:get|set)\b", re.sub(r"^\s*(@\w+(\([^\n]*?\))?\s*)+", "", piece))[0]
    return kind == "var" and "(" in first.partition("=")[2]


def reached(text, called):
    """The text without what the functions `called` do not reach, or None if they need all of it."""
    pieces, names = declarations(text), collections.defaultdict(list)
    kept = []
    for n, piece in enumerate(pieces):
        found = DECLARED.match(piece)
        if found:
            names[found[2]].append(n)
        # Without a name: class_name, extends, an enum's cases.
        if not found or found[2] in called or runs(found[1], found[2], piece):
            kept.append(n)
    for n in kept:
        for word in set(re.findall(r"\w+", re.sub(r"#[^\n]*", "", pieces[n]))):
            kept += [m for m in names.get(word, []) if m not in kept]
    if len(kept) == len(pieces):
        return None
    return "\n".join(pieces[n] for n in sorted(kept))
