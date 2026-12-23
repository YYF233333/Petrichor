"""Generates the operation table of ops.h from src/ops/ops.txt and the rows of
Σ④ that ops-gen prints from lean/Ops/Table.lean, with the Σ line of each row
as lean/CoreK/Text.lean prints it (ops.h SigmaRow).

SConstruct runs this at build time; the output is not kept in the repository.
A name without a row, a term whose types do not fit, a printed name that two
rows could make, or a row of lean/Ops/Table.lean that nothing uses stops the
build.
"""

import re

_COMMENT = re.compile(r"#(?!\d).*")
_TERM = re.compile(r"\s*(#(\d+)|(@?)([\w.\[\]]+)\()")
_PRE = re.compile(r"^(.*) else (\w+)$")


def _split(text):
    """The comma-separated items of `text`, at depth 0 of brackets."""
    items, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += c in "([" and 1 or c in ")]" and -1 or 0
        if c == "," and depth == 0:
            items.append(text[start:i].strip())
            start = i + 1
    last = text[start:].strip()
    return items + [last] if last or items else items


def _head(text, where):
    """NAME(ITEMS) at the start of `text`: the name, the items and the rest."""
    match = re.match(r"\s*([^\s(]+)\(", text)
    assert match, f"{where}: expected NAME(...): {text}"
    depth = 0
    for i in range(match.end() - 1, len(text)):
        depth += text[i] == "(" and 1 or text[i] == ")" and -1 or 0
        if depth == 0:
            return match.group(1), _split(text[match.end() : i]), text[i + 1 :].strip()
    assert False, f"{where}: unbalanced parentheses: {text}"


def _term(text, where):
    """A term: ("operand", i), or ("prim" or "load", name, [terms])."""

    def parse(i):
        match = _TERM.match(text, i)
        assert match, f"{where}: expected a term at '{text[i:]}'"
        if match.group(2) is not None:
            return ("operand", int(match.group(2))), match.end()
        args, i = [], match.end()
        while not text.startswith(")", i):
            arg, i = parse(i)
            args.append(arg)
            i = len(text) - len(text[i:].lstrip())
            if text.startswith(",", i):
                i += 1
        return ("load" if match.group(3) else "prim", match.group(4), args), i + 1

    term, end = parse(0)
    assert not text[end:].strip(), f"{where}: unexpected '{text[end:]}' after a term"
    return term


def _pre(text, where):
    match = _PRE.match(text.strip())
    assert match, f"{where}: expected 'TERM else FAULT': {text}"
    return _term(match.group(1), where), match.group(2)


def _indices(words, i):
    """The integers at words[i:], and the position after them."""
    found = []
    while i < len(words) and words[i].isdigit():
        found.append(int(words[i]))
        i += 1
    return found, i


class Table:
    def __init__(self):
        self.faults = {}  # name: spec
        self.prims = {}  # name: {args, result, pre, check, c}
        self.ops = []  # (symbol, operands, result, term or None, where)
        self.storages = {}  # name: {locators, content, writable, shared, pre, empty}
        self.holds = {}  # type: (retain, release)
        self.requests = {}  # name: {args, yields, borrows, takes, releases, pres, replies}
        self.calls = {}  # key: pre
        self.wholes = {}  # name: spec
        self.engine_call = None  # {name, yields, borrow, pre, null}
        self.methods = {}  # "Type.name": {params, result, request, args}
        self.where = {}  # (kind, name): "file:line"

    def _add(self, rows, kind, name, value, where):
        assert name not in rows, f"{where}: {kind} {name} is listed twice"
        rows[name] = value
        self.where[(kind, name)] = where

    def read_prims(self, path):
        with open(path, encoding="utf-8") as file:
            for number, line in enumerate(file, 1):
                where = f"{path}:{number}"
                kind, _, rest = line.strip().partition(" ")
                name, args, rest = _head(rest, where)
                match = re.match(r"-> (\w+)(?:\s+pre (.*?))?\s+c (\w+)$", rest)
                assert kind in ("prim", "check") and match, f"{where}: not a row of Σ④: {line}"
                pre = _pre(match.group(2), where) if match.group(2) else None
                self._add(self.prims, "prim", name, {"args": args, "result": match.group(1), "pre": pre, "check": kind == "check", "c": match.group(3)}, where)

    def read(self, path):
        with open(path, encoding="utf-8") as file:
            for number, line in enumerate(file, 1):
                where = f"{path}:{number}"
                line = _COMMENT.sub("", line).strip()
                if not line:
                    continue
                kind, _, rest = line.partition(" ")
                assert kind in ("op", "storage", "holds", "request", "call", "whole", "engine-call", "method"), f"{where}: unknown kind {kind}"
                getattr(self, "_" + kind.replace("-", "_"))(rest, where)

    def read_faults(self, path):
        """The kinds of ProgramError, `fault NAME | SPEC | WHEN` in methods.txt."""
        with open(path, encoding="utf-8") as file:
            for number, line in enumerate(file, 1):
                if line.startswith("fault "):
                    name, spec, _ = (cell.strip() for cell in line.removeprefix("fault ").split("|", 2))
                    self._add(self.faults, "fault", name, "§" + spec, f"{path}:{number}")

    def _op(self, rest, where):
        symbol, operands, rest = _head(rest, where)
        match = re.match(r"-> (\S+) = (.+)$", rest)
        assert match, f"{where}: expected 'op SYMBOL(OPERANDS) -> RESULT = TERM'"
        term = None if match.group(2) == "short-circuit" else _term(match.group(2), where)
        assert all((symbol, operands) != (s, o) for s, o, *_ in self.ops), f"{where}: op {symbol}({', '.join(operands)}) is listed twice"
        self.ops.append((symbol, operands, match.group(1), term, where))

    def _storage(self, rest, where):
        name, locators, rest = _head(rest, where)
        match = re.match(r": (\S+) (r|rw) (shared|private)(?: pre (.*?))?(?: empty (\w+))?$", rest)
        assert match, f"{where}: expected 'storage NAME(LOCATORS) : CONTENT r|rw shared|private [pre TERM else FAULT] [empty FAULT]'"
        pre = _pre(match.group(4), where) if match.group(4) else None
        row = {"locators": locators, "content": match.group(1), "writable": match.group(2) == "rw", "shared": match.group(3) == "shared", "pre": pre, "empty": match.group(5)}
        self._add(self.storages, "storage", name, row, where)

    def _holds(self, rest, where):
        match = re.match(r"(\S+)(?: retain (\S+))? release (\S+)$", rest)
        assert match, f"{where}: expected 'holds TYPE [retain REQUEST] release REQUEST'"
        self._add(self.holds, "holds", match.group(1), (match.group(2), match.group(3)), where)

    def _request(self, rest, where):
        head, _, replies = rest.partition(" -> ")
        name, args, rest = _head(head, where)
        pres = []
        if " pre " in f" {rest}":
            rest, _, pre = f" {rest}".partition(" pre ")
            pres.append(_pre(pre, where))
        words = rest.split()
        assert words and words[0] in ("yields", "noyield"), f"{where}: expected yields or noyield after the arguments"
        row = {"args": args, "yields": words[0] == "yields", "borrows": [], "takes": [], "releases": False, "fails": None, "pres": pres, "replies": []}
        i = 1
        while i < len(words):
            if words[i] in ("borrow", "take"):
                row[words[i] + "s"], i = _indices(words, i + 1)
            elif words[i] == "releases":
                row["releases"], i = True, i + 1
            elif words[i] == "fails" and i + 1 < len(words):
                row["fails"], i = words[i + 1], i + 2
            else:
                assert False, f"{where}: unknown '{words[i]}'"
        for text in replies.split(" | "):
            tag, payload, rest = _head(text, where)
            kind = rest or "normal"
            assert kind in ("normal", "fault", "stop"), f"{where}: unexpected '{rest}' after reply {tag}"
            row["replies"].append({"tag": tag, "payload": payload, "kind": kind})
        self._add(self.requests, "request", name, row, where)

    def _call(self, rest, where):
        key, _, pre = rest.partition(" pre ")
        self._add(self.calls, "call", key.strip(), _pre(pre, where), where)

    def _whole(self, rest, where):
        name, _, spec = rest.partition(" ")
        self._add(self.wholes, "whole", name, spec.strip(), where)

    def _engine_call(self, rest, where):
        assert self.engine_call is None, f"{where}: engine-call is written twice"
        match = re.match(r"([\w.]+)\[Class\.method\] (yields|noyield)( borrow objects)?(?: pre (.*? else \w+))?(?: null (\w+))?$", rest)
        assert match, f"{where}: expected 'engine-call NAME[Class.method] yields|noyield [borrow objects] [pre TERM else FAULT] [null FAULT]'"
        pre = _pre(match.group(4), where) if match.group(4) else None
        self.engine_call = {"name": match.group(1), "yields": match.group(2) == "yields", "borrow": bool(match.group(3)), "pre": pre, "null": match.group(5)}
        self.where[("engine-call", "")] = where

    def _method(self, rest, where):
        name, params, rest = _head(rest, where)
        match = re.match(r"-> (\S+) = (.+)$", rest)
        assert match and "." in name, f"{where}: expected 'method TYPE.NAME(PARAMS) -> RESULT = REQUEST(ARGS)'"
        request, args, tail = _head(match.group(2), where)
        assert not tail, f"{where}: unexpected '{tail}' after the request"
        for arg in args:
            assert arg == "self" or re.fullmatch(r"#\d+", arg), f"{where}: an argument is #i or self, not '{arg}'"
        args = [("self", 0) if a == "self" else ("operand", int(a[1:])) for a in args]
        self._add(self.methods, "method", name, {"params": params, "result": match.group(1), "request": request, "args": args}, where)

    def check(self, library, checks):
        """Every name has its row, every term fits its types, every row of
        lean/Ops/Table.lean is used, there or in the library, whose preconditions
        name `checks`, and those that `library` has too, by name, are the same
        line there."""
        used = set()

        def type_of(term, operands, where):
            if term[0] == "operand":
                assert term[1] < len(operands), f"{where}: #{term[1]} is past the {len(operands)} operands"
                return operands[term[1]]
            kind, name, args = term
            rows = self.prims if kind == "prim" else self.storages
            assert name in rows, f"{where}: no {'row of lean/Ops/Table.lean' if kind == 'prim' else 'storage family'} {name}"
            row = rows[name]
            types = [type_of(a, operands, where) for a in args]
            if kind == "load":
                assert len(args) == len(row["locators"]), f"{where}: {name} takes {len(row['locators'])} locators, given {len(args)}"
                return row["content"]
            used.add(name)
            assert types == row["args"], f"{where}: {name}({', '.join(row['args'])}) is given ({', '.join(types)})"
            return row["result"]

        def pre(p, operands, where):
            assert type_of(p[0], operands, where) == "bool", f"{where}: a precondition is a bool"
            fault(p[1], where)

        def fault(name, where):
            assert name in self.faults, f"{where}: no fault {name}"

        def request(name, where):
            assert name in self.requests, f"{where}: no request {name}"
            return self.requests[name]

        for name, p in self.prims.items():
            if p["pre"]:
                where = self.where[("prim", name)]
                pre(p["pre"], p["args"], where)
                assert self.prims[p["pre"][0][1]]["check"], f"{where}: {p['pre'][0][1]} is no check"
        for symbol, operands, result, term, where in self.ops:
            if term:
                got = type_of(term, operands, where)
                assert got == result, f"{where}: {symbol} gives {result}, its term {got}"
        for name, s in self.storages.items():
            where = self.where[("storage", name)]
            if s["pre"]:
                pre(s["pre"], s["locators"], where)
            if s["empty"]:
                fault(s["empty"], where)
        for name, (retain, release) in self.holds.items():
            where = self.where[("holds", name)]
            if retain:
                request(retain, where)
            assert request(release, where)["releases"], f"{where}: {release} is no release request"
        for name, r in self.requests.items():
            where = self.where[("request", name)]
            for i in r["borrows"] + r["takes"]:
                assert i < len(r["args"]), f"{where}: {name} has no argument {i}"
            for p in r["pres"]:
                pre(p, r["args"], where)
            if r["fails"]:
                assert r["fails"] == _argument(name)[1] or r["fails"] in self.faults, f"{where}: fails names its static argument or a fault"
        for key, p in self.calls.items():
            pre(p, [], self.where[("call", key)])
        assert self.engine_call, "src/ops/ops.txt has no engine-call row"
        if self.engine_call["pre"]:
            pre(self.engine_call["pre"], ["Object"], self.where[("engine-call", "")])
        if self.engine_call["null"]:
            fault(self.engine_call["null"], self.where[("engine-call", "")])
        for name, m in self.methods.items():
            where = self.where[("method", name)]
            r = request(m["request"], where)
            assert len(m["args"]) == len(r["args"]), f"{where}: {m['request']} takes {len(r['args'])} arguments, given {len(m['args'])}"
            for (kind, i), want in zip(m["args"], r["args"]):
                assert i <= len(m["params"]), f"{where}: #{i} is past the receiver and the {len(m['params'])} arguments"
                got = name.partition(".")[0] if i == 0 else m["params"][i - 1]
                assert (_is_var(want) if kind == "self" else got == want or _is_var(want)), f"{where}: {m['request']} takes {want} where {kind} {i} is given"
            normal = [y["payload"] for y in r["replies"] if y["kind"] == "normal"]
            assert normal == [[] if m["result"] == "void" else [m["result"]]], f"{where}: the normal reply of {m['request']} is not {m['result']}"
        unused = [name for name in self.prims if name not in used | library.keys() | checks]
        assert not unused, f"lean/Ops/Table.lean has {', '.join(unused)}, which no row of src/ops/ops.txt and no line of {LIBRARY} uses"
        for name, line in library.items():
            if name in self.prims:
                own = _prim_line(name, self.prims[name])
                assert line == own, f"{LIBRARY} has {line}, but lean/Ops/Table.lean {own}"


def _is_var(text):
    """A type variable of a row: one capital letter, as C, T, R, P."""
    return len(text) == 1 and text.isupper()


def _type_terms(text):
    """A type as ops.txt writes it, in prefix order: (kind, name, arity) for
    NAME, whose arguments follow, VAR, and OPTION, EMPTY_PLUS and TUPLE, whose
    parts follow. A generic written without arguments is a NAME of none:
    `Task` is a task whose result the row does not name."""

    def skip(i):
        return len(text) - len(text[i:].lstrip())

    def parts(i, close):
        found = []
        while not text.startswith(close, i):
            part, i = parse(i)
            found.append(part)
            i = skip(i)
            i = skip(i + 1) if text.startswith(",", i) else i
        return found, i + 1

    def parse(i):
        if text.startswith("Empty+", i):
            inner, i = parse(i + len("Empty+"))
            terms = [("EMPTY_PLUS", "", 1)] + inner
        elif text.startswith("(", i):
            items, i = parts(i + 1, ")")
            terms = [("TUPLE", "", len(items))] + [t for p in items for t in p]
        else:
            match = re.compile(r"[\w.]+").match(text, i)
            assert match, f"src/ops/ops.txt: expected a type at '{text[i:]}' in {text}"
            name, i = match.group(0), match.end()
            items = []
            if text.startswith("[", i):
                items, i = parts(i + 1, "]")
            terms = [("VAR" if _is_var(name) else "NAME", name, len(items))] + [t for p in items for t in p]
        while text.startswith("?", i):
            terms, i = [("OPTION", "", 1)] + terms, i + 1
        return terms, i

    terms, end = parse(0)
    assert end == len(text), f"src/ops/ops.txt: unexpected '{text[end:]}' after the type {text}"
    return terms


def _argument(name):
    """A row's name split at its static argument: ("rt.fail", "K") for
    rt.fail[K], or (name, "")."""
    match = re.fullmatch(r"([\w.]+)\[([\w.]+)\]", name)
    return (match.group(1), match.group(2)) if match else (name, "")


# The types that lean/CoreK/Text.lean knows without a declaration in Σ.
_CORE_TYPES = {"int", "bool", "float", "void", "Site", "Fault", "Ctx", "Reason", "Ticket"}


def _lean_type(text):
    """A type of the rows as lean/CoreK/Text.lean prints it (showTy), with
    "$X" for the type variable X."""
    terms = iter(_type_terms(text))

    def show():
        kind, name, arity = next(terms)
        if kind == "VAR":
            return "$" + name
        if kind == "OPTION":
            return show() + "?"
        if kind == "EMPTY_PLUS":
            return "Empty+" + show()
        parts = [show() for _ in range(arity)]
        if kind == "TUPLE":
            return "(" + ", ".join(parts) + ")"
        return ("()" if name == "void" else name) + ("[" + ", ".join(parts) + "]" if parts else "")

    return show()


def _variables(texts):
    """The type variables that `texts` name, in the order they first appear."""
    found = []
    for text in texts:
        found += [name for kind, name, _ in _type_terms(text) if kind == "VAR" and name not in found]
    return "".join(found)


def _classes(texts):
    """The classes that `texts` name, which Σ declares (type NAME = class)."""
    found = []
    for text in texts:
        found += [name for kind, name, _ in _type_terms(text) if kind == "NAME" and name not in _CORE_TYPES and name not in found]
    return found


def _term_text(term, operand):
    """A term as Σ prints it. A load of a family whose static argument is a
    type variable prints that variable's text after its base ("$C")."""
    if term[0] == "operand":
        return operand(term[1])
    kind, name, args = term
    base, arg = _argument(name)
    name = f"{base}.${arg}" if arg else name
    return ("@" if kind == "load" else "") + name + "(" + ", ".join(_term_text(a, operand) for a in args) + ")"


def _pre_text(p, operand=lambda i: f"#{i}"):
    """`pre TERM else FAULT` as lean/CoreK/Text.lean prints it (showPres)."""
    return f"pre {_term_text(p[0], operand)} else {p[1]}"


def sigma(table):
    """The Σ line of each row of STORAGES and CALLS, as a template in which
    "$@" stands for the static argument's text and "$X" for that of type
    variable X, and of each row of REQUESTS the parts that ops.cpp
    request_line() lays out, as engine method requests are; the lines each
    needs; and the engine call rule's pre and needs (ops.h SigmaRow,
    EngineCall)."""
    raisers = [n for n, r in table.requests.items() if r["fails"] and r["fails"] == _argument(n)[1]]
    assert len(raisers) == 1, f"src/ops/ops.txt: one request raises the fault its static argument names, not {raisers}"

    def raise_of(fault):
        return (("REQUEST", raisers[0]), fault, [])

    def needs_of(p, forms):
        """What a pre on operands of types `forms` needs: each storage family
        it loads, its variables and its static argument, which can only be
        one of them, bound from the operands' types, and the request that
        raises its fault."""
        found = []

        def walk(term):
            if term[0] == "operand":
                return
            kind, name, args = term
            if kind == "load":
                family = table.storages[name]
                static = _argument(name)[1]
                assert not static or _is_var(static), f"src/ops/ops.txt: a pre loads {name}, whose static argument is no type variable"
                bound = {}
                for locator, arg in zip(family["locators"], args):
                    if _is_var(locator):
                        assert arg[0] == "operand", f"src/ops/ops.txt: {name}'s {locator} is bound from an operand"
                        bound[locator] = _lean_type(forms[arg[1]])
                variables = _variables(family["locators"] + [family["content"]])
                assert set(variables + static) <= set(bound), f"src/ops/ops.txt: a pre leaves a variable of {name} unbound"
                found.append((("STORAGE", name), bound[static] if static else "", [bound[v] for v in variables]))
            for arg in args:
                walk(arg)

        walk(p[0])
        return found + [raise_of(p[1])]

    rows = []
    for name, s in table.storages.items():
        base, arg = _argument(name)
        line = f"storage {base}{'.$@' if arg else ''}({', '.join(map(_lean_type, s['locators']))}): {_lean_type(s['content'])}"
        line += ("" if s["writable"] else " ro") + (" shared" if s["shared"] else "")
        needs = []
        if s["pre"]:
            line += " " + _pre_text(s["pre"])
            needs += needs_of(s["pre"], s["locators"])
        if s["empty"]:
            line += f" empty {s['empty']}"
            needs.append(raise_of(s["empty"]))
        texts = s["locators"] + [s["content"]]
        rows.append({"table": "STORAGE", "name": name, "base": base, "argument": arg, "variables": _variables(texts), "line": line, "needs": needs, "classes": _classes(texts)})
    for name, r in table.requests.items():
        base, arg = _argument(name)
        needs = []
        for p in r["pres"]:
            needs += needs_of(p, r["args"])
        parts = {
            "args": [_lean_type(t) for t in r["args"]],
            "fails": ("$@" if r["fails"] == arg else r["fails"]) if r["fails"] else "",
            "pres": [_pre_text(p) for p in r["pres"]],
            "payloads": [_lean_type(t) for y in r["replies"] for t in y["payload"]],
        }
        texts = r["args"] + [t for y in r["replies"] for t in y["payload"]]
        rows.append({"table": "REQUEST", "name": name, "base": base, "argument": arg, "variables": _variables(texts), "line": None, "parts": parts, "needs": needs, "classes": _classes(texts)})
    for key, p in table.calls.items():
        rows.append({"table": "CALL", "name": key, "base": key, "argument": "", "variables": "", "line": f"call {key} {_pre_text(p)}", "needs": needs_of(p, []), "classes": []})

    # A printed name is a row's whole name, or a base, `.` and the static
    # argument's text. No name is another's base followed by `.`, so a printed
    # name gives back its row and argument (ops.h find_sigma_name).
    e = table.engine_call
    named = [(r["base"], bool(r["argument"])) for r in rows if r["table"] != "CALL"] + [(e["name"], True)]
    assert len({b for b, _ in named}) == len(named), "src/ops/ops.txt: two rows print one name"
    for base, takes in named:
        for other, _ in named:
            assert not (takes and other.startswith(base + ".")), f"src/ops/ops.txt: {other} could be {base}[...] printed"
    engine_pre = _pre_text(e["pre"], lambda i: "#$#" if i == 0 else f"#{i}") if e["pre"] else ""
    engine_needs = needs_of(e["pre"], ["Object"]) if e["pre"] else []
    return rows, engine_pre, engine_needs, raisers[0]


def _c_string(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


class _Pool:
    """One array; rows refer into it by position."""

    def __init__(self, c_type, name):
        self.c_type, self.name, self.rows = c_type, name, []

    def add(self, rows):
        start = len(self.rows)
        self.rows.extend(rows)
        return f"{self.name} + {start}, {len(rows)}" if rows else "nullptr, 0"

    def pointer(self, row):
        self.rows.append(row)
        return f"{self.name} + {len(self.rows) - 1}"

    def define(self):
        if not self.rows:
            return f"static const {self.c_type} *const {self.name} = nullptr;\n"
        return f"static const {self.c_type} {self.name}[] = {{\n" + "".join(f"\t{row},\n" for row in self.rows) + "};\n"


# The rows that the front end calls beside those of ops.txt.
LIBRARY = "src/ops/library.e"
METHODS = "src/ops/methods.txt"


def _prim_line(name, p):
    """The row as Core-K writes it."""
    pre = " " + _pre_text(p["pre"]) if p["pre"] else ""
    return f"prim {name}({', '.join(p['args'])}) -> {p['result']}{pre}"


def _library_prims(path):
    """The `prim` lines of a Core-E program, by name, and the checks that the
    preconditions of its rows name."""
    with open(path, encoding="utf-8") as file:
        lines = [line.strip() for line in file if not line.startswith("#")]
    prims = {re.match(r"prim ([^(\[]+)", line).group(1): line for line in lines if line.startswith("prim ")}
    return prims, {name for line in lines for name in re.findall(r" pre (\w+)\(", line)}


# A slot of 64 bits as an argument of a primitive's C function, and back.
_FROM_SLOT = {"float": "float_of({})"}
_TO_SLOT = {"float": "bits_of({})"}


def generate(ops_path, prims_path, library_path, methods_path, out_path):
    table = Table()
    table.read_prims(prims_path)
    table.read_faults(methods_path)
    table.read(ops_path)
    table.check(*_library_prims(library_path))

    faults = list(table.faults)
    prims = list(table.prims)
    storages = list(table.storages)
    requests = list(table.requests)
    texts = _Pool("char *const", "TYPES")
    indices = _Pool("uint32_t", "INDICES")
    terms = _Pool("Term", "TERMS")
    pres = _Pool("Pre", "PRES")
    replies = _Pool("Reply", "REPLIES")

    def type_list(types):
        return texts.add([_c_string(t) for t in types])

    def term_rows(term):
        if term[0] == "operand":
            return [f"{{ Term::Kind::OPERAND, {term[1]}, 0 }}"]
        kind, name, args = term
        index = (prims if kind == "prim" else storages).index(name)
        return [f"{{ Term::Kind::{kind.upper()}, {index}, {len(args)} }}"] + [row for a in args for row in term_rows(a)]

    def pre_row(p):
        return f"{{ {terms.add(term_rows(p[0]))}, {faults.index(p[1])} }}"

    def optional_pre(p):
        return pres.pointer(pre_row(p)) if p else "nullptr"

    def fault_index(name):
        return faults.index(name) if name else -1

    def c_call(p):
        return f"{p['c']}({', '.join(_FROM_SLOT.get(t, '{}').format(f'a[{i}]') for i, t in enumerate(p['args']))})"

    rows = {}
    rows["FAULTS"] = ("Fault", [f"{{ {_c_string(n)}, {_c_string(s)} }}" for n, s in table.faults.items()])
    rows["PRIMS"] = ("Prim", [
        f"{{ {_c_string(n)}, {type_list(p['args'])}, {_c_string(p['result'])}, {optional_pre(p['pre'])}, {'true' if p['check'] else 'false'}, "
        f"[](const uint64_t *a) -> uint64_t {{ return {_TO_SLOT.get(p['result'], '{}').format(c_call(p))}; }}, {_c_string(_prim_line(n, p))} }}"
        for n, p in table.prims.items()
    ])
    rows["OPERATORS"] = ("Operator", [
        f"{{ {_c_string(s)}, {type_list(o)}, {_c_string(r)}, {terms.add(term_rows(t)) if t else 'nullptr, 0'} }}"
        for s, o, r, t, _ in table.ops
    ])
    rows["STORAGES"] = ("Storage", [
        f"{{ {_c_string(n)}, {type_list(s['locators'])}, {_c_string(s['content'])}, {str(s['writable']).lower()}, "
        f"{str(s['shared']).lower()}, {optional_pre(s['pre'])}, {fault_index(s['empty'])} }}"
        for n, s in table.storages.items()
    ])
    rows["HOLDINGS"] = ("Holding", [
        f"{{ {_c_string(t)}, {requests.index(retain) if retain else -1}, {requests.index(release)} }}"
        for t, (retain, release) in table.holds.items()
    ])
    request_rows = []
    for n, r in table.requests.items():
        reply_rows = [f"{{ {_c_string(y['tag'])}, {type_list(y['payload'])}, Reply::Kind::{y['kind'].upper()} }}" for y in r["replies"]]
        request_rows.append(
            f"{{ {_c_string(n)}, {type_list(r['args'])}, {str(r['yields']).lower()}, {str(r['releases']).lower()}, "
            f"{indices.add([str(i) for i in r['borrows']])}, {indices.add([str(i) for i in r['takes']])}, "
            f"{pres.add([pre_row(p) for p in r['pres']])}, {replies.add(reply_rows)} }}"
        )
    rows["REQUESTS"] = ("Request", request_rows)
    rows["CALLS"] = ("Call", [f"{{ {_c_string(k)}, {optional_pre(p)} }}" for k, p in table.calls.items()])
    rows["WHOLES"] = ("Whole", [f"{{ {_c_string(n)}, {_c_string(s)} }}" for n, s in table.wholes.items()])

    method_args = _Pool("MethodArg", "METHOD_ARGS")

    def method_arg(kind, index):
        return f"{{ MethodArg::Kind::{'LEXICAL_SELF' if kind == 'self' else 'OPERAND'}, {index} }}"

    rows["METHODS"] = ("Method", [
        f"{{ {_c_string(n.partition('.')[0])}, {_c_string(n.partition('.')[2])}, {type_list(m['params'])}, {_c_string(m['result'])}, "
        f"{requests.index(m['request'])}, {method_args.add([method_arg(k, i) for k, i in m['args']])} }}"
        for n, m in table.methods.items()
    ])

    # Every type text of the rows, parsed, so that C++ reads types as data.
    texts_used = {t for p in table.prims.values() for t in p["args"] + [p["result"]]}
    texts_used |= {t for _, o, r, _, _ in table.ops for t in o + [r]}
    texts_used |= {t for s in table.storages.values() for t in s["locators"] + [s["content"]]}
    texts_used |= set(table.holds)
    texts_used |= {t for r in table.requests.values() for t in r["args"] + [p for y in r["replies"] for p in y["payload"]]}
    texts_used |= {t for n, m in table.methods.items() for t in m["params"] + [m["result"], n.partition(".")[0]]}
    type_terms = _Pool("TypeTerm", "TYPE_TERMS")

    def type_term(kind, name, arity):
        return f"{{ TypeTerm::Kind::{kind}, {_c_string(name)}, {arity} }}"

    rows["TYPE_FORMS"] = ("TypeForm", [f"{{ {_c_string(t)}, {type_terms.add([type_term(*x) for x in _type_terms(t)])} }}" for t in sorted(texts_used)])

    sigma_rows, engine_pre, engine_needs, raiser = sigma(table)
    sigma_index = {(r["table"], r["name"]): i for i, r in enumerate(sigma_rows)}
    needs = _Pool("SigmaNeed", "SIGMA_NEEDS")

    def need_rows(found):
        return needs.add([f"{{ {sigma_index[key]}, {_c_string(arg)}, {type_list(types)} }}" for key, arg, types in found])

    tables = {"STORAGE": storages, "REQUEST": requests, "CALL": list(table.calls)}

    def texts_at(items):
        """Where `items` start in the pool of texts; null for none."""
        return type_list(items).split(",")[0]

    def request_parts(parts):
        if not parts:
            return 'nullptr, "", nullptr, nullptr'
        return f"{texts_at(parts['args'])}, {_c_string(parts['fails'])}, {texts_at(parts['pres'])}, {texts_at(parts['payloads'])}"

    rows["SIGMA_ROWS"] = ("SigmaRow", [
        f"{{ SigmaRow::Table::{r['table']}, {tables[r['table']].index(r['name'])}, {_c_string(r['base'])}, {_c_string(r['argument'])}, "
        f"{_c_string(r['variables'])}, {_c_string(r['line']) if r['line'] is not None else 'nullptr'}, {request_parts(r.get('parts'))}, "
        f"{need_rows(r['needs'])}, {type_list(r['classes'])} }}"
        for r in sigma_rows
    ])
    e = table.engine_call
    engine_call = (
        f"{{ {_c_string(e['name'])}, {str(e['yields']).lower()}, {str(e['borrow']).lower()}, {fault_index(e['null'])}, "
        f"{_c_string(engine_pre)}, {need_rows(engine_needs)} }}"
    )

    with open(out_path, "w", encoding="utf-8", newline="\n") as out:
        out.write("// Generated by src/ops/ops_gen.py from src/ops/ops.txt and the rows of lean/Ops/Table.lean. Do not edit.\n\n")
        out.write('#include "ops/ops.h"\n#include "ops/prims.gen.h"\n\nnamespace petrichor::ops {\n\n')
        for pool in (texts, indices, terms, pres, replies, method_args, type_terms, needs):
            out.write(pool.define() + "\n")
        for name, (c_type, items) in rows.items():
            out.write(f"const {c_type} {name}[] = {{\n" + "".join(f"\t{row},\n" for row in items) + "};\n")
            out.write(f"const size_t {name}_COUNT = {len(items)};\n\n")
        out.write(f"const EngineCall ENGINE_CALL = {engine_call};\n")
        out.write(f"const uint32_t SIGMA_RAISER = {sigma_index[('REQUEST', raiser)]};\n\n")
        out.write("} // namespace petrichor::ops\n")
