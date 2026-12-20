"""Generates the operation table of ops.h from src/ops/ops.txt, the rows of
Σ④ that ops-gen prints from lean/Ops/Table.lean, and, for the engine methods
that ops.txt lists, the extension API and src/compiler/binding_metadata.txt.

SConstruct runs this at build time; the output is not kept in the repository.
A name without a row, a term whose types do not fit, or a row of
lean/Ops/Table.lean that nothing uses stops the build.
"""

import json
import re

import builtin_api_gen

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
        self.engine = []  # "Class.method"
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
                assert kind in ("fault", "op", "storage", "holds", "request", "call", "whole", "engine"), f"{where}: unknown kind {kind}"
                getattr(self, "_" + kind)(rest, where)

    def _fault(self, rest, where):
        name, _, spec = rest.partition(" ")
        self._add(self.faults, "fault", name, spec.strip(), where)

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
        row = {"args": args, "yields": words[0] == "yields", "borrows": [], "takes": [], "releases": False, "pres": pres, "replies": []}
        i = 1
        while i < len(words):
            if words[i] in ("borrow", "take"):
                row[words[i] + "s"], i = _indices(words, i + 1)
            elif words[i] == "releases":
                row["releases"], i = True, i + 1
            else:
                assert False, f"{where}: unknown '{words[i]}'"
        for text in replies.split(" | "):
            tag, payload, rest = _head(text, where)
            words = rest.split()
            gives, i = _indices(words, 1) if words[:1] == ["give"] else ([], 0)
            kind = words[i] if i < len(words) else "normal"
            assert kind in ("normal", "fault", "stop") and i + (kind != "normal") == len(words), f"{where}: unexpected '{rest}' after reply {tag}"
            row["replies"].append({"tag": tag, "payload": payload, "gives": gives, "kind": kind, "null": None})
        self._add(self.requests, "request", name, row, where)

    def _call(self, rest, where):
        key, _, pre = rest.partition(" pre ")
        self._add(self.calls, "call", key.strip(), _pre(pre, where), where)

    def _whole(self, rest, where):
        name, _, spec = rest.partition(" ")
        self._add(self.wholes, "whole", name, spec.strip(), where)

    def _engine(self, rest, where):
        assert rest not in self.engine, f"{where}: engine {rest} is listed twice"
        self.engine.append(rest)
        self.where[("engine", rest)] = where

    def add_engine(self, api, non_null):
        """The request rows of the listed engine methods (see ops.txt)."""
        classes = {c["name"]: c for c in api["classes"]}

        def is_class(name, base):
            while name in classes and name != base:
                name = classes[name].get("inherits")
            return name == base

        for key in self.engine:
            where = self.where[("engine", key)]
            cls, _, method = key.partition(".")
            found = next((m for m in classes.get(cls, {}).get("methods", []) if m["name"] == method), None)
            assert found, f"{where}: the engine has no method {key}"
            assert not found.get("is_vararg"), f"{where}: {key} takes varargs, which the rule does not cover yet"
            args = ([] if found.get("is_static") else [cls]) + [a["type"] for a in found.get("arguments", [])]
            for i, a in enumerate(found.get("arguments", [])):
                assert a["type"] in classes or (a["type"] in ("int", "bool") and a.get("meta", "int64") == "int64"), (
                    f"{where}: argument {i} of {key} is {a['type']} {a.get('meta', '')}; the rule covers int, bool and objects so far"
                )
            objects = [i for i, a in enumerate(args) if a in classes]
            result = found.get("return_value", {}).get("type", "")
            reply = {"tag": "ok", "payload": [], "gives": [], "kind": "normal", "null": None}
            if result:
                assert result in classes or result in ("int", "bool"), f"{where}: {key} returns {result}; the rule covers int, bool and objects so far"
                reply["payload"] = [result + "?" if result in classes else result]
                if is_class(result, "RefCounted"):
                    reply["gives"] = [0]
                if result in classes and key in non_null:
                    reply["null"] = "NullFromEngine"
            pres = [(("load", "rt.object_alive", [("operand", i)]), "ObjectFreed") for i in objects]
            row = {"args": args, "yields": True, "borrows": objects, "takes": [], "releases": False, "pres": pres, "replies": [reply]}
            self._add(self.requests, "request", f"engine.call[{key}]", row, where)

    def check(self):
        """Every name has its row, every term fits its types, and every row
        of lean/Ops/Table.lean is used."""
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
            for reply in r["replies"]:
                for i in reply["gives"]:
                    assert i < len(reply["payload"]), f"{where}: reply {reply['tag']} has no payload {i}"
                if reply["null"]:
                    fault(reply["null"], where)
        for key, p in self.calls.items():
            pre(p, [], self.where[("call", key)])
        unused = [name for name in self.prims if name not in used]
        assert not unused, f"lean/Ops/Table.lean has {', '.join(unused)}, which no row of src/ops/ops.txt uses"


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


def generate(ops_path, prims_path, json_path, metadata_path, out_path, marks_path=None):
    table = Table()
    table.read_prims(prims_path)
    table.read(ops_path)
    with open(json_path, encoding="utf-8") as file:
        api = json.load(file)
    marks = api
    if marks_path:
        with open(marks_path, encoding="utf-8") as file:
            marks = json.load(file)
    table.add_engine(api, set(builtin_api_gen.binding_metadata(api, marks, metadata_path)[0]))
    table.check()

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

    rows = {}
    rows["FAULTS"] = ("Fault", [f"{{ {_c_string(n)}, {_c_string(s)} }}" for n, s in table.faults.items()])
    rows["PRIMS"] = ("Prim", [
        f"{{ {_c_string(n)}, {type_list(p['args'])}, {_c_string(p['result'])}, {optional_pre(p['pre'])}, {'true' if p['check'] else 'false'}, "
        f"[](const uint64_t *a) -> uint64_t {{ return {p['c']}({', '.join(f'a[{i}]' for i in range(len(p['args'])))}); }} }}"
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
        reply_rows = [
            f"{{ {_c_string(y['tag'])}, {type_list(y['payload'])}, {indices.add([str(i) for i in y['gives']])}, "
            f"Reply::Kind::{y['kind'].upper()}, {fault_index(y['null'])} }}"
            for y in r["replies"]
        ]
        request_rows.append(
            f"{{ {_c_string(n)}, {type_list(r['args'])}, {str(r['yields']).lower()}, {str(r['releases']).lower()}, "
            f"{indices.add([str(i) for i in r['borrows']])}, {indices.add([str(i) for i in r['takes']])}, "
            f"{pres.add([pre_row(p) for p in r['pres']])}, {replies.add(reply_rows)} }}"
        )
    rows["REQUESTS"] = ("Request", request_rows)
    rows["CALLS"] = ("Call", [f"{{ {_c_string(k)}, {optional_pre(p)} }}" for k, p in table.calls.items()])
    rows["WHOLES"] = ("Whole", [f"{{ {_c_string(n)}, {_c_string(s)} }}" for n, s in table.wholes.items()])

    with open(out_path, "w", encoding="utf-8", newline="\n") as out:
        out.write("// Generated by src/ops/ops_gen.py from src/ops/ops.txt, the rows of lean/Ops/Table.lean and ")
        out.write(f"{api['header']['version_full_name']}. Do not edit.\n\n")
        out.write('#include "ops/ops.h"\n#include "ops/prims.gen.h"\n\nnamespace petrichor::ops {\n\n')
        for pool in (texts, indices, terms, pres, replies):
            out.write(pool.define() + "\n")
        for name, (c_type, items) in rows.items():
            out.write(f"const {c_type} {name}[] = {{\n" + "".join(f"\t{row},\n" for row in items) + "};\n")
            out.write(f"const size_t {name}_COUNT = {len(items)};\n\n")
        out.write("} // namespace petrichor::ops\n")
