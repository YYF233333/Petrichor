"""Programs for the differential group of run.py: each is made from a seed, runs
without compile errors, and prints its state after every step, so that two
runs of it, one with an optimization turned off (PETRICHOR_OFF), can be
compared line by line. They go for what the optimizations touch: containers
and structs in self's members, another object's (also self, or one object
held twice) and static variables, read, written, iterated and changed by
their methods while calls in indices, arguments and callbacks replace, free
or change them; objects made, freed and let go; coroutines that end at once;
engine methods and properties; and constant expressions in function bodies.

They leave out what spec §14 leaves open, and every coroutine ends before
the step that started it returns, so no output depends on frames.
"""

import math
import os
import random
import re
import shutil
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

# Containers of the world each program has, by where they are and what they hold.
INT_ARRAYS = ["a", "sa", "st.items", "peer.items", "peer.st.items", "rp.items", "me.a", "me.st.items", "q.items", "peer2.items", "nest[0]", "sts[0].items", "me.sts[1].items"]
PACKED = ["pk", "sp", "peer.pk", "rp.pk", "me.pk"]
BOX_ARRAYS = ["objs", "peer.objs", "rp.objs", "me.objs"]
VECTORS = ["v", "st.pos", "peer.v", "peer.st.pos", "rp.st.pos", "me.v", "q.st.pos", "pv[0]", "sts[0].pos"]
FLOAT_ARRAYS = ["fa", "me.fa"]


class Fn:
    """A declaration with a body: a function or an inner class. Its items are
    statements (text, a compound statement whole) or declarations."""

    def __init__(self, head, body=None, fixed=False):
        self.head = head
        self.body = body if body is not None else []
        self.fixed = fixed

    def clone(self):
        return Fn(self.head, [item.clone() if isinstance(item, Fn) else item for item in self.body], self.fixed)


class Program:
    def __init__(self, name, items):
        self.name = name
        self.items = items

    def render(self, name=None):
        if name:
            return self.render().replace(self.name, name)
        out = []

        def put(item, depth):
            if isinstance(item, Fn):
                out.append("\t" * depth + item.head)
                if not item.body:
                    out.append("\t" * (depth + 1) + "pass")
                for each in item.body:
                    put(each, depth + 1)
                if depth == 0:
                    out.append("")
            else:
                out.extend("\t" * depth + line for line in item.split("\n"))

        for item in self.items:
            put(item, 0)
        return "\n".join(out) + "\n"

    def clone(self):
        return Program(self.name, [item.clone() if isinstance(item, Fn) else item for item in self.items])

    def removable(self):
        """Paths to what may be removed, outer before inner, each a tuple of
        indices into nested bodies."""
        paths = []

        def walk(items, prefix):
            for i, item in enumerate(items):
                if isinstance(item, Fn):
                    if not item.fixed:
                        paths.append(prefix + (i,))
                    walk(item.body, prefix + (i,))
                elif not item.startswith("class_name") and not item.startswith("extends"):
                    paths.append(prefix + (i,))

        walk(self.items, ())
        return paths

    def without(self, paths):
        copy = self.clone()
        for path in sorted(paths, reverse=True):
            items = copy.items
            for index in path[:-1]:
                items = items[index].body
            del items[path[-1]]
        return copy


def wrap64(value):
    value &= (1 << 64) - 1
    return value - (1 << 64) if value >> 63 else value


class Maker:
    def __init__(self, seed, index):
        self.random = random.Random(f"{seed}:{index}")
        self.name = f"D{seed}N{index}"
        self.mutators = []
        # Those that leave each container its size: a loop over a container
        # goes on while it grows. Each program has one at least.
        self.steady = []
        self.coroutines = []
        self.counter = 0
        # Containers that the program's calls replace more often than others,
        # and its statements use more often, so that the two meet.
        self.focus = [self.random.choice(INT_ARRAYS), self.random.choice(PACKED), self.random.choice(BOX_ARRAYS)]

    def container(self, names):
        focused = next(name for name in self.focus if name in names)
        return focused if self.chance(0.5) else self.random.choice(names)

    def replacement(self, name):
        """A statement that puts a new container where `name` reads one."""
        if name.startswith("rp."):
            return f'rp = RPeer.new("{self.tag()}")'
        owner, _, field = name.removeprefix("me.").removeprefix("q.").rpartition(".")
        owner = "peer" if name.startswith("q.") else owner
        target = f"{owner}.{field}" if owner else field
        if field == "items":
            return self.pick(f"{target} = [{self.random.randint(0, 9)}, 6, 6]", f"{owner} = S(items = [3, 4, 5], pos = Vector2(9, 9))" if owner in ("st", "peer.st") else f"{target} = [7, 7]")
        if field in ("pk", "sp"):
            return f"{target} = PackedInt32Array([{self.random.randint(0, 9)}, 1, 1])"
        if field == "objs":
            return f'{target} = [box("{self.tag()}")]'
        return f"{target} = [{self.random.randint(0, 9)}, 8, 9]"

    def pick(self, *choices):
        return self.random.choice(choices)

    def chance(self, p):
        return self.random.random() < p

    def tag(self):
        self.counter += 1
        return f"t{self.counter}"

    # What a call made in an index, an argument or a callback does.
    def mutation(self):
        r = self.random
        actions = [
            "a = [7, 8, 9]",
            "a.append(4)",
            "a[0] = 50",
            "sa = [5, 6, 7]",
            "sa.append(8)",
            "st = S(items = [3, 4, 5], pos = Vector2(9, 9))",
            "st.items = [4, 4, 4]",
            "st.pos.x = 7.0",
            "peer.items = [6, 6, 6]",
            "peer.st = S(items = [2, 2, 2], pos = Vector2(5, 5))",
            "peer.st.items.append(1)",
            "objs = []",
            f'objs = [box("{self.tag()}"), box("{self.tag()}")]',
            "objs.clear()",
            f'objs.append(box("{self.tag()}"))',
            "peer.objs = []",
            "rp.objs = []",
            f'rp = RPeer.new("{self.tag()}")',
            "raw = []",
            "pk = PackedInt32Array([1, 1, 1])",
            "pk.append(8)",
            "sp = PackedInt32Array([2, 2, 2])",
            "peer.pk = PackedInt32Array([3, 3, 3])",
            "v = Vector2(8, 8)",
            "fa = [9.5, 9.5, 9.5]",
            "d = {\"x\": 40, \"y\": 41}",
            "d[\"x\"] = 30",
            "s = \"xyz\"",
            "sts = [S(items = [9, 9], pos = Vector2(9, 9)), S(items = [8], pos = Vector2(8, 8))]",
            "sts[0] = S(items = [5, 5], pos = Vector2(5, 5))",
            "nest = [[7, 7], [6]]",
            "pv = PackedVector2Array([Vector2(7, 7), Vector2(6, 6)])",
            "ps = PackedStringArray([\"z\", \"y\"])",
            "peer2.items = [5, 5, 5]",
            "ba = [false, false]",
        ]
        if self.chance(0.04):
            return "if is_instance_valid(peer):\n\tpeer.free()" + self.pick("", "\npeer = Peer.new()")
        if self.chance(0.5):
            return self.replacement(self.random.choice(self.focus))
        return r.choice(actions)

    def make_mutator(self):
        name = f"m{len(self.mutators)}"
        body = [f'print("{name}")']
        for _ in range(self.random.randint(1, 2)):
            body.append(self.mutation())
        body.append(f'print("{name} done")')
        body.append(f"return {self.random.randint(0, 1)}")
        self.mutators.append(name)
        if not any(".append(" in line or ".clear(" in line for line in body):
            self.steady.append(name)
        return Fn(f"func {name}() -> int:", body)

    def make_coroutine(self):
        name = f"co{len(self.coroutines)}"
        body = []
        if self.chance(0.5):
            body.append(f"{self.mutator()}()")
        if self.coroutines and self.chance(0.6):
            other = self.random.choice(self.coroutines)
            if self.chance(0.5):
                body.append(f"var x := await {other}()")
            else:
                body.append(f"var t := {other}()")
                body.append("var x := await t")
            body.append(f"return x + {self.random.randint(0, 2)}")
        else:
            body.append(f"return {self.random.randint(0, 1)}")
        self.coroutines.append(name)
        return Fn(f"async func {name}() -> int:", body)

    def mutator(self):
        return self.random.choice(self.mutators)

    def steady_mutator(self):
        return self.random.choice(self.steady)

    # Expressions of int, small enough to index the containers the
    # mutations leave.
    def index(self, in_async):
        r = self.random.random()
        if r < 0.35:
            return str(self.random.choice([0, 1, -1]))
        if r < 0.7:
            return f"{self.mutator()}()"
        if r < 0.8 and in_async and self.coroutines:
            return f"(await {self.random.choice(self.coroutines)}()) % 2"
        if r < 0.9:
            return "PackedStringArray(raw).size() % 2"
        return f"{self.random.choice(INT_ARRAYS)}.size() % 2"

    def value(self, in_async):
        r = self.random.random()
        if r < 0.3:
            return str(self.random.randint(0, 9))
        if r < 0.5:
            return f"{self.mutator()}()"
        if r < 0.6 and in_async and self.coroutines:
            return f"await {self.random.choice(self.coroutines)}()"
        if r < 0.8:
            return f"{self.random.choice(INT_ARRAYS)}[{self.index(in_async)}]"
        if r < 0.9:
            return f"{self.random.choice(PACKED)}[{self.index(in_async)}]"
        return f"{self.random.choice(INT_ARRAYS + PACKED)}.size()"

    def lambda_calling(self, kind):
        m = f"{self.steady_mutator()}()"
        if kind == "sort":
            return f"func(x: int, y: int) -> bool: return {m} >= 0 and x < y"
        if kind == "map":
            return f"func(x: int) -> int: return x + {m}"
        return f"func(x: int) -> bool: return {m} == 0 or x > 2"

    def statement(self, in_async):
        """One statement, or a compound one whole."""
        t = self.tag()
        k = self.random.random()
        c = self.container(INT_ARRAYS)
        p = self.container(PACKED)
        o = self.container(BOX_ARRAYS)
        vec = self.random.choice(VECTORS)
        i = lambda: self.index(in_async)
        e = lambda: self.value(in_async)
        if k < 0.07:
            return f'print("{t}", {c}[{i()}])'
        if k < 0.13:
            return f"{c}[{i()}] = {e()}"
        if k < 0.18:
            return f"{c}[{i()}] {self.pick('+=', '-=', '*=')} {e()}"
        if k < 0.22:
            return f"{p}[{i()}] {self.pick('=', '+=')} {e()}"
        if k < 0.25:
            return f'print("{t}", {p}[{i()}], {p}.size() + {self.mutator()}())'
        if k < 0.28:
            return f"{vec}.{self.pick('x', 'y')} {self.pick('=', '+=', '*=')} float({e()})"
        if k < 0.30:
            return f'print("{t}", {vec}, {vec}.length())'
        if k < 0.33:
            return f'{self.pick("fa", "me.fa")}[{i()}] = float({e()}) / 2.0'
        # A loop whose body calls nothing that runs code goes over a place, so
        # it prints what it saw once it ends.
        if k < 0.38:
            # Strings made of a local's objects, whose _to_string() runs a hook,
            # with no temporary to release (CLEAR runs code).
            if self.chance(0.3):
                return f"var {t}r := raw\nvar {t} := 0\nfor x in {c}:\n\t{t} = {t} * 3 + x + PackedStringArray({t}r).size()\nprint(\"{t}\", {t})"
            body = self.pick(f"{self.steady_mutator()}()", f"{c}[0] = x + 1", f"{c} = [x, x]", "var n := PackedStringArray(raw)", f"{self.random.choice(INT_ARRAYS)}[0] = x", "pass")
            return f"var {t} := 0\nfor x in {c}:\n\t{t} = {t} * 3 + x\n\t{body}\nprint(\"{t}\", {t})"
        if k < 0.41:
            body = self.pick(f"{self.steady_mutator()}()", "var n := PackedStringArray(raw)", f"{o} = []", "pass")
            return f'var {t} := ""\nfor b in {o}:\n\t{t} += b.name\n\t{body}\nprint("{t}", {t})'
        if k < 0.43:
            if self.chance(0.3):
                return f"var {t}r := raw\nvar {t} := 0\nfor x in {p}:\n\t{t} = {t} * 3 + x + PackedStringArray({t}r).size()\nprint(\"{t}\", {t})"
            body = self.pick(f"{self.steady_mutator()}()", "var n := PackedStringArray(raw)", f"{p}[0] = x", "pass")
            return f"var {t} := 0\nfor x in {p}:\n\t{t} = {t} * 3 + x\n\t{body}\nprint(\"{t}\", {t})"
        if k < 0.47:
            return f'print("{t}", {c}.size() + {self.mutator()}())'
        if k < 0.50:
            return f"{c}.append({e()})"
        if k < 0.53:
            return f'{c}.sort_custom({self.lambda_calling("sort")})\nprint("{t}", {c})'
        if k < 0.56:
            return f'print("{t}", {c}.map({self.lambda_calling("map")}))'
        if k < 0.58:
            return f'print("{t}", {c}.filter({self.lambda_calling("filter")}))'
        if k < 0.60:
            return f'print("{t}", {c}.has({e()}), {c}.find({e()}), {c}.pop_back().unwrap_or(-1))'
        if k < 0.62:
            return f'{c}.reverse()\nprint("{t}", {c}.duplicate())'
        if k < 0.65:
            return f'print("{t}", {o}[{i()}].name, {o}.size())'
        if k < 0.68:
            return f'{o} = [box("{self.tag()}"), hooked("{self.tag()}", {self.steady_mutator()})]\nprint("{t}", {o}.size() + {self.mutator()}())'
        if k < 0.70:
            return f'raw = [hooked("{self.tag()}", {self.steady_mutator()}), box("{self.tag()}")]'
        if k < 0.73:
            return f'print("{t}", {c}[PackedStringArray(raw).size() % 2], PackedStringArray(raw))'
        if k < 0.75:
            return f'{c}[PackedStringArray(raw).size() % 2] = {e()}'
        if k < 0.77:
            return f'print("{t}", "%s" % [raw], str(raw).length())'
        if k < 0.79:
            return f'var {t} := PackedInt32Array({c})\n{t}[0] = {e()}\nprint("{t}", {t}, {c})'
        if k < 0.81:
            return f'rp = RPeer.new("{self.tag()}")\nprint("{t}", rp.items)'
        if k < 0.83:
            return f'var {t}: Array[int] = {c}\n{c} = [{e()}, 0]\nprint("{t}", {t}, {c})'
        if k < 0.85:
            return self.engine(t)
        if k < 0.88:
            return f'print("{t}", {self.folded()})'
        if k < 0.92:
            return self.loop(t, in_async)
        if k < 0.935 and in_async and self.coroutines:
            co = self.random.choice(self.coroutines)
            return self.pick(f'print("{t}", await {co}())', f'var {t} := {co}()\nprint("{t}", await {t})', f"{co}().detach()", f'print("{t}", (await {co}()) + {c}[{i()}])')
        if k < 0.95 and in_async:
            return self.signalled(t)
        if k < 0.96:
            return f'st.items[{i()}] = {e()}\nst.pos.y += 1.0\nprint("{t}", st.items, st.pos)'
        if k < 0.97:
            return self.pick(
                f'var {t} := 0\nfor k in d:\n\t{t} += d[k]\nprint("{t}", {t})',
                f'print("{t}", s[0], s[-1], s.length())',
                f'ps[{i()}] += "x"\nprint("{t}", ps)',
                f'ba[{i()}] = not ba[{i()}]\nprint("{t}", ba)',
                f'var {t} := 0\nfor h in {self.pick("sts", "me.sts")}:\n\t{t} += h.items.size()\n\t{self.pick("h.items.append(1)", "pass", f"{self.steady_mutator()}()")}\nprint("{t}", {t})',
                f'var {t} := 0\nfor row in nest:\n\t{t} += row.size()\nprint("{t}", {t})',
                f'var {t} := peer\nvar {t}n := 0\nfor x in {t}.items:\n\t{t}n += x\n\t{t} = peer2\nprint("{t}", {t}n, {t}.items)',
            )
        return f'd["{self.pick("x", "y")}"] {self.pick("=", "+=")} {e()}\nprint("{t}", d)'

    def signalled(self, t):
        """A coroutine that waits for a signal, and one that waits for it, so
        that a task is awaited before it ends; or cancelled first."""
        n = self.random.randint(0, 9)
        lines = [f"var {t}a := waiter()", f"var {t}b := relay({t}a)"]
        if self.chance(0.3):
            lines.append(f"{t}a.cancel()")
        lines += [f"ping.emit({n})", f'print("{t} emitted")', f'print("{t}", await {t}b)']
        return "\n".join(lines)

    def engine(self, t):
        return self.pick(
            f'var {t} := Node2D.new()\n{t}.position = Vector2({self.random.randint(0, 5)}, 2)\n{t}.position.x += 1.0\n{t}.rotation = 0.5\n{t}.name = "n{t}"\nadd_child({t})\nprint("{t}", {t}.position, {t}.rotation, {t}.name, {t}.get_index(), get_child_count())\n{t}.free()',
            f'var {t} := Line2D.new()\n{t}.points = PackedVector2Array([Vector2(1, 1), Vector2(2, 2)])\n{t}.points[{self.random.randint(0, 1)}] = Vector2(5, 5)\n{t}.add_point(Vector2(3, 3))\nprint("{t}", {t}.points, {t}.get_point_count())\n{t}.free()',
            f'print("{t}", s.length(), s.to_upper(), s.substr(1, 2), v.dot(Vector2(1, 1)), pk.has(5), ",".join(PackedStringArray(["a", "b"])), a.size(), "a,b".split(","))',
            f'var {t} := Node.new()\n{t}.set_meta("k", {self.random.randint(0, 9)})\nprint("{t}", {t}.get_meta("k"), {t}.has_meta("k"), {t}.get_class())\n{t}.free()',
            f'var {t} := Curve2D.new()\n{t}.add_point(Vector2(1, 2))\n{t}.add_point(Vector2(3, 4))\nprint("{t}", {t}.point_count, {t}.get_point_position(1), {t}.get_baked_length() > 0.0)',
        )

    def folded(self):
        kind = self.random.random()
        if kind < 0.55:
            return self.int_expr(3)[0]
        if kind < 0.75:
            return self.float_expr(3)
        if kind < 0.85:
            return self.pick("Vector2(1, 2) * 3", "Vector2(3, 4) + Vector2(1, -1)", "Vector2i(7, 9) / 2", "Vector2(1, 0).rotated(PI / 2)", "Color(0.5, 0.25, 1.0) * 2.0", "-Vector2(K, 2)")
        if kind < 0.95:
            return self.pick('"ab" + "cd"', '"%d-%s" % [K, "x"]', 'str(K) + "!"', '"abc".length() * K', '"x".repeat(3)', 'str(1.5)', '"ab" < "b"', 'char(65 + K)', 'ord("A") + K')
        return self.pick("K > 3 and not (K == 7)", "(K & 3) == 3 or K < 0", "(1 < 2) != (3 > 4)")

    def int_expr(self, depth):
        """A constant int expression and its value, as spec §4.5 and §5.1 define it."""
        r = self.random
        if depth == 0 or r.random() < 0.25:
            choice = r.random()
            if choice < 0.7:
                value = r.randint(-20, 20)
            elif choice < 0.85:
                value = r.choice([9223372036854775807, 4611686018427387904, -4611686018427387905, 4294967296, 65537])
            else:
                return "K", 7
            return (f"({value})" if value < 0 else str(value)), value
        left, a = self.int_expr(depth - 1)
        op = r.choice(["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "**", "neg", "~", "posmod", "wrapi", "maxi", "absi", "clampi"])
        if op in ("neg", "~"):
            return (f"-({left})" if op == "neg" else f"~({left})"), wrap64(-a if op == "neg" else ~a)
        if op == "absi":
            return (f"absi({left})", abs(a)) if a != -(1 << 63) else (left, a)
        right, b = self.int_expr(depth - 1)
        if op in ("+", "-", "*", "&", "|", "^"):
            value = {"+": a + b, "-": a - b, "*": a * b, "&": a & b, "|": a | b, "^": a ^ b}[op]
            return f"({left} {op} {right})", wrap64(value)
        if op in ("/", "%", "posmod"):
            if b == 0 or (a == -(1 << 63) and b == -1):
                return left, a
            q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
            if op == "/":
                return f"({left} / {right})", wrap64(q)
            rem = a - q * b
            if op == "%":
                return f"({left} % {right})", rem
            return f"posmod({left}, {right})", rem + b if rem != 0 and (rem < 0) != (b < 0) else rem
        if op in ("<<", ">>"):
            amount = r.randint(0, 62)
            if a < 0:
                return left, a
            return f"({left} {op} {amount})", wrap64(a << amount if op == "<<" else a >> amount)
        if op == "**":
            exponent = r.randint(0, 4)
            return f"({left} ** {exponent})", wrap64(a ** exponent)
        if op == "maxi":
            return f"maxi({left}, {right})", max(a, b)
        if op == "clampi":
            low, high = min(a, b), max(a, b)
            return f"clampi({left}, {low if low >= 0 else f'({low})'}, {high if high >= 0 else f'({high})'})", max(low, min(a, high))
        # wrapi(value, min, max) with min < max, small, as the engine computes
        # it (core/math/math_funcs.h).
        low, size = r.randint(-5, 5), r.randint(1, 9)
        shifted = wrap64(a - low)
        rem = abs(shifted) % size * (-1 if shifted < 0 else 1)
        return f"wrapi({left}, {low if low >= 0 else f'({low})'}, {low + size})", low + (rem + size) % size

    def float_expr(self, depth):
        r = self.random
        if depth == 0 or r.random() < 0.3:
            return self.pick("0.5", "1.25", "3.0", "(-2.5)", "1e10", "float(K)", "PI", "0.1")
        left = self.float_expr(depth - 1)
        right = self.float_expr(depth - 1)
        op = r.choice(["+", "-", "*", "/", "sin", "floor", "sqrt", "int", "lerpf", "fmod", "snapped", "**"])
        if op in "+-*":
            return f"({left} {op} {right})"
        if op == "/":
            return f"({left} / 4.0)"
        if op == "**":
            return f"({left} ** 2.0)"
        if op == "sqrt":
            return f"sqrt(absf({left}))"
        if op == "int":
            return f"float(int(clampf({left}, -1e9, 1e9)))"
        if op == "lerpf":
            return f"lerpf({left}, {right}, 0.25)"
        if op == "fmod":
            return f"fmod({left}, 1.5)"
        if op == "snapped":
            return f"snappedf({left}, 0.25)"
        return f"{op}({left})"

    def loop(self, t, in_async):
        k = self.random.random()
        if k < 0.3:
            return f'var {t} := 0\nfor i in {self.random.randint(0, 4)}:\n\t{t} += i\nprint("{t}", {t})'
        if k < 0.5:
            start, stop = self.random.randint(-3, 3), self.random.randint(-3, 9)
            step = self.random.choice([1, 2, 3, -1, -2])
            return f'for i in range({start}, {stop}, {step}):\n\tprint("{t}", i)'
        if k < 0.7:
            return f'for i in {self.random.choice(INT_ARRAYS)}.size():\n\tprint("{t}", i, {self.mutator()}())'
        if k < 0.85:
            return f'var {t} := 0\nfor i in {self.value(in_async)}:\n\t{t} += i * 2\nprint("{t}", {t})'
        return f'for c in s:\n\tprint("{t}", c)\n\ts = "q"'

    def make(self):
        r = self.random
        items = [f"class_name {self.name}", "extends Node", f"const K := 7"]
        items.append(Fn("class Box extends RefCounted:", [
            'var name := ""',
            "var hook: Callable",
            Fn("func _notification(what: int) -> void:", ['if what == NOTIFICATION_PREDELETE:\n\tprint("free ", name)']),
            Fn("func _to_string() -> String:", ["if hook.is_valid():\n\thook.call()", "return name"]),
        ]))
        peer_fields = [
            'var label := ""',
            "var items: Array[int] = [1, 2, 3]",
            "var objs: Array[Box] = []",
            "var st := S(items = [4, 5], pos = Vector2(1, 1))",
            "var pk := PackedInt32Array([1, 2, 3])",
            "var v := Vector2(3, 4)",
        ]
        items.append(Fn("class Peer extends Node:", list(peer_fields) + [
            Fn("func _notification(what: int) -> void:", ['if what == NOTIFICATION_PREDELETE:\n\tprint("free ", label)']),
        ]))
        items.append(Fn("class RPeer extends RefCounted:", list(peer_fields) + [
            Fn("func _init(n: String) -> void:", ["label = n", f'objs = [Box.new(), Box.new()]', 'objs[0].name = n + "a"', 'objs[1].name = n + "b"']),
            Fn("func _notification(what: int) -> void:", ['if what == NOTIFICATION_PREDELETE:\n\tprint("free ", label)']),
        ]))
        items.append(Fn("struct S:", ["var items: Array[int]", "var pos: Vector2", "var tag := 0"]))
        items += [
            "var a: Array[int] = [1, 2, 3]",
            "var objs: Array[Box] = []",
            "var raw: Array = []",
            'var d: Dictionary[String, int] = {"x": 1, "y": 2}',
            "var pk := PackedInt32Array([5, 6, 7])",
            "var fa: Array[float] = [0.5, 1.5, 2.5]",
            "var v := Vector2(1, 2)",
            'var s := "abc"',
            "var st := S(items = [1, 2], pos = Vector2(1, 1))",
            'var peer := Peer.new()',
            'var rp := RPeer.new("rp0")',
            'var peer2 := Peer.new()',
            "var sts: Array[S] = [S(items = [1, 2], pos = Vector2(1, 1)), S(items = [3], pos = Vector2(2, 2))]",
            "var nest: Array[Array[int]] = [[1, 2], [3]]",
            "var pv := PackedVector2Array([Vector2(1, 1), Vector2(2, 2)])",
            'var ps := PackedStringArray(["p", "q"])',
            "var ba: Array[bool] = [true, false]",
            "pub signal ping(v: int)",
            "static var sa: Array[int] = [10, 20, 30]",
            "static var sp := PackedInt32Array([30, 40, 50])",
        ]
        items.append(Fn("func box(n: String) -> Box:", ["var b := Box.new()", "b.name = n", "return b"]))
        items.append(Fn("func hooked(n: String, h: Callable) -> Box:", ["var b := box(n)", "b.hook = h", "return b"]))
        items.append(Fn("func names(list: Array[Box]) -> Array[String]:", ["var out: Array[String] = []", "for b in list:\n\tout.append(b.name)", "return out"]))
        for _ in range(r.randint(2, 5)):
            items.append(self.make_mutator())
        while not self.steady:
            items.append(self.make_mutator())
        for _ in range(r.randint(0, 3)):
            items.append(self.make_coroutine())
        items.append(Fn("async func waiter() -> int:", ["var v := await ping", 'print("waiter ", v)', "return v"]))
        items.append(Fn("async func relay(t: Task[int]) -> int:", ["var x := await t", 'print("relay ", x)', "return x + 1"]))
        for step in range(r.randint(2, 4)):
            in_async = self.chance(0.4)
            body = [f"var me: {self.name} = self", "var q := peer"]
            if step == 0:
                body += ['peer.label = "peer"', f'objs = [box("o0"), box("o1"), box("o2")]', f'peer.objs = [box("p0"), box("p1")]', f'raw = [hooked("h0", {self.steady_mutator()}), box("h1")]']
            for _ in range(r.randint(3, 8)):
                body.append(self.statement(in_async))
            items.append(Fn(f"pub {'async ' if in_async else ''}func step_{step}() -> void:", body))
        items.append(Fn("pub func dump() -> void:", [
            'print("a=", a, " sa=", sa, " fa=", fa)',
            'print("objs=", names(objs), " raw=", raw.size())',
            'print("pk=", pk, " sp=", sp, " d=", d)',
            'print("v=", v, " s=", s, " st=", st.items, st.pos, st.tag)',
            'print("rp=", rp.label, rp.items, names(rp.objs), rp.st.items, rp.st.pos, rp.pk)',
            'if is_instance_valid(peer):\n\tprint("peer=", peer.items, names(peer.objs), peer.st.items, peer.st.pos, peer.pk, peer.v)',
            'print("sts=", Array(sts), " nest=", nest, " pv=", pv, " ps=", ps, " ba=", ba)',
            'if is_instance_valid(peer2):\n\tprint("peer2=", peer2.items)',
        ], True))
        items.append(Fn("pub func teardown() -> void:", ["if is_instance_valid(peer):\n\tpeer.free()", "if is_instance_valid(peer2):\n\tpeer2.free()", "raw = []", "objs = []"], True))
        return Program(self.name, items)


def program(seed, index):
    return Maker(seed, index).make()


# Each run of the driver prints "@@ <index>" before each program and "@@ done"
# at the end.
MARK = re.compile(r"^@@ (\d+|done)\s*$")
VARYING = [
    (re.compile(r"#-?\d+"), "#ID"),
    (re.compile(r"\b0x[0-9a-fA-F]+\b"), "0xADDR"),
    (re.compile(r"(object|Object|instance|ID) -?\d{5,}"), r"\1 ID"),
]


def normalized(line):
    for pattern, replacement in VARYING:
        line = pattern.sub(replacement, line)
    return line.rstrip()


def by_program(output):
    """What each program printed, by its index: its other lines, in order, and
    its error lines, in order, kept apart as the engine writes errors to
    another stream."""
    programs = {}
    current = None
    in_error = False
    for line in output.splitlines():
        found = MARK.match(line.strip())
        if found:
            current = None if found[1] == "done" else int(found[1])
            if current is not None:
                programs[current] = ([], [])
            continue
        if current is None:
            continue
        line = normalized(line)
        if not line.strip():
            continue
        if "ERROR" in line or "WARNING" in line:
            in_error = True
        elif not re.match(r"\s+(at: |\[\d+\] )|GDScript backtrace", line):
            in_error = False
        programs[current][1 if in_error else 0].append(line)
    return programs


# The engine's own errors, other than those of what a program asked of it, as GDScript gets them too.
INTERNAL = re.compile(r"^(?!.*SCRIPT ERROR)(?!.*bad comparison function).*\bERROR: |CrashHandlerException|Program crashed|signal \d+ received|USER ERROR|WARNING: ")


def internal_errors(lines):
    """The lines that tell of an engine's internal error, not a program error."""
    return [line for line in lines if INTERNAL.search(line)]


def failed_to_compile(outcome, i):
    """Whether the build reported an error in program i."""
    return re.search(rf"^p/p{i}\.pet:[\d:]* error: ", outcome.build, re.M) is not None


# What PETRICHOR_OFF names, each an optimization that changes nothing a
# program does (src/adapter/register_types.cpp).
OPTIMIZATIONS = ["places", "folding", "engine_calls", "engine_properties", "builtin_calls", "scalar_arrays", "packed_elements", "loop_sources", "lazy_tasks"]
# Seconds a run may go without starting the next program.
STALLED = 20

PROJECT_GODOT = """config_version=5

[application]

config/name="Differential"
run/main_scene="res://driver.tscn"
config/features=PackedStringArray("4.7")
"""

DRIVER_SCENE = """[gd_scene format=3]

[ext_resource type="Script" path="res://driver.gd" id="1"]

[node name="Driver" type="Node"]
script = ExtResource("1")
"""

# Runs the programs from --start=<index> on, each step a call from the engine,
# so that a program error ends that step alone (spec §8.1).
DRIVER = """extends Node


func _ready() -> void:
	var i := 0
	for arg in OS.get_cmdline_user_args():
		if arg.begins_with("--start="):
			i = int(arg.substr(8))
	while FileAccess.file_exists("res://p/p%d.pet" % i):
		print("@@ %d" % i)
		var script: Script = load("res://p/p%d.pet" % i)
		var o: Node = script.new() if script != null and script.can_instantiate() else null
		if o != null:
			add_child(o)
			var step := 0
			while is_instance_valid(o) and o.has_method("step_%d" % step):
				o.call("step_%d" % step)
				if is_instance_valid(o):
					o.call("dump")
				step += 1
			if is_instance_valid(o):
				o.call("teardown")
				o.free()
		i += 1
	print("@@ done")
	get_tree().quit()
"""


class Outcome:
    """A run of programs with some optimizations off: what each printed, and
    the programs that the engine crashed or stalled in, each with which."""

    def __init__(self, build, output, stopped):
        self.build = build
        self.programs = by_program(output)
        self.stopped = stopped
        # What the library printed at exit under PETRICHOR_RELOAD_EVERY.
        self.reloads = sum(int(n) for n in re.findall(r"^PETRICHOR_RELOAD_EVERY: (\d+) reloads", output, re.M))


def run_programs(t, godot, work, name, texts, off, reload=0, until=math.inf):
    """Builds and runs the programs in a project of their own, with the
    optimizations `off` turned off, and with `reload` every n-th function
    entered first reloading its file (PETRICHOR_RELOAD_EVERY): in a new copy
    each time, compiled from the start, so that no bytecode of another set is
    read. After a crash or a stall past `until`, the rest are left unrun."""
    project = Path(tempfile.mkdtemp(prefix=f"{name}-", dir=work))
    shutil.copytree(t.PROJECT / "bin", project / "bin", copy_function=t.link_or_copy)
    shutil.copy(t.PROJECT / "petrichor.gdextension", project)
    for path, text in [("project.godot", PROJECT_GODOT), ("driver.tscn", DRIVER_SCENE), ("driver.gd", DRIVER)]:
        (project / path).write_text(text, encoding="utf-8", newline="\n")
    # An editor opened on a project for the first time loads the extension
    # only in its first scan, and then runs no command of this language; the
    # import lists it in .godot/, before the programs are there to scan.
    t.import_project(godot, project)
    (project / "p").mkdir()
    for i, text in enumerate(texts):
        (project / f"p/p{i}.pet").write_text(text, encoding="utf-8", newline="\n")
    env = dict(os.environ, PETRICHOR_OFF=",".join(off), PETRICHOR_RELOAD_EVERY=str(reload))
    building = t.Running(godot, "-e", "--path", str(project), "--", "--petrichor-build", env=env)
    building.deadline += 0.1 * len(texts)  # Some 30 ms a program here.
    _, build = building.finish()
    output = ""
    stopped = {}
    start = 0
    while start < len(texts) and time.monotonic() < until:
        running = t.Running(godot, "--path", str(project), "--", f"--start={start}", env=env)
        running.deadline = time.monotonic() + 24 * 3600
        scanned = 0
        moved = time.monotonic()
        while True:
            with running.changed:
                running.changed.wait(timeout=1)
                ended = running.ended
                started = running.output.find(b"\n@@ ", scanned) >= 0
                scanned = max(scanned, len(running.output) - 3)
            if ended:
                why = "the engine crashed in it"
                break
            if started:
                moved = time.monotonic()
            elif time.monotonic() - moved > STALLED:
                why = "the engine stalled in it"
                running.kill()
                break
        _, text = running.finish()
        output += text
        if "@@ done" in text:
            break
        started = re.findall(r"^@@ (\d+)", text, re.M)
        last = int(started[-1]) if started else start
        stopped[last] = (why, text[-3000:])
        start = last + 1
    # The engine, which a console executable starts, may still be ending.
    for _ in range(20):
        shutil.rmtree(project, ignore_errors=True)
        if not project.exists():
            break
        time.sleep(0.5)
    return Outcome(build, output, stopped)


def verdicts(base, outcome, compared, count):
    """The programs whose run went wrong, each with why: a crash or a stall
    (C), an internal error of the engine (C), or, when `compared`, output
    other than with every optimization on and no reloads (D)."""
    found = {}
    for i in range(count):
        if i in outcome.stopped:
            found[i] = ("C", *outcome.stopped[i])
            continue
        lines, errors = outcome.programs.get(i, ([], []))
        internal = internal_errors(lines + errors)
        if internal:
            found[i] = ("C", "the engine reported an internal error", "\n".join(internal[:10]))
        elif compared and base is not None and i not in base.stopped and base.programs.get(i) != outcome.programs.get(i):
            found[i] = ("D", "it printed otherwise than with every optimization on and no reloads", difference(base.programs.get(i, ([], [])), outcome.programs.get(i, ([], []))))
    return found


def difference(expected, got):
    import difflib
    out = []
    for part, (a, b) in zip(("output", "errors"), zip(expected, got)):
        if a != b:
            out.append(f"{part}:")
            out.extend(list(difflib.unified_diff(a, b, "on", "off", lineterm="", n=2))[2:40])
    return "\n".join(out)


def minimized(t, godot, work, program, off, reload, verdict, deadline):
    """The program with statements and declarations removed while it still
    compiles and its run still goes wrong in the same way (`verdict`), until
    nothing more can go."""
    compared = bool(off or reload)

    def failing(candidates):
        texts = [each.render(f"{program.name}V{i}") for i, each in enumerate(candidates)]
        with ThreadPoolExecutor(2) as pool:
            base = pool.submit(run_programs, t, godot, work, "min-on", texts, [], 0, deadline) if compared else None
            outcome = pool.submit(run_programs, t, godot, work, "min-off", texts, off, reload, deadline).result()
            base = base.result() if base else None
        found = verdicts(base, outcome, compared, len(texts))
        ran = [i in outcome.programs and (base is None or i in base.programs) for i in range(len(texts))]
        return [ran[i] and i in found and found[i][:2] == verdict and not failed_to_compile(outcome, i) for i in range(len(texts))]

    while time.monotonic() < deadline:
        paths = program.removable()
        results = failing([program.without([path]) for path in paths])
        good = [path for path, ok in zip(paths, results) if ok]
        if not good:
            break
        # Of those that go alone, as many together as still fail: halves,
        # quarters and so on, tried at once.
        outermost = [path for path in good if not any(other != path and path[:len(other)] == other for other in good)]
        chunks = []
        size = len(outermost)
        while size > 1:
            chunks += [outermost[i:i + size] for i in range(0, len(outermost), size)]
            size //= 2
        results = failing([program.without(chunk) for chunk in chunks]) if chunks else []
        best = max((chunk for chunk, ok in zip(chunks, results) if ok), key=len, default=[good[0]])
        program = program.without(best)
    return program


def run_group(t, godot, options, reload_every=()):
    """python tests/engine/run.py <godot> differential [--seed=<n>]
    [--count=<n>] [--off=<names>] [--minimize=<minutes>] [--jobs=<n>]
    [--reload-every=<n>[,<n>...]]

    Programs made from the seed run with every optimization on, and again
    with each of `off` turned off (all by default, and then all at once),
    and with each n of --reload-every every n-th function entered first
    reloading its file (PETRICHOR_RELOAD_EVERY). A crash, a stall or an
    internal error of the engine fails (C), and so does output other than
    with every optimization on and no reloads (D). Each failure is shown
    with its program cut down for at most --minimize minutes."""
    seed = int(options.get("seed", 1))
    count = int(options.get("count", 100))
    names = [name for name in options.get("off", ",".join(OPTIMIZATIONS)).split(",") if name]
    unknown = set(names) - set(OPTIMIZATIONS)
    if unknown:
        raise SystemExit(f"unknown optimization(s): {', '.join(sorted(unknown))}; they are {', '.join(OPTIMIZATIONS)}")
    budget = float(options.get("minimize", 10)) * 60
    jobs = int(options.get("jobs", 3))
    started = time.monotonic()
    programs = [program(seed, i) for i in range(count)]
    texts = [each.render() for each in programs]
    # Each run: what it is called, the optimizations it turns off, and every
    # how many functions entered it reloads.
    runs = [(f"{','.join(off) or 'none'} off", off, 0) for off in [[]] + [[name] for name in names] + ([names] if len(names) > 1 else [])]
    runs += [(f"a reload every {n} calls", [], n) for n in reload_every]
    with tempfile.TemporaryDirectory(prefix="petrichor-differential-", ignore_cleanup_errors=True) as folder:
        work = Path(folder)
        with ThreadPoolExecutor(jobs) as pool:
            outcomes = list(pool.map(lambda each: run_programs(t, godot, work, each[1][0] if len(each[1]) == 1 else ("all" if each[1] else f"reload{each[2]}" if each[2] else "on"), texts, each[1], each[2]), runs))
        base = outcomes[0]
        broken = [i for i in range(count) if failed_to_compile(base, i)]
        t.expect(f"differential: the {count} programs of seed {seed} compile", " 0 with errors" in base.build and not broken, base.build[-4000:] + "\n".join(f"program {i}" for i in broken))
        failures = []
        for (label, off, reload), outcome in zip(runs, outcomes):
            built = "petrichor build: " in outcome.build
            t.expect(f"differential: the build with {label} ends", built, outcome.build[-2000:])
            if reload:
                t.expect(f"differential: the run with {label} reloads", outcome.reloads > 0)
            for i, (kind, why, detail) in verdicts(base, outcome, bool(off or reload), count).items() if built and "petrichor build: " in base.build else []:
                failures.append((label, off, reload, i, kind, why, detail))
        t.say(f"differential: seed {seed}, {count} programs, {len(runs)} runs of them in {time.monotonic() - started:.0f} s")
        firsts = {}
        for label, off, reload, i, kind, why, detail in failures:
            t.expect(f"differential: {kind} with {label}, seed {seed} program {i}: {why}", False, detail)
            firsts.setdefault((kind, why, label), (off, reload, i))
        # The first of each verdict and set cut down, while time is left.
        deadline = time.monotonic() + budget
        for (kind, why, label), (off, reload, i) in firsts.items():
            if time.monotonic() < deadline:
                small = minimized(t, godot, work, programs[i], off, reload, (kind, why), deadline)
                t.say(f"differential: seed {seed} program {i}, {kind} with {label}, cut down:\n{small.render()}")
