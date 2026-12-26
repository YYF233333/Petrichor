"""Compares the executor with Lean's semantics on random Core-E programs whose
values have parts: structs, tuples, enums and T?, inside one another, in loops
and calls.

    python tests/exec/random_runs.py [--seed N] [--count N]

Needs what `scons` built. One program comes of each seed, from N on, after
those of tests/exec/random-seeds.txt. Lean lowers and admits it. The executor
runs its functions (tests/exec/test_random.cpp) with random arguments, answers
each request at random and writes down the script and what came out. Lean runs
the same script (corek-trace) and must get the same requests, values, releases
and exit in the same order. A seed whose runs differ goes to random-seeds.txt.
Exits with 1 if any differs. Everything is in build/exec-random.
"""

import argparse
import collections
import concurrent.futures
import os
import random
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
WORK = os.path.join(ROOT, "build", "exec-random")
SEEDS = os.path.join(ROOT, "tests", "exec", "random-seeds.txt")
EXE = ".exe" if os.name == "nt" else ""
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin")
TESTS = os.path.join(ROOT, "tests", "compiler", "bin", "compiler_tests" + EXE)
LIMIT = 300

INT, BOOL, FLOAT, ITEM = ("int",), ("bool",), ("float",), ("Item",)


class Var:
    def __init__(self, name, type, mode, region):
        self.name, self.type, self.region = name, type, region
        self.mode = mode  # own: held here; loan: a borrow; plain: carries no holding.
        self.moved = False


class Program:
    """A type is a tuple: the leaf ("int",), ("enum" | "struct" | "sum", name),
    ("opt", T), ("tuple", T...) or ("Pair", A, B)."""

    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.decls = {}  # Of a struct its fields, of a sum its tags, of an enum its numbers.
        self.ids = {}  # The types that requests are made for.
        self.requests = collections.OrderedDict()
        self.functions = []
        self.names = self.locs = 0
        self.vars, self.region = [], 0
        self.regions = 0
        self.leaving = False  # The path ends in a return, so it may move what is held outside.
        self.took = False  # The path moved a variable.
        self.make_types()
        for _ in range(self.rng.randint(2, 4)):
            self.function()

    # Types ----------------------------------------------------------------

    def make_types(self):
        rng = self.rng
        self.decls["Side"] = ("enum", [("A", 0), ("B", 1), ("C", 2)][: rng.randint(1, 3)])
        self.decls["Far"] = ("enum", rng.sample([("P", -5), ("Q", 0), ("R", 3), ("S", 900), ("T", 2**62)], rng.randint(2, 5)))
        self.pool = [INT, BOOL, FLOAT, ITEM, ("enum", "Side"), ("enum", "Far")]
        for i in range(rng.randint(2, 5)):
            if rng.random() < 0.5:
                fields = [(f"f{k}", self.some_type()) for k in range(rng.randint(1, 4))]
                self.decls[f"S{i}"] = ("struct", fields)
                self.pool.append(("struct", f"S{i}"))
            else:
                # No digits: Lean names the block of an arm by its tag and a number.
                tags = [("Tag" + "abcde"[k], [self.some_type() for _ in range(rng.choice((0, 1, 1, 2, 3)))]) for k in range(rng.randint(1, 5))]
                self.decls[f"E{i}"] = ("sum", tags)
                self.pool.append(("sum", f"E{i}"))
        self.pool += [self.some_type() for _ in range(4)]

    def some_type(self):
        t, k = self.rng.choice(self.pool), self.rng.random()
        if k < 0.3:
            return ("opt", t)
        if k < 0.4:
            return ("tuple", t, self.rng.choice(self.pool))
        if k < 0.5:
            return ("Pair", t, self.rng.choice(self.pool))
        return t

    def text(self, t):
        if t[0] in ("enum", "struct", "sum"):
            return t[1]
        if t[0] == "opt":
            return self.text(t[1]) + "?"
        if t[0] == "tuple":
            return "(" + ", ".join(map(self.text, t[1:])) + ")"
        if t[0] == "Pair":
            return f"Pair[{self.text(t[1])}, {self.text(t[2])}]"
        return t[0]

    def fields(self, t):
        if t[0] == "struct":
            return self.decls[t[1]][1]
        if t[0] == "tuple":
            return [(f"_{i}", u) for i, u in enumerate(t[1:])]
        if t[0] == "Pair":
            return [("a", t[1]), ("b", t[2])]
        return None

    def arms(self, t):
        fields = self.fields(t)
        if fields is not None:
            return [("fields", [u for _, u in fields])]
        if t == BOOL:
            return [("false", []), ("true", [])]
        if t[0] == "opt":
            return [("None", []), ("Some", [t[1]])]
        if t[0] == "sum":
            return self.decls[t[1]][1]
        if t[0] == "enum":
            return [(tag, []) for tag, _ in self.decls[t[1]][1]]
        return None

    def holds(self, t):
        return t == ITEM or t[0] != "enum" and any(self.holds(u) for _, us in self.arms(t) or [] for u in us)

    # Requests ---------------------------------------------------------------

    def request(self, what, t):
        """show(T) lends the value, take(T) takes it, get(int) gives one, and
        pass(T) takes one and gives one."""
        n = self.ids.setdefault(t, len(self.ids))
        name, text = f"{what}{n}", self.text(t)
        if name not in self.requests:
            yields = " yields" if self.rng.random() < 0.5 else ""
            if what == "pass":
                self.requests[name] = f"request {name}({text}) take [0]{yields} {{ got({text}) }}"
            elif what == "get":
                self.requests[name] = f"request {name}(int){yields} {{ got({text})" + (" failed(Fault) fault" if self.rng.random() < 0.3 else "") + " }"
            elif what == "show":
                self.requests[name] = f"request {name}({text})" + (" borrow [0]" if self.holds(t) else "") + yields + " { seen(int) }"
            else:
                self.requests[name] = f"request {name}({text})" + (" take [0]" if self.holds(t) else "") + yields + " { done() }"
        return name

    def releases(self):
        """A release for each type that holds, and so may be dropped."""
        seen, front = [], list(self.pool) + list(self.ids)
        while front:
            t = front.pop()
            if t not in seen:
                seen.append(t)
                front += [u for _, us in self.arms(t) or [] for u in us]
        return [f"request drop{i}({self.text(t)}) take [0] releases {{ reply() }}" for i, t in enumerate(seen) if self.holds(t)]

    # Expressions ------------------------------------------------------------

    def loc(self):
        self.locs += 1
        return f"@{self.fname}#func_{self.locs}"

    def op(self, what, *args):
        return f"op[{what}]({', '.join(args)}) {self.loc()}"

    def fresh(self, prefix="v"):
        self.names += 1
        return f"{prefix}{self.names}"

    def bind(self, t, mode=None):
        v = Var(self.fresh(), t, mode or ("own" if self.holds(t) else "plain"), self.region)
        self.vars.append(v)
        return v

    def alive(self, test=lambda v: True):
        return [v for v in self.vars if not v.moved and test(v)]

    def movable(self, v):
        return v.mode == "own" and (v.region == self.region or self.leaving and v.region is not None)

    def closed(self, body):
        """`body` in a region of its own: it runs any number of times, so it
        moves nothing from outside, and it uses up what `bound` binds in it."""
        outer, mark, leaving, took = self.region, len(self.vars), self.leaving, self.took
        self.regions += 1
        self.region, self.leaving, self.took = self.regions, False, False
        text = body()
        left = [v for v in self.vars[mark:] if v.mode == "own" and v.region == self.region and not v.moved]
        moved = self.took
        self.region, self.leaving, self.took = outer, leaving, took
        del self.vars[mark:]
        return text, left, moved

    def finish(self, t, text, left, moved):
        """The end of a path that meets others. All must hold the same in the
        same order: what is left is taken, and a result made of variables,
        which has their place, goes for a new one."""
        if moved and self.holds(t):
            text = self.op("ask " + self.request("pass", t), text)
        if not left:
            return text
        self.rng.shuffle(left)
        r = self.fresh()
        takes = [self.op("ask " + self.request("take", v.type), v.name) for v in left]
        return f"let ({r}) = {text} in " + "".join(f"seq({x}, " for x in takes) + r + ")" * len(takes)

    def expr(self, t, size):
        """An expression whose value of type `t` nobody else holds."""
        rng = self.rng
        ways = [self.build] * 2
        same = self.alive(lambda v: v.type == t and (v.mode == "plain" or self.movable(v)))
        if same:
            ways += [lambda t, size: self.use(rng.choice(same))] * 4
        if size > 0:
            ways += [self.ask, self.let, self.let, self.case, self.case, self.loop]
            if self.copies(t):
                ways += [self.part] * 5
            if any(r == t for _, _, r in self.functions):
                ways += [self.call] * 2
            if t == INT:
                ways += [self.show] * 3
        return rng.choice(ways)(t, size - 1)

    def use(self, v):
        v.moved = v.mode == "own"
        self.took = self.took or v.moved
        return v.name

    def build(self, t, size):
        rng = self.rng
        if t == INT:
            if size > 0 and rng.random() < 0.5:
                return self.op(rng.choice(("addInt", "subInt", "mulInt")), self.expr(INT, size - 1), self.expr(INT, size - 1))
            return str(rng.choice((0, 1, 2, 3, -1, 7, 2**63 - 1)))
        if t == BOOL:
            if size > 0 and rng.random() < 0.6:
                return self.op(rng.choice(("ltInt", "eqInt")), self.expr(INT, size - 1), self.expr(INT, size - 1))
            return rng.choice(("true", "false"))
        if t == FLOAT:
            # 0, -0, 1.5, the infinities and two NaNs. Core-E writes a float by its bits.
            return rng.choice(("0x0000000000000000", "0x8000000000000000", "0x3ff8000000000000", "0x7ff0000000000000", "0xfff0000000000000", "0x7ff8000000000000", "0xfff8000000000123"))
        if t == ITEM:
            return self.ask(t, size)
        tag, parts = rng.choice(self.arms(t))
        args = [self.expr(u, size - 1) for u in parts]
        return self.op("make " + self.text(t) + ("" if tag == "fields" else " " + tag), *args)

    def ask(self, t, size):
        return self.op("ask " + self.request("get", t), self.expr(INT, 0))

    def lent(self, v):
        """An operand that lends `v`, or a field of it, and what it shows."""
        t, text = v.type, v.name
        while self.fields(t) and self.rng.random() < 0.5:
            name, u = self.rng.choice(self.fields(t))
            text, t = self.op(f"field {self.text(t)} {name}", text), u
        return text, t

    def show(self, t, size):
        lenders = self.alive()
        if not lenders:
            return self.build(t, size)
        text, u = self.lent(self.rng.choice(lenders))
        return self.op("ask " + self.request("show", u), text)

    def copies(self, t):
        """The fields of type `t` that whatever is alive has, if it carries no holding."""
        return [(v, name) for v in self.alive() for name, u in self.fields(v.type) or [] if u == t and not self.holds(t)]

    def part(self, t, size):
        v, name = self.rng.choice(self.copies(t))
        return self.op(f"field {self.text(v.type)} {name}", v.name)

    def let(self, t, size):
        lenders = self.alive(lambda v: self.fields(v.type) or v.mode == "own")
        if lenders and self.rng.random() < 0.3:
            # A name for a borrow, whose lender stays while it lives.
            v = self.rng.choice(lenders)
            text, u = self.lent(v)
            if self.holds(u):
                if text == v.name:
                    text = self.op("borrow", v.name) if v.mode == "own" else v.name
                if text != v.name:
                    def body():
                        b = self.bind(u, "loan")
                        return f"let ({b.name}) = {text} in " + self.expr(t, size)

                    return self.closed(body)[0]
        u = self.rng.choice(self.pool + [x for x in self.pool if self.fields(x)] * 2)
        value = self.expr(u, size)
        mark = len(self.vars)
        v = self.bind(u)
        if v.mode == "own" and self.rng.random() < 0.3:
            # A new value for the variable, which may read the old one; that goes at once.
            v.region = None
            new = self.expr(u, size - 1)
            v.moved = True
            again = self.bind(u)
            rest = f"let ({again.name}) = replace({v.name}, {new}) in " + self.expr(t, size)
        else:
            rest = self.expr(t, size)
        del self.vars[mark:]
        return f"scope {self.fresh('s')} {{ let ({v.name}) = {value} in {rest} }}"

    def case(self, t, size):
        """Opens a value that is held, lent or made for it."""
        rng = self.rng
        found = self.alive(lambda v: self.arms(v.type))
        mode = None
        if found and rng.random() < 0.7:
            v = rng.choice(found)
            u = v.type
            if v.mode == "own" and (not self.movable(v) or rng.random() < 0.4):
                scrutinee, mode = self.op("borrow", v.name), "loan"
            else:
                scrutinee, mode = self.use(v), "loan" if v.mode == "loan" else None
        else:
            u = rng.choice([x for x in self.pool if self.arms(x)])
            scrutinee = self.expr(u, size - 1)
            if scrutinee in ("true", "false"):
                scrutinee = self.op("eqInt", self.expr(INT, 0), "0")
        arms = rng.sample(self.arms(u), len(self.arms(u)))
        texts = [self.arm(t, size, tag, parts, mode, k > 0 and rng.random() < 0.25) for k, (tag, parts) in enumerate(arms)]
        return f"case {scrutinee} {{ {' '.join(texts)} }}"

    def arm(self, t, size, tag, parts, mode, leaves):
        names, moved = [], [v.moved for v in self.vars]

        def inside():
            self.leaving = leaves
            for u in parts:
                names.append(self.bind(u, mode if self.holds(u) else None).name)
            return self.expr(self.result if leaves else t, size - 1)

        text, left, took = self.closed(inside)
        if leaves:
            for v, was in zip(self.vars, moved):
                v.moved = was
        return f"{tag}({', '.join(names)}) -> " + (f"return({text})" if leaves else self.finish(t, text, left, took))

    def loop(self, t, size):
        """A few rounds that carry a value on, which each round uses up."""
        rng = self.rng
        states = [rng.choice(self.pool + [x for x in self.pool if self.fields(x)])]
        for _ in range(rng.randint(0, 3)):
            # Often of a type that the others have too, so that rounds can hand values around.
            near = states + [u for x in states for _, u in self.fields(x) or []]
            states.append(rng.choice(near if rng.random() < 0.7 else self.pool))
        first = [self.closed(lambda: self.expr(u, size - 1))[0] for u in states]
        name, i = self.fresh("loop"), self.fresh("i")
        params = []

        def enter(body):
            def inside():
                counter = Var(i, INT, "plain", self.region)
                self.vars.append(counter)
                for k, u in enumerate(states):
                    v = Var(params[k], u, "own" if self.holds(u) else "plain", self.region)
                    self.vars.append(v)
                return body()

            return self.closed(inside)

        params = [self.fresh("p") for _ in states]
        def leave():
            """Shows what the rounds made."""
            shown = "".join(f"let ({self.fresh()}) = {self.op('ask ' + self.request('show', u), q)} in " for q, u in zip(params, states))
            return shown + self.expr(t, size - 1)

        done = self.finish(t, *enter(leave))

        def round():
            values = []
            for u in states:
                self.took = False
                mine = [v for v in self.vars if v.region == self.region and v.mode == "plain"]
                around = [v.name for v in mine if v.type == u]
                around += [self.op(f"field {self.text(v.type)} {f}", v.name) for v in mine for f, x in self.fields(v.type) or [] if x == u]
                value = rng.choice(around) if around and rng.random() < 0.6 else self.expr(u, size - 1)
                if self.took and self.holds(u) and sum(map(self.holds, states)) > 1:
                    value = self.op("ask " + self.request("pass", u), value)  # Keeps their order.
                values.append(value)
            names = [self.fresh() for _ in states]
            mine = [v for v in self.vars if v.mode == "own" and v.region == self.region and not v.moved]
            for v in mine:
                v.moved = True
            again = f"jump {name}({self.op('addInt', i, '1')}, {', '.join(names)})"
            for v in mine:
                again = f"seq({self.op('ask ' + self.request('take', v.type), v.name)}, {again})"
            for n, x in zip(reversed(names), reversed(values)):
                again = f"let ({n}) = {x} in {again}"
            return again

        body = enter(round)[0]
        head = ", ".join([f"{i}: int"] + [f"{p}: {self.text(u)}" for p, u in zip(params, states)])
        return (
            f"join {{ {name}({head}) = case {self.op('ltInt', i, str(rng.randint(0, 4)))} {{ false() -> {done} true() -> {body} }} }}"
            f" in jump {name}({', '.join(['0'] + first)})"
        )

    def call(self, t, size):
        name, params, _ = self.rng.choice([f for f in self.functions if f[2] == t])
        return self.op("direct " + name, *[self.expr(u, size - 1) for u in params])

    def function(self):
        self.fname, self.locs = f"f{len(self.functions)}", 0
        params = [self.rng.choice(self.pool + [x for x in self.pool if self.fields(x)]) for _ in range(self.rng.randint(1, 3))]
        self.result = result = self.rng.choice(self.pool)
        self.vars, self.region = [], 0
        names = [self.bind(t).name for t in params]
        body = self.expr(result, self.rng.randint(4, 7))
        head = ", ".join(f"{n}: {self.text(t)}" for n, t in zip(names, params))
        self.functions.append((self.fname, params, result))
        self.requests["contract " + self.fname] = f"contract {self.fname}({', '.join(map(self.text, params))}) -> ({self.text(result)}) {{ ok fault }}"
        self.requests["body " + self.fname] = f"{self.fname}({head}) -> ({self.text(result)}) {{\n    return({body})\n}}\n"

    def source(self):
        lines = ["type Option[T] = { None(), Some(T) }", "type Item = class", "type Pair[A, B] = (a: A, b: B)"]
        for name, (kind, of) in self.decls.items():
            if kind == "enum":
                lines.append(f"type {name} = enum {{ " + ", ".join(f"{tag} = {n}" for tag, n in of) + " }")
            elif kind == "struct":
                lines.append(f"type {name} = (" + ", ".join(f"{f}: {self.text(t)}" for f, t in of) + ")")
            else:
                lines.append(f"type {name} = {{ " + ", ".join(f"{tag}({', '.join(map(self.text, us))})" for tag, us in of) + " }")
        lines += self.releases()
        lines += [x for k, x in self.requests.items() if " " not in k]
        lines += [x for k, x in self.requests.items() if k.startswith("contract")]
        return "\n".join(lines) + "\n\n" + "\n".join(x for k, x in self.requests.items() if k.startswith("body"))


def read_seeds():
    with open(SEEDS, encoding="utf-8") as file:
        return [int(x) for line in file for x in line.split("#")[0].split()]


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("--seed", type=int, default=1)
    options.add_argument("--count", type=int, default=200)
    args = options.parse_args()
    kept = read_seeds()
    seeds = kept + [s for s in range(args.seed, args.seed + args.count) if s not in kept]
    shutil.rmtree(WORK, ignore_errors=True)
    os.makedirs(WORK)

    def prepare(seed):
        path = os.path.join(WORK, f"{seed}.e")
        with open(path, "w", encoding="utf-8", newline="\n") as out:
            out.write(Program(seed).source())
        run = subprocess.run([os.path.join(LEAN, "coree-test" + EXE), "lower", path], capture_output=True, encoding="utf-8")
        text = run.stdout.replace("\r\n", "\n")
        if run.returncode != 0 or not text.endswith("\n-- admitted\n"):
            return seed, (text.strip().split("\n")[-1] + " " + run.stderr.strip())[-300:]
        with open(os.path.join(WORK, f"{seed}.k"), "w", encoding="utf-8", newline="\n") as out:
            out.write(text[: -len("\n-- admitted\n")])
        made = subprocess.run([os.path.join(LEAN, "admit" + EXE), f"{path}={os.path.join(WORK, f'{seed}.petk')}"], capture_output=True, encoding="utf-8")
        return seed, made.stderr.strip() if made.returncode != 0 else None

    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        refused = [(s, why) for s, why in pool.map(prepare, seeds) if why]
    for seed, why in refused[:10]:
        print(f"seed {seed}: Lean refuses the program: {why}")
    try:
        ran = subprocess.run([TESTS, "-tc=Random programs*"], env=dict(os.environ, PETRICHOR_EXEC_RANDOM=WORK), capture_output=True, encoding="utf-8", timeout=LIMIT)
    except subprocess.TimeoutExpired:
        # Every loop of the programs ends, so one that does not is a difference.
        begun = max((f for f in os.listdir(WORK) if f.endswith(".runs")), key=lambda f: os.path.getmtime(os.path.join(WORK, f)), default="none")
        print(f"The executor did not end in {LIMIT} s; the last program it began is {begun}")
        return 1
    runs = sorted(f for f in os.listdir(WORK) if f.endswith(".runs"))
    if ran.returncode != 0 or not runs:
        print(ran.stdout + ran.stderr)
        return 1

    def trace(name):
        run = subprocess.run([os.path.join(LEAN, "corek-trace" + EXE), os.path.join(WORK, name), WORK], capture_output=True, encoding="utf-8")
        found = re.search(r"^(\d+)/(\d+) passed$", run.stdout, re.M)
        return name, found and (int(found.group(1)), int(found.group(2))), run.stdout + run.stderr

    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        traced = list(pool.map(trace, runs))
    failed = sorted(int(name.split(".")[0]) for name, found, _ in traced if not found or found[0] < found[1])
    passed, total = (sum(found[i] for _, found, _ in traced if found) for i in (0, 1))
    with open(os.path.join(WORK, "traced.txt"), "w", encoding="utf-8") as out:
        out.writelines(f"{name}\n{text}\n" for name, _, text in traced)
    # What the comparison covered, as a run that does nothing passes too.
    lowered = "".join(open(os.path.join(WORK, f), encoding="utf-8").read() for f in os.listdir(WORK) if f.endswith(".k"))
    forms = {name: len(re.findall(pattern, lowered)) for name, pattern in (("make", r"pure make"), ("field", r"pure field"), ("borrow", r"pure borrow"), ("case", r"\n    case "), ("loop", r"\nloop\w*[(]"))}
    expects = [line for name in runs for line in open(os.path.join(WORK, name), encoding="utf-8") if line.startswith("expect")]
    print(f"{len(seeds) - len(refused)} programs of {len(seeds)} seeds with {forms}")
    print(f"{passed}/{total} runs as Lean's; {sum(line.count('; ') + 1 for line in expects)} requests, {sum(len(re.findall(r'drop[0-9]+[(]', line)) for line in expects)} releases, {sum('=> running' in line for line in expects)} runs cut short")
    for seed in failed:
        print(f"seed {seed} differs: build/exec-random/{seed}.e, .runs and traced.txt")
    new = [s for s in failed if s not in kept]
    if new:
        with open(SEEDS, "a", encoding="utf-8", newline="\n") as out:
            out.writelines(f"{s}\n" for s in new)
    # A program that breaks a rule of Core-E says nothing about the executor.
    return 1 if failed or len(refused) > len(seeds) // 20 else 0


if __name__ == "__main__":
    sys.exit(main())
