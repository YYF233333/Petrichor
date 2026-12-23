"""Random programs of the slice, for the comparison of the two runs.

    python lean/Meaning/random_pet.py FIRST COUNT DIRECTORY

Writes DIRECTORY/r<seed>/r<seed>.pet with lib/item.pet beside it, each a project of its own. A
program has a case (`#> call t0()` and so on) without results: nobody has worked them out, they
are for `Meaning.Compare` alone. The same seed gives the same program.

What the programs aim at is the order of things in one statement. So nearly every expression can
announce itself (`say`), and an index, a key or an argument can be a call that changes the place
the statement is about: `swap_held()` gives `held` another value and then an index into `rows`.
Every program is meant to be legal. One that the checker refuses is a finding or a mistake here.
"""
import pathlib
import random
import sys

# Without the `_notification` of tests/cases/lib/item.pet, which is outside of the slice: with it no
# program would be accepted. Both runs log by themselves when the last hold on an object is gone.
ITEM = """class_name Item

pub var name: String

pub func _init(n: String) -> void:
	name = n
"""

# What a type is called here, and as it is written.
T = {
    "int": "int", "float": "float", "bool": "bool", "str": "String", "item": "Item", "ints": "Array[int]",
    "items": "Array[Item]", "rows": "Array[Array[int]]", "names": "Dictionary[String, int]", "byid": "Dictionary[int, Item]",
    "pair": "Pair", "pairs": "Array[Pair]", "box": "Box", "opt": "int?", "bytes": "PackedInt32Array", "any": "Variant",
}

# The variables of the file's class (also static) and of `Box`, which every function sees.
MEMBERS = {"held": "item", "nums": "ints", "stock": "items", "rows": "rows", "ages": "names", "byid": "byid", "pair": "pair",
           "pairs": "pairs", "box": "box", "count": "int", "ratio": "float", "bytes": "bytes", "maybe": "opt", "any": "any"}
STATICS = {"s_held": "item", "s_nums": "ints", "s_count": "int", "s_rows": "rows"}
OF_BOX = {"item": "item", "size": "int", "list": "ints", "own": "pair", "next": "ints"}
OF_PAIR = {"first": "item", "second": "item", "n": "int", "xs": "ints"}

FIRST = {
    "held": 'Item.new("held")', "nums": "[3, 1, 2]", "stock": '[Item.new("i0"), Item.new("i1")]', "rows": "[[1, 2], [3], []]",
    "ages": '{"a": 1, "b": 2}', "byid": '{0: Item.new("d0"), 1: Item.new("d1")}', "count": "4", "ratio": "0.5",
    "pair": 'Pair(first = Item.new("p1"), second = Item.new("p2"))', "pairs": '[Pair(first = Item.new("q1"), second = Item.new("q2"))]',
    "box": 'Box.new("b", 1)', "bytes": "PackedInt32Array([5, 6, 7])", "maybe": "7", "any": "1",
    "s_held": 'Item.new("static")', "s_nums": "[10, 20]", "s_count": "0", "s_rows": "[[7], [8, 9]]",
}

# Calls that change a place and give an index. `{n}` is a number of its own, for the names of items.
CHANGES = {
    "held": ["held = Item.new(\"h{n}\")"],
    "nums": ["nums = [6, 7, 8]", "nums.append(9)", "nums.clear()", "nums.pop_front()", "nums[0] = 40", "nums.resize(1)", "nums.reverse()"],
    "stock": ["stock = [Item.new(\"s{n}\")]", "stock.clear()", "stock.append(Item.new(\"s{n}\"))", "stock[0] = Item.new(\"s{n}\")",
              "stock.pop_back()", "stock.resize(0)"],
    "rows": ["rows = [[5, 5], [6]]", "rows[0] = [8, 8]", "rows[0].append(4)", "rows.pop_front()", "rows.reverse()"],
    "ages": ["ages = {{\"a\": 70}}", "ages.erase(\"a\")", "ages[\"c\"] = 3", "ages.clear()", "ages[\"a\"] = 50"],
    "byid": ["byid[0] = Item.new(\"y{n}\")", "byid.erase(0)", "byid.clear()"],
    "pair": ["pair = Pair(first = Item.new(\"u{n}\"), second = Item.new(\"v{n}\"))", "pair.first = Item.new(\"w{n}\")", "pair.n = 9", "pair.xs.append(1)"],
    "pairs": ["pairs[0].first = Item.new(\"z{n}\")", "pairs.append(Pair(first = Item.new(\"j{n}\"), second = Item.new(\"k{n}\")))", "pairs.clear()"],
    "box": ["box = Box.new(\"o{n}\", 2)", "box.item = Item.new(\"m{n}\")", "box.size = 8", "box.list = [1]", "box.own.first = Item.new(\"l{n}\")"],
    "count": ["count = 1", "count += 1"],
    "bytes": ["bytes = PackedInt32Array([1])", "bytes.append(3)", "bytes[0] = 2"],
    "maybe": ["maybe = None", "maybe = 3"],
    "s_held": ["s_held = Item.new(\"t{n}\")"], "s_nums": ["s_nums = [30, 31]", "s_nums.append(5)", "s_nums.pop_back()"],
    "s_count": ["s_count += 1"], "s_rows": ["s_rows[0] = [70, 71]", "s_rows.reverse()"],
}


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0          # names of items, locals and labels
        self.changes = {}   # name of a changing function -> its body
        self.locals = {}
        self.root = None    # the member that the statement is about

    def fresh(self):
        self.n += 1
        return self.n

    def pick(self, *xs): return self.r.choice(xs)
    def chance(self, p): return self.r.random() < p

    # ---- places

    def roots(self, want):
        """Places without an index that have the type `want`."""
        out = [x for x, t in self.locals.items() if t == want]
        out += [x for x, t in MEMBERS.items() if t == want] + ["self." + x for x, t in MEMBERS.items() if t == want]
        out += [x for x, t in STATICS.items() if t == want] + ["Main." + x for x, t in STATICS.items() if t == want]
        out += ["self." + x for x, t in STATICS.items() if t == want and self.chance(0.3)]
        out += ["box." + x for x, t in OF_BOX.items() if t == want] + ["pair." + x for x, t in OF_PAIR.items() if t == want]
        out += ["box.own." + x for x, t in OF_PAIR.items() if t == want]
        return out

    def place(self, want, depth):
        """A place that can be read and written."""
        kinds = [("root", 3)]
        if depth > 0:
            kinds += {"int": [("ints", 3), ("rows", 3), ("names", 2), ("dot", 1), ("bytes", 1), ("pairs.n", 2)],
                      "item": [("items", 3), ("byid", 2), ("pairs.first", 3)], "ints": [("row", 3), ("pairs.xs", 1)],
                      "pair": [("pairs", 2)]}.get(want, [])
        kind = self.r.choices([k for k, _ in kinds], [w for _, w in kinds])[0]
        if kind == "root":
            found = self.roots(want)
            return self.note(self.r.choice(found)) if found else None
        source, field = {"ints": ("ints", ""), "rows": ("ints", ""), "names": ("names", ""), "dot": ("names", ".a"), "bytes": ("bytes", ""),
                         "pairs.n": ("pairs", ".n"), "items": ("items", ""), "byid": ("byid", ""), "pairs.first": ("pairs", ".first"),
                         "row": ("rows", ""), "pairs.xs": ("pairs", ".xs"), "pairs": ("pairs", "")}[kind]
        base = self.place(source, depth - 1)
        if base is None: return None
        if kind == "dot": return base + ".a"
        index = self.key(depth - 1) if source == "names" else self.index(depth - 1)
        return f"{base}[{index}]{field}"

    def note(self, x):
        """Remembers the member that the statement is about, so that an index can change it."""
        name = x.replace("self.", "").replace("Main.", "").split(".")[0]
        if name in CHANGES and (self.root is None or self.chance(0.5)): self.root = name
        return x

    def change(self):
        name = self.root if self.root and self.chance(0.8) else self.r.choice(sorted(CHANGES))
        body = self.r.choice(CHANGES[name]).format(n=self.fresh())
        f = f"change{len(self.changes)}"
        self.changes[f] = (body, self.pick(0, 0, 0, 1, -1), self.chance(0.5))
        return f + "()"

    def index(self, depth):
        if self.chance(0.35): return self.change()
        if depth > 0 and self.chance(0.4): return self.expr("int", depth - 1) if self.chance(0.3) else f'say("i{self.fresh()}", {self.pick("0", "0", "1", "-1")})'
        return self.pick("0", "0", "0", "1", "-1", "5")

    def key(self, depth):
        if self.chance(0.3): return f"key({self.change()})"
        return self.pick('"a"', '"a"', '"b"', '"new"')

    # ---- expressions

    def expr(self, want, depth):
        r = self.r
        if depth > 0 and self.chance(0.5):
            p = self.place(want, depth)
            if p and want != "int": return p
            if p: return p if self.chance(0.6) else f'say("r{self.fresh()}", {p})'
        d = depth - 1
        if want == "int":
            if depth <= 0: return str(r.randint(0, 9))
            return r.choice([
                lambda: f"({self.expr('int', d)} {self.pick('+', '-', '*', '%', '/', '&', '|', '<<')} {self.expr('int', d)})",
                lambda: f"-{self.pick('count', '3', 's_count')}", lambda: f"len({self.expr(self.pick('ints', 'str', 'names', 'items'), d)})",
                lambda: f"take({self.expr('item', d)}, {self.expr('int', d)})", lambda: f"take({self.expr('item', d)}, {self.change()})",
                lambda: f"total({self.expr('ints', d)}, {self.index(d)})", lambda: f"box.grow({self.expr('int', d)})",
                lambda: f"Box.next_id({self.expr('int', d)})", lambda: f"{self.expr('ints', d)}.size()", lambda: f"{self.expr('ints', d)}.find({self.expr('int', d)})",
                lambda: f'say("e{self.fresh()}", {self.expr("int", d)})', lambda: self.change()])()
        if want == "float":
            return self.pick("1.5", "0.0", "ratio", f"({self.expr('int', d)} + 0.5)" if depth > 0 else "2.0", "(ratio * 3)")
        if want == "bool":
            if depth <= 0: return self.pick("true", "false")
            return r.choice([
                lambda: f"({self.expr('int', d)} {self.pick('<', '<=', '>', '>=', '==', '!=')} {self.expr(self.pick('int', 'float'), d)})",
                lambda: f"({self.expr('bool', d)} {self.pick('and', 'or')} {self.expr('bool', d)})", lambda: f"not {self.expr('bool', d)}",
                lambda: f"({self.expr('ints', d)} == {self.expr('ints', d)})", lambda: f"({self.expr('item', d)} == {self.expr('item', d)})",
                lambda: f"{self.expr('ints', d)}.has({self.expr('int', d)})", lambda: f"({self.expr('str', d)} < {self.expr('str', d)})"])()
        if want == "str":
            if depth <= 0: return f'"t{self.fresh()}"'
            return r.choice([lambda: f"{self.expr('item', d)}.name", lambda: f'("x" + {self.expr("str", d)})', lambda: f"str({self.expr('int', d)})"])()
        if want == "item":
            if depth <= 0 or self.chance(0.4): return f'Item.new("n{self.fresh()}")'
            return r.choice([lambda: f"same({self.expr('item', d)})", lambda: f"other({self.expr('item', d)}, {self.expr('item', d)})",
                             lambda: f"{self.expr('pair', d)}.first", lambda: f"box.swap({self.expr('item', d)})"])()
        if want == "ints":
            if depth <= 0: return self.pick("[1, 2, 3]", "[4]", "[8, 9]")
            return r.choice([lambda: f"[{self.expr('int', d)}, {self.expr('int', d)}]", lambda: f"({self.expr('ints', d)} + {self.expr('ints', d)})",
                             lambda: f"{self.expr('ints', d)}.duplicate()", lambda: f"{self.expr('ints', d)}.slice({self.pick('0', '1', '-1')})"])()
        if want == "items": return f"[{', '.join(self.expr('item', d) for _ in range(r.randint(1, 2)))}]"
        if want == "rows": return f"[{', '.join(self.expr('ints', d) for _ in range(r.randint(1, 3)))}]"
        if want == "names": return '{"a": ' + self.expr("int", d) + ', "b": ' + self.expr("int", d) + "}"
        if want == "byid": return "{0: " + self.expr("item", d) + ", " + self.index(d) + ": " + self.expr("item", d) + "}"
        if want == "pair":
            fields = [f"first = {self.expr('item', d)}", f"second = {self.expr('item', d)}"]
            if self.chance(0.3): fields.append(f"n = {self.expr('int', d)}")
            r.shuffle(fields)
            return f"Pair({', '.join(fields)})"
        if want == "pairs": return f"[{self.expr('pair', d)}]"
        if want == "box":
            more = f", size = {self.expr('int', d)}" if self.chance(0.3) else ""
            return f'{self.pick("Box", "Box", "Crate")}.new("c{self.fresh()}", {self.expr("int", d)}{more})'
        if want == "opt": return self.pick("None", "maybe", self.expr("int", d))
        if want == "bytes": return self.pick("PackedInt32Array([1, 2])", "bytes", "bytes.duplicate()")
        if want == "any": return self.pick("None", "1.5", '"s"', "any", self.expr("int", d), "nums")
        raise KeyError(want)

    # ---- statements

    def statement(self, depth):
        self.root = None
        r = self.r
        kind = r.choices(["set", "op", "call", "var", "bare", "new"], [9, 6, 5, 3, 1, 2])[0]
        if kind == "set":
            want = self.pick("int", "int", "item", "item", "ints", "ints", "pair", "names", "items", "rows", "float", "opt", "any", "box", "byid")
            p = self.place(want, depth)
            value = self.change() if want == "int" and self.chance(0.3) else self.expr(want, depth - 1)
            if want == "float" and self.chance(0.4): value = self.expr("int", depth - 1)
            return f"{p} = {value}"
        if kind == "op":
            want = self.pick("int", "int", "int", "ints", "float")
            p = self.place(want, depth)
            op = {"int": self.pick("+=", "-=", "*=", "%=", "|="), "ints": "+=", "float": self.pick("+=", "*=")}[want]
            value = self.change() if want == "int" and self.chance(0.4) else self.expr(want, depth - 1)
            return f"{p} {op} {value}"
        if kind == "call":
            what = self.pick("ints", "ints", "items", "names", "byid", "bytes")
            p = self.place(what, depth - 1)
            i, d = self.index(depth - 1), depth - 1
            return f"{p}." + {
                "ints": lambda: self.pick(f"append({self.expr('int', d)})", f"insert({i}, {self.expr('int', d)})", f"remove_at({i})", "sort()", "clear()",
                                          f"erase({self.expr('int', d)})", f"append_array({self.expr('ints', d)})", f"assign({self.expr('ints', d)})", f"fill({self.expr('int', d)})"),
                "items": lambda: self.pick(f"append({self.expr('item', d)})", f"insert({i}, {self.expr('item', d)})", f"remove_at({i})", "clear()", "pop_back()",
                                           f"fill({self.expr('item', d)})", f"assign({self.expr('items', d)})"),
                "names": lambda: self.pick(f"erase({self.key(d)})", f"merge({self.expr('names', d)}, true)", "clear()", f"get_or_add({self.key(d)}, {self.expr('int', d)})"),
                "byid": lambda: self.pick(f"erase({i})", f"set({i}, {self.expr('item', d)})", "clear()", f"merge({self.expr('byid', d)})"),
                "bytes": lambda: self.pick(f"append({self.expr('int', d)})", "reverse()"),
            }[what]()
        if kind == "var":
            want = self.pick("int", "item", "ints", "pair", "opt", "items")
            x = f"v{self.fresh()}"
            text = f"var {x}: {T[want]} = {self.expr(want, depth)}" if want == "opt" or self.chance(0.5) else f"var {x} := {self.expr(want, depth)}"
            self.locals[x] = want
            return text
        if kind == "bare": return self.pick(f"take({self.expr('item', depth)}, {self.change()})", f"same({self.expr('item', depth)})", self.expr("items", depth) + ".size()")
        return f"{self.pick('Box', 'Crate')}.new(\"k{self.fresh()}\", {self.expr('int', depth - 1)})"

    def program(self):
        tests = []
        for k in range(6):
            self.locals = {}
            lines = [self.statement(self.r.randint(1, 3)) for _ in range(self.r.randint(2, 5))]
            tests.append((f"t{k}", lines + [f"print({x})" for x, t in self.locals.items() if t in ("int", "ints", "opt")]))
        out = ["class_name Main", "", "struct Pair:", "\tvar first: Item", "\tvar second: Item", '\tvar n: int = Main.say_static("pair n", 1)', "\tvar xs: Array[int] = []", "",
               "class Box:", "\tstatic var made: int = Main.say_static(\"Box.made\", 100)", '\tvar item: Item = Item.new("box item")',
               '\tvar size: int = Main.say_static("Box.size", 2)', "\tvar list: Array[int] = [1, 2]", "\t@late var next: Array[int]", "\tvar own: Pair", "",
               "\tfunc _init(name: String, n: int) -> void:", '\t\town = Pair(second = Item.new(name + "2"), first = Item.new(name + "1"))', "\t\tsize += n", "",
               "\tfunc grow(n: int) -> int:", "\t\tsize += n", '\t\tprint("grow ", size)', "\t\treturn size", "",
               "\tfunc swap(x: Item) -> Item:", "\t\tvar old := item", "\t\titem = x", "\t\treturn old", "",
               "\tstatic func next_id(n: int) -> int:", "\t\tmade += n", "\t\treturn made", "",
               "class Crate extends Box:", '\tvar lid: Item = Item.new("lid")', "", "\tfunc _init(name: String, n: int) -> void:", '\t\tprint("crate ", name)', "\t\tsuper(name, n + 1)", "",
               "\tfunc grow(n: int) -> int:", '\t\tprint("crate grows")', "\t\treturn super.grow(n * 2)", ""]
        out += [f"static var {x}: {T[t]} = {FIRST[x]}" for x, t in STATICS.items()]
        out += [f"var {x}: {T[t]} = {FIRST[x]}" for x, t in MEMBERS.items()]
        out += ["", "static func say_static(text: String, value: int) -> int:", "\tprint(text)", "\treturn value", "",
                "func say(text: String, value: int) -> int:", "\tprint(text)", "\treturn value", "",
                "func take(x: Item, n: int) -> int:", '\tprint("take ", x.name)', "\treturn n", "",
                "func same(x: Item) -> Item:", "\treturn x", "",
                "func other(x: Item, y: Item) -> Item:", '\tprint("other ", x.name)', "\treturn y", "",
                "func total(xs: Array[int], n: int) -> int:", "\tprint(xs)", "\treturn xs.size() + n", "",
                "func key(n: int) -> String:", '\tprint("key ", n)', '\treturn "a"', ""]
        for f, (body, index, speaks) in self.changes.items():
            out += [f"func {f}() -> int:"] + ([f'\tprint("{f}")'] if speaks else []) + [f"\t{body}", f"\treturn {index}", ""]
        out += ["@reflect func show() -> void:", "\tprint(count, \" \", ratio, \" \", nums, \" \", rows, \" \", ages, \" \", bytes, \" \", maybe, \" \", any)",
                "\tprint(s_count, \" \", s_nums, \" \", s_rows, \" \", len(stock), \" \", len(byid), \" \", len(pairs), \" \", box.size, \" \", box.list)",
                "\tprint(held.name, \" \", s_held.name, \" \", pair.first.name, \" \", pair.n, \" \", pair.xs, \" \", box.item.name, \" \", box.own.first.name)", "",
                "#> 4.3.2: random, for the comparison of two runs"]
        for f, _ in tests: out += [f"#> call {f}()", "#> call show()"]
        for f, lines in tests: out += [f"@reflect func {f}() -> void:"] + ["\t" + x for x in lines] + [""]
        return "\n".join(out)


if __name__ == "__main__":
    first, count, where = int(sys.argv[1]), int(sys.argv[2]), pathlib.Path(sys.argv[3])
    for seed in range(first, first + count):
        d = where / f"r{seed}"
        (d / "lib").mkdir(parents=True, exist_ok=True)
        (d / f"r{seed}.pet").write_text(Gen(seed).program(), encoding="utf-8", newline="\n")
        (d / "lib/item.pet").write_text(ITEM, encoding="utf-8", newline="\n")
