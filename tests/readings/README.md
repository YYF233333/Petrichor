# Readings of programs

A reading says what a program means where its text leaves that to the rules: which
declaration a name stands for, which type a value has, what it is converted to. The
rules of `lean/Meaning` say whether the reading is right, and then run the program by
it. A person can write one by hand, and a compiler can write one from its decisions.

A reading says what was chosen and nothing else. It never names the candidates: the
rules list them from the source. [What has to be said](#what-has-to-be-said) is little. The
rest may be left out, and where a reading says it all the same, both have to agree. What is
neither worked out nor said is `unsettled`, and the program is then neither accepted nor refused.

## What makes one right

- **It says exactly what the text of the specification says, and not only something that fits.** This is about the
  type arguments that are left out and the type of a lambda, where more than one choice can fit. In
  `Tree.Node(value = None if n > 1 else M.LOW, kids = [])` everything goes to `Tree[int?]` too, as a `Mode` goes to an
  `int`. But 03 §3.5.4 gives `Tree[Mode?]`, and the other one stores numbers instead of an enum.
- **It makes up for nothing.** Where the text gives no answer, the program is refused, and no reading can
  give one instead. There is no reading of a program that the language refuses.
- The rules that work out type arguments and lambdas are not written yet. Until they are, a program with
  such a claim is `unsettled`, however well it fits.
- What is refused because of a claim speaks of the reading and never of the program, as another reading may
  be right. A reading without any claim has chosen nothing, so what is refused then is the program.
- Each thing that can be said has one way to say it. Where a rule here leaves two, that is a mistake in this file.

The reading of `tests/cases/ch3/calls.pet` is `tests/readings/ch3/calls.reading`, in
UTF-8. A program of several files has one for each.

## The form

```gdscript
func half(xs: Array[float], n: Node) -> float?:     # line 3
	if n is Timer and xs.size() > 0:
		return xs[0] / n.wait_time
	return None
```

```
5: return xs[0] / n.wait_time
  `n` is n at 3 : Timer
  `n.wait_time` is Timer.wait_time : float
  `xs[0] / n.wait_time` : float => float?
6: return None
  `None` : float?
```

- A line that begins with a number begins the claims about that line of the source: the
  number, `: `, and the text of the line without the blanks around it. If the text is not
  what stands there, the reading is not of this source.
- A line that begins with a blank is one claim: a piece of the source in backquotes, and
  what is said of it. A piece begins in the line that is named above it.
- `#` at the start of a line, behind blanks or not, begins a comment. Empty lines mean nothing.
- The lines of the source stand in their order. The claims of one line may stand in any.

### Pieces

A piece is the exact text of one part of the program, from its first word to its last: an
expression, a name, a type. Of a chain each beginning is a part, and so is each beginning
of a row of operators that are worked out from the left:

| In | the piece | is |
|---|---|---|
| `a.b(c).d` | `a`, `a.b`, `a.b(c)`, `a.b(c).d` | the value so far. What is said of a name behind `is` is said of the last one, as `b` in `a.b` |
| `a + b - c` | `a + b`, `a + b - c` | the value of the last operator in it. `b - c` is no part |
| `(a + b)` | `(a + b)`, `a + b` | the same |
| `func(x): return x` | `func` | the lambda. It is named by this word alone, also with `async` before it |

- A piece begins and ends where words of the language do (01 §1.3): in `x2 + x` the piece `x` stands once.
  `$` and `%` are words, so `Label` stands twice in `var label: Label = $Label`.
- If its text stands several times in the line, a number says which one: `` `x`#1 ``, `` `x`#2 ``. Without it
  that is an error. Every place counts where the text stands, also one that is no part: in
  `x + x + x` the first sum is `` `x + x`#1 ``.
- A part that ends in another line has its beginning, `..`, and the line and piece of its
  end: `` `add(` .. 9 `)` ``. Both follow the rules above. It goes from the start of the first to the end of
  the second.
- If a piece has a backquote, two stand around it, or more than it has in a row, and a blank inside
  of them is left away: ``` `` "a`b" `` ```.

### Claims

| Claim | Says |
|---|---|
| `` `e` : T `` | the value has the type `T` as it is read here, with all that is known at this place. For a name that is declared: the type of what is declared |
| `` `e` : S => T `` | the value has the type `S`, and its place takes it as a `T`, which is another type. Without `=>` it is taken as it is, so `: S` alone is wrong where it is converted |
| `` `n` is D `` | the name stands for the declaration `D` |
| `` `n` is D : T ``, `` `n` is D : S => T `` | both in one |
| `` `t` is type T `` | what stands here is a type and no value, and it is `T` |
| `` `f` -> T `` | the function that is declared by this name gives a `T` |
| `` `while` holds x: T `` | on every way to the head of this loop, also from its end, `x` reads as a `T`. The word is `while` or `for` |
| `` `while` holds x bound `` | and is an async method of an object that is known (03 §3.7.1 item 3) |
| `` `while` holds x open `` | and is a signal that may go to the host (the same) |
| `` `I` takes J.m `` | of what the parents of the interface `I` ask for by the name `m`, it takes that of `J` (02 §2.1.3 item 2). A generic `J` has its arguments here: `Source[Node2D].next` |

- A part has one claim, and that says all that is said of it: `` `n` is D : T ``, and not one claim for `D` and one for
  `T`. Only claims with `holds` or `takes` stand several times at one word, once for each `x` or `m`.
- A path of names that is a type or a case is one part, the longest: of `Gear.Kind.LOW` only the whole
  is said to be something, and not `Gear` or `Gear.Kind`. The same holds in a type that is written.
- `x` behind `holds` can be a field of a struct in a variable, as `x.hit.target`. Which `x` it is the
  place of the loop says.
- At the head of a loop everything holds that held before the loop, but for what a claim says otherwise. A claim
  about `x` says nothing of `x.hit`: if that holds no longer, it has a claim of its own. That `x` has a value is never
  said, as no loop takes one away. Behind `holds x: T` it is neither `bound` nor `open` unless another claim says so.
- What `holds` says is just what all ways to the head have in common (03 §3.7.1 item 5), and not less. `Node??` is wrong where `x`
  is a `Node?` on each of them, though it is one too.
- `=> T` stands only where the program or a declaration names a type `T` for the place: a type that is written,
  the parameter of a function, the item of an array that is built, a field, the row of an operator that calculates. An
  argument of `min`, `lerp` or `print`, an array whose items a method takes one by one, the value before `.m`, an
  argument of an annotation, and both sides of a comparison have `: S` alone.
- An array, a dictionary, `Ok`, `Err` or a lambda that is built for its place has the type before `=>` that it is built as, and that
  is the one inside the layers of `T?`: `` `[n]` : Array[int] => Array[int]?? ``. `None` and `Some(e)` are built as the whole:
  `` `None` : float? ``, `` `Some(1)` : int?? ``.
- A name that is written by `=` has no type: `` `hits` is hits at 9 ``. In `hits[k] = h` it is read, so it has one, and of
  `hits[k]` nothing is said. Of `x += e` the left side is read as well, and has its type.
- Which rule converts `S` to `T` is not said, as the two types decide it.

## Declarations

`D` is the way to a declaration as one would write it at the top of the same file, by the
class that declares it, and not by one that inherits it. An alias (02 §2.3 item 7) stands for what it
names, so no `D` and no type names one. A constant that is a value stands for itself.

| `D` | Is |
|---|---|
| `x at 7` | the variable, constant, parameter, loop variable, name of a pattern, or name of a lambda that line 7 declares. If it declares several of this name: `x at 7#1`, `x at 7#2`. What the alternatives of one pattern bind by one name is one variable, and counts where it stands first |
| `hp`, `Inner.hp`, `State.IDLE` | what this file declares: in its own class, in a class within it, a case of an enum. The name of its own class never stands before it |
| `Player.hp`, `Player.Inner.hp` | what the class `Player` of another file declares |
| `preload("res://a.pet").hp` | the same where that file has no `class_name`. The path is the whole one from `res://` |
| `Node`, `Config`, `print`, `KEY_A`, `Default` | what every file sees: a class, an autoload, a function, a constant of the engine or the language |
| `Foo.new` | the function that makes a `Foo`. It is named by the class of the object, whichever class declares `_init` |
| `Node.get_name`, `Vector2.x`, `Color.RED`, `Array.append`, `Task.any` | what a type of the engine or of the language has |
| `?.unwrap`, `func.bind`, `signal.emit`, `await.x` | what `T?`, a function, a signal with its parameters, and what several values of a signal give when they are waited for have |
| `key k` | no declaration: `d.k` is the entry `"k"` of a dictionary |

- The first name is looked for in this file's own class, not in its bases, and then among what
  every file sees. `global print` leaves the first out.
- What `super` stands for is the method that is called: `` `super` is Base.f ``.
- Type arguments that are written or left out stand where they do in the language:
  `first[Node]`, `Order[int].Give`, `Array.map[String]`.
- Those of the class before a member are left out, as in `Stack.items`: the type of the value
  that it is asked of has them.
- Of several constructors or functions of the engine by one name, the types of the parameters
  tell which: `Vector2(float, float)`. `Color(Variant)` is the one that the value in a `Variant` picks as the
  program runs (03 §3.1.2). None has a parameter of that type otherwise.
- `Input` can be the object of a class or the class. Before a member that is asked of the object it is `Input`, before a
  constant, an enum or a static function it is a type.

## Types

A type is written as in the language, and its names are read as those of a declaration.
The class of a file without `class_name` is `preload("res://a.pet")`, also if an autoload has a name for it.
What stands in a generic class has the arguments of that class before it, also within the class: `Pool[T].Slot`.
A type parameter is found from the place of the claim outwards. If another one hides it, the
declaration stands before it: `Box.T`.

The language has no way to write some types. They are written so:

| Written | Is |
|---|---|
| `signal(x: int, y: String)` | a signal with its parameters. The names are those that `await` gives them, and `_0`, `_1` where they have been lost (03 §3.4.3) |
| `await(x: int, y: String)` | what `await` gives for it |
| `enum(IDLE)` | the enum without a name whose first case is `IDLE`. In another class: `enum(Player.IDLE)` |
| `preload("res://a.pet")` | the class of a file without `class_name`. `preload("res://a.pet").Inner` is a class in it |
| `Stack` | behind `is type`, in an alias alone: the generic declaration itself, without arguments (02 §2.7.2 item 6) |

## What has to be said

Everything may be left out that the rules work out from the source, the declarations of all files and the
claims that are made. They look names up, take a type from a declaration, and work out that of an expression from its
parts and its place. They never try one meaning to go back and take another.

- Statement comes after statement, as each one changes what the next one sees (03 §3.7.1), and code that is never
  reached is no exception.
- Within a statement the order is that of the types (03 §3.2.1), and not the one in which it runs: first the place, and then
  what is built for it. In `fs = [1, 2]` the type of `fs` comes first, though the array is made first (04 §4.3.2). In
  `[1, 2] == fs` it is the other side.

So only this has to be said:

| Where | Say |
|---|---|
| type arguments are left out, also in `Array.map` and the like | `` `nearest` is nearest[Node2D] `` |
| more than one constructor or function of the engine by the name takes these arguments | `` `Vector2` is Vector2(Vector2i) `` for `Vector2(cell)` |
| a variable, constant or field of a class or struct has no type | `` `state` : enum(IDLE) `` |
| a parameter has a default and no type, and no method above says it | `` `skip` : int `` |
| a lambda leaves out a type that it gives or takes | `` `func` : func(Node) -> Node2D? ``, the whole type once |
| `$A/B`, `%A` | `` `$A/B` : Sprite2D ``, and `=> Node` if its place takes that: the scene has it, and the source does not |
| something that held before a loop does not hold at each beginning of it | `` `while` holds x: Node? `` |
| two parents of an interface ask for one name differently | `` `I` takes J.m `` |

So these need no claim: what a name stands for, and that something is a type; the type of a literal, an operator, a call,
an index, a pattern's variable, a loop's variable, and of a variable of a function; what an array or a dictionary is
built as; every conversion; a type that is narrowed, and where ways meet; what a variable of the type `Callable` is known
to hold (03 §3.7.1 item 3), so that `c.call(2)` has the types of that function; and what a method takes and gives that leaves its
types to the one above (03 §3.2.2). A method without `->` that overrides none gives nothing.

A compiler says everything, so that each of its decisions is compared. A person writes what has to be said, and
whatever the case is about.

## How to say it

| Form | Say |
|---|---|
| a name, `x.m`, `super` | `is D`, and the type if it is a value |
| a literal, an operator, a call, an index, `a if c else b`, `await e`, `e?`, `$A/B`, `preload(...)` | its type |
| anything that goes to a place with a type: a first value, the right side of `=`, an argument, an item, an operand, `return`, an arm of `a if c else b` | `: S => T` |
| a key `k` in `{k = v}` | its type, `` `k` : String => StringName `` |
| `[a, b]` whose items are used one by one (03 §3.2.4) | the items. The literal has no type |
| `x op= e` | `x` as it is read, and `e : S => T` with the `T` that the operator takes |
| `e as T` | its type, `T` or `T?` |
| `e is T`, `extends T`, `implements I`, `@parent(T)`, `[X: I]`, every type that is written | `` `T` is type T `` for each name in it that a file declares, and each class or enum of the engine. `int`, `Array`, `Vector2` and the like need nothing. For the name of a constraint `` `Default` is Default `` |
| `f(...)` with type arguments that are left out | `is D[...]` with them |
| `S(x = e)`, `C.new(...)`, `T.try_from(e)` | `` `S` is type S ``, and what each argument is converted to |
| `int(e)`, `Vector2(a, b)` | `` `int` is int(float) ``, `` `Vector2` is Vector2(float, float) ``. Where the value can be assigned, that is what is done (03 §3.1.2): `int(Mode.LOW)` is `int(int)`, and `Mode.LOW` goes `=> int` |
| `Variant(e)`, `Array(e)` that write a value of the language as data (06 §6.4) | `` `Variant` is Variant(Hit) ``, with the type of the value |
| `E.A`, `E.B(x = e)`, `Some(e)` | `` `E.A` is E.A `` |
| a type as a value: `Item`, `E` | `is D`, with the type of the value |
| `const A = T` | `` `T` is type T `` if `A` is an alias, and nothing of `A`. Otherwise the type of the value |
| `var x = e`, `const x = e`, a field or a parameter without a type | `` `x` : T `` |
| `func f(...)` without `->` that overrides one which gives something | `` `f` -> T `` |
| a lambda | its type, which has those of its parameters and what it gives. Neither is said again. What it captures follows from the names in it |
| `f.bind(a, b)` | the type of the whole, and of `a` and `b` without `=>`: they are converted when it is called. If `a` is built for a type, that is its type |
| `s.connect(f)`, `Task.all([a, b])`, `f.callv([a, b])` | as any call; the items of the literal one by one |
| `for x in e` | the type of `e`, and `` `x` : S `` with that of an item |
| `for x: T in e` | the type of `e`, and `` `x` : S => T ``, or `` `x` : T `` where each item is looked at as a `T` |
| `for x in [a, b]`, `for x: T in [a, b]` | `` `a` : S => T ``, or `` `a` : S `` where it is looked at |
| `while`, `for` | what holds at the head, if it is not what held before the loop |
| a variable behind `!= None` or `is T` | its type where it is read. Nothing is said of the test, nor where ways meet |
| `match e` | the type of `e` |
| `var x` in a pattern | `` `x` : T `` |
| `S(x = p)`, `E.B(p)`, `Some(p)` as a pattern | `` `S` is type S ``, `` `E.B` is E.B ``, `` `Some` is Some `` |
| a value or a key in a pattern | its type, `: S => T` if it is converted |
| `get = f`, `set = f` | `` `f` is D `` |
| `interface I extends J, K` | `` `I` takes J.m `` for each name that both ask for otherwise |

## A longer example

```gdscript
class_name Turret                                                                  # line 1
extends Node2D
signal fired(at: Vector2, power: int)
enum { IDLE, BUSY }
const Aim = Vector2
var state := IDLE

func nearest[T: Node2D](items: Array[T], keep: func(T) -> bool) -> T?:
	var best: T? = None
	for one in items:
		if keep.call(one) and (best == None or one.position < best.position):
			best = one
	return best

async func hunt(all: Array[Node]) -> void:
	var near := nearest(all.map(func(n): return n as Node2D).filter(func(n): return n != None).map(func(n): return n.unwrap()), func(n): return n.visible)
	match near:
		Some(var it):
			fired.emit(it.position, 2)
		None:
			pass
	var shot := await fired
	print(shot.power)
	$Barrel.look_at(Aim(1, shot.power))
```

This is the whole reading that a person has to write:

```
6: var state := IDLE
  `state` : enum(IDLE)
16: var near := nearest(all.map(func(n): return n as Node2D).filter(func(n): return n != None).map(func(n): return n.unwrap()), func(n): return n.visible)
  `nearest` is nearest[Node2D]
  `all.map` is Array.map[Node2D?]
  `all.map(func(n): return n as Node2D).filter(func(n): return n != None).map` is Array.map[Node2D]
  `func`#1 : func(Node) -> Node2D?
  `func`#2 : func(Node2D?) -> bool
  `func`#3 : func(Node2D?) -> Node2D
  `func`#4 : func(Node2D) -> bool
24: $Barrel.look_at(Aim(1, shot.power))
  `$Barrel` : Sprite2D
```

And these are some of the claims that a compiler adds:

```
5: const Aim = Vector2
  `Vector2` is type Vector2
6: var state := IDLE
  `IDLE` is IDLE : enum(IDLE)
9: var best: T? = None
  `T` is type T
  `None` : T?
10: for one in items:
  `one` : T
  `items` is items at 8 : Array[T]
11: if keep.call(one) and (best == None or one.position < best.position):
  `keep` is keep at 8 : func(T) -> bool
  `keep.call` is func.call
  `keep.call(one)` : bool
  `one`#1 is one at 10 : T
  # Behind `or`, `best` is there.
  `best`#2 is best at 9 : T
  `best.position` is Node2D.position : Vector2
12: best = one
  `best` is best at 9
  `one` is one at 10 : T => T?
16: var near := nearest(all.map(func(n): return n as Node2D).filter(func(n): return n != None).map(func(n): return n.unwrap()), func(n): return n.visible)
  `near` : Node2D?
  `n`#2 is n at 16#1 : Node
  `n as Node2D` : Node2D?
18: Some(var it):
  `Some` is Some
  `it` : Node2D
19: fired.emit(it.position, 2)
  `fired` is fired : signal(at: Vector2, power: int)
  `fired.emit` is signal.emit
22: var shot := await fired
  `shot` : await(at: Vector2, power: int)
23: print(shot.power)
  `shot.power` is await.power : int
24: $Barrel.look_at(Aim(1, shot.power))
  `$Barrel.look_at` is Node2D.look_at
  `Aim` is Vector2(float, float)
  `1` : int => float
  `shot.power` is await.power : int => float
```

Line 16 declares `n` four times: `n at 16#2` is the one of the second lambda, which stands at `` `n`#3 ``.

## Not settled

What the rules will do here depends on some that are not written. Until then these are `unsettled`, and nobody should
take a reading's word for them. Each is settled together with the rules of the section that is named.

| Open | With |
|---|---|
| whether a method of the engine that gives an object can give none, as `get_child(i)`: a `Node`, or a `Node?`. The source does not say it, and neither does the engine's description | 06 §6.2 |
| types that come from a scene or a resource by another way than `$` and `%`: `get_node("Cam")`, `load("res://a.tres")`, `preload("x.tscn")` in an expression | 06 §6.6 |
| `f.bind(a)` without a target, where each number of arguments has to be tried, and `for x: T in [a, b]`, where each item is tried as a `T` first | 03 §3.3 item 4, 03 §3.2.4 |
| what an array in `PackedColorArray([...])` is built as | 03 §3.3 item 2 |
| a member that several bounds of a type parameter have, as `next` for `X: Leaf & Named` | 02 §2.7 |
| the type arguments of `Task.any`, `Task.all` and `Task.of`, where each item can have another one | 03 §3.4 |
| whether `hp` in a property's own accessor is the slot or the accessor again. No claim can say it | 02 §2.2 item 4 |
| by which class a static method is chosen, `self`'s or the one that is named. No claim can say it | 02 §2.6.3 item 2 |
