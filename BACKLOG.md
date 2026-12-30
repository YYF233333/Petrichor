# Backlog

`First` and `Next release` are in order; the rest are not. Remove an item as soon as it is done or settled, leaving no trace; record decisions in the spec or architecture and leave history to git.

## First

Refactorings that unify split concepts or remove debt, taken in this order. Each minor release's simplification pass takes one batch of them ([Briefs and acceptance](skills/coordination.md)).

- One function for the lookups in sorted tables of `src/compiler/builtin_api.cpp`, which differ in the element's type and key (seen in 0.5's batch).
- Retire the three cross-stage adapters in `lean/Front/Check/Program/`: splitting `.missingFields` user diagnostics out of internal errors in `Body/Expr.lean` and `Body.lean`, synthesizing temporary `NameId` constants (`0xFFFFFFFD - e.loc.id`) in `Given.lean` with `startsWith "export"` filtering in `Notes.lean`, and re-reading raw CST names in `Project/Statics.lean` instead of `Front.Fact`.

## Next release

0.6, released once it passes the gate of architecture §5, step 12. Its focus is the rebuild and the work around it (owner, 12-18 and 12-20). In order:

- The whole implementation, rebuilt within 0.6 (owner, 12-17, 12-18 and 12-20): compiler, runtime, adapter, tools and tests. The rebuild is not built beside the old code. Its branch, `rebuild-0.6`, carries none of the old compiler, runtime or adapter, and replaces `dev` in one cutover once it passes its acceptance. Its plan is not in the tree yet; `docs/architecture.md` is rewritten at the cutover.
  - The old code is material to save work: a part is rewritten where changing it would cost more. 0.5 takes no more fixes (owner, 12-20).
  - Acceptance does not rest on the old compiler (owner, 12-20).
  - Connect the whole-project Lean checker and the Core-E to Core-K translation to the [compiler goals](docs/compiler-goals.md). Establish the facts of the actual project view from the source snapshot and the host contract (§8).
  - Load two generic instances with different type arguments after `lean/Front/Build/Generic.lean` specialization and compare the property, signal, enum and interface types visible through reflection; add an unrelated specialization and compare published answers separately from internal declaration numbers.
  - Support named arguments to `PackedScene.instantiate()` and check exported required fields missing from a known scene at the call site (§6.6), matching delivery of the instance and the inspector's handling independently.
  - Its acceptance cases include five defects of the 0.5 compiler, confirmed on dev `3deace9b` by a build of the compiler alone (12-18), each given with its reproduction: three under Language and two under Editor.
- With the rebuild, the compiler topics the owner set for 0.6 on 12-17, none of them in the old compiler:
  - Whether function values can cross to the engine as plain Callables, without the box that carries them today: an evaluation. A function value, or an Option of one, reaches the engine as a box, a CallableCustom of this library, so the engine and GDScript see only a Callable, which GDScript finds not valid. After `6b553882` this still shows: a box passed to a `Callable` parameter and called fails with "The function value's object was freed.", `is Callable` holds for an Option box, and a GDScript lambda put into an `Array[func() -> int]` is refused at the entry check yet taken when read out. The owner's aim is that a Callable and a function type convert both ways without loss. It follows the cutover, as its outcome can change what legal code does at run time.
  - The memory of migrations and checks. A syntax tree takes about 200 bytes per byte of source, each scene is kept three times and each `Reference` about 0.7 KB. Since `143c061e` migrating Thru3D-Media-Player peaks at 4.7 GB, and `pet check` and `pet build` on migrated wutw-public at 3.2 GB (12-17). Migrating EraLife (corpus v3), whose `scenes/MainScene.gd` is 7 MB, peaks at 6.1 GB and takes 469 s (dev `95b3841a`, 12-17). The rewrite takes it.
  - Joining node paths (spec §6.6.2) through a member or a local that holds a self path, narrowed to members that are not `pub` and are assigned only where declared. Corpus v3 has 612 such sites, 399 of them compile errors today. It is a rule of the new checker.
- Beside the rebuild, a native code probe from the same Core-K (spec README, §8.3.2). One translator runs an integer loop and a particle loop in two configurations: frame slots kept in memory, and scalar slots promoted to registers. The first bounds what stitched templates can reach, the second what LLVM gains, so their speeds decide between handing code generation to LLVM and stitching templates. The probe also checks whether a generated module loads and runs without a toolchain on the user's machine, and whether its floating-point results equal the interpreter's bit for bit. It checks error lines, call stacks and fallback to the interpreter, with calls between native and interpreted functions both ways. How native code is generated and delivered is settled in writing on this probe by the time 0.6 is released; wiring it in can come later (owner, 12-21; architecture §7).
  - It reads only engine layouts that have not moved from 4.0 to 4.7.2 and master, as the engine's C# glue mirrors them: a Variant's type, payload and object pair, and a Vector's data pointer. A loop over an Array or a packed array may then take its length and first element once. CowData's header moved in 4.3 and 4.6, and Object's fields in most releases. Dictionary lookup, ObjectDB and reference counting are protocols as well as layouts, so they stay with the engine. Check what is read when the library loads.
  - Before 4.5, the engine hands out a read-only Array's elements through a stand-in, not their address (`core/variant/array.cpp`, commit `883ca56517`).
  - The interpreter stays: it generates no machine code, so it runs on iOS and consoles, which forbid generating code at run time.
  - On the Web and on 32-bit platforms native code is best effort: where it cannot be had, the interpreter runs there (owner, 12-23). The probe starts with the 64-bit desktop, and a gap on those two does not decide the route.
  - Its benchmarks and targets are set before it starts, and native code supports the profiler from the start, as it does the debugger and error lines. CPython's Steering Council asked its JIT for a PEP with a maintenance plan, compatibility with profilers and debuggers, and measurable targets, or removal from main after six months ([announcement](https://discuss.python.org/t/an-announcement-from-the-steering-council-regarding-the-jit-project/107638), 2026-06-05). [PEP 836](https://peps.python.org/pep-0836/), written for it, was withdrawn on 2026-10-19.
- After the cutover, Mods end to end as an internal feature that users are not told of: a package compiled alone from declarations without bodies, with the four link checks working once it is mounted (architecture §6.1). The package must be mounted before its targets first load (engine facts).
- After the cutover, a native test framework in its smallest form (owner, 12-16). What that form holds is for the owner to decide. Its rules are written in the new checker, not in code about to be deleted. Once it is done, a migration that GUT or gdUnit4 stops tells the user to move the tests to it. The corpus survey of 12-16 counts which test classes each set of features would cover (`local/memos/2026-12-16-test-plugin-usage.md`).
- The headless service that stays between commands (Editor). Its probe of what the analysis lacks without `-e` waits for the cutover, as the rewrite changes what the analysis needs from the editor. If 0.6 has no room for it, it moves to 0.7.
- Exported games on Android, iOS and Web (architecture §6.3) run in CI on the Web (4.5 to 4.8) and on Android emulators (4.7 and 4.8 on x86_64 and x86, 4.5 on x86_64), with the language scene for the 32-bit layouts. Left:
  - arm32 has not run, as CI has no ARM emulator;
  - iOS in the simulator. 4.7.2's simulator `libgodot.a` has no `_main` for arm64 under Xcode 16.4, so the build is x86_64, which runs only under Rosetta;
  - `playwright install --with-deps` once hung for over 6 minutes in CI (run 47153738742);
  - the addon's deepest path, in the iOS xcframework, is 125 characters, so unpacked deep on Windows it passes the 260 of `MAX_PATH`.
- An export with the engine's templates, in CI before a release and not on each push: export a project with `--export-debug` and `--export-release`, and start the game. tests/exec/source.py exports the pack alone and runs it with the editor's program and the editor's library, as the templates are a large download. So nothing shows yet that the libraries built with `target=template_debug` and `target=template_release` load a script, nor that the export puts them beside the game.

## Later releases

By release, as architecture §5 (step 12) themes them; each takes what the one before leaves.

- 0.7, the semantics that would change what legal code means: the pending choices that change it (`docs/principles.md` E4.2), which 0.9 needs settled (architecture §5, step 13); checks that refuse legal code (Language); the defects of Runtime.
- 0.8, the tools the spec names: its warnings and hints, with the IR's liveness (Editor, Performance); the debugger's gaps and the call stack across `await` and deferred calls; function times in the profiler; diagnostics that serve programs. Also the editor's gaps, such as the panel of errors. The project then stays at 0.8 for outside projects.
- 0.8.x, while it stays: native code, generated and delivered as concluded by 0.6; the agent evaluation; what promotion needs; performance; and the migration tool by outside reports.
- Outside trials widen by release, and each contact brings measurements of the other side's project:
  - from 0.5, the teams of the projects that migrated best, each with its migration rerun by the new release on the team's engine version, to try it on a branch. Each release after reruns their projects and tells them how their issues stand;
  - from 0.6, individual reviewers and tutorial authors;
  - while 0.8 waits, a public call; promotion starts at 0.9.

  What blocks a trial is fixed first, the week it comes in. Feedback comes through a trials category of GitHub Discussions with a template for trial reports; the repository has neither yet.
- Unscheduled: running out of stack, a known limitation for now, to be taken later as a topic of its own, much like a performance problem (owner, 12-21). The spec sets no limit on nesting and leaves to the implementation how the compiler keeps from overflowing a 1 MiB stack (spec §8.3.2). Spec §4.1.3 asks for a program error on entering call depth 1025, never a system stack overflow. In 0.5, by clang's arm64 frames, about 240 nested calls exhausted macOS's background threads of 1 MiB, and six files of about 250 nested calls checked on one stack exhausted 8 MiB (design notes). In the rebuild's executor (12-21), a re-entry through an engine callback takes 1,296 bytes of machine stack per level, 208 of them the engine's: an 8 MiB thread holds all 1024 levels, but a 1 MiB thread, which only macOS meets, stops at about 790, and at level 800 the process exits without a message.
  - Deep data can exhaust the stack without nested script calls. In the `try-from` review (12-30, Linux, Godot 4.8 editor, 8 MiB main thread), `Tree` had one field `var kids: Array[Tree] = []`. Starting with `var d: Dictionary = {}`, each level set `d = {"kids": [d]}`. The two depths observed for each operation bracket the failure.

    | Operation | Levels completed | Levels at exit −11 |
    |---|---:|---:|
    | `Tree.try_from(d)` | 8,000 | 10,000 |
    | `d.duplicate(true)` | 12,000 | 15,000 |
    | `Variant(tree)` | 20,000 | 30,000 |
    | Releasing `d` alone | 50,000 | 100,000 |
    | `Variant(link)` | 10,000 | 20,000 |
    | `Link.try_from(d)` | 9,000 | 12,000 |
    | Freezing `link` in `{link: 1}` | 20,000 | 40,000 |
    | `[link].duplicate(true)` | 20,000 | 40,000 |

    The last four rows use the same setup (12-30) with `Link` declaring `var v: int = 0` and `var next: Link? = None`. Each level adds `Link(v = i, next = link)` to `Link()` or `{"v": i, "next": d}` to `{}`.

## Language

- Should `@export_custom(PROPERTY_HINT_NONE, "") var target: Node2D?` be an error? A custom hint can hide a node or a direct node element, key or value from PackedScene. It then keeps the old node instead of storing a path to relocate (§6.5.1 points 3–4, `6b1d992` `scene/resources/packed_scene.cpp:970-1060`).
- A static variable that needs a value and gets none compiles, as `static var current: Game` with `current = self` in `_init`. The first use of `Game` is `RequiredMissing` and each later one `StaticFailed`, until the game ends. For a member it is the compile error `missing_fields`, and GDScript begins with `null`. Spec §5.2.2 point 1 asks at run time only and does not speak of a report where it is certain, and §7.3.2 does not name it for a migration. Some 1,200 lines in 226 projects of the corpus look like this, counted by line and so with enums and variables that only have accessors.
- A recursive generic whose type arguments grow at each step is legal (§3.6.1). For example, `enum Chain[X] { End, Link(x: X, tail: Chain[Array[X]]) }` still gives `[unsupported] it would need instances with larger and larger type arguments`, even with the tail inside an array (`Front/Build/Generic/Needs.lean`).
- Spec §8.2.1 lists the products and sums without a held part among the types that carry no holding, and does not except one that contains itself by value, as `struct Link: var next: Link? = None`. The compiler and `Program.owns` give it a holding, as its layers are memory of their own. No script can see the difference. The list needs the exception, which waits for the next change of the spec that the owner decides.
- After 0.3.1's migration batches, when there is room: a node whose engine class is more derived than its script's native base is typed as both. The engine attaches such a script to any node of a derived class (`modules/gdscript/gdscript.cpp:415-419`, `ed1daf0`). Agreed with the owner on 11-29; the spec is written when the implementer starts.
  - It applies to the types the scenes give: `$X`, `%X`, literal `get_node` paths and stored values. `self` in the script stays the script's class, since the script may sit on other nodes.
  - Members of both are found, and the node fits places of either type. Scenes that give different engine classes give their common base, as now.
  - Corpus v2's games have 887 such nodes, with 545 scripts in 70 games. Most are `Control` scripts on containers (132 on `VBoxContainer` or `MarginContainer`), `Node` scripts on `Node2D` (92) and `CollisionObject3D` scripts on `Area3D` (56). Only about 20 errors come of it, as code seldom reads the engine class's members through them.
- A class inside a GDScript class as a type, once somebody asks for it. For `class Item:` in addon.gd with `class_name Addon`, `Addon.Item` is a constant of type `GDScript`: `Addon.Item.new()` gives a `Variant`, and `var x: Addon.Item` is an error.
  - Lean has the place for it (`Front.HostMember.cls`). The facts ask for the members of a file (`ForeignMembersRequest`) and would have to name the class in it, and `ForeignScripts` would have to know what such a class extends, which the editor's file system does not tell.
- A scene that stores `null` for an `@late` export over a value its base scene stores is only a program error at run time: the entry check refuses the null and the base's value stays (spec §2.2; `scene/resources/packed_scene.cpp:229-238, 494, 980-1000`, `ed1daf0`). The scene check sees both values and could report it on the scene.
- Load cycles the check misses (spec §6.6.3): a subclass in another file that uses its base's `preload` constant as a value, and a constant copied through two or more constants. Both load the script at run time without an edge (`load_edges()` in `src/compiler/script_classes.cpp`); the old token scan missed them too.
- The scene check can refuse an empty array that Godot saved. With `ints: Array[int]` emptied on one node and `names: Array[String]` on another, the scene has `names = Array[int]([])`, and the project does not build for `mismatch`. Godot keeps equal values of a scene once, whatever their tags are (`6b1d992`, `scene/resources/packed_scene.cpp:866, 1084`). In the game the value is right. `storedValue` in `lean/Front/Check/Scene.lean` compares only the values of one node.
- The scene check can refuse a `Dictionary[String, NodePath]` that Godot saved. If a node also stores a dictionary of nodes with the same keys and paths, as `by_name = {"a": NodePath("A")}`, the scene has the second without its tag, and the check reports `mismatch`. Godot keeps equal values of a scene once and compares dictionaries without their tags (`6b1d992`, `scene/resources/packed_scene.cpp:866-874`, `core/variant/dictionary.cpp:278-301`), also with GDScript. The game loads it, as the member has the tag. The check could let a bare dictionary of paths through if `node_paths` of the node names an equal one.
- A constant that reads a GDScript class is refused in words that misname what it reads: `const SIZE := Foo.SIZE` gives `"SIZE" is a variable, not a constant.`, and `const F := Foo` gives `Identifier "Foo" is not declared in the current scope.` (12-15). Whether the constant expressions of spec §3.6.3 take another language's constants, which would load its script as the class loads, is not settled.
- A track naming an engine property that ClassDB does not list is refused, as `current` of AudioListener2D (spec §7.1.2). The engine takes such a name through `_set`. The check could ask an instance of the class for its properties.
- A stored value whose variable the script has renamed is lost without a word. After `hp` became `health`, a scene still has `hp = 5`. The check of scenes in 0.6 says nothing: a name that nobody declares can belong to the engine's class, which spec §7.1.2 forbids to call missing. `GridMap` takes `data` in its `_set`, `CanvasItem` the parameters of its shader (engine `6b1d992`, `modules/gridmap/grid_map.cpp:65-68`, `scene/main/canvas_item.cpp:687-694`). A list of such names or prefixes for each class with a `_set` would allow a warning. Reopen when users lose values after renaming a variable.
- `find_key()` of `Dictionary[T?, V]` for an object `T`. The engine gives null for a missing key and for a None key. Until then `tests/engine/containers.py` reads such keys without it.
- Scenes used as roots that the checks do not know as such (spec §6.6.1, §6.6.2):
  - autoloads that are scenes, and the paths that `change_scene_to_file()` and a MultiplayerSpawner name, which spec §6.6.1 checks as entries of their own. Such a scene counts as referenced by nothing, so it may lack a node that another scene has without an error;
  - for the node paths of a script, all but the main scene. The script check does not ask how a scene is used. So a scene also inherited may lack a node without an error, which the run-time check catches.
- The root of a scene that only GDScript uses as a root (spec §6.6.1). Is it a compile error when it lacks a must-assign export? GDScript can assign one after `instantiate()`. Now only the checks at run time look: at ready, or at a read before it.
- Another file reading a type from a `preload` constant (spec §6.6.3). The check of another file reads no resources, so `Visuals.STYLE` of `pub const STYLE := preload("res://style.tres")` is a compile error there, asking for the type to be written. The declaring file's declarations should take the resource's type instead, as a subclass already reads its base's declarations with the resources. deck_builder_tutorial reads three such constants in four places, as `card_ui.BASE_STYLEBOX`. A struct field and a parameter written `style := preload(...)` go the same way.
- The errors about a struct's layout come from lowering (`struct_index` in `src/compiler/lower.cpp`): a struct of a script with errors, and a field typed by a resource, as above. They show at the start of the statement or function, as `3:1` for `func f(look: Visuals.Look)`, where the errors about a member show at the expression. A check that does not lower misses them, as the migration's with inflows. The checker should report them, at the type or the expression.
- A type that is reached through a value drops the value with all that it does (spec §2.3 point 5, §4.1.1 point 1). With `func mk() -> C` that prints, `mk().N.X` of `enum N { X = 6 }` gives 6 and prints nothing, and so do `mk().P.B` and `mk().P.A(n = 1)` of an enum with values, and `mk().In.K`, `mk().In.s` and `mk().In.g()` of a class `In` inside of `C`. `mk().K` and `var n := mk().N` do call `mk()`. In `lean/Front/Check/Program/Body/Expr.lean` a constant keeps the value directly before it (`behind a`), and before `X` stands a type. `through_value` in `tests/cases/ch4/order.pet` has the links with one step only.
- An empty literal that is copied into a container that has a type is refused with `untyped`: `a.append_array([])`, `a.assign([])`, `d.merge({})` and `d.assign({})`, with `a: Array[int]` and `d: Dictionary[int, int]`. GDScript takes them, and they can mean one thing alone (principle A2.3), while `a + []` compiles. The type of the source is a parameter of its own, and nothing tells it. How often projects write this was not counted.
- A track or synchronized property whose path leads to no node: a warning (spec §7.1.2). It goes with the warnings of spec §6.6.1.
- Members that animation tracks and synchronized properties name, unchecked for `@reflect` and existence (spec §7.1.2, §6.3.1):
  - through a path that leaves the scene storing it, as from an AnimationPlayer at its root;
  - after the first subname, on a resource of this language, as `health` in `Body:stats:health`.
- Animation tracks in an inherited scene. The checks read the `root_node` and the libraries of the scene's own layer only (`src/adapter/editor/scene_index.cpp:240-245, 295-307`). So a derived scene can miss an error or get a false one.
- Types of a C# class's members that are narrower than what is seen (spec §7.3.1):
  - an exported object property is `Object?`, as its class is only in the hint string;
  - a method's parameters and results have their native class, as the engine's generator drops the script class.
- An assignment inside a branch forgets the `None` narrowing of every level, the outer ones and sibling branches included (`Checker::forget()`). On dev `3deace9b` this refuses code with "Cannot return a value of type int? as int." (12-18). In `func g(a: int?, b: bool) -> int`, after `if a == None: return 0`, the `return a` here is refused for the assignment in the other branch:
  ```gdscript
  if b:
  	a = 1
  else:
  	return a
  ```
  Nothing on the `else` path assigns `a`, so by spec §3.7.1 it is still narrowed there, and the code is legal. It compiles when the first branch only reads `a`. The fix keeps the outer state per branch and intersects it where they meet. The rewrite of 0.6 fixes it, and the reproduction is an acceptance case of the new pipeline.
- In an inner class, a bare value naming an outer class's instance function is refused for want of an outer object. That holds even when the inner class's engine base has a method of the name. Bare-name resolution looks up engine members first (spec §2.3), and GDScript takes the engine method.
- A script without a path cannot take a method of its own struct as a value. The value names its class by the script's path. The verifier then rejects the module as an internal compiler error (`src/compiler/lower.cpp`, `struct_method_call`). A script made at run time in the editor, as by `PetScript.new()`, has no path.
- A GDScript class written by its autoload's name in a container type differs from the class written by its `class_name`. With `res://export_manager.gd`, a GDScript class `ExportManager` that extends Node, and an autoload `Export` of it:
  ```gdscript
  extends Node

  func f(a: Array[Export]) -> Array[ExportManager]:
  	return a
  ```
  This is refused with "Cannot return a value of type Array[ExportManager] as Array[ExportManager].", and so is the other direction. Returning an `Export` as an `ExportManager` compiles, and an autoload of a class of this language is not affected. By spec §6.6.2 an autoload's name in a type names the same class, so the two types are one (spec §2.6.2). The rewrite of 0.6 fixes it, and the reproduction is an acceptance case of the new pipeline (dev `3deace9b`, 12-18).
- A constant's error dropped by a tentative check. With no script at `res://missing.pet`:
  ```gdscript
  extends Node
  const Alias = preload("res://missing.pet")
  struct S:
  	var x := Alias.Hit.try_from(1)
  ```
  The checker reports nothing, and lowering then reports "Internal compiler error: the checker gave this expression no type." `Alias` is first checked inside the tentative check of the field's default (`Checker::named_type()`), which drops its error, and it is not checked again. With `try_from({})` only the empty dictionary's error shows. The code is illegal either way, but 0.5 spec §8.4 has a diagnostic give its reason, here "There is no script of this language at res://missing.pet.", which is what reading `Alias` in a function body gives. The rewrite of 0.6 fixes it, and the reproduction is an acceptance case of the new pipeline (dev `3deace9b`, 12-18).
- The type that a generic call or construction is wanted for does not reach an argument that leaves its type arguments out as well (spec §3.5.4). `None` and `[]` have no type there:
  ```gdscript
  enum Box[T] { Empty, Full(value: T) }

  func same[T](x: T) -> T:
  	return x

  func f() -> void:
  	var a: Box[Box[int?]] = Box.Full(value = Box.Full(value = None))  # untyped at `None`
  	var b: Box[int?] = same(Box.Full(value = None))                   # untyped at `None`
  	var o: int? = 1
  	var d: Array[int]? = same(o.map(func(x): return []))              # untyped at the lambda
  	print(a, b, d)
  ```
  A struct is like the enum. `argument` in `lean/Front/Check/Call.lean` gives an argument its goal.
- A type from another argument does not reach a call in either arm of a conditional expression, in `Some` or in an array literal (spec §3.5.4). The checker asks for the types of `a` and `b`. It also reports `untyped` on the lambda with no parameters in `make`. Writing `take[int]`, `maybe[int]`, `rows[int]` and `same[Array[int]]` makes all four calls compile.
  ```gdscript
  class Holder[T]:
  	pass

  func make_holder[T, U](f: func(T) -> U) -> Holder[T]:
  	return Holder[T].new()

  func take[T](h: Holder[T], x: T) -> void: pass
  func maybe[T](h: Holder[T]?, x: T) -> void: pass
  func rows[T](hs: Array[Holder[T]], x: T) -> void: pass
  func make[T](g: func() -> T) -> T: return g.call()
  func same[T](x: T, y: T) -> T: return x

  func f(c: bool) -> void:
  	take(make_holder(func(a): return a + 1) if c else make_holder(func(b): return b + 1), 1)
  	maybe(Some(make_holder(func(a): return a + 1)), 1)
  	rows([make_holder(func(a): return a + 1)], 1)
  	print(same(make(func(): return []), [1]))
  ```
- A literal that is looked for among items which want it in several types is `[unsupported]` (spec §3.2.4):
  ```gdscript
  func f(floats: Array[float], bare: Array) -> void:
  	print([1] in [floats, [1]])
  	print([1, 2.5] in [bare, floats])
  ```
  So is `Some` around a condition with `None` in it, among items that can be missing at different layers of `T?`, as in `Some(1 if c else None) in [deep, inner]` for an `int???` and an `int??`, or beside one item of an open type, as in `Some(v if c else None) in [x]` for `v: Variant` and `x: T??`. In `==` both compile.
- An order does not build a condition for more layers if no `None` is written in it, so `(1 if c else 2) < q` for `q: int?` is `no_operator` (spec §3.2.1). `([1] if c else [2]) < xo` compiles. `raised` in `lean/Front/Check/Operator.lean` leaves it out.
- `(1 if c else None) == Some(None)` is `mismatch` at the `None` in `Some`, which would need two layers (spec §3.2.3 point 1).
- Two parameters of one lambda that wait for one type parameter do not tell each other, even with a written type (spec §3.5.4). For `func two[T](f: func(T, T) -> int)` the call `two(func(x, y: int = 2): return y)` is `needs_type` at `x`.
- An inner generic call tells nothing while it waits for the parameter of the lambda around it, also if each type left would give the same result. For `func twice[T](f: func(T) -> T, x: T) -> T` and `func give[T](f: func() -> T, x: T) -> T` the call `twice(func(a): return give(func() -> float: return 2.5, a), 0)` is `mismatch`, as only the `0` counts. `a: float` helps. Spec §3.5.4 point 2 names operators and overloads alone (`7f988662` has the choice).
- Two lambdas with defaults whose results have no type in common can be reported as `[unsupported]`. With `func self_both[T](f: func(T) -> T, g: func(T) -> T) -> void` that is so for `self_both(func(a = o?): return [], func(b = 2.5): return b + 1)`, where `o` is an `int?`. The program is wrong either way.
- A type for the variable of a loop does not take off the layers that an item has more (spec §3.7.3 point 2). A layer that is empty has to be a `ProgramError`:
  ```gdscript
  func f(vos: Array[Variant?], deep: Array[int??]) -> void:
  	for x: Variant in vos: print(x)  # mismatch, and allowed by the spec
  	for x: int? in deep: print(x)    # [unsupported]
  	for x: int in deep: print(x)     # as it should be
  ```
- The scripts of a class with type parameters (spec §2.7.2 point 5). `Box[int]` and `Box[String]` have a script each at run time, as the spec asks, and the program cannot name them:
  ```gdscript
  class Box[T]:
  	pass

  func f(b: Box[int]) -> void:
  	print(b.get_script() == Box[int])  # no_value, and true by the spec
  	print(b.get_script() == Box)       # [unsupported], and false by the spec
  ```
  - No script stands above them yet that `Box` alone could be. The case "a generic class alone is one Script resource, and no object has that one" in `ch3/static-values.pet` waits for it.
- A constant key, a class or a `preload` that stands twice in a dictionary literal gives no error (spec §1.4.2): `{1: "a", 1: "b"}`, and `{1: "a", 1.0: "b"}` where the keys are `float`. The table of `tests/front/diagnostics.txt` has `duplicate` for it, whose text speaks of a name.
- A method of the engine that takes any number of arguments is `[unsupported]` as a value, as in `var g := node.call` or `emit_signal`. `ofEngine` in `lean/Front/Check/Read.lean` leaves it out.
- A method that takes a class above the one in the function type that is wanted, or gives one below it, is `[unsupported]` there, though the checker accepts it (spec §2.6.3 point 1). A static one is alike:
  ```gdscript
  class A:
  	pass
  class B extends A:
  	pass

  func make(x: A) -> B:
  	return B.new()

  func f() -> void:
  	var g: func(B) -> A = make
  ```
- A constructor and a method of a struct with any number of arguments are no functions yet: `var make := Bag.new` reports `[unsupported]` for `func _init(...xs: Array[int])`, and so does `var add := offset.add` (`forwardEntries` in `lean/Front/Check/Program/Body/Capture.lean`). A static method is one. `ch4/variadic.pet:147` waits for both.
- A function of several signatures is `[unsupported]` as an argument if another argument has to tell which one is meant (spec §3.3.3, §3.5.4):
  ```gdscript
  func apply[T](x: T, f: func(T) -> T) -> T:
  	return f.call(x)

  func f(xs: Array[String]) -> void:
  	print(apply(-3, abs))
  	print(xs.reduce(str, ""))
  ```
  `apply[int](-3, abs)` works. `value` in `lean/Front/Check/Taken.lean` sees only what the place says.
- A generic function, and the constructor of a class with type parameters, is `[unsupported]` as an argument if another argument has to tell its types (spec §2.7.2, §3.5.4). For `func applied[T, U](x: T, f: func(T) -> U) -> U` and `func id[T](x: T) -> T` that is so for `applied(1, id)` and `applied(1, Box.new)`. `applied(1, id[int])` works, and so does `[1].map(id)`. `decided` in `lean/Front/Check/Infer.lean` stops there.
- `is_typed()`, `is_typed_key()`, `get_typed_key_builtin()` and the like are `[unsupported]` for a dictionary that the engine cannot share, as a `Dictionary[Array[int], int]` (spec §6.1.2 point 3). They ask for the engine's type label, which such a table does not have, and no rule says what they give. The same methods of a `Dictionary[String, int]` work.
- `var g := d.get_or_add` is reported as `overload` for a `Dictionary[String, int]`. Spec §3.5.2 point 2 writes one signature for it whose second argument can be left out if the value type has a default, so it is a `func(String, int) -> int` with the last one optional. For a bare dictionary it is so. `src/ops/methods.txt` has two rows for the typed one, and only the shorter one asks for the default.
- As values these are still `[unsupported]`: `call` and `bind` of a function, `connect` and `disconnect` of a signal, methods of a `PackedScene[T]`, and what a type has, as `Mode.try_from`, `Task.delay` and `Task.all` (spec §3.3.3; `methodOf` in `lean/Front/Check/Read.lean`).
- A lambda in a method of a struct that uses `self` or a field is `[unsupported]`, as `return func(): return n + 1` in `struct S` with `var n: int` (spec §3.3.5; `lambdaHeads` in `lean/Front/Check/Program/Body/Capture.lean`).
- `const N := int.try_from(3)` is `not_const`, while `const N := Variant(3)` is taken. Spec §3.6.3 point 1 takes the conversions of the language itself where their arguments are constants, as long as no code of the program runs, so a struct with a default that is no constant stays refused.
- A script that is preloaded by the name of a constant is no type (spec §2.3 point 7, §3.6.3; GDScript takes it):
  ```gdscript
  const PATH := "thing.pet"
  const T := preload(PATH)           # preload("thing.pet") works

  func f() -> void:
  	print(T.K)                       # no_member
  	var x: T = T.new()               # undeclared
  ```
  `lean/Front/Decls.lean` settles the aliases before any constant is worked out.
- Two interfaces that ask for one method, one with a parameter of a type that has a form for the host and the other with `Variant`, are not merged. The second serves both (spec §2.1.3 point 2, §2.6.3 point 2):
  ```gdscript
  interface A:
  	func show(x: int) -> void
  interface B:
  	func show(x: Variant) -> void

  func f[T: A & B](s: T) -> void:
  	s.show(1)  # ambiguous_member
  ```
  `interface C extends A, B` is `parents_clash`. `serves` in `lean/Front/Check/Serves.lean` asks only for a subtype, where the check of an override also takes a conversion that leaves the host the same value.
- `for x in w` reports `not_iterable` for a class of GDScript with `_iter_init`, `_iter_next` and `_iter_get` (spec §3.7.3 point 1). What such a class declares is not known yet: `w.hello()` is `[unsupported]` (spec §7.3.1).
- Adding an unreachable arm with many fields after an already exhaustive `match` can turn the check from `covered` into `not_exhaustive` through `Large` (`lean/Types/Spec/Cover.lean`, `lean/Front/Check/Pattern/Cover.lean`). It matches spec §3.8 point 3's whole-`match` bound of 100,000 cases, so changing it to a prefix or unmentioned-constructor quotient updates the spec and `cover_iff` together.

## Runtime

- Godot's binary formats omit array and dictionary tags, including in the default export of text files (`6b1d992` `core/io/resource_format_binary.cpp:461-489,1826-1844`, `editor/export/editor_export_platform.cpp:1677`). A declared container can recover them, but `@export var raw: Variant` with `Array[int]([3])` comes back as `[3]` with element tag 0 in a `.scn`, tag 2 in a `.tscn`. Binary files made without the script's storage record cannot distinguish a bare array from one that had a tag when the member starts at `None` (§6.1.2, §6.5.1).
- Two type names in `ConversionError.message` and `WriteRefused` still differ from the compiler's spelling (spec §4.1.3 point 1, `src/library/type_name.cpp`). For a file without a `class_name`, keep the full path in the run-time message in both cases.
  - A class inside a generic class appears as `res://main.pet.Pool.Entry[int]`. The type argument belongs to the outer class, as in `res://main.pet.Pool[int].Entry`.
  - An anonymous enum appears as `res://main.pet.enum._0`. The compiler uses the first case, as in `res://main.pet.enum { Plain, ... }`.
- What `print` shows of a function, a signal and a task is not always its static type (spec §6.4.2). Core-E has one type for `async func() -> int` and `func() -> Task[int]` and for an enum of the engine and `int`, so the second prints as the first, and a `func(k: Key) -> void` as `func(int) -> void` (`function_type` in `src/library/type_name.cpp`). For the same reason a `Callable` made from a `func() -> int` passes `is func() -> Node.ProcessMode`, which should give `false` (§3.1.3 point 3). `print(went)` of a `signal went(n: int)` shows `Signal`, and a `Task[int]` shows `Task` (`shown_name` in `src/library/walk.cpp`).
- `T.try_from(v)` is `[unsupported]` where `T: ToVariant` stands for a signal, as in `same(told, v)` with `func same[T: ToVariant](x: T, v: Variant)`. No type of a signal can be written, so only an argument leads there. It needs `signal.from_raw`, which asks for the source, the declaration and `@reflect` (spec §3.1.3 point 3; `LATER` in `src/library/rows.txt`).
- Where GDScript hands a function of its own to a `cb: func(int) -> int`, the engine says `Cannot convert argument 1 from Callable to Callable`, since it knows the parameter by its kind alone. An error of this language could name the signature that is wanted, as `WriteRefused` does for a property. `Array` to `Array` reads the same.
- A property of the engine that can be `None` takes a freed object as `None` without an error, as in `owner = gone` with a freed `gone: Node`, and so does a nullable parameter. A parameter that cannot be `None` reports `ObjectFreed`, as `add_child(gone)` does, and so does `set("owner", gone)` (spec §6.1.1, §6.3.2 point 1). `Ops.Engine.needsAlive` leaves nullable arguments out.
- **A callback that the engine already holds can still crash Godot by following a freed object.** Run each example on a fresh node in the tree (Godot 4.8, `6b1d992`). The script can check a call when it queues it and the connections before it sends a signal. It cannot take a pointer back from the queue or from a connection that the engine invokes itself.
  - The argument goes away after the call is queued (outside the check in §6.3.2 point 1). Let the next frame run after each method.
    ```gdscript
    extends Node
    @reflect signal plain()
    @reflect func run() -> void:
        var enemy := Node.new()
        call_deferred("add_child", enemy)
        enemy.free()

    @reflect func queued() -> void:
        var enemy := Node.new()
        connect("plain", Callable(self, "add_child").bind(enemy), CONNECT_DEFERRED)
        plain.emit()
        enemy.free()
    ```
  - The first listener frees the argument of the second during delivery (`core/object/object.cpp:1325-1368`).
    ```gdscript
    extends Node
    @reflect signal plain()
    @reflect func run() -> void:
        var enemy := Node.new()
        connect("plain", Callable(enemy, "free"))
        connect("plain", Callable(self, "add_child").bind(enemy))
        plain.emit()
    ```
  - The engine sends a signal on its own after the argument has gone away (`scene/main/node.cpp:1471`). Start with a name other than `other`.
    ```gdscript
    extends Node
    @reflect func run() -> void:
        var enemy := Node.new()
        connect("renamed", Callable(self, "add_child").bind(enemy))
        enemy.free()
        name = "other"
    ```
- **An object can still be deleted while its own code runs, if a signal, `propagate_call`, `call_group` or `call_recursive` leads to `free`** (spec §6.2 point 3; Godot 4.8, `6b1d992`). The check for `call` and `Callable.call` (`now` in `src/library/handed.cpp`) does not follow these. Within a `_get` or a getter that `n.get("x")` runs:
  - `propagate_call("free")` deletes the node, and Godot then writes to its memory (`scene/main/node.cpp:2620-2637`). It should report `FreeRefused`.
  - `emit_signal("renamed")`, connected to `Callable(self, "free")`, is stopped by Godot itself, with two errors of the engine, and in debug builds only (`core/object/object.cpp:865-872`).
- A freed object for a property of the engine is refused before `_set` is asked if it comes by `set_indexed`, `call_group` or a signal, as in `n.set_indexed("owner", gone)`, though the hook might take it (spec §6.3.2 point 1). `set(...)` and `call("set", ...)` ask first (`check_write` in `src/library/handed.cpp`).
- A signal can be refused with `ObjectFreed` though the freed object would reach only a `Variant`, or nobody (spec §6.3.2 point 1). The check before a send (`src/library/handed.cpp`) runs no listener and no getter, and refuses where it cannot tell, as Godot could crash. None of these occur without a freed object. Let `enemy` be freed and `plain` be connected to `Callable(self, "add_child").bind(enemy)`:
  - `rpc("emit_signal", "plain")` and `rpc_id(...)` are refused also where the call only goes to others, after `rpc_config("emit_signal", {"rpc_mode": 1})`, or could not be sent at all. The settings of the node do not answer it. The engine keeps those that it read at the first call (`6b1d992` `modules/multiplayer/scene_rpc_interface.cpp:105-116`), and does not say when that was.
  - A signal that sends `plain` on is refused also where a listener before that disconnects `add_child`.
  - A connection with `CONNECT_ONE_SHOT` counts also when its signal is sent for a second time on the way, though Godot can have disconnected it by then. Godot gives out the flags alone, and they are the same where a later `CONNECT_REFERENCE_COUNTED` keeps the connection.
  - A signal can lead back to itself with other arguments each time, until a listener disconnects it. After 128 such returns the signal is refused if it can lead to a freed object at all.
  - A connection to `set_indexed` with a path of several names, as `other:root`, goes by the last one. It is refused if a class of the engine has a property of that name, though `root` may be a `Variant` of a script here.
  - A list with a freed object in it cannot be sent to `execute` of an `Expression`, whatever the expression does with it.
  - A connection that has a freed object bound for a `Variant` of an engine's method is refused, as with `set_shader_parameter` of a `ShaderMaterial`, since the engine can follow it there too. Those that only keep metadata, as `set_meta`, still get it (`meta` in `src/library/handed.cpp`).
- `call("set_indexed", "other:owner", v)` with a freed `v` sets the `owner` to null without a report, as a connection does with a path to a resource such as `other:texture`. `call("set_indexed", "owner", v)` reports `ObjectFreed`. Finding out what the path leads to would run its getters twice.
- A list with a freed object in it goes out as a copy where the engine keeps a call for later and a method of the engine could get the list, so that the call does not see what is written to the list afterwards. This is so if the engine takes the list apart for such a method, sends it on with `emit_signal`, or knows the method only later (`stays_with_script` in `src/library/handed.cpp`). With `connect("renamed", Callable(get_tree(), "call_group").bind("g", "update", list))` a script's `update` gets a copy too, as `ImageTexture` has a method of that name. The list stays the same one if no class of the engine has the name.
- **A freed object can still crash Godot where nobody can take its pointer away** (spec §6.1.1, §6.3.2 point 1; Godot 4.8, `6b1d992`):
  - It is inside a `Callable.create(v, name)` of GDScript, or bound to one of the engine's own from before it was freed, as in `Callable.create(sig, "connect").bind(c)`. The engine does not give `v` out (`core/variant/variant_callable.cpp:64-83`), so that the `Callable` cannot be made anew.
  - The engine itself reads it out of an array, a dictionary or the metadata, as an `Expression` with `add_child(items[0])` does.
  - It is a key of a typed dictionary that the engine copies by itself, as in `Callable.create(bare, "duplicate").call()` over a `Dictionary[Node, int]`. A debug build leaves the entry out with an error, and a release build follows the pointer (`core/variant/container_type_validate.cpp:53-77`, read and not run). `bare.duplicate()` is safe.
- `Callable.create(v, name)` over a `Callable`, a `Signal` or an `Array`, with a method that calls another one, as `call`, `emit` or `map`, gives a Callable of this library (`src/library/variant_method.cpp`), which knows its `v`. An extension cannot give the engine a method name (`6b1d992` `core/extension/gdextension_interface.cpp:139`). So `get_method()` is empty in GDScript, an error of the engine says `callable: ''`, and `==` with one that GDScript has made is `false`. In `.pet` the name is there, also behind `bind` and `unbind`.
- The check of what goes to the engine should become smaller (`src/library/handed.cpp`, about 1,550 lines, from 680). Which methods call another one, and where its name and arguments stand, is written in `Walk::forward`, and in part again in `Reach::expand` and in `check_method` of `signal_reaches`, which keeps sending fast. The three have to agree, or a freed object gets through. Make them read one description of each method, and compare by random programs with and without freed objects, as those found most of the slips.
- A signal hands a packed array in a read-only list to GDScript without a copy (spec §4.4.4 point 2). Let `list` be `[PackedInt32Array([1])]` and read-only, and `pair` be connected to `Callable(n, "callv")`. After `pair.emit("grow", list)`, where `grow` of `n` in GDScript appends to its argument, `list[0]` has two items. A call by name hands over a copy. All who hear a signal get the same list, so it cannot be exchanged for one of them.
- A write by name to an engine property gives no report when the property is read-only (`set("multiplayer", x)`) or the value does not fit (`set("process_priority", x)`), with `x: Variant = "a"`. Both should report `WriteRefused` at the `set(...)` (spec §6.3.2 point 1).
- A peer beyond 32 bits sends to everyone: `hit.rpc_id(1 << 33, 1)`, `rpc_id(1 << 33, "hit", 1)` and `Callable(n, "hit").rpc_id(1 << 33, 1)` all go out as `rpc`, as the engine cuts the number off to 0 (`_rpc_id_bind`, `scene/main/node.cpp`, `6b1d992`). Spec §6.2 point 2 has it refused before. The dumped API gives no width for this parameter, so it needs a line in `src/compiler/binding_metadata.txt`, and `callable_rpc` in `src/library/byname.cpp` a check of its own.
- GDScript cannot send through a method that it reads from an object of this language: `enemy.hit.rpc(7)` ends with `Nonexistent function 'rpc' in base 'Callable'`, while `enemy.rpc("hit", 7)` and `Callable(enemy, "hit").rpc(7)` send. Spec §6.3.2 point 1 has the read give a Callable that belongs to the script instance, and an extension has no way to answer `rpc` for one (`GDExtensionCallableCustomInfo2`, `6b1d992`). Whether a method with `@rpc` gives the engine's own Callable instead waits for the owner.
- `set_indexed("level", x)`, `call("set", "level", x)`, `callv("set", ...)` and `Callable(n, "set").call("level", x)` report `WriteRefused` at the declaration of the member, as spec §6.3.2 point 1 names only the `set(...)` and has what the engine writes there. The line of the call would say more to whoever wrote it. Reopen when someone looks for such a write in vain.
- If a member initializer or `_init` installs a script of another language while Godot is attaching a Petrichor script, the adapter detaches that last instance and reports the failure. Keep it if the engine ever lets an extension return the instance already on the object without running its `_init` twice. `Object::set_script` overwrites it with the return value, and `object_get_script_instance` gives only extension data for the requested language (`6b1d992`, `core/object/object.cpp:1068`, `core/extension/gdextension_interface.cpp:1583-1599`).
- Where the engine puts a script on an object, the class starts after its script instance is there: `_instance_create` binds, and `C.class.attach` starts the class. So `r is Starts` is `true` in the `_static_init` of `Starts`, and a script that it puts on `r` stays there in place of `Starts`. `C.new` starts the class before there is an instance (spec §5.1.2 point 2), and by that order `r` would end with `Starts`. For the engine §5.2.1 point 1 only has the start before the first values. No memory is at risk either way. Settle the text first; the case with `_static_init` in `tests/cases/ch5/swap-in-init.pet` takes both results until then.
- `@onready` values of a class without `_ready` come later than with one. `@onready var playing := is_playing()` in a script on an `AnimationPlayer` with an `autoplay` is `true`, and `false` once the script has `func _ready() -> void: pass`. GDScript has `false` both times. The engine calls `_ready` of a script without one too, before the native class starts to play (`6b1d992` `core/object/make_virtuals.py:1-10`, `scene/animation/animation_player.cpp:153-158`), and `call_func` in `src/adapter/pet_script.cpp` returns there, so `get_ready` waits for the notification. Spec §5.1.1 point 2 has it so in words and gives no reason (`lean/Basis/Claims/S51.lean`). Settle the text first.
- A class whose static set-up waits for a thread that uses the same class never gets ready, and the game stands still without a report: `static var n: int = start()`, where `start()` starts a `Thread` on a static method of the class and calls `wait_to_finish()`. GDScript gives 1. `ensure` in `src/adapter/statics.cpp` knows only which class a thread waits for, and not that a thread waits for another one. Spec §5.2.2 point 3 looks for circles that are known at run time and does not say which waits those are (`lean/Basis/Claims/S52.lean`).
- What an object held can go late. With `var a := [Keeps.new(), Keeps.new()]`, where each has a member whose `_notification` adds 1 to `Count.n` as it goes, `a.clear()` and then `print(Count.n)` give 0, and 2 in GDScript. `k = None` does the same. The members wait for the next request or entry (`enqueue_retired` in `src/adapter/runtime.cpp`), and a read of a static variable is neither. Spec §4.3.1 point 2 releases an old value at once, and §5.3.6 point 2 lets what cannot run inside the engine wait for the next safe place, without saying which places those are.
- Two threads can crash Godot if one releases tasks that wait for a signal of the engine, or for one with `@reflect`, while the other frees the sender, which spec §5.3.6 point 2 allows. With 4 threads that release 40 waiting objects each and 2 that free the 40 senders, 2 of 10 runs ended in a crash or stood still (Linux, 12-30, before and after `e390c13f`), and others reported `Nonexistent signal`. Signals without `@reflect` had no such run. The same program in GDScript crashed in 10 of 10. `Wait::disconnect` in `src/adapter/runtime.cpp` hands the engine a pointer that the other thread is deleting, and an extension cannot hold a Node. For a sender with a script, a lock that `close_root` takes too could keep it there until the wait is disconnected.
- Stopping a deep tree of tasks takes time by the square if something that each of them holds starts another task as it goes: 5,000 levels take 52 ms and 20,000 take 786 ms. Whatever closes moves `seal_epoch` in `src/adapter/runtime.cpp`, and the search for the next leaf starts from the top. Without those tasks 40,000 levels take 26 ms. Reopen if a real project has such trees.
- A task that is stopped by a release still starts a child: where the destructor behind `guard = None` cancels the running task, `var t := child()` in the next line runs `child` up to its first call. A closed owner takes in no child (spec §5.3.2 phase 1). `Runtime::start` in `src/adapter/runtime.cpp` does not ask whether the owner is closed. The text does not say whether the task stops there or reports an error (`lean/Basis/Claims/S53.lean`, 5.3.2.1b).
- A signal without `@reflect` does not hold its sender while it is sent. With `var s := bell.unwrap().rang`, a first listener that lets go of the last reference to `bell` destroys it at once. The others are still called, one with `CONNECT_APPEND_SOURCE_OBJECT` ends with `HoldRefused`, and a task that waits is `Cancelled(2)`. With `@reflect` and in GDScript the sender stays to the end (`6b1d992` `core/object/object.cpp:1320-1322`). `emit` in `src/adapter/signal.cpp`. Spec §5.3.5 needs a sentence first.
- `set_block_signals(true)` does not stop a signal without `@reflect`. With `@reflect` and in GDScript nothing is delivered, and one-shot connections and waits stay for the next time (`6b1d992` `core/object/object.cpp:1256-1259`). `emit` in `src/adapter/signal.cpp`. Spec §5.3.5 says that both kinds of signal behave alike and does not name this one.
- `print(await g().settled())` with `async func g() -> void` shows `Finished(())`, where spec §6.4.2 has `Finished` (`src/library/walk.cpp`).
- Two errors with a script that is replaced stand at no line of the program, where spec §4.1.3 point 1 has a declaration: the `BindingTerminated` of `s.call("new")` for an `s: Script` whose `_init` puts another script on, and that of a script which is replaced while it is put on, by an object that the one before it lets go.
- A copy that is refused with `RequiredMissing` (spec §4.5.1, §6.6.3 point 1, `Copying` in `src/library/item.h`):
  - In a container it goes before the error is reported, so the `NOTIFICATION_PREDELETE` of the copy runs first. `res.duplicate_deep()` has the right order.
  - A failed delivery has the same order of events. `object_deliver` in `src/library/values.cpp` releases the object before returning the error, so `NOTIFICATION_PREDELETE` runs before `BindingTerminated` from `Swaps.new()` when `_init` replaces the script, or before `RequiredMissing` from `scene.instantiate()`. Report the error first (spec §4.1.3 point 1).
  - If its resources refer to each other in a circle, it is never released, as nobody has it to break the circle.
  - What a setter in GDScript copies or gives a script while Godot copies is taken for a part of the copy, so one that lacks a value and is kept refuses a copy that lacks nothing. Code of this language is told apart.
- With `DUPLICATE_INTERNAL_STATE`, `Node.duplicate()` also copies properties without `PROPERTY_USAGE_STORAGE` (`6b1d992`, `scene/main/node.cpp:3114`). For an unwritten `@export @late var level: int` it writes `null` to the copy and gets `WriteRefused` (spec §6.5.2 point 2).
- `var_to_str(o)` writes every property with `PROPERTY_USAGE_SCRIPT_VARIABLE` even when it lacks `PROPERTY_USAGE_STORAGE` (`6b1d992`, `core/variant/variant_parser.cpp:2098`). With an unwritten `@export @late var level: int`, `str_to_var` then reports `WriteRefused`.
- `PackedScene.pack()` skips a `Node?` set to `None` because a property with the node type hint must give a path to be saved (`6b1d992`, `scene/resources/packed_scene.cpp:970-979`). An `@late` member comes back empty. For a required struct with a field `to: Node?` without a default, `instantiate()` reports `RequiredMissing`. Removing the hint would save the value but lose the inspector's node picker (spec §6.5.1 point 4).
- `n.get("level")` gives `null` where `n.level` gives 5, if a class overrides the accessors of its base with some that keep the value elsewhere: `@export @late var level: int: get = read_level, set = write_level`, where both use `level` in the base and `kept` in the derived class. The accessor of the base counts as one that reads the member's own place (spec §2.2 point 4), which stays empty, so `pending` in `src/adapter/exports.cpp` does not ask the `get`. For the same reason the member is neither stored nor copied.
- A resource that comes with a copied node or with an instance of a scene is not asked for its values: `node.duplicate()` copies what stands in a property with `PROPERTY_USAGE_ALWAYS_DUPLICATE` (`scene/main/node.cpp:3129`, `6b1d992`), as `TextEdit.syntax_highlighter`, and `instantiate()` one with `resource_local_to_scene`. A required member that is not stored is `SlotEmpty` where it is read. The spec names only the nodes.
- A struct or a case with a payload goes after what its last field has made on the way, and by spec §4.3.1 point 1 it goes before, as it is made later. An array that is written out has the right order.
  ```gdscript
  # `size()` takes an Item and gives an int, and `by_struct()` takes the struct Duo.
  by_struct(Duo(a = Item.new("f"), n = size(Item.new("t"))))  # drop t, drop f
  ```
- A static container whose items are of a class of this language leaves an object at exit, even when it is empty again or was only read: `static var host: Array[Other] = []` with `class Other extends RefCounted`, and a function that prints `len(host)`. `Array[Gradient]` leaves none. `static var one: Other?` that still holds an object at exit leaves two. `static var one: Script = Other` leaves one if the file is loaded by itself, and none in a project. The cause is not looked into.
- Check shutdown when a resource cycle goes only through a nested class or a struct in the same file. Compare release and the values visible during `NOTIFICATION_PREDELETE` with the direct and indirect cases in `tests/exec/project_build/closing_circle`. Also check a reload while a task is suspended (§6.6.3).
- Bindings of this library on objects that outlive it. The engine frees GDExtensionManager, ResourceUID, IP, Time and the GDExtension objects only after it has closed this library (docs/engine-facts.md), so `free_bindings_left()` (`src/adapter/register_types.cpp`, `a664ae90`) frees this library's bindings on the singletons recorded by instance ID at the last level initialized, and on the GDExtension objects. Left (12-17):
  - a singleton registered after that record, as by `Engine.register_singleton`;
  - any other object that has a binding of this library and lives past the unload, such as a leaked object, which the engine frees only in `ObjectDB::cleanup` (`core/register_core_types.cpp:493`, `6b1d992`);
  - the fix at the root: `is`, `as` and the other ways code of this language takes an engine object as an Object without making a binding. Its cost in speed is not measured yet.
- When the `_init(...)` that `new(...)` calls with arguments is a program error, the chain ends, but the object already sits in a temporary (spec §5.1.2). A RefCounted one is released with the frame without first losing its script instance, and a Node is not freed. GDScript frees both (`modules/gdscript/gdscript.cpp:195-203, 241-246`, `ed1daf0`). The initializers' and a bare `_init()`'s errors already free it (`discard()`, `src/runtime/method_callable.cpp`).

- A struct method taken as a value binds the class image of its creation (`src/runtime/method_callable.h`, `StructMethodCallable`). After a hot reload it still runs the old body, unlike spec §6.6.3.
- Comparing and hashing a struct, a payload enum or `T??` uses the raw object id of a nested `T?` field. A freed object there does not compare equal to `None`, though it does at the top level (`src/runtime/values.cpp`).
- GDScript that reads a constant's Array or Dictionary can change a packed array in it (spec §4.4.4). Corpus v3 has one such constant among 25,727 constant Arrays and Dictionaries, in a test. Seen on 0.5 and not tried on the rebuild. A key goes the same way (seen on the rebuild, 12-30): what `Expression` reads from a bare Dictionary is the packed array that the table holds, so a change of it leaves a key that nobody finds.

  ```gdscript
  var d: Dictionary = {PackedInt32Array([1]): 1}
  var e := Expression.new()
  e.parse("x.keys()[0]", PackedStringArray(["x"]))
  var p := e.execute([d])
  if p is PackedInt32Array: p.append(2)
  print(d, " ", d.has(PackedInt32Array([1])))  # { [1, 2]: 1 } false
  ```
- A Task of another result type is described by its class alone, as in "expected CoroutineTask, found CoroutineTask".
- A class that cannot be loaded, or whose script has errors and no image in use, is named by its path in program errors also in a file with a class_name, as `res://a.pet::Plain`, where the others write `A.Plain`: its class_name cannot be read then. These are `Cannot load %s, which types the container.` (`element_script` in `src/runtime/values.cpp`), `%s cannot be loaded.` (`static_variable` in `src/runtime/vm.cpp`), `Cannot construct %s: it has errors.` without a linked image (`new_object` in `src/runtime/vm.cpp`), and `%s cannot be constructed: it has errors.` and `%s has errors and cannot be instantiated.` (`_new` and `_instance_create` in `src/adapter/pet_script.cpp`), where the last good image may hold a class_name since changed.
- Program errors write an object of a GDScript inner class as its engine class and its script's language, as `RefCounted (a GDScript without a path)` (`objects_description()` in `src/runtime/values.cpp`), so two inner classes of one file read alike. It is a known limitation (owner, 12-15): such a script has no path and no class_name, and no bound method gives the name that GDScript's own errors write, as `RefCounted (Circle)` (engine facts). It waits for the engine to give that name. Searching the constants of the outer scripts that can be reached is not taken: it would name only the inner classes whose outer script has a class_name or was referenced from this language, and leave the rest as they read now. The inner classes of a migrated file are classes of this language and have names.
- An error about a wrong item in an array or a dictionary does not say which item it is (spec §6.1.2 point 1). With `enum State { OFF, ON }`, `@reflect var states: Array[State]` and an `xs: Array[int] = [0, 27]`, `set("states", xs)` reports only `WriteRefused (member states: Array[State] takes no Array)`. A signal reports `CallArgs` with the name of the listener. `Array[State].try_from(xs)` says `$[1]: expected State, found int 27`. A call by name can tell the engine no more than which argument is wrong (§6.3.2 point 1), so §6.1.2 has to ask for the place only where the language itself reports the error.
- The spec does not say how a key is looked up through a bare dictionary whose table has a type for its keys. §6.1.2 point 2 has it only for a write, and §4.4.4 point 1 leaves the lookup to Godot, which cuts 1.2 to 1. The runtime converts the key as for a write and takes one that does not convert as missing, so `bare.erase(1.2)` no longer erases the entry of 1. The text has to say so or say otherwise, and then the reasons in `lean/Basis/Claims/S61.lean` for `经裸容器写入时` and for the two empty keys.
- Erasing a freed key from a typed dictionary makes the whole table anew, as Godot lets nobody erase such a key. A loop that clears 100 of them from a `Dictionary[Node, int]` takes 2 ms, 400 take 64 ms and 1000 take 0.8 s (Linux builder). In a dictionary without types 1000 take 0.5 ms.
- An empty object of the engine, as `sprite.get("texture")` gives without a texture, goes into an `int?` only in some places. `for n: int? in [v]`, `assign()`, `append_array()` and `callv()` of a function take it as `None`. A call by name, `set()`, `try_from()` and a signal refuse it. A `Variant` with it is as empty as one with `null` (spec §3.1.1 point 3), so all of them should take it. §6.1.2 point 1 speaks of `NIL` alone and has to name both.
- A scene with another root comes in as a `PackedScene[T]`. If the root of `v` is a `Node2D`, `v as PackedScene[Sprite2D]` gives `None` and `try_from()` an `Err`, but a call by name, `set()`, a signal and an `Array[PackedScene[Sprite2D]]` take it, and only `instantiate()` reports `SceneRoot`. The value has to satisfy its type at the entry (spec §6.1.2 point 1), and what a scene is should not depend on how it is asked. §6.6.3 point 1 names only `is` and `as` and has to name the entries too. Try first what a scene says of its root while scenes that refer to each other are loaded.
- Reading an empty container without an element type where a typed one is expected says only "Expected Array[int], found Array.". It should name the cause and the fix, as 0.5 spec §3.8's known limitation on untyped views explains: "found an empty Array without an element type, which resize() or a write through an untyped Array puts in. Resize or write through Array[Array[int]]."
- GDScript can pass an `async func() -> String` where `func() -> Task[int]` is expected. `.call()` then reports the mismatch only at the `await`, while `callv()` refuses at once. Read from the code, not run.
- `call()` by a name that is not `@reflect` fails without naming the method or the cause. It only says that calling `call()` failed.
- Ordering of arrays of engine types as spec §4.4.2 says. It differs from the engine's operators only with NaN: the spec decides by the first pair of elements that are not `==`, so a NaN there makes `<` false, where the engine takes elements it cannot order as equal and goes on to the next (engine facts).
- Range checks of ints passed through an engine method's value, as `f.call(x)` (spec §6.2). The value is the engine's Callable, which converts without them.
- At exit, Godot 4.8's GDScript also takes its script off every object still alive, which frees what a leaked object's members hold (`modules/gdscript/gdscript.cpp:2272-2296`, `c51ff06e8`). This language does not, as its leak report at exit (0.5 spec §6.7) lists those instances later. So on 4.8, Ring's leaked consumables keep their scripts and `consumable_info` resources in use, which GDScript frees; Ring's `reset()` frees them by hand meanwhile (`tests/engine/ring/breakout/scenes/managers/breakout_manager.pet`). Matching 4.8 means taking the report before the scripts come off, which changes what it lists.
- Destruction order of `LambdaCallable` at exit when `WorkerThreadPool` holds unclaimed tasks (`main/main.cpp:5268, 5295`, `core/object/worker_thread_pool.cpp:855-880`, `ed1daf0`). Add an engine test and verify teardown.

## Editor

- The project list still registers `class_name Pool[T: Node] extends Node2D` as a global class (§2.1.1 point 6). With `class_name Timers extends Pool[Timer]`, dropping a Timers node onto `@export var pool: Pool[Timer]?` works because that list contains Pool. When removing that registration, resolve the native base of Timers and use the nearest registered base for the inspector hint (`script_header.cpp`, `Exports.globalName`, Godot `6b1d992` `editor/inspector/editor_properties.cpp:3242-3254`, `editor/editor_node.cpp:6094-6112`).
- In the editor a `.pet` script has no methods for the engine (spec §6.3.2 point 2). For `@reflect func hit(n: int = 3)` on a node, `get_script_method_list()` is empty and `has_method("hit")` is `false`, also after a build, where the same `.gd` gives `hit` with `[3]` (run at `0f22aeac`). So `hit` is not among the methods to pick for a signal, and a method track of an animation takes no key for it (`6b1d992`, `editor/scene/connections_dialog.cpp:407`, `editor/animation/animation_track_editor.cpp:6151`). `PetLoader::_load` in `src/adapter/pet_script.cpp` reads only the header of the source there, which has the signals. The background check now brings a script's exports to the editor (`src/adapter/editor/inspector.cpp`), so its methods can come the same way. The placeholder there answers no question about methods yet.
- The inspector's placeholders in an instance each look through the nodes of its scene as they come into the tree (`read_layers()` in `src/adapter/editor/inspector.cpp`), so the time grows with the square of their number. An instance with 800 scripted nodes opens in 35 ms and one with 1600 in 104 ms, where GDScript takes 17 and 35 ms (Linux builder, 12-30). An index of each scene's nodes by their paths would do.
- Tool code that reads an instance outside the tree can get the script's default where the game has the base scene's value: the base stores `rolled = 9`, the derived scene `rolled = null` for an `int`. In the tree it is 9. Godot reads properties before it gives the root the derived scene's path, and the placeholder looks for the base only once (`resolve_pending()` in `src/adapter/editor/inspector.cpp`, 12-30).
- Mark missing required exports in both the scene tree and the inspector as a scene is edited (§7.1.2). Allow clearing and filling them in steps and starting a test run.
- `pet migrate --dry-run fluid_text_adventure/actions.gd` on corpus v3's godot-fluid-hierarchical-task-network grows its headless editor by about 1 GB a minute without end, with the editor library of `3a36c8e3` and with that of the branch for load cycles alike (official 4.8, 12-16). Stopped at 4-5 GB; the cause is not looked into. The file's static variables hold lambdas typed `Callable`.
- Renaming through binary `.scn` and `.res` files, by an engine resave of `PackedScene._bundled` (design-notes). Until then such a reference refuses the rename. Done when someone asks for it.
- A rename with a scene part writes the scene files and reloads the open ones that show their nodes, which clears their undo histories. An open scene with unsaved changes is saved first (architecture §2.3).
  - An open scene could take the change through its own history, as the editor rewrites NodePaths. Its nodes would first need the scripts' new exported properties.
  - Closed scenes and resource files have no unsaved form in the editor.
- Undoing a refactoring adds a step to a tab edited after it, which keeps that edit (architecture §2.3). Ctrl+Z there then undoes that step in that script alone. The refactoring's text comes back in the tab, unsaved, while the files stay undone.
- A refactoring in Godot that changes a script the LSP client has unsaved changes to is refused (architecture §6.5). The server cannot save the client's text. Should it instead write the file and leave the conflict to the client?
- Member names in the `advance_expression` of AnimationTree transitions. Find references and rename do not see them, so a rename breaks the expression silently. They are expressions evaluated at run time, not a literal-name position of spec §7.1.2. Corpus v2 has 447 in 63 files. Candidates: list them as unchecked candidates, or parse the expression and check it as the spec checks literal names.
- An icon for `.pet` scripts, plus a standalone mark and an organization avatar before 0.9. The release notes of 0.1 ask reviewers what the script icon should be.
- The VS Code extension goes on the Visual Studio Marketplace and Open VSX at 0.9. Until then it has no publisher, so its ID is `undefined_publisher.petrichor`, and each GitHub release carries its `.vsix`.
- Check first import and immediate editor exit on Godot builds with the documentation shutdown change (godot#126531, `f83f47d10e`). Try a fresh cache and a cache from a different build. Compare both with the first scan and reopen in `tests/exec/cold.py` before changing the first scan's 60-frame wait (godot#111048).
  - Fresh copies of the acceptance project with this branch, official 4.7.2, 11-30: the first `--import` crashed in 3 runs of 3, and the first `--export-release` wrote the game and crashed in 2 of 3. With `--frame-delay 800` the imports exited 0 in 2 of 2.
  - After the .NET editor wrote the cache, a run as `pet` starts it on an imported project crashed in 3 of 3, and so did an `--import` of an imported project without the addon. With their own build's cache, both exited 0 in 2 of 2.
- On Windows, a Godot editor opened while another process has the project open, such as the headless editor of a `pet` command or of `pet lsp`, loads this extension only in its first scan, as any editor does on a project's first opening (engine-facts.md). That scan has dropped this language's global classes, so the autoloads and plugins made next load without them. An editor with a window asks to restart once that scan has ended, and the editor it restarts into loads this extension as it starts, also while the other process stays open; a headless one runs no `pet` command (`PetEditorPlugin::loaded_late`). The engine disables in memory the enabled plugins whose scripts failed, and the next save of the project's settings wrote that into `project.godot`, which a restart did not undo: wutw lost godotsteam and wutw_exporter (12-17). The editor now puts them back in the list once the scan has ended (`PetEditorPlugin::restore_plugins()`); enabling or disabling a plugin in that session still writes them as disabled. `pet` no longer starts an editor beside another on Windows.
- What a headless editor that loaded this extension late says (`LATE_HEADLESS` in `src/adapter/editor/pet_editor_plugin.cpp`) names one cause, another Godot process holding the copy of the library. A fresh project whose `.godot/` does not list Petrichor yet, opened straight with `--petrichor-build`, gets it too, as the differential group's projects did before `019373d8` (12-17). `LATE_EDITOR` names both causes. `pet` imports such a project first.
- Hand-try H11 (12-17, on 0.5's candidate; `local/work/hand-tries/h11/report-1.md`) saw, without blocking the release:
  - the warning starts with the source path of this library, as `WARNING: src\adapter\editor\pet_editor_plugin.cpp:287 - `;
  - it names two causes, and the user could not tell which one applied, nor what ".godot/ did not list Petrichor yet" means. Both now take the same restart, which a dialog asks for without naming the cause;
  - a compile error converting an int to an enum of a file without `class_name` says to write `res://x.pet.State(x)`, where its quick fix writes `X.State(n)` through a constant that preloads the file;
  - hovering an override shows the types it takes from the method it overrides only once the script is saved.
- The branch `service-history` (`cd8706b0`) reads a GDScript class as unread when the engine lacks a function its source declares, by name (`92190687`, `cd8706b0`). Merged instead was the check by presence (`f2eaf84f`, `95b3841a`). On wutw it found 7 more half-compiled classes, each with a compile error in the editor's log. It read a class as unread after a function was added to its `.gd`, while the service read the old compile: the headless service recompiles changed GDScript since `3a73384d`, but a graphical editor does not while the script is open in a tab and the window has not had focus again (12-17).
- For 0.6: the headless service that stays between commands and yields to an editor opened later. On Windows such an editor loads this language late while the service runs, as above. Both processes also write the same `.godot/`. Without it each command opens the project again: 2.6 s for the generated project of 1000 scripts, about 7 s for tanks-of-freedom-ii (Performance).
  - First a probe: what the analysis lacks in a process started without `-e`, which loads the library without the copy.
- After a save, check the whole project and send the diagnostics of every file with errors, as gopls does. The server now sends them for the files the client has open (`LspServer::step()` in `src/adapter/editor/lsp_server.cpp`). Turn it on once a whole-project check is fast enough; measure it on the generated 1000-script project first.
- The hints of the spec other than `unused_ignore`, as the one on a redundant `as` (0.5 spec §5.3). None is implemented.
- The warnings of 0.5 spec §6.7:
  - a lambda capturing self stored in a member of self, a signal connection or a container;
  - two RefCounted classes referring to each other through strong fields;
  - a node from `new()` or `instantiate()` that some path neither adds to the tree, returns, stores nor frees;
  - a node that `remove_child` removes and some path neither stores nor frees.
- When lints are added, consider a hint on an exported property whose setter syncs a node. Its initial value goes straight to storage, not through the setter (spec §5.1.1), so `_ready` should sync it once.
- The warnings of spec §6.6.1, §6.6.2 and §7.1.2:
  - a literal `get_node_or_null` path that no scene has;
  - a scene that nothing references lacking a node that another scene has, or a value for a must-assign export. Neither gives a diagnostic now. The scene checks pass on no warnings: `Analysis::check_scene` checks without them, and the build, the editor and LSP sessions show only its errors;
  - writes to a resource known to be shared.
- The error explaining why a GDScript file cannot extend a class of this language (spec §7.3.1).
- The quick fix of 0.5 spec §7.2 for a `$X` that no scene has: store the node in a typed member where it is added, as `var tetromino: Tetromino?`. No fix is offered now. The places that add the node are not known to the check.
- Lints are to be checks in the checker, sharing the warnings' diagnostics and `@warning_ignore` (spec §7.1.2), not a pass of their own. Split them out only once the checker grows hard to maintain for them; a new pass is the owner's decision.
- The conversions of whole numbers that nobody writes are to become an error: `int` and an enum to `float`, and `Vector2i`, `Vector3i`, `Vector4i` and `Rect2i` to the ones with `float`. No warning comes before it, as migration writes `float(...)` and `Vector2(...)` by itself (owner, 12-30).
  - Arithmetic is no conversion: `n * 0.5` is an operation on an `int` and a `float` (owner, 12-30), and so is `cell * 0.5`. `min(n, x)` gives back one of its arguments, so they have one type. §3.5.1 says so of arithmetic. §3.5.3 still gives `min(n, x)` a `float`, which holds as long as the conversion does.
  - In this order:
    1. The rule for a number that is written, `var x: float = 1`: spec §3.2.1 has it. The checker still converts the `int`, which gives the same values, and has to stop before the error comes. The rule leaves about 5,300 of 69,299 places in corpus v3, and 3,301 of these are arithmetic.
    2. The fix, from the checker's own conversions, as the last step of migration. It writes `float(...)` around the whole expression: `n / 2` becomes `float(n / 2)`, as `float(n) / 2.0` is another number. A prototype took 162 conversions out of the three games in one round, those in arithmetic among them.
    3. The error, before 0.6 is out. Later it would need an edition for the projects that are there by then.
- When lints are added, consider a hint on ordering arrays whose elements can be NaN. GDScript's results differ there (spec §4.4.2).
- When lints are added, a warning on a method that overrides a `pub` method without writing `pub`, for projects that want visibility written everywhere (spec §2.4). Such an override is `pub` unwritten (owner, 12-16).
- When lints are added, a warning on a string in single or double quotes that spans lines, for projects that want such strings in triple quotes (spec §1.3.2). The owner (12-16) leaves what a project wants to forbid to lints.
- A string left without its closing quote goes on to the next quote (spec §1.3.2), so its errors stand far below it. Where a string over several lines is followed by an error in the line it ends in, the parser could instead report one missing quote at the end of the string's first line. Statements of 2,000 correct corpus files cut in the middle of a string (12-23): 3,225 of 3,835 texts have an error outside the statement, up to 924 lines away.
- With the lints, a warning on code that relies on the order of side effects between an assignment's target and its right side (spec §4.3.2, design-notes). Also on a call that changes a variable its expression read before it (spec §4.1.1).
  - Examples are `next_slot().value = compute()`, whose calls run in another order in GDScript, `arr[i] = next()` with `next()` assigning `i`, and `items[f()] = b` with `f()` assigning `items`.
  - The owner (12-09): a literal whose later element changes what an earlier key read gets this warning. With `a` holding `[1, 2]`, the first key of `{a: 1, a.pop_at(1): 2}` is `[1]`, as the literal is built after its elements (spec §4.1.1).
- With the lints, if it can be found, a warning on a callback of `map()`, `filter()`, `reduce()`, `any()` or `all()` that changes the length of the array it runs over (spec §4.5.1). In GDScript such a callback crashes `map()` and `filter()`.
  - It needs a rule in the spec and a count of its noise in the corpus first. Corpus v3 has no confirmed case of the last kind (design-notes).
- When lints are added, consider a warning on names spelled as this language's keywords, such as `async`, or `None` as a value of a named enum (spec §1.3.1). They are legal but not recommended.
- When lints are added, a warning on a method named like a utility function, as GDScript's `SHADOWED_GLOBAL_IDENTIFIER` gives. A direct call of the name calls the utility function (spec §2.3). Of 13 first-party files in the corpus that call such a method directly, 12 mean the utility function.
- Compiled bytecode is checked against its own source only. A game run from the command line without a build keeps old bytecode. That happens after a change to a scene or to a script it uses. Only the runtime checks (signatures, `$X` classes) then catch the difference. The analysis knows what each script read, but keeps it only in the editor's memory (architecture §2.1).
- The check of stored values sees a resource file's containers after the engine converted them to the member's type, as the scene index loads the file. When the conversion fails, the engine prints an error and leaves an empty container, which the check does not see; nor does it see a conversion that loses a value.
- The scene index merges an inherited scene's overrides by path (`read_scene` in `src/adapter/editor/scene_index.cpp`). Since 4.6 the engine finds them by `unique_id` after a base scene renames a node (`scene/resources/packed_scene.cpp:286-299`, `ed1daf0`). So a check may report a false error until the inherited scene is saved again.
- An external resource whose edited flag is up but whose content Godot has not changed gets the notice that the disk replaced its unsaved changes, when its file changes on disk. The notice compares the resource with the changed file (`edited_resource` in `src/adapter/editor/editor_compat.cpp`).
- Completion of the names in strings that the checks read but completion does not offer (spec §7.1.2). They are property names, as in `set_deferred("speed", v)`, members of other objects, as in `other.connect("hit", f)`, and the paths of `get_node("...")`.
- Completing a bare name takes about 75 ms in the test project, GDScript about 21 ms. Our check takes 19 ms of it. The editor spends most of the rest on about 2550 options. GDScript's list lacks about 470 editor classes.
- Declarations that are not pub show in the editor's help beyond their own file. The engine's documentation has no visibility (`core/doc_data.h:698-720`, `ed1daf0`). Keeping them to their own file needs support from the engine, to be sought later.
  - Structs, interfaces and inner classes have documentation classes of their own, which the whole project searches (`editor/doc/editor_help_search.cpp:113`).
  - Enums and members are listed on their class's page.
- The migration tool, one way (spec §7.3).
  - The survey [tool-migration](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/tool-migration.md) measures what the tool leaves in three games of corpus v1, by cause. Rerun it after each step and add its row. At `bbdd797` they leave 10.5 errors per 100 lines.
  - Scenes read fast, taken from the large projects (Performance). Each round on a game checks its whole project. A pass now holds what it loads, so a check of tanks-of-freedom-ii with its assets takes 17 s, from 47 to 50 s. Without the assets, as in the sparse corpus clone, each missing file is still a failing load in every scene that names it. Its migration dry run takes 90 s there, from 119 s.
  - Types inferred over the whole project and written down. Parameters, returns, members, locals, signal parameters and the elements of empty containers are typed, from code and from scenes. Left:
    - the calls from GDScript files outside the set, whose untyped arguments make a type's evidence incomplete;
    - an error of the candidate check at the range of another that is about a declaration elsewhere, as a value from a method not yet `pub` that does not fit. It withdraws nothing now. Taken as any other error, it would withdraw tanks-of-freedom-ii's `maps` and `online`, written `:= {}` and assigned what `read_json_from_file()` gives (`scripts/services/map_manager.gd:18, 21, 61-62`). Those are types a person would write, so it stays until a rule tells such errors apart.
    - a parent reached through a member or as a grandparent, or of a class without `class_name`, which `@parent(T)` from the scenes does not type. A member assigned `get_parent()` needs `@parent(T)` settled before the inference writes the member's type: jdungeon's `_target_node = get_parent()` (`components/behaviors/attackandwanderbehaviorcomponent/AttackAndWanderBehaviorComponent.gd:37`, `components/behaviors/components/aggrocomponent/AggroComponent.gd:54`) leaves 274 errors on such members. A grandparent, `@onready var parent = get_parent().get_parent()` in SonicWorldsNext's `Scripts/Player/State.gd:3`, is behind most of its 835 "Node has no …"; no annotation covers it. A parent class without `class_name` has no name for `@parent(T)`, as `Scripts/Objects/Capsule.gd` for `CapsuleButton.gd:14` there: 7 of SonicWorldsNext's 9 direct reads of the parent, which would need an alias constant, as the inference writes one for a type;
    - `resize()` on an array that the tool types, as `Array[int]`. GDScript fills the new elements with null, the typed array with 0, and the inference counts no inflow of null there. Whether it should is open: a variable's implicit null counts only when its type is a class.
  - The rewrites that the survey showed. Left:
    - A member that a concrete class lacks stays a compile error with no fix. Only on `Object` does the tool write access by name (`type_method_call` in `src/compiler/checker_calls.cpp`, `check_stmt` in `checker_statements.cpp`). The design before 12-11 offered two fixes there: access by name, and a cast to a concrete class. SonicWorldsNext's 835 "Node has no …" above meet it, through a grandparent. Should the tool offer either?
    - A null appended to a typed Array of a class or filling it, which the code uses as empty slots: abyssal-walker's `support_gems` (`scripts/core/gems/gem_link.gd:101`) and sourceofmana's `equipmentEffects` (`sources/actor/entity/components/Visual.gd:58`), 2 in nine games. `Array[T?]` holds them as GDScript does, but each read of an element then needs `.unwrap()`, and a place typed `Array[T]` refuses the array.
    - A class with a method named as one of `T?`'s, as `unwrap`, `expect`, `map`, `filter` or `or`. Once the tool writes a value of the class as `T?`, a call of that method binds to the method of `T?` without an error. Such a call needs `.unwrap()` before it. Count these method names in the corpus first.
  - Members that the scenes type and other files read stay unknown in tanks-of-freedom-ii, such as `map.camera` (72 reads), `ui.picker` (43) and `ui.radial` (33).
  - The report lists by-name access with names that are not literals, and `get_name()` on signals. Their members may need `@reflect` (spec §6.3.1).
  - Coroutines that go on in GDScript and end otherwise here. Spec §7.3.2 point 4 names the ones that a virtual method of the engine leaves behind, and point 5 asks for a report of differences in time in general. Not named, each with an answer of Godot in `lean/Basis/EngineTasks.lean`:
    - the object that waits is freed, and the coroutine of another object that it waits for goes on (`CallerGone`);
    - a listener, a method called by name or a coroutine that has ended leaves one behind (`EntryReturned`, `ParentReturned`);
    - the one that is waited for fails, and the one that waits goes on with null (`AwaitFault`);
    - another thread sends the signal, and the coroutine goes on there (`WaitWorker`);
    - a listener sends the same signal again, and the one that waits gets the value of the outer one (`WaitNested`).
  - In a dry run, which writes no `.pet`, a message that names a place of another file still gives the `.pet` and its line, as "has errors (res://Scripts/Global/Global.pet, line 156)" in SonicWorldsNext. The report's own places are those of the `.gd` files.
  - A class that stays in GDScript gives its enums as `Dictionary` constants. So a migrated file's `CharacterRegistry.CharacterType.X` is an error. In corpus v2, 18 of 50 sampled dot accesses on a `Dictionary` are such reads, of 7,009 in 53 games (migration-v2).
  - `@warning_ignore` above `class_name`, `extends` or an annotation of the class, which GDScript takes. Spec 01 §1.4.1 item 1 refuses it: an annotation of a member ends the head. 53 files in 5 projects of corpus v3 have it, 39 of them in godotwind and 11 in comedot. Leave the line out, or where it names a warning of ours write `@warning_ignore_start` instead, which may stand there. A file with nothing after the annotation, as Script-Splitter's `_POPGDScript_.gd`, needs the line left out too.
- Before 1.0, localize the items this extension adds to the code editor's context menu, "Find References" and "Format" (`src/adapter/editor/pet_editor_plugin.cpp`).
- A bottom panel listing the errors that keep the project from running, wanted in 0.3 or later. A click opens the file at the line.
  - Now the errors reach only the Output panel and a toast (`src/adapter/editor/script_compiler.cpp:62`).
  - GDScript compiles as the game loads, so its debugger shows them. C# opens its MSBuild panel on a failed build (`modules/mono/editor/GodotTools/GodotTools/Build/BuildManager.cs:51-56`, `ed1daf0`).
  - Consider a toast too when saving a scene breaks a script.
- The debugger's evaluator in a frame without an instance, as a static function's, resumes the game instead of answering, as in GDScript. The engine leaves its loop there; continuing it would be an upstream fix (`core/debugger/remote_debugger.cpp:553-556`, `ed1daf0`).
- The debugger's evaluator reads members through `Object::get`, so only `@reflect` ones, where the members panel shows all. Spec §7.1.2 sets no rule for what the evaluator reads, and what the debugger sees grants scripts no access by name.
  - Giving it the members with the locals that it asks for right after the frame's instance (`bdd783f9`, reverted) failed on 4.8. There the evaluator asks for the locals first and the instance last (`core/debugger/remote_debugger.cpp:549-613`, `3977c58c`). No call tells the evaluator from the stack's panel on every version, so it needs a change in the engine, such as members from the script language.
- Evaluating in the debugger loads every global class, which runs the static initialization of each. GDScript does the same.
- In 0.8, the call stack across `await` and deferred calls. Now a resumed frame or one run from the queue stands on whatever resumed or ran it. The frames waiting on its task could follow it, with their locals, then the line that started the first task; after a deferred call, the line that deferred it. The debugger's stack, error output and `ScriptBacktrace` all list the frames `PetLanguage` gives (`core/debugger/remote_debugger.cpp:483-494`, `core/object/script_backtrace.cpp:77-96`, `ed1daf0`). A signal connected with `CONNECT_DEFERRED` stays out of reach: the engine queues its call itself (`core/object/object.cpp:1288-1289`, `ed1daf0`). A frame without an instance meets the evaluator's problem above.
- Before 0.9, diagnostics and semantic queries that serve programs, not only the editor's interface. The agent evaluation that accepts them runs its first round once the lints land.
- Before 0.9, function times in Godot's profiler. The `_profiling_*` methods of `PetLanguage` are empty, so the profiler shows no function of this language. Deeper integration comes after 1.0 (0.5 spec §14.2).
  - Before it, one entry into functions of this language. Now `vm::call`, `call_function`, `call_directly`, `construct_directly`, `call_value` and `start_task` each find the callee's image, index and `self_image`. Spec §4.1.3's chain or engine entry becomes a field of the callee, not a thread-local protocol.
- A script can keep its result from before a change to a scene that its scene instances. `res://hud.tscn` has a Control root with `res://hud.pet`, a Node `Other` with `res://other.pet`, and `Bar`, an instance of `res://bar.tscn`, whose Control root has a Label `Fill`:
  ```gdscript
  extends Control

  func f():
  	$Bar/Fill.text = "a"
  ```
  ```gdscript
  extends Node

  func g():
  	$"../Bar/Fill".text = "b"
  ```
  One `Analysis` compiles both. Then `Fill` becomes a TextureRect, which has no `text`, and it compiles both again. The script compiled second the first time keeps its result: no error, and the module made for a Label. The other, and either one from scratch, gets "TextureRect has no property "text"." The second script to use `hud.tscn`'s view in a pass does not record that it read `bar.tscn`. Architecture §2.1 asks an incremental check for the diagnostics and results of a check from scratch. What a game does with the old module was not run. The rewrite of 0.6 fixes it, and the reproduction is an acceptance case of the new pipeline (dev `3deace9b`, 12-18).
- Completion after an error that hover sees past. Completing at the end of this gives no items:
  ```gdscript
  extends Node

  func f(n: Node2D?) -> void:
  	var p := n.position
  	p.
  ```
  With `print(p)` as the last line, the check reports "The value may be None (Node2D?); check it before reading "position"." and goes on with `p` as a `Vector2`, which hover shows. With `n: Node2D`, completion gives Vector2's 51 members. Hover and completion should agree on `p` (spec §7.1.2), and code past bad input can still be completed (architecture §2.1), so both take `Vector2`. The rewrite of 0.6 fixes it, and the reproduction is an acceptance case of the new pipeline (dev `3deace9b`, 12-18).

## Tests

- `tests/basis/notices.py` runs in no group and not in CI. Two of its trials changed a choice that `fc2ba7c6` had taken out, and it broke off there until somebody ran it by hand (12-30). It takes about 20 s on the builder with the library built, and it changes files of its checkout while it runs, `docs/principles.md` and `tests/cases/rules.txt` among them, so it needs a stage of its own in `tools/check_all.py`.
- `tools/ask_godot.py` stops at `EngineConstruct.lean` in a checkout where `lean/Basis` was never built. It builds `Basis.Form` alone before it reads the questions, and that file imports others. Until it builds what the `Engine*.lean` import, run `lake build Basis` first.
- Migrate one or two popular open-source games with the migration tool as real-code tests. Keep `thirdparty/ring` as a real-code test.
  - deck_builder_tutorial runs as the `deck` group, and the FPS kit and Ring as `fps` and `ring`, each the tool's output finished by hand. They are the games of 0.3. Next is tanks-of-freedom-ii, from 0.4 on and gating no release. Finishing it rewrites its `Dictionary` data layer to structs, a change of paradigm that the tool does not make: about 1,000 to 1,400 places are left at `4c34d25`. Until then the tool-migration survey measures what the tool leaves in it.
  - Inheritance trees with an `@tool` file hold 44% of godot-open-rpg's scripts and 6% of the scripts of corpus v1's games ([corpus-counts](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/corpus-counts.md)).
- The compiler tests run with 4.7's tables alone. With 4.6's, `INT64_MIN` changes 1 assertion. With 4.5's, the error for `@export_multiline`'s arguments also stops one case. With 4.4's, the errors for exports of a Variant or a T? and the lack of `duplicate_deep` also change 20 assertions, and stop a second case.
- No engine test saves open scenes first before 4.7. The editor checks there leave out the refactorings and quick fixes, which close and save tabs through 4.7's interfaces (`NEEDS` in `tests/engine/run.py`).
- The `lsp` group on Windows once timed out (run 46155562473, first attempt): its helper `tests/engine/lsp/addons/lsp_hold/plugin.gd` read `res://probe` as empty, though `hold()` replaces the file whole, and loaded `res://`. A rerun passed. The log shows no failed open, so the cause is unknown.
- Android acceptance on API 29 x86 hangs after its tests pass. In runs 47510555403 and 47515418519 (12-05) the script prints `0 failure(s)`, then the emulator action's "Terminate Emulator" waits until the job's 45 minutes run out, and the run shows as cancelled. Earlier runs ended normally. It hung again in run 47547198984 (12-06), after saving the emulator's snapshot; `f1bfde06` restored the action's default `-no-snapshot`, and the next run passed. It hung once more in run 47861106722 (12-08), with `-no-snapshot`, though it still printed "Saving snapshot 'default_boot'": the snapshot is not the cause.
- With a warm cache a macOS build takes about a minute, and a run waits mostly for macOS's five runners. Building iOS in the macOS job of the same engine version would cut the macOS jobs from 14 to 10.
- The differential (architecture §3) does not generate yet: objects whose decoding runs a script's setter, as `76d3f3b3` fixed; suspensions across frames; containers grown in place in a loop body or a callback. With `lazy_tasks` off, a wait on a task through its signal runs only in the language group and for signals sent in the same statement.
- The differential cuts a stall down by little in its `--minimize` minutes (`minimized()` in `tests/engine/differential.py`). Each candidate that still stalls waits out `STALLED`, 20 s, before the next one starts. In 5 minutes, seed 202612142's program 2045 as generated before `f8886e7d`, whose loop never ends, lost only its `const K`.
- The differential's `--minimize` minutes do not bound its cut-down. In Nightly 49553006105 (12-15, job 152572769163), with `--minimize=5`, cutting down seed 202612151's program 532 ran from 13:54 to 14:47 UTC, 53 minutes. `minimized()` in `tests/engine/differential.py` checks its deadline between rounds. `run_programs()` passes it to its loop of runs only, not to the import, the build (`TIMEOUT` plus 0.1 s a program) or a run already started. The log does not show which of these took the time.
- Each run of the sanitized differential has a large fixed cost. With `--jobs=1`, seed 202612171 took 4,598 s for its 11 runs with 2,500 programs (Nightly 49978878639) and 4,547 s with 1,250 (Nightly 49991406050). The eight jobs of 1,250 there took 3,715 to 4,549 s, which leaves 14 to 28 of the job's 90 minutes, and one passed 90. Each run imports a fresh project, then starts an editor for `--petrichor-build` and the game (`run_programs()` in `tests/engine/differential.py`). Where the time goes is not measured.
- The website's repository, not public yet, does not build from 0.5.0's documents as they are. Its `scripts/fetch-docs.mjs` wants each document's first line to be its `# ` title (`forRendering()`), and each English edition now starts with the "Generated from" marker (`skills/spec-translation.md`). A clean clone also lacks the ignored `src/content/docs/`, which `fetchDocs()` lists before writing it, so it stops with ENOENT. The release check of 12-17 got past both in a scratch copy (`build/release-0.5/snapshot/site-shim.diff`), and `pnpm check` then passed.
- The language group's sections cannot run alone, as an editor check can (`--check` in `tests/engine/run.py`). They share the objects that `language_test.gd` makes in `_ready()`, and the errors a skipped section expects would fall to the next. Each section needs objects of its own first.
- Remove what is left of the test audit of 12-06 (`local/work/2026-12-05/test-audit/candidates.tsv`, by its numbers). Of 138 candidates, 51 went once the test that still covers each was named. Of the 85 left, about 50 wait to be checked one by one: compiler cases, steps of `run.py`, checks of the editor plugin and language checks, whose line numbers in the expected errors move with them. The other 35 stay, as no other test covers what they guard.
- Windows builds no sanitized compiler tests, so mutants crash there without a report and ASan runs on Linux in CI alone. scoop's LLVM lacks the sanitizer runtimes, and SConstruct puts `-fsanitize` into LINKFLAGS, which `link.exe` refuses under `/WX` (LNK4044).
- `benchmarks/large.py` holds only the three counts under their budgets. A scan that misses files lowers them, and the run passes and asks for a lower budget. It should also match the summary line's 1000 scripts and 300 scenes, with the pattern `benchmarks/run.py` has.
- `cancel()` on a task that has ended (spec §5.3.1). No test runs it.
- On macOS, the README's quarantine step has never run. The x86_64 half of the libraries runs only under Rosetta, on Godot 4.8.
  - CI can mark the unpacked package with `xattr -w com.apple.quarantine`, run the README's step and load the library.
  - That checks the step, but not that Gatekeeper refuses without it, if the runners do not enforce it.
- Cross-rule checks kept from the former conformance checklist:
  - `player.last_hit.damage = 3` running `last_hit`'s setter (spec §4.3.2, §2.2);
  - for §2.6.3 and §3.4.1:
    - function-type parameter contravariance;
    - rejecting `async` for an ordinary function parameter;
    - connecting an `async` method to a signal;
  - awaiting a `Signal` variable with two parameters yielding `Array` in `Variant` (§3.4.3, §5.3.4);
  - a scene-saved value triggering a pre-ready setter error, and `if is_node_ready():` guarding it (spec §5.1.1);
  - GDScript assigning a cancelled `Transform3D` coroutine result (0.5 spec §9.8);
  - a lambda created before a body-only hot reload running its old body (§6.6.3).
- The style rules of the Chinese documents are checked on a commit's changed lines only. `python tools/check_doc_style.py --all README.md docs/*.zh.md`, which reads the documents whole, ran in CI's Pre-commit workflow until `6a96280c` removed the workflow (owner, 12-15), and runs nowhere now. A rule added to the checker does not reach text already written. Open: whether the whole-document run belongs to a release's gate or to a hook.

## Performance

Engine methods with a MethodBind, also the accessors of engine properties, are called through its ptrcall. Vararg methods and other languages' methods and properties still go by name with Variant arguments.

- Each hash of an array or a dictionary as a key makes a `std::map` of the containers in it, for those that hold themselves (`hash_of` in `src/library/walk.cpp`). For a `Dictionary[Array[int], int]` with 100,000 keys of one item that is about a fifth of the time: putting them in takes 112 ms, and 92 ms with a hash that looks only four levels down (Linux builder). An array whose items hold nothing needs no map.
- Checking a generic call nested in a lambda parameter's default can take about twice as long for each extra level. Start with `1` and put the previous expression in place of `e` in `get_value(make_holder(func(x, y = e): return x + y), 1)`. Here `make_holder[T, U]` takes a `func(T) -> U` and returns a `Holder[T]`, and `get_value[T]` takes a `Holder[T]` and a `T` and returns the latter. On Linux at `3babac6b`, `tests/cases/run.py --only` took 0.31 s at 8 levels and 0.86 s at 14, and had not ended after 100 s at 24. The same growth with `apply` was present at `a3cc9754`.
- Checking calls within each other takes twice as long or more for each extra level, if the lambda of each waits for its own result, has a `return` that tells something new, and gives its parameter to the call within:
  ```gdscript
  func twice[T](g: func(T) -> T, x: T) -> T:
  	return g.call(x)

  func f() -> void:
  	print(twice(func(x2):
  		if x2 == 0: return 0.5
  		return x2 + twice(func(x1):
  			if x1 == 0: return 0.5
  			return x1 + 1, x2), 1))
  ```
  On Linux at `7f988662`, `tests/cases/run.py --only` took 0.12 s at 2 levels, 0.18 s at 8, 1.10 s at 12 and 4.13 s at 14. Without the first `return` it is 0.13 s at 14. `refineSCC` in `lean/Front/Check/Walk.lean` looks at a lambda again, and the calls in it begin anew each time.
- `script_new` is 906 ns per turn against GDScript's 422, with the loop, since `a8e6538a` (12-09 evening). The owner (12-09): left out of 0.5, as making objects seldom stands in a hot loop.
  - It spends about 168 ns making the engine object, then the godot-cpp binding, about 100 making the instance, 67 or more on the initializers through `vm::call`, and about 190 releasing the object it overwrites.
  - Computing each class's initializer chain at load and allocating members with the storage would take a new analysis at load.

- A change of a packed array inside of a container, as `grid[y][x] = v` for an `Array[PackedInt32Array]`, takes about 0.1 µs more since `0bca1454`: 200,000 of them 43 ms, before 24 (Linux builder). `packedItem?` in `lean/Front/Check/Program/Body/Back.lean` puts the array into a `Result` that says whether the container is read-only, and takes it out again after the write. To ask a container that is not read-only once, without the `Result`, would do.
- Engine callbacks such as `_process(delta)`: no entry check of value-type arguments, whose types the engine guarantees.
- A String constant is copied into a slot each time it is used, as `text == "hello"` in a loop. That is about 15 ns of the 16 by which `string_equals` is slower than GDScript, whose operators read a constant in place (`modules/gdscript/gdscript_compiler.cpp:490`, `ed1daf0`; profile of 12-09).
- Calls within a class: since inheritance, they pass arguments the general way of calls between classes. They also repeat checks that loading made. The calls benchmark went from 18 to 22 ms (architecture §4).
- A call of a struct method value checks its arguments through Variants, as a call whose signature is not the function's own does (`invoke_callable()` in `src/runtime/vm.cpp`).
- `map()`, `filter()`, `reduce()`, `any()` and `all()` call their function with Variant arguments at each element (`Callback` and `run_over()`, `src/runtime/vm.cpp`); a function value of this language skips only the engine's dispatch. It could take the direct call with typed arguments that `f.call(x)` takes. Native code may later turn a call with a lambda written in place into a loop. Add a benchmark case first.
- `assign()`, `append_array()`, `merge()` and `merged()` from an untyped container check each element against the whole type through a value buffer, also an int: a 1,000-int `assign()` into `Array[int]` takes 33.1 µs against GDScript's 2.3-2.8 (12-08, editor build). A scalar element could be checked in place.
- A non-null interface type read from a container is checked twice: by the read (`checked_when_read`) and again by the CHECK_OBJECT after it. The second can go.
- Calls by name: every object result is asked whether it is a `GDScriptFunctionState`, by a call into the engine. Only methods of GDScript classes return one, and methods that pass a call's result on, as `call()` does (0.5 spec §9.8; `core/object/object.cpp:613-629`, `ed1daf0`).
- Registers whose scopes do not overlap could share slots, as GDScript pools its temporaries (`modules/gdscript/gdscript_byte_codegen.cpp:122-131`, `ed1daf0`).
- A member or static variable read before a call or `await` of its expression, as `items` in `items.append(make())` or `items[f()] = b`, is copied to hold its reference across it (spec §4.1.1, §4.3.1). In the interpreter the copy costs about 60 ns, two calls into the engine for the reference count, where a read in place costs about 12 ns and a script call about 40 ns. Ways that keep the meaning, once a profile shows the cost:
  - change the reference count directly, as native code will;
  - a summary per function of the members and statics it may write, over every override, since scripts compile together. A signal or a Callable makes it unknown.
  - The copy is also kept when a call follows the last use in the statement, as in `f(items[i])`, since it holds its references until the statement ends (spec §4.3.1). A container whose elements cannot be objects, such as an `Array[int]`, shows nothing when released early, so it could keep its place there.
- Optimizations from what static analysis knows, keeping the meaning. Lowering does not know which classes are RefCounted, so CLEAR clears every object register (spec §4.3.1). An object whose static type is a class that cannot be RefCounted, such as a Node, holds no reference, and its clear can go. `Object` and an interface type can hold a RefCounted one.
- Reading an element of an `Array[Piece]`, `Piece` a class of this language. The engine checks the class and script of every element written into it (`core/variant/container_type_validate.h:108-140`, `ed1daf0`), so an element goes wrong after that only as null, or when its object's script is replaced, which frees the instance of this language. While no instance has been taken off a live object, such an element needs only the null check; after the first, the full one. Only a C++ extension that writes elements past the engine's check then meets its error at the use, not at the loop (agreed with the owner, 12-09). In 0.5 the full check took about 20 of the 56.5 ns per element of `object_array_loop`, where GDScript took 3.6.
- Containers. Reading, writing and iterating over an Array's elements call the engine once each.
  - Built-in methods with a Variant result, such as `pop_back()`, take the general way of a call. So do methods that handle elements or keys. It costs about 11 ns more than a plain call.
  - A Dictionary read calls the engine once for the lookup, after the key is made a Variant.
  - The check that a container is not read-only before each change is a call into the engine (spec §4.4.4).
  - Escape analysis can give containers that do not escape a private representation. The engine container stays the reference semantics.
  - A private representation supports some operations. A container that uses others keeps the engine's. Each private operation is tested against the engine's.
- An interpreter whose speed does not depend on code layout. The compute benchmarks could then gate changes again (`benchmarks/run.py`).
  - Placing `run` first in `.text` (`__declspec(code_seg(".text$a"))`) steadied float_loop, members and vectors, but not int_loop.
  - Candidates:
    - dispatch without one shared indirect jump, as computed goto or tail calls do (`src/bytecode/opcodes.h`). Switch dispatch stays as the fallback, since not every toolchain guarantees tail calls, such as MSVC's debug builds;
    - placing the hot handlers.
- Instructions left in compute code, which already beats GDScript by 1.2 to 3.5 times.
  - Each evaluation of a String literal copies it with an instruction. Other literals are preset in the frame or read from the constant table.
  - Each statement starts with a LINE instruction, one of six per iteration of int_loop. GDScript debug builds also emit one per statement (`modules/gdscript/gdscript.cpp:2871-2875`, `ed1daf0`). Release builds emit none.
    - A table from code positions to lines would replace it.
    - An error would look its line up by position. The handler calls that pass a line would drop it.
    - Every engine error captures the backtraces of all languages (`core/error/error_macros.cpp:126`, `ed1daf0`). So a frame would save its position before each instruction that can call the engine. Lua saves it only before such instructions. CPython 3.11 and later save it at every instruction.
    - Under the debugger, breakpoints, stepping and the editor's break button need a call at each line (`core/debugger/engine_debugger.h:128-134`, `ed1daf0`). The debugger is on or off for the whole process. When it is off, the runtime would drop LINE as it loads the code.
    - The compiler could record each instruction's statement in the table. Such a table would also fix a wrong line. From the second pass on, an error in a `while` condition is reported at the body's last statement. GDScript does the same (`modules/gdscript/gdscript_compiler.cpp:1903`, `ed1daf0`).
- Large projects. On the official 4.7.2 editor, headless, the generated project of 1000 scripts and 300 scenes (`benchmarks/large.py`) opens in 2.6 s and builds in 8.1 to 8.6 s. tanks-of-freedom-ii as the tool migrates it opens in 6.8 to 7.1 s, its GDScript original in 4.4 s. Left:
  - After a keystroke a check makes two passes, compiling the script and collecting the scenes' errors in it (`Analysis::placed_errors`). Each pass lists every scene and parses the header of each script on a node.
  - Each round of a migration's inference and of its loop of fixes checks the whole project again; corpus v2's three slowest games take 222 to 281 s a dry run at `b5a44c1e` ([migration-v2](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/migration-v2.md)). A round could check again only the files whose inputs changed, keyed by a file's text and the types of the slots it reads.
  - A file's check drops the declarations it read as it ends, so the next reader checks them again: 1352 checks for 392 scripts in PVZ-Godot-Dream, 3.3 to 4.5 s of its check.
  - Renaming a `pub` member that every script and scene of the generated project uses took 9 to 16 s to its preview and about 100 s to apply, two thirds of it reloading the open scene. That was before a pass held what it reads; measure it again first. `EditorFileSystem::update_file` takes 15 ms for each script there, as it saves the whole list of global classes, and `update_files` is not bound (`editor/file_system/editor_file_system.cpp:2160-2197, 3730`, `ed1daf0`).
  - The reference table keeps 680 bytes per entry, 480 of them the scene fields that a script's entries carry too (`Reference`, `src/compiler/references.h`). The generated project's 19,000 entries take about 15 MB, after finding references and checking every script and scene on the official 4.7.2 editor. A KB of source makes about 60 KB, so the table reaches 100 MB at about 1.7 MB of source. Move the scene fields out of the entry before then.
- Benchmarks of real workloads; optimizations of the IR and code generation after those. In the init function, instructions that can run other code are barriers to them.
- Liveness of the IR's registers (`src/compiler/ir.h`), one analysis on the IR before any optimization.
  - It serves the warning `modified_copy` (0.5 spec §3.6), which is off until then.
  - It also serves native code's register allocation.
  - Which operands an instruction reads and writes follows from its emit schema: it writes dst and reads the others. Five opcodes differ and get a function of their own: `SET_FIELD`, `SET_INDEX`, `ITERATE_INT`, `ITERATE` and `CLEAR`. Writing a View writes part of its root.
  - With this first IR lint, lowering gets a warning channel, and `@warning_ignore` filters after lowering. Each instruction records its statement's token range, where the warning shows.
  - The warning takes a write to a field of a struct loop variable, after which the variable is not live. The write may also go through a value type's subscript, as `h.pos[0] = 1.0`.
  - A read in an inner loop's next iteration keeps the variable live, as `while h.count > 0: h.count -= 1`. So does a lambda's capture.
  - `continue`, `break` and `return` end its paths.
  - The warning shows only for files without errors, which have IR. The checker's former cases are in `git show 3e63b1c:tests/compiler/test_warnings.cpp`.

## Open questions

- Watch: how far the type of one argument reaches into another (owner, 12-30). An inner call that has its type from a default of its own tells it to a lambda beside it, as in `pair(make(func(a = 1): return a), make(func(b): return b))`, where `b` is an `int` (spec §3.5.4 point 4, `3babac6b`). Think of it first when a type is a surprise in a call within a call: one that nobody wrote or meant, an error far from its cause, another result when two arguments change places, or a check that takes long. The other choice was `needs_type` at `b`. It would refuse programs that compile now, also `kept(make(func(a = 1): return a), func(y): return y)`, which did so before `3babac6b`.
- Whether GDScript can go over an object whose `_iter_get` gives a type that the host has no form for, such as a struct. Spec §2.6.3 point 2 allows the method and does not say what the host gets. Now its `for` reports `There was an error calling "_iter_get" on iterator object`.
- Whether a migration can write the conversion of a `Variant` read into a typed place, as `var player_max_health: int = init_message["player_max_health"]`. Ring has 12 such places (`breakout/scenes/managers/breakout_manager.gd:124-155`), tanks-of-freedom-ii about 100. GDScript converts there by its strict table and fails otherwise, in a debug build (`modules/gdscript/gdscript_vm.cpp:1425-1448`, `core/variant/variant.cpp:532`, `ed1daf0`). Neither `int(v)` nor `int.try_from(v).unwrap()` converts as that table does, so the error stays for a person.
- Whether `get_node()` of an exported `NodePath` takes the class of the nodes that the scenes store there, as an exported node takes it in a migration. tanks-of-freedom-ii keeps `@export var swap_target: NodePath` and reads its members through `var swap_target_node: Node = get_node(swap_target)` (`scenes/ui/online/lobby_player.gd:34-45, 166-186`). Eight such declarations stay `Node` there, and each member read is an error.
- How the migration rewrites a GDScript `_init` that awaits. Spec §2.2 makes `async func _init()` a compile error, as `new()` would hand out an object whose `_init` has not finished; GDScript's `new()` returns at the first suspension and runs the rest later. Corpus v3 has 109 such files in 79 projects, which the migration now leaves as errors.
