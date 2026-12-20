# Backlog

`First` and `Next release` are in order; the rest are not. Remove an item as soon as it is done or settled, leaving no trace; record decisions in the spec or architecture and leave history to git.

## First

Refactorings that unify split concepts or remove debt, taken in this order. Each minor release's simplification pass takes one batch of them ([Briefs and acceptance](skills/coordination.md)). The line counts are estimates from reading the code.

- Small ones seen in 0.5's batch:
  - `compound_operator` (`src/compiler/lexer.cpp`), a switch of 11 cases, from the lexer's table: a compound assignment's spelling without its last `=`;
  - the bytecode's `u8` and `get_u8` (`src/bytecode/module.cpp`) as the other integers are, about 5 lines less;
  - one function for the five lookups in sorted tables of `src/compiler/builtin_api.cpp`, which differ in the element's type and key;
  - one walk up FakeEngine's class chain (`tests/compiler/fake_engine.h`) for the five loops left, as in `find_constant` and `find_enum`.

## Next release

0.6, released once it passes the gate of architecture §5, step 12. Its focus is the rewrite of the compiler and the work around it (owner, 12-18). In order:

- The whole compiler, redesigned and rewritten within 0.6 (owner, 12-17 and 12-18). The new pipeline is built beside the old one and replaces it in one cutover. Its design and plan are not in the tree yet; `docs/architecture.md` is rewritten at the cutover.
  - The old compiler is frozen as the comparison. Until the cutover it takes only fixes for a crash, memory corruption or a broken type guarantee on a legal script.
  - Each batch of the new pipeline is compared with the old compiler on the corpus, file by file. The cutover comes once every difference is classified, and the batch that cuts over deletes the old code.
  - The first code generator of the new pipeline writes the present bytecode format, so that old and new are compared on one runtime.
  - The first batch includes a list of the functions and branches of `src/` that no test reaches (owner, 12-11). llvm-cov makes it in the nightly run, over the engine tests, the three migrated games and the generated programs. The list shows which rules of the old compiler have no test to carry them over.
  - Its acceptance cases include nine defects of the present compiler, confirmed on dev `3deace9b` by a build of the compiler alone (12-18), each given with its reproduction: seven under Language and two under Editor. One of them counts only if spec §3.7.1 keeps narrowing where branches meet.
- With the rewrite, the compiler topics the owner set for 0.6 on 12-17, none of them in the old compiler:
  - The compiler's use of the stack. The nesting limit of 256 levels (0.5 spec §2.7) holds on 8 MiB stacks, not on macOS's background threads of 1 MiB, where by clang's arm64 frames about 240 nested calls already exhaust it, nor across files whose checks run on one stack: six files of about 250 nested calls exhaust 8 MiB (design notes). Smaller frames per level, or a compiler that does not recurse, would hold both. The rewrite takes it; measure its code on macOS first.
  - Whether function values can cross to the engine as plain Callables, without the box that carries them today: an evaluation. A function value, or an Option of one, reaches the engine as a box, a CallableCustom of this library, so the engine and GDScript see only a Callable, which GDScript finds not valid. After `6b553882` this still shows: a box passed to a `Callable` parameter and called fails with "The function value's object was freed.", `is Callable` holds for an Option box, and a GDScript lambda put into an `Array[func() -> int]` is refused at the entry check yet taken when read out. The owner's aim is that a Callable and a function type convert both ways without loss. It follows the cutover, as its outcome can change what legal code does at run time.
  - The memory of migrations and checks. A syntax tree takes about 200 bytes per byte of source, each scene is kept three times and each `Reference` about 0.7 KB. Since `143c061e` migrating Thru3D-Media-Player peaks at 4.7 GB, and `pet check` and `pet build` on migrated wutw-public at 3.2 GB (12-17). Migrating EraLife (corpus v3), whose `scenes/MainScene.gd` is 7 MB, peaks at 6.1 GB and takes 469 s (dev `95b3841a`, 12-17). The rewrite takes it.
  - Joining node paths (spec §6.6.2) through a member or a local that holds a self path, narrowed to members that are not `pub` and are assigned only where declared. Corpus v3 has 612 such sites, 399 of them compile errors today. It is a rule of the new checker.
  - A placeholder that tool code keeps from a check's load (0.5 spec §12.6, a known limitation since `f7586a16`), taken by the rewrite. Two fixes to weigh: when the check's pass ends, compile in full the classes it refused and turn their placeholders still alive into instances; or let compile frames nest, so that such a class compiles inside the check as it did before `04f76a23`. Loading with `CACHE_MODE_IGNORE_DEEP` closes it too, but `pet check` on migrated wutw-public did not finish in 600 s, against 105 s (12-17).
- Beside the rewrite, a native code probe from the same bytecode (spec README, §8.3.2), not waiting for what is left of the groundwork (0.x, unscheduled). One translator runs an integer loop and a particle loop in two configurations: frame slots kept in memory, and scalar slots promoted to registers. The first bounds what stitched templates can reach, the second what LLVM gains, so their speeds decide between handing code generation to LLVM and stitching templates. The probe also checks whether a generated module loads and runs without a toolchain on the user's machine, and whether its floating-point results equal the interpreter's bit for bit. It checks error lines, call stacks and fallback to the interpreter, with calls between native and interpreted functions both ways. When and how native code is generated and delivered follows from it (architecture §7).
  - It reads only engine layouts that have not moved from 4.0 to 4.7.2 and master, as the engine's C# glue mirrors them: a Variant's type, payload and object pair, and a Vector's data pointer. A loop over an Array or a packed array may then take its length and first element once. CowData's header moved in 4.3 and 4.6, and Object's fields in most releases. Dictionary lookup, ObjectDB and reference counting are protocols as well as layouts, so they stay with the engine. Check what is read when the library loads.
  - Before 4.5, the engine hands out a read-only Array's elements through a stand-in, not their address (`core/variant/array.cpp`, commit `883ca56517`).
  - The interpreter stays: it generates no machine code, so it runs on iOS and consoles, which forbid generating code at run time.
  - Its benchmarks and targets are set before it starts, and native code supports the profiler from the start, as it does the debugger and error lines. CPython's Steering Council asked its JIT for a PEP with a maintenance plan, compatibility with profilers and debuggers, and measurable targets, or removal from main after six months ([announcement](https://discuss.python.org/t/an-announcement-from-the-steering-council-regarding-the-jit-project/107638), 2026-06-05). [PEP 836](https://peps.python.org/pep-0836/), written for it, was withdrawn on 2026-10-19.
- After the cutover, the decisions of the bytecode format (Runtime), with Mods end to end as an internal feature that users are not told of: a package compiled alone from declarations without bodies, with the four link checks working once it is mounted (architecture §6.1). The package must be mounted before its targets first load (engine facts).
- After the cutover, a native test framework in its smallest form (owner, 12-16). What that form holds is for the owner to decide. Its rules are written in the new checker, not in code about to be deleted. Once it is done, a migration that GUT or gdUnit4 stops tells the user to move the tests to it. The corpus survey of 12-16 counts which test classes each set of features would cover (`local/memos/2026-12-16-test-plugin-usage.md`).
- The headless service that stays between commands (Editor). Its probe of what the analysis lacks without `-e` waits for the cutover, as the rewrite changes what the analysis needs from the editor. If 0.6 has no room for it, it moves to 0.7.
- Exported games on Android, iOS and Web (architecture §6.3) run in CI on the Web (4.5 to 4.8) and on Android emulators (4.7 and 4.8 on x86_64 and x86, 4.5 on x86_64), with the language scene for the 32-bit layouts. Left:
  - arm32 has not run, as CI has no ARM emulator;
  - iOS in the simulator. 4.7.2's simulator `libgodot.a` has no `_main` for arm64 under Xcode 16.4, so the build is x86_64, which runs only under Rosetta;
  - `playwright install --with-deps` once hung for over 6 minutes in CI (run 47153738742);
  - the addon's deepest path, in the iOS xcframework, is 125 characters, so unpacked deep on Windows it passes the 260 of `MAX_PATH`.

## Later releases

By release, as architecture §5 (step 12) themes them; each takes what the one before leaves.

- 0.7, the semantics that would change what legal code means: the open questions that 0.5 spec §14.3 sets before 0.9; checks that refuse legal code (Language), and whether narrowing holds where branches meet (spec §3.7.1); the defects of Runtime.
- 0.8, the tools the spec names: its warnings and hints, with the IR's liveness (Editor, Performance); the debugger's gaps and the call stack across `await` and deferred calls; function times in the profiler; diagnostics that serve programs. Also the editor's gaps, such as the panel of errors and the inspector of exported structs. The project then stays at 0.8 for outside projects.
- 0.8.x, while it stays: user-defined generics (spec §2.7); when and how native code is generated and delivered; the agent evaluation; what promotion needs; performance; and the migration tool by outside reports.
- Outside trials widen by release, and each contact brings measurements of the other side's project:
  - from 0.5, the teams of the projects that migrated best, each with its migration rerun by the new release on the team's engine version, to try it on a branch. Each release after reruns their projects and tells them how their issues stand;
  - from 0.6, individual reviewers and tutorial authors;
  - while 0.8 waits, a public call; promotion starts at 0.9.

  What blocks a trial is fixed first, the week it comes in. Feedback comes through a trials category of GitHub Discussions with a template for trial reports; the repository has neither yet.
- 0.x, unscheduled (owner, 12-11): what is left of the bytecode's groundwork, so that the interpreter and native code both get it (architecture §2.2), taken when there is room. Each is done when it is no slower than GDScript. Times are net ns per operation against GDScript from `benchmarks/run.py --export` (12-08, while two reviews ran), by case name. In order:
  - names between classes linked once, until a script gets a new image (`src/runtime/class_image.h`):
    - linked: members and methods of other objects, static methods, `Class.new()` and GET_SCRIPT. Per operation with the loop, 12-08 after the link: `other_int_read` 18.7 against 21.1, `other_int_write` 17.9 against 17.7, `other_method` 55.0 against 56.1, `other_static_call` 38.7 against 39.3. Less each language's loop of `total += 1` (2.21 and 6.79), they are still slower: 16.5 against 14.4, 15.7 against 10.9, 52.8 against 49.3, 36.5 against 32.5. Left in them: the call into the engine for the instance, and for a method the spin lock and two shared_ptr copies of `scripted_object`, which an InstanceContext that borrows would drop. `StaticCallable` (a static function or `new` as a value) still loads its script by path at each call;
    - linked too since `9e439ed4`: class checks, other classes' static variables, singletons and autoloads. Net of the loop, 12-09: `is_script_class` 19.1 against 26.2 and `other_static_var` 13.5 against 42.5 are done. `object_array_loop` is 56.5 against 3.6 per element: reading, holding and clearing the element take about 37 ns, and the check the spec asks for about 20, which GDScript does not make. Agreed with the owner 12-09 for the next batch of links:
      - The engine checks the class and script of every element written into an `Array[Piece]` (`core/variant/container_type_validate.h:108-140`, `ed1daf0`). An element goes wrong after that only as null, or when its object's script is replaced, which frees the instance of this language. While no instance has been taken off a live object, an element of a class of this language needs only the null check; after the first, the full one. Only a C++ extension that writes elements past the engine's check then meets its error at the use, not at the loop;
      - CLEAR of an object slot by its own path;
      - the case iterates 64 different objects, as real arrays hold, where GDScript also counts references: about 23 ns per element (12-08 profile). Reading each element through the engine stays until native code. `engine_singleton` is 29.7 against 6.3 and `autoload` 25.8 against 19.6, with no lookup left: GET_SINGLETON and GET_AUTOLOAD with their temporary still take about 19 and 16 ns, for a cause not found yet (samply, with the owner there). In the same runs `signals` went from 0.83-0.87 of GDScript's speed to 0.72-0.79, on no path the batch changed;
    - entry checks (arguments from the engine, results, members written by name) and `exactly_typed` still compare classes by path, as `ValueCheck` carries no class index. Right, but not linked;
  - temporaries: dead slots build no containers since `5443b7b3` (`starts_dead()`, `src/bytecode/module.h`). Since `a8e6538a` a literal is one MAKE_CONTAINER, and GET_INDEX, CAST_OBJECT, NEW_OBJECT, literals and every declaration's value go straight into the local, without MOVE_VALUE and CLEAR (`assign_local()`, `src/compiler/lower.cpp`). Net of the day's loops, 12-09 evening while another build ran: `temp_arrays` 119.7 ns per turn against 134.8 is done. `temp_dictionaries` 226.4 against 210.7 is still 7% slower, for a cause not profiled yet;
  - `untyped_dict_reads`, 49.1 against 25.9 with the loop since `a8e6538a` (12-09 evening). It reads straight into its local now. Where the rest goes was not profiled again.

## Language

- After 0.3.1's migration batches, when there is room: a node whose engine class is more derived than its script's native base is typed as both. The engine attaches such a script to any node of a derived class (`modules/gdscript/gdscript.cpp:415-419`, `ed1daf0`). Agreed with the owner on 11-29; the spec is written when the implementer starts.
  - It applies to the types the scenes give: `$X`, `%X`, literal `get_node` paths and stored values. `self` in the script stays the script's class, since the script may sit on other nodes.
  - Members of both are found, and the node fits places of either type. Scenes that give different engine classes give their common base, as now.
  - Corpus v2's games have 887 such nodes, with 545 scripts in 70 games. Most are `Control` scripts on containers (132 on `VBoxContainer` or `MarginContainer`), `Node` scripts on `Node2D` (92) and `CollisionObject3D` scripts on `Area3D` (56). Only about 20 errors come of it, as code seldom reads the engine class's members through them.
- A scene that stores `null` for an `@late` export over a value its base scene stores is only a program error at run time: the entry check refuses the null and the base's value stays (spec §2.2; `scene/resources/packed_scene.cpp:229-238, 494, 980-1000`, `ed1daf0`). The scene check sees both values and could report it on the scene.
- Load cycles the check misses (spec §6.6.3): a subclass in another file that uses its base's `preload` constant as a value, and a constant copied through two or more constants. Both load the script at run time without an edge (`load_edges()` in `src/compiler/script_classes.cpp`); the old token scan missed them too.
- A constant that reads a GDScript class is refused in words that misname what it reads: `const SIZE := Foo.SIZE` gives `"SIZE" is a variable, not a constant.`, and `const F := Foo` gives `Identifier "Foo" is not declared in the current scope.` (12-15). Whether the constant expressions of spec §3.6.3 take another language's constants, which would load its script as the class loads, is not settled.
- A track naming an engine property that ClassDB does not list is refused, as `current` of AudioListener2D (spec §7.1.2). The engine takes such a name through `_set`. The check could ask an instance of the class for its properties.
- `find_key()` of `Dictionary[T?, V]` for an object `T`. The engine gives null for a missing key and for a None key. Until then `tests/engine/containers.py` reads such keys without it.
- Scenes used as roots that the checks do not know as such (spec §6.6.1, §6.6.2):
  - autoloads that are scenes, and the paths that `change_scene_to_file()` and a MultiplayerSpawner name. The spec does not list them. Such a scene counts as referenced by nothing, so it may lack a node that another scene has without an error;
  - for the node paths of a script, all but the main scene. The script check does not ask how a scene is used. So a scene also inherited may lack a node without an error, which the run-time check catches.
- The root of a scene that only GDScript uses as a root (spec §6.6.1). Is it a compile error when it lacks a must-assign export? GDScript can assign one after `instantiate()`. Now only the checks at run time look: at ready, or at a read before it.
- Another file reading a type from a `preload` constant (spec §6.6.3). The check of another file reads no resources, so `Visuals.STYLE` of `pub const STYLE := preload("res://style.tres")` is a compile error there, asking for the type to be written. The declaring file's declarations should take the resource's type instead, as a subclass already reads its base's declarations with the resources. deck_builder_tutorial reads three such constants in four places, as `card_ui.BASE_STYLEBOX`. A struct field and a parameter written `style := preload(...)` go the same way.
- The errors about a struct's layout come from lowering (`struct_index` in `src/compiler/lower.cpp`): a struct of a script with errors, and a field typed by a resource, as above. They show at the start of the statement or function, as `3:1` for `func f(look: Visuals.Look)`, where the errors about a member show at the expression. A check that does not lower misses them, as the migration's with inflows. The checker should report them, at the type or the expression.
- A track or synchronized property whose path leads to no node: a warning (spec §7.1.2). It goes with the warnings of spec §6.6.1.
- Members that animation tracks and synchronized properties name, unchecked for `pub` and existence (spec §7.1.2, §6.3.1):
  - through a path that leaves the scene storing it, as from an AnimationPlayer at its root;
  - after the first subname, on a resource of this language, as `health` in `Body:stats:health`.
- Animation tracks in an inherited scene. The checks read the `root_node` and the libraries of the scene's own layer only (`src/adapter/editor/scene_index.cpp:240-245, 295-307`). So a derived scene can miss an error or get a false one.
- Types of a C# class's members that are narrower than what is seen (spec §7.3.1):
  - an exported object property is `Object?`, as its class is only in the hint string;
  - a method's parameters and results have their native class, as the engine's generator drops the script class.
- An assignment inside a branch forgets the `None` narrowing of every level, the outer ones and sibling branches included (`Checker::forget()`), and an `if` keeps one branch's narrowing only when the other must leave. On dev `3deace9b` both refuse code with "Cannot return a value of type int? as int." (12-18):
  - In `func g(a: int?, b: bool) -> int`, after `if a == None: return 0`, the `return a` here is refused for the assignment in the other branch:
    ```gdscript
    if b:
    	a = 1
    else:
    	return a
    ```
    Nothing on the `else` path assigns `a`, so by spec §3.7.1 it is still narrowed there, and the code is legal. It compiles when the first branch only reads `a`.
  - `return x` is refused here, though `x` is an `int` on both paths:
    ```gdscript
    func f(x: int?) -> int:
    	if x == None:
    		x = 0
    	return x
    ```
    Whether that is legal depends on whether spec §3.7.1 keeps narrowing where branches meet, which it does not say.

  The fix keeps the outer state per branch and intersects it where they meet. The rewrite of 0.6 fixes the first case, whose reproduction is an acceptance case of the new pipeline. The second becomes one if spec §3.7.1 keeps narrowing where branches meet.
- Whether GDScript should see a `pub` function's containers whose elements exist only in this language (spec §6.1.1). Overrides of engine virtuals returning `Variant` and `pub` static variables do not apply that rule now. A foreign element is a program error when read, with no memory problem.
- In an inner class, a bare value naming an outer class's instance function is refused for want of an outer object. That holds even when the inner class's engine base has a method of the name. Bare-name resolution looks up engine members first (spec §2.3), and GDScript takes the engine method.
- A script without a path cannot take a method of its own struct as a value. The value names its class by the script's path. The verifier then rejects the module as an internal compiler error (`src/compiler/lower.cpp`, `struct_method_call`). A script made at run time in the editor, as by `PetScript.new()`, has no path.
- An index of a vector constant, as `V[0]` of `const V := Vector3(1, 2, 3)`, is refused in a constant expression, though spec §3.6.3 lists indexes of constants. The engine computes the vector when the class loads, and the compiler folds only indexes of what it knows (`fold_subscript` in `src/compiler/constant.cpp`); the constants function could index the computed vector with GET_INDEX. The same holds for `Color`, `Basis` and the other values the engine indexes.
- Constants of two files that read each other's, with no cycle among the constants themselves, as `res://a.pet` and `res://b.pet` here:
  ```gdscript
  class_name A
  extends Node

  pub const X = B.Y
  pub const Z = 1
  ```
  ```gdscript
  class_name B
  extends Node

  pub const Y = A.Z
  ```
  `a.pet` gets "B.Y has errors (res://b.pet, line 4)." whichever file compiles first, and `b.pet` compiles clean. When `a.pet` asks for `B.Y` midway through its declarations, the check of `b.pet` gets null for `A` (`ScriptClasses::declarations()` in `src/compiler/script_classes.cpp`). A member typed by its initializer fails the same way, as `pub var m := B.K` against `pub const K := A.Z`. Spec §3.6.3 lets a constant read another class's constant as `B.Y`, so both files compile. The rewrite of 0.6 fixes it, and the reproduction is an acceptance case of the new pipeline (dev `3deace9b`, 12-18).
- The check of 0.5 spec §6.5 on an async setter of a must-assign member walks a statement in source order, not in the order it runs (`walk_stmt()` in `src/compiler/checker.cpp`). With `@export var relic: Node : set = set_relic`, it misses one error and makes one up (dev `3deace9b`, 12-18):
  - In a script that extends Node2D, with `signal moved(to: Vector2)` and a method `func holder() -> Node2D` that returns `self`, this compiles:
    ```gdscript
    async func set_relic(new_relic: Node) -> void:
    	holder().position = await moved
    	relic = new_relic
    ```
    The right side runs before the call in the target (spec §4.3.2), so the setter reaches the `await` before it stores `relic` or calls a method of its own, which 0.5 spec §6.5 makes a compile error. The error comes with `var p: Vector2 = await moved` first, which runs in the same order. By spec §5.1.2 the node then reports a program error at ready; that was not run.
  - In a script that extends Node, with `signal picked(n: Node)` and a method `func ready_now() -> bool`, this is refused with "The setter may reach this await before it stores "relic", which must be assigned, so the member is still unassigned at ready. Store it before the await.":
    ```gdscript
    async func set_relic(new_relic: Node) -> void:
    	relic = (await picked) if self.ready_now() else new_relic
    ```
    The condition runs first, so the setter calls a method of its own before the `await`, and by 0.5 spec §6.5 the code is legal. It compiles with `var now := self.ready_now()` first.

  The rewrite of 0.6 fixes both, and each reproduction is an acceptance case of the new pipeline.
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

## Runtime

- Bindings of this library on objects that outlive it. The engine frees GDExtensionManager, ResourceUID, IP, Time and the GDExtension objects only after it has closed this library (docs/engine-facts.md), so `free_bindings_left()` (`src/adapter/register_types.cpp`, `a664ae90`) frees this library's bindings on the singletons recorded by instance ID at the last level initialized, and on the GDExtension objects. Left (12-17):
  - a singleton registered after that record, as by `Engine.register_singleton`;
  - any other object that has a binding of this library and lives past the unload, such as a leaked object, which the engine frees only in `ObjectDB::cleanup` (`core/register_core_types.cpp:493`, `6b1d992`);
  - the fix at the root: `is`, `as` and the other ways code of this language takes an engine object as an Object without making a binding. Its cost in speed is not measured yet.
- When the `_init(...)` that `new(...)` calls with arguments is a program error, the chain ends, but the object already sits in a temporary (spec §5.1.2). A RefCounted one is released with the frame without first losing its script instance, and a Node is not freed. GDScript frees both (`modules/gdscript/gdscript.cpp:195-203, 241-246`, `ed1daf0`). The initializers' and a bare `_init()`'s errors already free it (`discard()`, `src/runtime/method_callable.cpp`).

- A struct method taken as a value binds the class image of its creation (`src/runtime/method_callable.h`, `StructMethodCallable`). After a hot reload it still runs the old body, unlike spec §6.6.3.
- Comparing and hashing a struct, a payload enum or `T??` uses the raw object id of a nested `T?` field. A freed object there does not compare equal to `None`, though it does at the top level (`src/runtime/values.cpp`).
- A packed array in a constant's Array or Dictionary can be changed through a shallow copy of the container, such as `duplicate()`, `values()`, `slice()`, `filter()` or `+`. A callable given its elements and GDScript reading the constant can change it too. Only reads straight from the constant give copies (spec §3.6.3, §4.4.4). Corpus v3 has one such constant among 25,727 constant Arrays and Dictionaries, in a test. A Dictionary's key, read-only too, leaks the same way, and the changed key is no longer found: with `key := d.keys()[0]` an `Array[PackedInt32Array]`, `var element := key.duplicate()[0]` then `element[0] = 9` leaves `d.has(original)` false (07b review).
- A Task of another result type is described by its class alone, as in "expected CoroutineTask, found CoroutineTask".
- A class that cannot be loaded, or whose script has errors and no image in use, is named by its path in program errors also in a file with a class_name, as `res://a.pet::Plain`, where the others write `A.Plain`: its class_name cannot be read then. These are `Cannot load %s, which types the container.` (`element_script` in `src/runtime/values.cpp`), `%s cannot be loaded.` (`static_variable` in `src/runtime/vm.cpp`), `Cannot construct %s: it has errors.` without a linked image (`new_object` in `src/runtime/vm.cpp`), and `%s cannot be constructed: it has errors.` and `%s has errors and cannot be instantiated.` (`_new` and `_instance_create` in `src/adapter/pet_script.cpp`), where the last good image may hold a class_name since changed.
- Program errors write an object of a GDScript inner class as its engine class and its script's language, as `RefCounted (a GDScript without a path)` (`objects_description()` in `src/runtime/values.cpp`), so two inner classes of one file read alike. It is a known limitation (owner, 12-15): such a script has no path and no class_name, and no bound method gives the name that GDScript's own errors write, as `RefCounted (Circle)` (engine facts). It waits for the engine to give that name. Searching the constants of the outer scripts that can be reached is not taken: it would name only the inner classes whose outer script has a class_name or was referenced from this language, and leave the rest as they read now. The inner classes of a migrated file are classes of this language and have names.
- A `for` loop reports an element that does not fit after the first at its body's last line, from which it jumps back. ITERATE fails with the line the body's last LINE set, as the step block it is in has none (`src/compiler/lower.cpp`, the `For` case; `op_iterate` in `src/runtime/vm.cpp`). A LINE in the step block costs an instruction per turn and makes the debugger stop at the `for` line on each, which GDScript's does not, as its jump back carries no line (`modules/gdscript/gdscript_byte_codegen.cpp:1763-1767`, `6b1d992`); an operand of ITERATE changes the bytecode format. `tests/engine/containers.py` lists it in `KNOWN`.
- When GDScript passes a container as an argument or writes it to a member with `set()`, an invalid enum value or `None` in a non-nullable element goes undetected until the element is read. Spec §6.1.2 requires a program error at entry. With `pub enum State { OFF, ON }`, GDScript can pass `[27]` as `Array[int]` and `[null]` as `Array[Node]` to `pub func count(states: Array[State], nodes: Array[Node]) -> int: return states.size() + nodes.size()` and get 2. `tests/engine/containers.py` lists this in `KNOWN`.
- Reading an empty container without an element type where a typed one is expected says only "Expected Array[int], found Array.". It should name the cause and the fix, as 0.5 spec §3.8's known limitation on untyped views explains: "found an empty Array without an element type, which resize() or a write through an untyped Array puts in. Resize or write through Array[Array[int]]."
- GDScript can pass an `async func() -> String` where `func() -> Task[int]` is expected. `.call()` then reports the mismatch only at the `await`, while `callv()` refuses at once. Read from the code, not run.
- `call()` by a name that is not pub fails without naming the method or the cause. It only says that calling `call()` failed.
- Ordering of arrays of engine types as spec §4.4.2 says. It differs from the engine's operators only with NaN, so it waits for the open question on NaN.
- Range checks of ints passed through an engine method's value, as `f.call(x)` (spec §6.2). The value is the engine's Callable, which converts without them.
- At exit, Godot 4.8's GDScript also takes its script off every object still alive, which frees what a leaked object's members hold (`modules/gdscript/gdscript.cpp:2272-2296`, `c51ff06e8`). This language does not, as its leak report at exit (0.5 spec §6.7) lists those instances later. So on 4.8, Ring's leaked consumables keep their scripts and `consumable_info` resources in use, which GDScript frees; Ring's `reset()` frees them by hand meanwhile (`tests/engine/ring/breakout/scenes/managers/breakout_manager.pet`). Matching 4.8 means taking the report before the scripts come off, which changes what it lists.
- Destruction order of `LambdaCallable` at exit when `WorkerThreadPool` holds unclaimed tasks (`main/main.cpp:5268, 5295`, `core/object/worker_thread_pool.cpp:855-880`, `ed1daf0`). Add an engine test and verify teardown.
- Before the bytecode format gets its version, with Mod, settle these decisions of the format:
  - the await instructions do not carry the type of their result;
  - `Task[T]` holds T as a key string in the type table and as a type index in instructions. Function type names, `base_signature` and `interface_signatures` are strings too, where new type information takes a type index (`src/bytecode/module.h`);
  - `SOME`, and `BOX` before a write into a container, are emitted or not by type at compile time, where each other operation on values has a form that acts by a type operand (`src/bytecode/opcodes.h`, `src/compiler/lower.cpp`);
  - opcodes are numbered by their position in the X macro, so inserting one renumbers the rest;
  - `Function::params` repeats a prefix of `slots`, and `CALL_AWAIT_BUILTIN` is recognized by its method name.

## Editor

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
- A headless editor that exits right after its work can crash as it exits, 0xC0000005 on Windows (godot#111048, fixed by the unmerged PR #123658). It meets a fresh copy's first run, which loads this extension in its first scan, and the first run after another build wrote the documentation cache. `pet` ignores the code of its first import and reads the command's whole result. Once the engine has the PR, check the runners' imports again.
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
- The hint of 0.5 spec §6.5 on an exported property whose setter syncs a node. Its default value never passes the setter, so `_ready` should sync it once.
- The warnings of spec §6.6.1, §6.6.2 and §7.1.2:
  - a literal `get_node_or_null` path that no scene has;
  - a scene that nothing references lacking a node that another scene has, or a value for a must-assign export. Neither gives a diagnostic now. The scene checks pass on no warnings: `Analysis::check_scene` checks without them, and the build, the editor and LSP sessions show only its errors;
  - writes to a resource known to be shared.
- The error explaining why a GDScript file cannot extend a class of this language (spec §7.3.1).
- The quick fix of 0.5 spec §7.2 for a `$X` that no scene has: store the node in a typed member where it is added, as `var tetromino: Tetromino?`. No fix is offered now. The places that add the node are not known to the check.
- Lints are to be checks in the checker, sharing the warnings' diagnostics and `@warning_ignore` (spec §7.1.2), not a pass of their own. Split them out only once the checker grows hard to maintain for them; a new pass is the owner's decision.
- When lints are added, consider a hint on ordering arrays whose elements can be NaN. GDScript's results differ there (spec §4.4.2).
- When lints are added, a warning on a method that overrides a `pub` method without writing `pub`, for projects that want visibility written everywhere (spec §2.4). Such an override is `pub` unwritten (owner, 12-16).
- When lints are added, a warning on a string in single or double quotes that spans lines, for projects that want such strings in triple quotes (spec §1.3.2). The owner (12-16) leaves what a project wants to forbid to lints.
- With the lints, a warning on code that relies on the order of side effects between an assignment's target and its right side (spec §4.3.2, design-notes). Also on a call that changes a variable its expression read before it (spec §4.1.1).
  - Examples are `next_slot().value = compute()`, whose calls run in another order in GDScript, `arr[i] = next()` with `next()` assigning `i`, and `items[f()] = b` with `f()` assigning `items`.
  - The owner (12-09): a literal whose later element changes what an earlier key read gets this warning. With `a` holding `[1, 2]`, the first key of `{a: 1, a.pop_at(1): 2}` is `[1]`, as the literal is built after its elements (spec §4.1.1).
- With the lints, if it can be found, a warning on a callback of `map()`, `filter()`, `reduce()`, `any()` or `all()` that changes the length of the array it runs over (spec §4.5.1). In GDScript such a callback crashes `map()` and `filter()`.
  - It needs a rule in the spec and a count of its noise in the corpus first. Corpus v3 has no confirmed case of the last kind (design-notes).
- When lints are added, consider a warning on names spelled as this language's keywords, such as `async`, or `None` as a value of a named enum (spec §1.3.1). They are legal but not recommended.
- When lints are added, a warning on a method named like a utility function, as GDScript's `SHADOWED_GLOBAL_IDENTIFIER` gives. A direct call of the name calls the utility function (spec §2.3). Of 13 first-party files in the corpus that call such a method directly, 12 mean the utility function.
- Compiled bytecode is checked against its own source only. A game run from the command line without a build keeps old bytecode. That happens after a change to a scene or to a script it uses. Only the runtime checks (signatures, `$X` classes) then catch the difference. The analysis knows what each script read, but keeps it only in the editor's memory (architecture §2.1).
- The typed inspector panel for exported structs and enums with payloads, an EditorInspectorPlugin that this extension registers. Until then the engine's generic Dictionary editor edits them.
  - A `None` field has no key in the stored value (0.5 spec §10.1), so the generic editor does not show the field. The panel, or a stored format of their own for exports, shows it.
- The check of stored values sees a resource file's containers after the engine converted them to the member's type, as the scene index loads the file. When the conversion fails, the engine prints an error and leaves an empty container, which the check does not see; nor does it see a conversion that loses a value.
- The scene index merges an inherited scene's overrides by path (`read_scene` in `src/adapter/editor/scene_index.cpp`). Since 4.6 the engine finds them by `unique_id` after a base scene renames a node (`scene/resources/packed_scene.cpp:286-299`, `ed1daf0`). So a check may report a false error until the inherited scene is saved again.
- An external resource whose edited flag is up but whose content Godot has not changed gets the notice that the disk replaced its unsaved changes, when its file changes on disk. The notice compares the resource with the changed file (`edited_resource` in `src/adapter/editor/editor_compat.cpp`).
- Completion of the names in strings that the checks read but completion does not offer (spec §7.1.2). They are property names, as in `set_deferred("speed", v)`, members of other objects, as in `other.connect("hit", f)`, and the paths of `get_node("...")`.
- Completing a bare name takes about 75 ms in the test project, GDScript about 21 ms. Our check takes 19 ms of it. The editor spends most of the rest on about 2550 options. GDScript's list lacks about 470 editor classes.
- Declarations that are not pub show in the editor's help beyond their own file. The engine's documentation has no visibility (`core/doc_data.h:698-720`, `ed1daf0`). Keeping them to their own file needs support from the engine, to be sought later.
  - Structs, interfaces and inner classes have documentation classes of their own, which the whole project searches (`editor/doc/editor_help_search.cpp:113`).
  - Enums and members are listed on their class's page.
- The two-way migration tool (0.5 spec §1.2, §13.4).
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
  - The report lists by-name access with names that are not literals, and `get_name()` on signals. Their members may need `pub` (spec §6.3.1).
  - In a dry run, which writes no `.pet`, a message that names a place of another file still gives the `.pet` and its line, as "has errors (res://Scripts/Global/Global.pet, line 156)" in SonicWorldsNext. The report's own places are those of the `.gd` files.
  - A class that stays in GDScript gives its enums as `Dictionary` constants. So a migrated file's `CharacterRegistry.CharacterType.X` is an error. In corpus v2, 18 of 50 sampled dot accesses on a `Dictionary` are such reads, of 7,009 in 53 games (migration-v2).
  - Forms that keep their file from converting back. The three games of 0.3 meet none, and each of their files converts back and runs.
    - methods of `T?` on more than a name or with an argument that may have effects, and `expect()` but as what a variable or a name takes;
    - `:=` of a value that GDScript reads untyped, which it cannot infer;
    - members passed by name but where a variable is declared, and `instantiate(...)` with them into `:=`;
    - `Some(_)` before a branch of `None`;
    - a typed literal of a class without a global name where GDScript knows no type for it, and `State(x)` in a constant;
    - an outer class's static member by its name alone.
  - Two rewrites of reverse conversion do a thing at another time than the source does (`src/compiler/reverse.cpp`):
    - `filter(p)` on a member of type `T?` reads the member again after `p.call(x)`, so a predicate that assigns the member changes the result. Rewriting it only for locals and parameters closes that;
    - `expect(message)` becomes an `assert` after the assignment. A message that reads the target or has effects then differs when the value is there, and a release build drops the assert (`modules/gdscript/gdscript_compiler.cpp:2181-2198`, `ed1daf0`). Candidates: the assert before the assignment when the receiver is a name, or refusing only such messages.
  - Reverse conversion writes `line.points[0] = p` as it is. GDScript 4.7 no longer writes such a change back to the engine property (godot#120406, open), so the converted script loses it. It should write the copy back itself while that is open.
  - A local declared with `:=` of a typed container literal converts back untyped, as GDScript infers it, and a typed variable, parameter or return it flows into then fails (`modules/gdscript/gdscript_vm.cpp:1454`, `ed1daf0`). A local `const` is the same. A class constant now takes its type written. No converted file of corpus v2's rerun meets either.
  - Reverse conversion could also have Godot's GDScript compiler check what it writes, and restore the files when that fails, as `cargo fix` does. First check whether an extension can check one GDScript file. It only finds output that does not compile, which a person sees on opening the project anyway, so it comes after the re-parse check (getting-started, "转回 GDScript").
- Before 1.0, localize the items this extension adds to the code editor's context menu, "Find References" and "Format" (`src/adapter/editor/pet_editor_plugin.cpp`).
- A bottom panel listing the errors that keep the project from running, wanted in 0.3 or later. A click opens the file at the line.
  - Now the errors reach only the Output panel and a toast (`src/adapter/editor/script_compiler.cpp:62`).
  - GDScript compiles as the game loads, so its debugger shows them. C# opens its MSBuild panel on a failed build (`modules/mono/editor/GodotTools/GodotTools/Build/BuildManager.cs:51-56`, `ed1daf0`).
  - Consider a toast too when saving a scene breaks a script.
- The debugger's evaluator in a frame without an instance, as a static function's, resumes the game instead of answering, as in GDScript. The engine leaves its loop there; continuing it would be an upstream fix (`core/debugger/remote_debugger.cpp:553-556`, `ed1daf0`).
- The debugger's evaluator reads members through `Object::get`, so only `pub` ones. 0.5 spec §10.5 says the debugger sees all members, as the members panel does.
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

- The test runners let a fresh copy's first editor run crash as it exits, for godot#111048 (`tests/engine/run.py`, around `older()`'s copies). A crash of ours there passes too: `d17f9bcb` fixed one that every script calling `Time` met on exit for 41 days. Each run now has a cache directory of its own (`prepare_project()`), so no other build's documentation cache sets the crash off: allow only the crash whose stack matches godot#111048 on Linux, where the engine prints one, and fail any other. Windows prints no stack, so it keeps the allowance. (Surveys of 12-10, `local/work/2026-12-10/agentic-practices/report.md` item 3.)

- Migrate one or two popular open-source games with the migration tool as real-code tests. Keep `thirdparty/ring` as a real-code test.
  - deck_builder_tutorial runs as the `deck` group, and the FPS kit and Ring as `fps` and `ring`, each the tool's output finished by hand. They are the games of 0.3. Next is tanks-of-freedom-ii, from 0.4 on and gating no release. Finishing it rewrites its `Dictionary` data layer to structs, a change of paradigm that the tool does not make: about 1,000 to 1,400 places are left at `4c34d25`. Until then the tool-migration survey measures what the tool leaves in it.
  - Inheritance trees with an `@tool` file hold 44% of godot-open-rpg's scripts and 6% of the scripts of corpus v1's games ([corpus-counts](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/corpus-counts.md)).
- The compiler tests run with 4.7's tables alone. With 4.6's, `INT64_MIN` changes 1 assertion. With 4.5's, the error for `@export_multiline`'s arguments also stops one case. With 4.4's, the errors for exports of a Variant or a T? and the lack of `duplicate_deep` also change 20 assertions, and stop a second case.
- No engine test saves open scenes first before 4.7. The editor checks there leave out the refactorings and quick fixes, which close and save tabs through 4.7's interfaces (`NEEDS` in `tests/engine/run.py`).
- The `reverse` group of the language tests asks the converter itself which scripts it converts, then converts those (`tests/engine/run.py`). A script that it newly refuses only leaves the set, and the group passes. The three games guard real code, as each must convert with nothing left out. Give the group its expected refusals, or the number converted, 47 at `fd60f9a`.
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
  - a scene-saved value triggering a pre-ready setter error, and `if is_node_ready():` guarding it (0.5 spec §6.5);
  - GDScript assigning a cancelled `Transform3D` coroutine result (0.5 spec §9.8);
  - a lambda created before a body-only hot reload running its old body (§6.6.3).
- The style rules of the Chinese documents are checked on a commit's changed lines only. `python tools/check_doc_style.py --all README.md docs/*.zh.md`, which reads the documents whole, ran in CI's Pre-commit workflow until `6a96280c` removed the workflow (owner, 12-15), and runs nowhere now. A rule added to the checker does not reach text already written. Open: whether the whole-document run belongs to a release's gate or to a hook.

## Performance

Engine methods with a MethodBind, also the accessors of engine properties, are called through its ptrcall. Vararg methods and other languages' methods and properties still go by name with Variant arguments.

- `script_new` is 906 ns per turn against GDScript's 422, with the loop, since `a8e6538a` (12-09 evening). The owner (12-09): left out of 0.5, as making objects seldom stands in a hot loop.
  - It spends about 168 ns making the engine object, then the godot-cpp binding, about 100 making the instance, 67 or more on the initializers through `vm::call`, and about 190 releasing the object it overwrites.
  - Computing each class's initializer chain at load and allocating members with the storage would take a new analysis at load.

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

- Whether a migration can write the conversion of a `Variant` read into a typed place, as `var player_max_health: int = init_message["player_max_health"]`. Ring has 12 such places (`breakout/scenes/managers/breakout_manager.gd:124-155`), tanks-of-freedom-ii about 100. GDScript converts there by its strict table and fails otherwise, in a debug build (`modules/gdscript/gdscript_vm.cpp:1425-1448`, `core/variant/variant.cpp:532`, `ed1daf0`). Neither `int(v)` nor `int.try_from(v).unwrap()` converts as that table does, so the error stays for a person.
- Whether `get_node()` of an exported `NodePath` takes the class of the nodes that the scenes store there, as an exported node takes it in a migration. tanks-of-freedom-ii keeps `@export var swap_target: NodePath` and reads its members through `var swap_target_node: Node = get_node(swap_target)` (`scenes/ui/online/lobby_player.gd:34-45, 166-186`). Eight such declarations stay `Node` there, and each member read is an error.
- How the migration rewrites a GDScript `_init` that awaits. Spec §2.2 makes `async func _init()` a compile error, as `new()` would hand out an object whose `_init` has not finished; GDScript's `new()` returns at the first suspension and runs the rest later. Corpus v3 has 109 such files in 79 projects, which the migration now leaves as errors.
