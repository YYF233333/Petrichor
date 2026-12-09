# Backlog

`First` and `Next release` are in order; the rest are not. Remove an item as soon as it is done or settled, leaving no trace; record decisions in the spec or architecture and leave history to git.

## First

Refactorings that remove code, taken in this order. Each minor release takes one batch of them (AGENTS.md, Workflow). The line counts are estimates from reading the code.

- Small ones seen in 0.5's batch:
  - `compound_operator` (`src/compiler/lexer.cpp`), a switch of 11 cases, from the lexer's table: a compound assignment's spelling without its last `=`;
  - the bytecode's `u8` and `get_u8` (`src/bytecode/module.cpp`) as the other integers are, about 5 lines less;
  - one function for the five lookups in sorted tables of `src/compiler/builtin_api.cpp`, which differ in the element's type and key;
  - one walk up FakeEngine's class chain (`tests/compiler/fake_engine.h`) for the five loops left, as in `find_constant` and `find_enum`.

## Next release

0.5, at the end of the week Godot 4.8 comes out (architecture §5, step 12), in order:

- Follow Godot 4.8's release at once, as the 0.1 release notes promise: move the engine facts to its commit with `tools/update_engine_facts.py` and re-read the facts it lists, 111 of 265 against master at 10-19. The 196 engine citations of `docs/architecture.md`, checked against the same commit, lie outside the tool's table and move by hand. The methods and constructors that `runs_code()` (`src/bytecode/module.cpp`) lists as running no script are read again too. CI runs the suites on rc1 since `be35306`, and they pass. The facts can be read against rc2 first, which leaves the release day only the changes since rc2.
- The bytecode's groundwork, so that the interpreter and native code both get it (architecture §2.2). Each is done when it is no slower than GDScript; one that cannot be goes to 0.6 if the owner agrees. Times are net ns per operation against GDScript from `benchmarks/run.py --export` (12-08, while two reviews ran), by case name. In order:
  - names between classes linked once, until a script gets a new image (architecture §2.2):
    - linked: members and methods of other objects, static methods, `Class.new()` and GET_SCRIPT. Per operation with the loop, 12-08 after the link: `other_int_read` 18.7 against 21.1, `other_int_write` 17.9 against 17.7, `other_method` 55.0 against 56.1, `other_static_call` 38.7 against 39.3. Less each language's loop of `total += 1` (2.21 and 6.79), they are still slower: 16.5 against 14.4, 15.7 against 10.9, 52.8 against 49.3, 36.5 against 32.5. Left in them: the call into the engine for the instance, and for a method the spin lock and two shared_ptr copies of `scripted_object`, which an InstanceContext that borrows would drop. `StaticCallable` (a static function or `new` as a value) still loads its script by path at each call;
    - linked too since `9e439ed4`: class checks, other classes' static variables, singletons and autoloads. Net of the loop, 12-09: `is_script_class` 19.1 against 26.2 and `other_static_var` 13.5 against 42.5 are done. `object_array_loop` is 56.5 against 3.6 per element: reading, holding and clearing the element take about 37 ns, and the check the spec asks for about 20, which GDScript does not make. Agreed with the owner 12-09 for the next batch of links:
      - The engine checks the class and script of every element written into an `Array[Piece]` (`core/variant/container_type_validate.h:108-140`, `ed1daf0`). An element goes wrong after that only as null, or when its object's script is replaced, which frees the instance of this language. While no instance has been taken off a live object, an element of a class of this language needs only the null check; after the first, the full one. Only a C++ extension that writes elements past the engine's check then meets its error at the use, not at the loop;
      - CLEAR of an object slot by its own path;
      - the case iterates 64 different objects, as real arrays hold, where GDScript also counts references: about 23 ns per element (12-08 profile). Reading each element through the engine stays until native code. `engine_singleton` is 29.7 against 6.3 and `autoload` 25.8 against 19.6, with no lookup left: GET_SINGLETON and GET_AUTOLOAD with their temporary still take about 19 and 16 ns, for a cause not found yet (samply, with the owner there). In the same runs `signals` went from 0.83-0.87 of GDScript's speed to 0.72-0.79, on no path the batch changed;
    - entry checks (arguments from the engine, results, members written by name) and `exactly_typed` still compare classes by path, as `ValueCheck` carries no class index. Right, but not linked;
    - a script without a name reads as its engine class in errors: "Array[Node] holds Node, not Node.";
  - temporaries: dead slots build no containers since `5443b7b3` (architecture §2.2, "死槽位"), and `temp_arrays` went from 212 to 145 ns per turn against 131, `temp_dictionaries` from 314 to 238 against 214-219. Less each language's loop they are still 15% and 13% slower. Left: a literal such as `[i, 1]` is built by NEW_CONTAINER and generic `push_back` calls, and a temporary is copied into its local and then cleared, not moved there. Moving it would also take MOVE_VALUE and CLEAR, about 40 ns, out of `script_new` and `untyped_dict_reads`;
  - `script_new`, `untyped_dict_reads` and `await_immediate`. Since `3bf412f5`, with the loop: `script_new` 807 against 375, `untyped_dict_reads` 65.7 against 24.9.
    - `script_new` still spends about 168 ns making the engine object, then the godot-cpp binding, about 100 making the instance, 67 or more on the initializers through `vm::call`, and about 190 releasing the object it overwrites. Computing each class's initializer chain at load and allocating members with the storage take a new analysis at load, which waits for the owner.
    - `untyped_dict_reads` spends about 20 of its rest on MOVE_VALUE and CLEAR, which moving temporaries takes.
    - `await_immediate` is 340 against 57 (12-08). An `await` of a function that returns at once builds its coroutine frame on the heap and lists its task at every call, where GDScript builds its state only when the function suspends (`modules/gdscript/gdscript_vm.cpp:2592-2607`, `ed1daf0`). Moving the frame to the heap at the first suspension needs a design first.
- `@tool` as spec §12.6 settles it, and the migration takes `@tool` files and their trees (architecture §6.6's exclusion goes).
  - Gather into one check the about ten branches on `Engine::is_editor_hint()` that mean no code runs in the editor.
  - `PetScript::set_image` swaps every instance's image without comparing declarations. A structural change must turn the instances into placeholders instead, or a changed layout corrupts memory.
  - On a placeholder the runtime now says "The receiver is not a Petrichor instance." (`src/runtime/vm.cpp:1403, 1807`). The error must name the script and say it lacks `@tool`.

## Later releases

By release, as architecture §5 (step 12) themes them; each takes what the one before leaves.

- 0.6:
  - A native code probe right after the groundwork. One complete AOT path from the same bytecode, for an integer loop and a particle loop. Check its results, error lines, call stack, fallback to the interpreter and speed. When and how native code is generated and delivered follows from it (architecture §7).
    - It reads only engine layouts that have not moved from 4.0 to 4.7.2 and master, as the engine's C# glue mirrors them: a Variant's type, payload and object pair, and a Vector's data pointer. A loop over an Array or a packed array may then take its length and first element once. CowData's header moved in 4.3 and 4.6, and Object's fields in most releases. Dictionary lookup, ObjectDB and reference counting are protocols as well as layouts, so they stay with the engine. Check what is read when the library loads.
    - Before 4.5, the engine hands out a read-only Array's elements through a stand-in, not their address (`core/variant/array.cpp`, commit `883ca56517`).
  - The headless service that stays between commands (Editor), after a probe of what the analysis lacks without `-e`.
  - Mods end to end, as an internal feature that users are not told of: a package compiled alone from declarations without bodies, with the four link checks working once it is mounted (architecture §6.1). With it, the decisions of the bytecode format (Runtime).
  - Exported games on Android, iOS and Web (architecture §6.3) run in CI on the Web (4.4 to 4.7) and on Android emulators (4.7 on x86_64 and x86, 4.4 on x86_64), with the language scene for the 32-bit layouts. Left:
    - arm32 has not run, as CI has no ARM emulator;
    - iOS in the simulator. 4.7.2's simulator `libgodot.a` has no `_main` for arm64 under Xcode 16.4, so the build is x86_64, which runs only under Rosetta;
    - `playwright install --with-deps` once hung for over 6 minutes in CI (run 47153738742);
    - the addon's deepest path, in the iOS xcframework, is 125 characters, so unpacked deep on Windows it passes the 260 of `MAX_PATH`.
- 0.7, the semantics that would change what legal code means: the open questions marked "Before 0.9"; checks that refuse legal code, such as narrowing after branches meet (Language); the defects of Runtime.
- 0.8, the tools the spec names: its warnings and hints, with the IR's liveness (Editor, Performance); the debugger's gaps and the call stack across `await` and deferred calls; function times in the profiler; diagnostics that serve programs. Also the editor's gaps, such as the panel of errors and the inspector of exported structs. The project then stays at 0.8 for outside projects.
- 0.8.x, while it stays: user-defined generics (Open questions); when and how native code is generated and delivered; the agent evaluation; what promotion needs (architecture §5, step 13); performance; and the migration tool by outside reports.

## Language

- After 0.3.1's migration batches, in 0.5 if there is room: a node whose engine class is more derived than its script's native base is typed as both. The engine attaches such a script to any node of a derived class (`modules/gdscript/gdscript.cpp:415-419`, `ed1daf0`). Agreed with the owner on 11-29; the spec is written when the implementer starts.
  - It applies to the types the scenes give: `$X`, `%X`, literal `get_node` paths and stored values. `self` in the script stays the script's class, since the script may sit on other nodes.
  - Members of both are found, and the node fits places of either type. Scenes that give different engine classes give their common base, as now.
  - Corpus v2's games have 887 such nodes, with 545 scripts in 70 games. Most are `Control` scripts on containers (132 on `VBoxContainer` or `MarginContainer`), `Node` scripts on `Node2D` (92) and `CollisionObject3D` scripts on `Area3D` (56). Only about 20 errors come of it, as code seldom reads the engine class's members through them.
- A scene that stores `null` for an `@late` export over a value its base scene stores is only a program error at run time: the entry check refuses the null and the base's value stays (spec §6.3; `scene/resources/packed_scene.cpp:229-238, 494, 980-1000`, `ed1daf0`). The scene check sees both values and could report it on the scene.
- Load cycles the check misses (spec §7.6): a subclass in another file that uses its base's `preload` constant as a value, and a constant copied through two or more constants. Both load the script at run time without an edge (`load_edges()` in `src/compiler/script_classes.cpp`); the old token scan missed them too.
- A track naming an engine property that ClassDB does not list is refused, as `current` of AudioListener2D (spec §7.7). The engine takes such a name through `_set`. The check could ask an instance of the class for its properties.
- `find_key()` of `Dictionary[T?, V]` for an object `T`. The engine gives null for a missing key and for a None key.
- Scenes used as roots that the checks do not know as such (spec §7.2, §7.3, §7.5):
  - autoloads that are scenes, and the paths that `change_scene_to_file()` and a MultiplayerSpawner name. The spec does not list them. Such a scene counts as referenced by nothing, so it may lack a node that another scene has without an error;
  - for the node paths of a script, all but the main scene. The script check does not ask how a scene is used (architecture §6.4). So a scene also inherited may lack a node without an error, which the run-time check catches.
- The root of a scene that only GDScript uses as a root (spec §7.5). Is it a compile error when it lacks a must-assign export? GDScript can assign one after `instantiate()`. Now only the checks at run time look: at ready, or at a read before it.
- Another file reading a type from a `preload` constant (spec §7.4). The check of another file reads no resources, so `Visuals.STYLE` of `pub const STYLE := preload("res://style.tres")` is a compile error there, asking for the type to be written. The declaring file's declarations should take the resource's type instead, as a subclass already reads its base's declarations with the resources. deck_builder_tutorial reads three such constants in four places, as `card_ui.BASE_STYLEBOX`. A struct field and a parameter written `style := preload(...)` go the same way.
- The errors about a struct's layout come from lowering (`struct_index` in `src/compiler/lower.cpp`): a struct of a script with errors, and a field typed by a resource, as above. They show at the start of the statement or function, as `3:1` for `func f(look: Visuals.Look)`, where the errors about a member show at the expression. A check that does not lower misses them, as the migration's with inflows. The checker should report them, at the type or the expression.
- A track or synchronized property whose path leads to no node: a warning (spec §7.7). It goes with the warnings of spec §7.2.
- Members that animation tracks and synchronized properties name, unchecked for `pub` and existence (spec §7.7, §10.5):
  - through a path that leaves the scene storing it, as from an AnimationPlayer at its root;
  - after the first subname, on a resource of this language, as `health` in `Body:stats:health`.
- Animation tracks in an inherited scene. The checks read the `root_node` and the libraries of the scene's own layer only (`src/adapter/editor/scene_index.cpp:240-245, 295-307`). So a derived scene can miss an error or get a false one.
- Types of a C# class's members that are narrower than what is seen (spec §11.1):
  - an exported object property is `Object?`, as its class is only in the hint string;
  - a method's parameters and results have their native class, as the engine's generator drops the script class.
- An assignment inside a branch forgets the `None` narrowing of every level, the outer ones and sibling branches included (`Checker::forget()`). An `if` keeps one branch's narrowing only when the other must leave. So legal code that relies on narrowing after branches meet can be refused. The fix keeps the outer state per branch and intersects it where they meet.
- Whether GDScript should see a `pub` function's containers whose elements exist only in this language (spec §3.14). Overrides of engine virtuals returning `Variant` and `pub` static variables do not apply that rule now. A foreign element is a program error when read, with no memory problem.
- In an inner class, a bare value naming an outer class's instance function is refused for want of an outer object. That holds even when the inner class's engine base has a method of the name. Bare-name resolution looks up engine members first (spec §4.1), and GDScript takes the engine method.
- A script without a path cannot take a method of its own struct as a value. The value names its class by the script's path. The verifier then rejects the module as an internal compiler error (`src/compiler/lower.cpp`, `struct_method_call`). A script made at run time in the editor, as by `PetScript.new()`, has no path.
- A payload enum whose variant names the enum itself is never freed after a compile. The field's type holds the enum's values, which hold the field (`Type::values` in `src/compiler/types.h`, `check_variant_fields` in `src/compiler/checker_names.cpp`). Each compile of such a script leaks them, and the editor compiles at every check, as with `enum Expr { NUM(v: int), ADD(items: Array[Expr]) }`. CI's sanitizer job runs without leak detection until then.
- An index of a vector constant, as `V[0]` of `const V := Vector3(1, 2, 3)`, is refused in a constant expression, though spec §4.5 lists indexes of constants. The engine computes the vector when the class loads, and the compiler folds only indexes of what it knows (`fold_subscript` in `src/compiler/constant.cpp`); the constants function could index the computed vector with GET_INDEX. The same holds for `Color`, `Basis` and the other values the engine indexes.

## Runtime

- When the `_init(...)` that `new(...)` calls with arguments is a program error, the chain ends, but the object already sits in a temporary (spec §6.1). A RefCounted one is released with the frame without first losing its script instance, and a Node is not freed. GDScript frees both (`modules/gdscript/gdscript.cpp:195-203, 241-246`, `ed1daf0`). The initializers' and a bare `_init()`'s errors already free it (`discard()`, `src/runtime/method_callable.cpp`).

- A struct method taken as a value binds the class image of its creation (`src/runtime/method_callable.h`, `StructMethodCallable`). After a hot reload it still runs the old body, unlike spec §12.4.
- An inner class that extends the class around it makes their images hold each other, through `base` and `inner_classes` (`src/runtime/class_image.h`). So the images are never freed, nor their static variables, even after the script unloads.
- Comparing and hashing a struct, a payload enum or `T??` uses the raw object id of a nested `T?` field. A freed object there does not compare equal to `None`, though it does at the top level (`src/runtime/values.cpp`).
- A packed array in a constant's Array or Dictionary can be changed through a shallow copy of the container, such as `duplicate()`, `values()`, `slice()`, `filter()` or `+`. A callable given its elements and GDScript reading the constant can change it too. Only reads straight from the constant give copies (spec §3.8, §4.5). Corpus v3 has one such constant among 25,727 constant Arrays and Dictionaries, in a test. A Dictionary's key, read-only too, leaks the same way, and the changed key is no longer found: with `key := d.keys()[0]` an `Array[PackedInt32Array]`, `var element := key.duplicate()[0]` then `element[0] = 9` leaves `d.has(original)` false (07b review).
- A Task of another result type is described by its class alone, as in "expected CoroutineTask, found CoroutineTask".
- Messages name an inner class by its path, as `res://a.pet::Plain`, where the script writes `A.Plain`.
- Reading an empty container without an element type where a typed one is expected says only "Expected Array[int], found Array.". It should name the cause and the fix, as spec §3.8's known limitation on untyped views explains: "found an empty Array without an element type, which resize() or a write through an untyped Array puts in. Resize or write through Array[Array[int]]."
- GDScript can pass an `async func() -> String` where `func() -> Task[int]` is expected. `.call()` then reports the mismatch only at the `await`, while `callv()` refuses at once. Read from the code, not run.
- `call()` by a name that is not pub fails without naming the method or the cause. It only says that calling `call()` failed.
- Ordering of arrays of engine types as spec §5.2 says. It differs from the engine's operators only with NaN, so it waits for the open question on NaN.
- Range checks of ints passed through an engine method's value, as `f.call(x)` (spec §10.6). The value is the engine's Callable, which converts without them.
- A Callable of another language after `bind()`, called through a function type, is taken for a function value of this language (spec §8.1). A program error in this language's code that it calls then ends the caller's run silently. The engine does not show what a bound Callable wraps.
- At exit, Godot 4.8's GDScript also takes its script off every object still alive, which frees what a leaked object's members hold (`modules/gdscript/gdscript.cpp:2272-2296`, `c51ff06e8`). This language does not, as its leak report at exit (spec §6.7) lists those instances later. So on 4.8, Ring's leaked consumables keep their scripts and `consumable_info` resources in use, which GDScript frees; Ring's `reset()` frees them by hand meanwhile (`tests/engine/ring/breakout/scenes/managers/breakout_manager.pet`). Matching 4.8 means taking the report before the scripts come off, which changes what it lists.
- Destruction order of `LambdaCallable` at exit when `WorkerThreadPool` holds unclaimed tasks (`main/main.cpp:5268, 5295`, `core/object/worker_thread_pool.cpp:855-880`, `ed1daf0`). Add an engine test and verify teardown.
- Before the bytecode format gets its version, with Mod (architecture §6.1), settle these decisions of the format:
  - the await instructions do not carry the type of their result;
  - `Task[T]` holds T as a key string in the type table and as a type index in instructions;
  - opcodes are numbered by their position in the X macro, so inserting one renumbers the rest;
  - `Function::params` repeats a prefix of `slots`, and `CALL_AWAIT_BUILTIN` is recognized by its method name;
  - hot reload compares declarations by a list kept by hand beside the serializer's fields. Driven by those fields, a new field would count by default. The list already lacks `checks_elements` of a built-in method (`same_initializers` in `src/runtime/class_image.cpp`).

## Editor

- A quick fix for a property written on an `Object?`, as `o.foo = 1`, which is reported as possibly `None` without one. The migration already writes it as `o.unwrap().set("foo", 1)`. The owner (12-09): take it in some later batch.
- Renaming through binary `.scn` and `.res` files, by an engine resave of `PackedScene._bundled` (design-notes). Until then such a reference refuses the rename (architecture §6.4). Done when someone asks for it.
- A rename with a scene part writes the scene files and reloads the open ones that show their nodes, which clears their undo histories. An open scene with unsaved changes is saved first (architecture §2.3).
  - An open scene could take the change through its own history, as the editor rewrites NodePaths. Its nodes would first need the scripts' new exported properties.
  - Closed scenes and resource files have no unsaved form in the editor.
- Undoing a refactoring adds a step to a tab edited after it, which keeps that edit (architecture §2.3). Ctrl+Z there then undoes that step in that script alone. The refactoring's text comes back in the tab, unsaved, while the files stay undone.
- A refactoring in Godot that changes a script the LSP client has unsaved changes to is refused (architecture §2.3). The server cannot save the client's text. Should it instead write the file and leave the conflict to the client?
- Member names in the `advance_expression` of AnimationTree transitions. Find references and rename do not see them, so a rename breaks the expression silently. They are expressions evaluated at run time, not a literal-name position of spec §10.4. Corpus v2 has 447 in 63 files. Candidates: list them as unchecked candidates, or parse the expression and check it as the spec checks literal names.
- "Fix all" takes one round, so it leaves a fix nested in another of its kind (`fix_all` in `src/compiler/compiler.cpp`). Read from the code, not run.
  - In `connect("died", Callable(self, "_on_died"))` of a signal and a method that are not `pub`, it rewrites the call and leaves the `Callable`. A second "Fix all", or the fix itself, takes that.
  - With one such line the item is listed and applies one fix. `fixes_all` counts the distinct fixes to list it (`src/adapter/editor/script_compiler.cpp`).
  - Candidates: rounds until no fix applies, as `migrate()` runs them; or the item listed only when a round applies two.
- An icon for `.pet` scripts, plus a standalone mark and an organization avatar before 0.9. The release notes of 0.1 ask reviewers what the script icon should be.
- The dialog that creates a script shows "No suitable template.", as this language has no templates. The script is created all the same.
- A headless editor that exits right after its work can crash as it exits, 0xC0000005 on Windows (godot#111048, fixed by the unmerged PR #123658). It meets a fresh copy's first run, which loads this extension in its first scan, and the first run after another build wrote the documentation cache. `pet` ignores the code of its first import and reads the command's whole result. Once the engine has the PR, check the runners' imports again.
  - Fresh copies of the acceptance project with this branch, official 4.7.2, 11-30: the first `--import` crashed in 3 runs of 3, and the first `--export-release` wrote the game and crashed in 2 of 3. With `--frame-delay 800` the imports exited 0 in 2 of 2.
  - After the .NET editor wrote the cache, a run as `pet` starts it on an imported project crashed in 3 of 3, and so did an `--import` of an imported project without the addon. With their own build's cache, both exited 0 in 2 of 2.
- On Windows, `--petrichor-build` cannot copy the extension's library while an editor has the same project open. Each editor process loads a copy named `~<library>`, which the open editor holds (`platform/windows/os_windows.cpp:488-504`, `core/extension/gdextension_library_loader.cpp:196`, `ed1daf0`).
  - The build still runs and prints its result. The process then ends with 0xC0000005 instead of its own exit code (two headless editors, 11-19).
  - The same holds for any second editor process on the project, such as a language server started apart from the editor.
- For 0.6: the headless service that stays between commands and yields to an editor opened later (architecture §6.5). On Windows such an editor lacks this language while the service runs, as above. Both processes also write the same `.godot/`. Without it each command opens the project again: 2.6 s for the generated project of 1000 scripts, about 7 s for tanks-of-freedom-ii (Performance).
  - First a probe: what the analysis lacks in a process started without `-e`, which loads the library without the copy.
  - Two `pet` commands at once without a service each start a headless editor, and they share `pet.out` and `pet.log` (`run_headless` in `src/pet/pet.cpp`). The service should make the second wait for the first or use it.
- Hover in the language server shows a `##` comment as written, its BBCode tags such as `[param amount]` included. GDScript's server turns them into Markdown (`modules/gdscript/language_server/godot_lsp.h:1919`, `ed1daf0`).
- After a save, check the whole project and send the diagnostics of every file with errors, as gopls does. The server now sends them for the files the client has open (architecture §2.4). Turn it on once a whole-project check is fast enough; measure it on the generated 1000-script project first.
- The hints of the spec other than `unused_ignore`, as the one on a redundant `as` (spec §5.3). None is implemented.
- The warnings of spec §6.7:
  - a lambda capturing self stored in a member of self, a signal connection or a container;
  - two RefCounted classes referring to each other through strong fields;
  - a node from `new()` or `instantiate()` that some path neither adds to the tree, returns, stores nor frees;
  - the result of `remove_child` neither stored nor freed.
- The hint of spec §6.5 on an exported property whose setter syncs a node. Its default value never passes the setter, so `_ready` should sync it once.
- The warnings of spec §7.2, §7.5 and §7.6:
  - a literal `get_node_or_null` path that no scene has;
  - a scene that nothing references lacking a node that another scene has, or a value for a must-assign export. Neither gives a diagnostic now. The scene checks pass on no warnings: `Analysis::check_scene` checks without them, and the build, the editor and LSP sessions show only its errors;
  - writes to a resource known to be shared.
- The error explaining why a GDScript file cannot extend a class of this language (spec §11.2).
- A quick fix adding the constructor for the other implicit conversions of GDScript that this language drops, as `Vector2i(v)` for a Vector2 (spec §3.14). An Array into a packed array and a float into an int have one.
- The quick fix of spec §7.2 for a `$X` that no scene has: store the node in a typed member where it is added, as `var tetromino: Tetromino?`. No fix is offered now. The places that add the node are not known to the check.
- When lints are added, consider a hint on ordering arrays whose elements can be NaN. GDScript's results differ there (spec §5.2).
- With the lints, a warning on code that relies on the order of side effects between an assignment's target and its right side (spec §3.6, design-notes). Also on a call that changes a variable its expression read before it (spec §5.1).
  - Examples are `next_slot().value = compute()`, whose calls run in another order in GDScript, `arr[i] = next()` with `next()` assigning `i`, and `items[f()] = b` with `f()` assigning `items`.
- With the lints, if it can be found, a warning on a callback of `map()`, `filter()`, `reduce()`, `any()` or `all()` that changes the length of the array it runs over (spec §3.8). In GDScript such a callback crashes `map()` and `filter()`.
  - It needs a rule in the spec and a count of its noise in the corpus first. Corpus v3 has no confirmed case of the last kind (design-notes).
- When lints are added, consider a warning on names spelled as this language's keywords, such as `async`, or `None` as a value of a named enum (spec §2.2). They are legal but not recommended.
- When lints are added, a warning on a method named like a utility function, as GDScript's `SHADOWED_GLOBAL_IDENTIFIER` gives. A direct call of the name calls the utility function (spec §2.6). Of 13 first-party files in the corpus that call such a method directly, 12 mean the utility function.
- Compiled bytecode is checked against its own source only. A game run from the command line without a build keeps old bytecode. That happens after a change to a scene or to a script it uses. Only the runtime checks (signatures, `$X` classes) then catch the difference. The analysis knows what each script read, but keeps it only in the editor's memory (architecture §2.1).
- The typed inspector panel for exported structs and enums with payloads (architecture §6.2). Until then the engine's generic Dictionary editor edits them.
  - A `None` field has no key in the stored value (spec §10.1), so the generic editor does not show the field. The panel, or a stored format of their own for exports, shows it.
- Completion of the names in strings that the checks read but completion does not offer (spec §10.4, §13.2). They are property names, as in `set_deferred("speed", v)`, members of other objects, as in `other.connect("hit", f)`, and the paths of `get_node("...")`.
- Completing a bare name takes about 75 ms in the test project, GDScript about 21 ms. Our check takes 19 ms of it. The editor spends most of the rest on about 2550 options. GDScript's list lacks about 470 editor classes.
- `_can_make_function`, so that the signal connection dialog generates the callback (editor/scene/connections_dialog.cpp:505-512; ed1daf0). It writes `pub func`, as connected methods need (spec §10.5).
- Declarations that are not pub show in the editor's help beyond their own file. The engine's documentation has no visibility (`core/doc_data.h:698-720`, `ed1daf0`). Keeping them to their own file needs support from the engine, to be sought later.
  - Structs, interfaces and inner classes have documentation classes of their own, which the whole project searches (`editor/doc/editor_help_search.cpp:113`).
  - Enums and members are listed on their class's page.
- The two-way migration tool (spec §1.2, §13.4; architecture §6.6).
  - The survey [tool-migration](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/tool-migration.md) measures what the tool leaves in three games of corpus v1, by cause. Rerun it after each step and add its row. At `bbdd797` they leave 10.5 errors per 100 lines.
  - Scenes read fast, taken from the large projects (Performance). Each round on a game checks its whole project. A pass now holds what it loads, so a check of tanks-of-freedom-ii with its assets takes 17 s, from 47 to 50 s. Without the assets, as in the sparse corpus clone, each missing file is still a failing load in every scene that names it. Its migration dry run takes 90 s there, from 119 s.
  - Types inferred over the whole project and written down. Parameters, returns, members, locals, signal parameters and the elements of empty containers are typed, from code and from scenes. Left:
    - the calls from GDScript files outside the set, whose untyped arguments make a type's evidence incomplete;
    - an error of the candidate check at the range of another that is about a declaration elsewhere, as a value from a method not yet `pub` that does not fit (architecture §6.6). It withdraws nothing now. Taken as any other error, it would withdraw tanks-of-freedom-ii's `maps` and `online`, written `:= {}` and assigned what `read_json_from_file()` gives (`scripts/services/map_manager.gd:18, 21, 61-62`). Those are types a person would write, so it stays until a rule tells such errors apart.
    - a parent reached through a member or as a grandparent, or of a class without `class_name`, which `@parent(T)` from the scenes does not type (architecture §6.6). A member assigned `get_parent()` needs `@parent(T)` settled before the inference writes the member's type: jdungeon's `_target_node = get_parent()` (`components/behaviors/attackandwanderbehaviorcomponent/AttackAndWanderBehaviorComponent.gd:37`, `components/behaviors/components/aggrocomponent/AggroComponent.gd:54`) leaves 274 errors on such members. A grandparent, `@onready var parent = get_parent().get_parent()` in SonicWorldsNext's `Scripts/Player/State.gd:3`, is behind most of its 835 "Node has no …"; no annotation covers it. A parent class without `class_name` has no name for `@parent(T)`, as `Scripts/Objects/Capsule.gd` for `CapsuleButton.gd:14` there: 7 of SonicWorldsNext's 9 direct reads of the parent, which would need an alias constant, as the inference writes one for a type;
    - `resize()` on an array that the tool types, as `Array[int]`. GDScript fills the new elements with null, the typed array with 0, and the inference counts no inflow of null there. Whether it should is open: a variable's implicit null counts only when its type is a class (architecture §6.6).
  - The rewrites that the survey showed. Left:
    - A null appended to a typed Array of a class or filling it, which the code uses as empty slots: abyssal-walker's `support_gems` (`scripts/core/gems/gem_link.gd:101`) and sourceofmana's `equipmentEffects` (`sources/actor/entity/components/Visual.gd:58`), 2 in nine games. `Array[T?]` holds them as GDScript does, but each read of an element then needs `.unwrap()`, and a place typed `Array[T]` refuses the array.
    - A class with a method named as one of `T?`'s, as `unwrap`, `expect`, `map`, `filter` or `or`. Once the tool writes a value of the class as `T?`, a call of that method binds to the method of `T?` without an error. Such a call needs `.unwrap()` before it. Count these method names in the corpus first.
  - Members that the scenes type and other files read stay unknown in tanks-of-freedom-ii, such as `map.camera` (72 reads), `ui.picker` (43) and `ui.radial` (33).
  - The report lists by-name access with names that are not literals, and `get_name()` on signals. Their members may need `pub` (spec §10.5).
  - In a dry run, which writes no `.pet`, a message that names a place of another file still gives the `.pet` and its line, as "has errors (res://Scripts/Global/Global.pet, line 156)" in SonicWorldsNext. The report's own places are those of the `.gd` files.
  - A class that stays in GDScript gives its enums as `Dictionary` constants (architecture §6.6). So a migrated file's `CharacterRegistry.CharacterType.X` is an error. In corpus v2, 18 of 50 sampled dot accesses on a `Dictionary` are such reads, of 7,009 in 53 games (migration-v2).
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
  - A local declared with `:=` of a typed container literal converts back untyped, as GDScript infers it, and a typed variable, parameter or return it flows into then fails (`modules/gdscript/gdscript_vm.cpp:1454`, `ed1daf0`). A local `const` is the same. A class constant now takes its type written (architecture §6.6). No converted file of corpus v2's rerun meets either.
  - Reverse conversion could also have Godot's GDScript compiler check what it writes, and restore the files when that fails, as `cargo fix` does. First check whether an extension can check one GDScript file. It only finds output that does not compile, which a person sees on opening the project anyway, so it comes after the re-parse check (architecture §6.6).
- Before 1.0, localize the items this extension adds to the code editor's context menu, "Find References" and "Format" (`src/adapter/editor/pet_editor_plugin.cpp`).
- When quick fixes insert `@warning_ignore` (0.4), place it after leading doc comments so `##` stays attached to the declaration.
- Class reference XML for the public classes `CoroutineTask` and `PetScript`, or making `PetScript` internal if F1 does not need it (`src/adapter/register_types.cpp:55-57`).
- A bottom panel listing the errors that keep the project from running, wanted in 0.3 or later. A click opens the file at the line.
  - Now the errors reach only the Output panel and a toast (`src/adapter/editor/script_compiler.cpp:62`).
  - GDScript compiles as the game loads, so its debugger shows them. C# opens its MSBuild panel on a failed build (`modules/mono/editor/GodotTools/GodotTools/Build/BuildManager.cs:51-56`, `ed1daf0`).
  - Consider a toast too when saving a scene breaks a script.
- The debugger's evaluator in a frame without an instance, as a static function's, resumes the game instead of answering, as in GDScript. The engine leaves its loop there; continuing it would be an upstream fix (`core/debugger/remote_debugger.cpp:553-556`, `ed1daf0`).
- The debugger's evaluator reads members through `Object::get`, so only `pub` ones. Spec §10.5 says the debugger sees all members, as the members panel does.
- Evaluating in the debugger loads every global class, which runs the static initialization of each. GDScript does the same.
- The debugger lists all locals of a function regardless of scope. So same-named locals of blocks side by side collide. The bytecode would record the scope of each slot.
- In 0.8, the call stack across `await` and deferred calls. Now a resumed frame or one run from the queue stands on whatever resumed or ran it. The frames waiting on its task could follow it, with their locals, then the line that started the first task; after a deferred call, the line that deferred it. The debugger's stack, error output and `ScriptBacktrace` all list the frames `PetLanguage` gives (`core/debugger/remote_debugger.cpp:483-494`, `core/object/script_backtrace.cpp:77-96`, `ed1daf0`). A signal connected with `CONNECT_DEFERRED` stays out of reach: the engine queues its call itself (`core/object/object.cpp:1288-1289`, `ed1daf0`). A frame without an instance meets the evaluator's problem above.
- Before 0.9, diagnostics and semantic queries that serve programs, not only the editor's interface (architecture §5, 0.9). The agent evaluation that accepts them runs its first round once the lints land.
- Before 0.9, function times in Godot's profiler. The `_profiling_*` methods of `PetLanguage` are empty, so the profiler shows no function of this language. Deeper integration comes after 1.0 (spec §14.2).
  - Before it, one entry into functions of this language. Now `vm::call`, `call_function`, `call_directly`, `construct_directly`, `call_value` and `start_task` each find the callee's image, index and `self_image`. Spec §8.1's chain or engine entry becomes a field of the callee, not a thread-local protocol.
- Saving a `.pet` (`src/adapter/pet_resource_format.cpp`, `_save()`) and writing a `.petc` (`src/adapter/pet_compiled.cpp`, `write_compiled()`) ignore what `store_string()` and `store_buffer()` return. On a full disk the editor marks the tab saved and `pet build` succeeds; GDScript's save checks (`modules/gdscript/gdscript_resource_format.cpp:161-164`, `ed1daf0`). Safe save still replaces the file as it closes, so returning the error only tells the user.

## Tests

- Each run of Godot that the test runners start gets a cache directory of its own: `LOCALAPPDATA` on Windows, `XDG_CACHE_HOME` on Linux (architecture §3: runs at the same time share no writable state). Now they share the editor's documentation cache (`%LOCALAPPDATA%\Godot\editor_doc_cache-4.7.res`). Another build, such as the official 4.7.2 of the benchmarks, may have written it. The next run then regenerates it and crashes as it exits (godot#111048, the form without extensions; `editor/doc/editor_help.cpp:3109, 3172`, `ed1daf0`). So the export test failed now and then (12-09). Agreed with the owner.

- Migrate one or two popular open-source games with the migration tool as real-code tests. Keep `thirdparty/ring` as a real-code test.
  - Take games without `@tool` first. Until 0.5 a file with `@tool` and its inheritance tree stay GDScript (architecture §6.6).
  - deck_builder_tutorial runs as the `deck` group, and the FPS kit and Ring as `fps` and `ring`, each the tool's output finished by hand. They are the games of 0.3. Next is tanks-of-freedom-ii, from 0.4 on and gating no release. Finishing it rewrites its `Dictionary` data layer to structs, a change of paradigm that the tool does not make: about 1,000 to 1,400 places are left at `4c34d25`. Until then the tool-migration survey measures what the tool leaves in it.
  - Such trees hold 44% of godot-open-rpg's scripts, and 6% of the scripts of corpus v1's games ([corpus-counts](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/corpus-counts.md)).
- The compiler tests run with 4.7's tables alone. With 4.6's, `INT64_MIN` changes 1 assertion. With 4.5's, the error for `@export_multiline`'s arguments also stops one case. With 4.4's, the errors for exports of a Variant or a T? and the lack of `duplicate_deep` also change 20 assertions, and stop a second case.
- No engine test saves open scenes first before 4.7. The editor checks there leave out the refactorings and quick fixes, which close and save tabs through 4.7's interfaces (`NEEDS` in `tests/engine/run.py`).
- The `reverse` group of the language tests asks the converter itself which scripts it converts, then converts those (`tests/engine/run.py`). A script that it newly refuses only leaves the set, and the group passes. The three games guard real code, as each must convert with nothing left out. Give the group its expected refusals, or the number converted, 47 at `fd60f9a`.
- The `lsp` group on Windows once timed out (run 46155562473, first attempt): its helper `tests/engine/lsp/addons/lsp_hold/plugin.gd` read `res://probe` as empty, though `hold()` replaces the file whole, and loaded `res://`. A rerun passed. The log shows no failed open, so the cause is unknown.
- Android acceptance on API 29 x86 hangs after its tests pass. In runs 47510555403 and 47515418519 (12-05) the script prints `0 failure(s)`, then the emulator action's "Terminate Emulator" waits until the job's 45 minutes run out, and the run shows as cancelled. Earlier runs ended normally. It hung again in run 47547198984 (12-06), after saving the emulator's snapshot; `f1bfde06` restored the action's default `-no-snapshot`, and the next run passed. It hung once more in run 47861106722 (12-08), with `-no-snapshot`, though it still printed "Saving snapshot 'default_boot'": the snapshot is not the cause.
- With a warm cache a macOS build takes about a minute, and a run waits mostly for macOS's five runners. Building iOS in the macOS job of the same engine version would cut the macOS jobs from 14 to 10.
- The differential (architecture §3) does not generate yet: objects whose decoding runs a script's setter, as `76d3f3b3` fixed; suspensions across frames; containers grown in place in a loop body or a callback. With `lazy_tasks` off, a wait on a task through its signal runs only in the language group and for signals sent in the same statement.
- The language group's sections cannot run alone, as an editor check can (architecture §3). They share the objects that `language_test.gd` makes in `_ready()`, and the errors a skipped section expects would fall to the next. Each section needs objects of its own first.
- Remove what is left of the test audit of 12-06 (`local/work/2026-12-05/test-audit/candidates.tsv`, by its numbers). Of 138 candidates, 51 went once the test that still covers each was named. Of the 85 left, about 50 wait to be checked one by one: compiler cases, steps of `run.py`, checks of the editor plugin and language checks, whose line numbers in the expected errors move with them. The other 35 stay, as no other test covers what they guard.
- Windows builds no sanitized compiler tests, so mutants crash there without a report and ASan runs on Linux in CI alone. scoop's LLVM lacks the sanitizer runtimes, and SConstruct puts `-fsanitize` into LINKFLAGS, which `link.exe` refuses under `/WX` (LNK4044).
- `benchmarks/large.py` holds only the three counts under their budgets. A scan that misses files lowers them, and the run passes and asks for a lower budget. It should also match the summary line's 1000 scripts and 300 scenes, with the pattern `benchmarks/run.py` has.
- `cancel()` on a task that has ended (spec §9.3). No test runs it.
- On macOS, the README's quarantine step has never run. The x86_64 half of the libraries runs only under Rosetta, on Godot 4.8.
  - CI can mark the unpacked package with `xattr -w com.apple.quarantine`, run the README's step and load the library.
  - That checks the step, but not that Gatekeeper refuses without it, if the runners do not enforce it.
- Cross-rule checks kept from the former conformance checklist:
  - `player.last_hit.damage = 3` running `last_hit`'s setter (spec §3.6, §4.4);
  - for §3.11 and §9.1:
    - function-type parameter contravariance;
    - rejecting `async` for an ordinary function parameter;
    - connecting an `async` method to a signal;
  - awaiting a `Signal` variable with two parameters yielding `Array` in `Variant` (§9.6);
  - a scene-saved value triggering a pre-ready setter error, and `if is_node_ready():` guarding it (§6.5);
  - GDScript assigning a cancelled `Transform3D` coroutine result (§9.8);
  - a lambda created before a body-only hot reload running its old body (§12.4).

## Performance

Engine methods with a MethodBind, also the accessors of engine properties, are called through its ptrcall (architecture §2.2). Vararg methods and other languages' methods and properties still go by name with Variant arguments.

- Engine callbacks such as `_process(delta)`: no entry check of value-type arguments, whose types the engine guarantees.
- A String constant is copied into a slot each time it is used, as `text == "hello"` in a loop. That is about 15 ns of the 16 by which `string_equals` is slower than GDScript, whose operators read a constant in place (`modules/gdscript/gdscript_compiler.cpp:490`, `ed1daf0`; profile of 12-09).
- Calls within a class: since inheritance, they pass arguments the general way of calls between classes. They also repeat checks that loading made. The calls benchmark went from 18 to 22 ms (architecture §4).
- A call of a struct method value checks its arguments through Variants, as a call whose signature is not the function's own does (`call_directly()` in `src/runtime/vm.cpp`).
- `map()`, `filter()`, `reduce()`, `any()` and `all()` call their function with Variant arguments at each element (`Callback` and `run_over()`, `src/runtime/vm.cpp`); a function value of this language skips only the engine's dispatch. It could take the direct call with typed arguments that `f.call(x)` takes (architecture §2.2). Native code may later turn a call with a lambda written in place into a loop. Add a benchmark case first.
- `assign()`, `append_array()`, `merge()` and `merged()` from an untyped container check each element against the whole type through a value buffer, also an int: a 1,000-int `assign()` into `Array[int]` takes 33.1 µs against GDScript's 2.3-2.8 (12-08, editor build). A scalar element could be checked in place.
- A non-null interface type read from a container is checked twice: by the read (`checked_when_read`) and again by the CHECK_OBJECT after it. The second can go.
- Calls by name: every object result is asked whether it is a `GDScriptFunctionState`, by a call into the engine. Only methods of GDScript classes return one, and methods that pass a call's result on, as `call()` does (spec §9.8; `core/object/object.cpp:613-629`, `ed1daf0`).
- Registers whose scopes do not overlap could share slots, as GDScript pools its temporaries (`modules/gdscript/gdscript_byte_codegen.cpp:122-131`, `ed1daf0`).
- A member or static variable read before a call or `await` of its expression, as `items` in `items.append(make())` or `items[f()] = b`, is copied to hold its reference across it (spec §5.1). In the interpreter the copy costs about 60 ns, two calls into the engine for the reference count, where a read in place costs about 12 ns and a script call about 40 ns. Ways that keep the meaning, once a profile shows the cost:
  - change the reference count directly, as native code will;
  - a summary per function of the members and statics it may write, over every override, since scripts compile together. A signal or a Callable makes it unknown.
  - The copy is also kept when a call follows the last use in the statement, as in `f(items[i])`, since it holds its references until the statement ends (spec §6.8). A container whose elements cannot be objects, such as an `Array[int]`, shows nothing when released early, so it could keep its place there.
- Optimizations from what static analysis knows, keeping the meaning. Lowering does not know which classes are RefCounted, so CLEAR clears every object register (spec §6.8). An object whose static type is a class that cannot be RefCounted, such as a Node, holds no reference, and its clear can go. `Object` and an interface type can hold a RefCounted one.
- Containers. Reading, writing and iterating over an Array's elements call the engine once each (architecture §2.2).
  - Built-in methods with a Variant result, such as `pop_back()`, take the general way of a call. So do methods that handle elements or keys. It costs about 11 ns more than a plain call.
  - A Dictionary read calls the engine once for the lookup, after the key is made a Variant.
  - The check that a container is not read-only before each change is a call into the engine (spec §3.8).
  - Escape analysis can give containers that do not escape a private representation (architecture §2.2). The engine container stays the reference semantics.
  - A private representation supports some operations. A container that uses others keeps the engine's. Each private operation is tested against the engine's.
- An interpreter whose speed does not depend on code layout. The compute benchmarks could then gate changes again (architecture §4).
  - Placing `run` first in `.text` (`__declspec(code_seg(".text$a"))`) steadied float_loop, members and vectors, but not int_loop.
  - Candidates:
    - dispatch without one shared indirect jump, as computed goto or tail calls do (architecture §2.2);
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
- Benchmarks of real workloads; optimizations of the IR and code generation after those. In the init function, instructions that can run other code are barriers to them.
- Liveness of the IR's registers (`src/compiler/ir.h`), one analysis on the IR before any optimization.
  - It serves the warning `modified_copy` (spec §3.6), which is off until then.
  - It also serves native code's register allocation (architecture §5).
  - Which operands an instruction reads and writes follows from its emit schema: it writes dst and reads the others. Five opcodes differ and get a function of their own: `SET_FIELD`, `SET_INDEX`, `ITERATE_INT`, `ITERATE` and `CLEAR`. Writing a View writes part of its root.
  - With this first IR lint, lowering gets a warning channel, and `@warning_ignore` filters after lowering. Each instruction records its statement's token range, where the warning shows.
  - The warning takes a write to a field of a struct loop variable, after which the variable is not live. The write may also go through a value type's subscript, as `h.pos[0] = 1.0`.
  - A read in an inner loop's next iteration keeps the variable live, as `while h.count > 0: h.count -= 1`. So does a lambda's capture.
  - `continue`, `break` and `return` end its paths.
  - The warning shows only for files without errors, which have IR. The checker's former cases are in `git show 3e63b1c:tests/compiler/test_warnings.cpp`.

## Upstream

- Godot: [#123658](https://github.com/godotengine/godot/pull/123658), not merged, fixes both forms of godot#111048. The owner may add three things under it. A repro needs one official 4.7.2 binary and no extension: a stale or broken `editor_doc_cache-4.7.res`, then `--headless --import`, crashes 5 times of 5. The crash site is `editor/doc/editor_help.cpp:3109` to `3172` (`ed1daf0`). `EditorFileSystem::singleton` is never reset (`editor/file_system/editor_file_system.cpp:3827-3832`), so the late call reads freed memory. Notes in `local/work/2026-12-08/exit-crash/`.
- Godot: [#126277](https://github.com/godotengine/godot/pull/126277), open for 4.x and breaking compatibility, makes `Object::set()` and `get()` ask ClassDB before the extension class and the script. It changes nothing at `ed1daf0`. If it merges, a script's `_get()` and `_set()` stop seeing engine property names. Three texts that state the old order then change: the engine fact on reading and writing objects by name, the comment on bare engine names in `src/compiler/checker_declarations.cpp`, and architecture's way back for migrating without rewriting scenes.

- List the gaps and workarounds hit in `ScriptLanguageExtension`, with citations, for the owner's reply on [#14652](https://github.com/godotengine/godot-proposals/issues/14652).
- Godot: three defects in `ScriptInstanceExtension` (`core/object/script_language_extension.h:870-892, 909-926`, `core/extension/gdextension_interface.cpp:1589`, `ed1daf0`):
  - missing fallback callbacks leave `*r_valid` uninitialized;
  - `object_get_script_instance` casts a placeholder instance to `ScriptInstanceExtension`;
  - an unset `refcount_decremented` returns `false`, leaking `RefCounted` owners.
- Godot: two defects in the GDScript VM (`modules/gdscript/gdscript_vm.cpp:1675-1681, 2667-2668`, `ed1daf0`):
  - resuming an `await` writes `null` unchecked into a typed value register, crashing on a cancelled coroutine;
  - in release builds, `as` copies a non-object value into a typed object slot.
- Godot: `ClassDB` leaves return and parameter metadata empty on the `MethodInfo` it makes from a MethodBind (`core/object/method_info.h:55-56`, `core/object/class_db.cpp:955-974`, `ed1daf0`). Filling and exporting them exposes `RequiredResult` and integer widths at runtime.
- Godot: GDScript cannot call static methods of an extension language's scripts: `ScriptExtension` keeps `Object::callp`, which C#'s script overrides to call them. Nor can it read the member types of non-GDScript autoloads (`core/object/object.cpp:800-826`, `modules/mono/csharp_script.cpp:2582-2592`, `modules/gdscript/gdscript_analyzer.cpp:806-826`, `ed1daf0`; [#14614](https://github.com/godotengine/godot-proposals/issues/14614)).
- Objects that an extension creates have no signal mutex. `_postinitialize` does not run for them (`core/extension/gdextension_interface.cpp:1669-1672`, `core/object/object.cpp:226-231`, `ed1daf0`; godot#125308). So a task's `completed` and `cancelled` are unguarded when GDScript awaits it from another thread. godot#119985 (open, 4.9) would give every object its mutex inline.
- GDScript's per-iteration clearing of loop-body locals, left as commented-out TODOs (engine facts). It would match spec §6.8. The owner may contribute it.
- Store-forwarding stalls in moves of Variant, found while profiling arrays (d516c08). A wide load reads a Variant just written by narrower stores. It then waits for those stores to reach the cache. The owner may contribute both fixes once the current work is done.
  - godot-cpp: the move constructor and assignment are out of line and swap the bytes (`src/variant/variant.cpp:90-92, 551-554`, `8070599`).
    - MSVC builds have no LTO by default, so no caller can inline them (`tools/windows.py:214-217`).
    - Every moved Variant therefore goes through memory. In one profile of Array element writes, 38% of the time was in the move.
    - Inline in the header, they could copy the bytes and set the source to NIL.
  - Godot: `Array::set()` copies the value, validates the copy and moves it into place (`core/variant/array.cpp:517-523`, `ed1daf0`).
    - For an int, the copy writes 8 bytes of `_data`, and the move reads all 16 (`core/variant/variant.cpp:1148-1150`, `core/variant/variant.h:853-861`, `ed1daf0`).
    - GDScript spends 54% of a loop writing `Array[int]` elements stalled there. `push_back()` has the same shape (`core/variant/array.cpp:282-287`, `ed1daf0`).
    - A candidate fix: `reference()` copies the whole `_data` for types that need no deinit.
  - Each patch needs a benchmark that shows its gain. The docstring of `benchmarks/run.py` describes the profiling.
- Godot: a script's `_get` and `_set` take engine property names in GDScript's `.` access, not in calls of their methods. On 4.7.2, `label.text = s` goes to a `_set` that takes `text`, and `label.set_text(s)` does not. Object's docs say these methods are not called for built-in properties (engine facts). The owner may report it as an issue, or contribute a PR that makes the docs and the behavior agree.
  - [#99828](https://github.com/godotengine/godot/issues/99828) is about a script's own properties, which these methods do not see. It likely led to the note in the docs.
- Godot: in the official Windows builds, each read of a `thread_local` goes through GCC's emulated TLS. The owner may report it as an issue.
  - Each read calls winpthreads' `pthread_getspecific`, as disassembly of the official 4.7.2 binary shows. That call saves the last error, takes a spin lock and restores the error.
  - Node's thread guards make such reads in each guarded method of debug builds (`scene/main/node.h:694-716, 934-948`, `core/os/thread_safe.cpp:36-38`, `ed1daf0`).
  - In the engine_method benchmark, each `Node3D.translate()` makes about four such reads. They take about two thirds of each iteration, in GDScript as in this language.
  - Candidate fixes: native TLS in the official builds, or guards that read fewer thread-locals.
- godot-cpp: each object an extension constructs makes a StringName from its engine class's name. The owner may contribute a fix.
  - The default constructor of an engine class passes its name as a C string (`include/godot_cpp/classes/wrapped.hpp:436, 516`, `8070599`).
  - Wrapped's constructor takes a StringName, so each construction converts it (`wrapped.hpp:133`, `8070599`). The engine then looks the name up under a lock.
  - In coroutines.pet, when each call made a CoroutineTask, this took 1.8% of the loop. The whole construction took 14.5%.
  - A candidate fix: pass the class's cached `get_class_static()` instead.
- Godot: objects record no creation site. The owner may contribute an option for debug builds that records one, which would serve GDScript too.
  - `ObjectDB::cleanup` lists leaked objects only with `--verbose`, by class, ID and path (`core/object/object.cpp:2532-2568`, `ed1daf0`).
  - Script backtraces can be captured at any point (`core/object/script_language.h:103`, `ed1daf0`). Capturing one as an object is made would give its site.
  - With it, this language's table of the engine objects it makes could go.
- Godot: the open [#124220](https://github.com/godotengine/godot/pull/124220) changes how the script editor takes an extension's errors and warnings. The owner may comment before it merges; nothing here changes until then.
  - It groups every error that names a path into one diagnostic on the last line. The editor does not underline it (`core/object/script_language_extension.h:425-436`, `editor/script/script_text_editor.cpp:756-758`, `05ee117`).
  - On 4.7 an extension must name its own script there, as this one does (`editor/script/script_text_editor.cpp:859-860`, `ed1daf0`; `PetLanguage::_validate`).
  - It also puts the extension's one-based lines and columns into zero-based ranges, so errors and warnings move down a line (`core/object/script_language_extension.h:429, 459`, `4febb8d`). GDScript's own conversion subtracts one (`modules/gdscript/gdscript_editor.cpp:161-164`, `4febb8d`).
  - Once it merges, one build would need different output per engine version. A fix in the wrapper keeps the contract: take the script's own path as its own, and subtract one.
- Godot: the editor crashes after about 196,000 errors, as Castlevania-Remnants-of-Darkness gives in corpus v2's sparse clone. The toaster defers a call for each (`editor/gui/editor_toaster.cpp:154-157`, `ed1daf0`). Once the message queue is full, its statistics destroy the messages and leave their pages in use, and the next flush crashes (`core/object/message_queue.cpp:347-440`). The owner may report it.
- Views of the enums, inner classes and static variables of GDScript classes, a later addition (spec §11.1, §14.2). A script lists its inner classes among its constants and its static variables among its properties (`modules/gdscript/gdscript_compiler.cpp:3003`, `modules/gdscript/gdscript.cpp:1051-1075`, `ed1daf0`). An enum is only a `Dictionary` constant there (`gdscript_compiler.cpp:2944`), so its view needs a change in Godot first, which the owner may contribute.
- Godot: `Array`'s `map()`, `filter()`, `reduce()`, `any()`, `all()`, `find_custom()` and `rfind_custom()` hand the callback a pointer into the array (`core/variant/array.cpp:402-403, 461-462, 604-719`, `ed1daf0`). The owner may add it to the reply on godot#125402, which reported the write past the end of `map()` and `filter()`.
  - `emit_signal()` passes that pointer to each connection (`core/object/object.cpp:1173, 1260-1294`, `ed1daf0`). A handler then reads what an earlier one wrote, or freed memory once the array grew. `names.reduce(Callable(self, "emit_signal"), &"s")` shows the first in GDScript.
  - `filter()` keeps the element as it is after the callback, not the value the callback tested.
- Godot: String has no method that replaces the character at a position. The owner may contribute one.
  - Its methods replace by content, insert or erase (`core/variant/variant_call.cpp:2039-2048`, `ed1daf0`).
  - Here `s[i] = c` is a compile error, and its fix uses `erase()` and `insert()` (spec §5.1).

## Open questions

- Whether a field can choose to encode `None` as a key with `null` (spec §10.1). Now a `T?` field leaves its key out, which serves readers that test `has()`. tanks-of-freedom-ii has both conventions in one dictionary: it writes `"type": null` and reads `trigger_definition['type'] == null`, while it tests `has('one_off')` (`scenes/map_editor/story/triggers/triggers.gd:45-50`, `scenes/board/logic/scripting.gd:43, 54`). A GDScript build of the game would fail on the missing key in a debug build (engine facts). Decide it when the game's data layer is written as structs (Tests).
- Whether a method may take the name of a property of its engine class, as `func position()` in a class that extends `Node2D`, which spec §4.1 allows now. `get("position")` then gives a Callable of the method on 4.7, in GDScript too (reproduced on the official 4.7.2; here `instance_get` in `src/adapter/pet_instance.cpp`). Count such methods in the corpus before refusing them.
- Whether a write by name is evidence for a member's type in a migration, as a call by name is for a parameter's (architecture §6.6). Now it is none. tanks-of-freedom-ii writes `outcome.board = self.board` to what `templates[name].new()` gives (`scenes/board/logic/scripting.gd:33-38`), so `board` stays `Variant` in two base classes, and about 140 uses of it are errors. About 18 members stay so. Nothing runs differently for it. The write is a compile error once migrated, as any access of a `Variant` is. Once a person types the receiver, a value that does not fit the member is an error at the write. Counting it would match members by name alone, while a call also has its number of arguments. The owner keeps it as it is. Decide it when the game is finished by hand (Tests), by the declarations it would save.
- Whether a migration can write the conversion of a `Variant` read into a typed place, as `var player_max_health: int = init_message["player_max_health"]`. Ring has 12 such places (`breakout/scenes/managers/breakout_manager.gd:124-155`), tanks-of-freedom-ii about 100. GDScript converts there by its strict table and fails otherwise, in a debug build (`modules/gdscript/gdscript_vm.cpp:1425-1448`, `core/variant/variant.cpp:532`, `ed1daf0`). Neither `int(v)` nor `int.try_from(v).unwrap()` converts as that table does, so the error stays for a person.
- Whether the nodes of a scene instanced from a constant are typed, as a script's own scene is (spec §7.1). Ring writes `var shard = SHARD.instantiate()` and then `shard.get_node("Polygon2D").texture` (`breakout/scenes/utility/shard_emitter.gd:72-92`). `get_node()` gives `Node` there, so each such use is an error: about 10 in Ring and 80 in tanks-of-freedom-ii.
- Whether `get_node()` of an exported `NodePath` takes the class of the nodes that the scenes store there, as an exported node takes it in a migration (architecture §6.6). tanks-of-freedom-ii keeps `@export var swap_target: NodePath` and reads its members through `var swap_target_node: Node = get_node(swap_target)` (`scenes/ui/online/lobby_player.gd:34-45, 166-186`). Eight such declarations stay `Node` there, and each member read is an error.
- Whether a method that overrides a `pub` method of a base class is `pub` without writing it (spec §4.2). Now the override must repeat `pub`, though an exported variable and an `@rpc` function need not write it. Kotlin keeps the overridden member's visibility, as its docs state for `protected` and `internal`. The owner finds that object-oriented languages have not settled it.
- Whether a C# property without `[Export]` is a known limitation (spec §11.1). The editor lists only exported ones, so `c.Hits` is a compile error.
- What a batch operation leaves in its container when one element fails a check (spec §3.8). The spec says only that the element is a program error. The engine checks all of `append_array`'s elements before it writes any (`core/variant/array.cpp:289-304`, `ed1daf0`). `Dictionary.merge` checks and writes key by key, so a failure leaves the keys before it written (`core/variant/dictionary.cpp:332-343`). Decide it before the freeze, per operation.
- Whether each instance of a scene gets its own copy of an exported packed array. Now an instance holds the array the scene stores, as in GDScript, so a change in one instance shows in the others and in later instances. The engine copies only an Array or a Dictionary there (`scene/resources/packed_scene.cpp:449-480`, `ed1daf0`).
- Whether `reduce()` types its lambda from the start value, as `func(A, T) -> A` (spec §3.8). Now the lambda's types must be written. A `None` start would need a rule of its own.
- Whether a function value turned into a Callable has only its result checked for `T??` and `Variant?` (spec §10.1). Parameters cannot lose a `None`: the engine passes null or a boxed value. Now `Array[int??].filter(func(x): ...)` is refused. `bind()`, `callv()` and a function type that holds `T??` are not checked, and turn `Some(None)` into `None`.
- Design questions from the third coverage rerun, which the spec leaves open:
  - engine classes as values, as gdUnit4 passes `[InputEventMouseButton, …]` (0.7% of the files; spec §2.6). They would also let `is_instance_of(v, T)` take a native class held in a variable. Decide them before 0.9, with the type patterns of `match` (spec §14.2). An identifier is a value pattern (spec §5.6), so a class that is a value takes the spelling of a type pattern;
  - `Array[T](a)` as a typed copy, which the corpus does not use.
- Before 0.9: how `NaN` behaves in containers, which GDScript handles inconsistently (spec §5.2, engine facts). NaN rarely stands for a legal state in game logic. Candidates:
  - forbid `NaN` from entering containers;
  - warn wherever a `NaN` is detected.
  A survey of the corpus decides. Until then, spec §5.2 marks it a known limitation.
- Before 0.9: whether a container that holds itself is a program error as a `Dictionary` key (spec §3.8). The engine stops hashing it at a depth of 100 with an error. One that holds itself twice takes about 2^100 steps, in GDScript too (`core/variant/array.cpp:195-208`, `ed1daf0`).
- Integer edge cases that spec §4.5 leaves open, found while fixing the crashes of `d3f5f791`:
  - whether `snappedi()` in a constant needs its step known. A step computed at class load can make the result overflow, as in `snappedi(9.0e18, Vector2i(1, 1).x * 4611686018427387904)`. Then the load fails, which the table says cannot happen;
  - `snapped()` of two ints gives `INT64_MIN` near 2^63 without an error, in a constant as in a function;
  - an integer vector divided by an int outside 32 bits divides by the int cut to 32 bits, as in GDScript: `v / 4294967297` divides by 1. Should that be an error?
- Whether a nesting depth limit is a compile error. Very deep code overflows the compiler's stack and crashes the editor. On Windows' 8 MB main thread a full compile crashes at 2,175 levels of `[[…]]`, 2,984 operands of one chain, 4,174 `elif` branches or 6,777 levels of parentheses (4.7.2, measured 2026-12-05). Corpus v2's longest `elif` chain has 77 branches. A threaded load of a resource that holds a script compiles only its declarations on a pool thread. That stack is 1 MiB on macOS (`drivers/apple/thread_apple.cpp:112-122`, `ed1daf0`); on Windows it crashes there at 6,773 levels of either bracket or 47,453 operands. Decide when a full compile runs on a thread with a small stack, or when someone hits the limit.
- The long-term boundary of compatibility with GDScript and Godot: which agreements are promises and which merely hold today. How semantics may change is settled (architecture §5, 0.9).
- Before 0.9: the text that `str`, `print` and `%` give for values of this language (spec §5.1). Showing them as written is a later addition (spec §14.2). After the freeze it would change what legal code does.
- Before 0.9: a design on paper for the cleanup code of a cancelled task, a later addition (spec §9.4, §14.2). It must fit `cancel()` releasing the frame at once (spec §9.3).
- While 0.8 waits for outside projects, before 0.9: user-defined generics, with their implementation (spec §3.10, §14.3, design-notes §1.1; architecture §5, step 12). Their definitions stay in their own modules (architecture §6.1).
- Tuples as a feature of their own, and whether `await Task.all([...])` then returns the results of its tasks (spec §9.5, §14.2). No real code asks for them yet.
  - Before them, `AWAIT_TASK` and `AWAIT_SIGNAL` must carry the type of their result, as other instructions with a result do. Now the VM searches the frame's slots on each resume.
- A file that stays in GDScript keeps the files it accesses at class level in GDScript, with their trees (architecture §6.6). Should the migration instead take them, and report the GDScript file that then breaks?
- GDScript cannot call this language's static methods or use its enums in types (spec §11.3). The migration takes the files that do so along with the class (spec §13.4).
  - The proper fix is upstream: [godot#118595](https://github.com/godotengine/godot/pull/118595) for static methods has waited for review since July. Enums in types need a change of their own.
  - Engines older than the fix keep the restriction, back to 4.4 (architecture §6.3).
  - GDScript cannot read an enum's values by name either, as `Room.Type.B`. Its analyzer types a constant of another language's script as a type of the value's kind, not as the value (`modules/gdscript/gdscript_analyzer.cpp:4321-4329`, `ed1daf0`). So `Room.Type == {...}` compiles, while `Room.Type.B` and `Room.Type.keys()` do not; spec §11.3 lists the forms that work. An upstream issue is to be filed later.
- The differences from GDScript that spec §1.2 names stay open for public comment until 0.9, literals typed by their elements above all (design-notes). Revisit one only on feedback with real code.
- A cycle of static initialization whose two classes load on two loader threads deadlocks, instead of being a program error (`initialize_class` in `src/runtime/vm.cpp`). The cycle is a program error anyway. Whether GDScript deadlocks too is unchecked.
- Whether the spec gives a spelling of GDScript's truthiness for a `Variant` condition. `v != None` misses 0, "" and empty values, and the exact `bool(type_convert(v, TYPE_BOOL))` is no idiom. The second paper migration has no such condition.
- What the migration writes for a bare `new()` in a method, or in a class without `class_name` (architecture §2.1). Both stay compile errors. In a method GDScript constructs the script of `self`, which may be a subclass. Corpus v1 has one, in a method of Ring's dialogue manager, an autoload without `class_name` (`addons/dialogue_manager/dialogue_manager.gd:490`).
- Whether a class may be named as a standard type of this language, as `class_name Result` (spec §4.1). It is a compile error for now. Corpus v1 has no such class name. Inner classes may take these names, as godot-tiny-mmo's `class Result` does.
- Whether a file's class_name or a type the file declares by that name comes first (spec §4.1). For now a struct, an enum, an interface or an inner class of the file, at any depth, named as its class_name is a compile error at its declaration. Spec §4.1 puts the class's own types before other files' class names only. GDScript takes the global class first in a type and the member first in a value (`modules/gdscript/gdscript_analyzer.cpp:789-791` before `:847`, `:4473-4481` before `:4572-4575`; `ed1daf0`). Corpus v1–v3 has no such inner class or enum in 156,718 GDScript files. Fuzzing found the case: the checker typed `Coin()` of a struct `Coin` as the class, and lowering crashed.
- Whether a member may have the name of a member of another kind in a base class of this language (spec §4.1). It is a compile error, as in GDScript (`modules/gdscript/gdscript_analyzer.cpp:234-253`, `ed1daf0`). An example is a function named as an inherited enum.
- Whether the scene index finds an inherited scene's overrides by `unique_id`, as the engine does since 4.6. After a base scene renames a node, the engine finds them by id (`scene/resources/packed_scene.cpp:286-299`, `ed1daf0`). The index merges them by path (`read_scene` in `src/adapter/editor/scene_index.cpp`). So a check may report a false error until the inherited scene is saved again.
- The rule that keeps a member's old name in its declaration (architecture §6.4). It is proposed when a team that edits scenes in parallel needs it. Until then renaming rewrites scenes.
- A constant named as an autoload, written in a type: a compile error for now (spec §11.1). Allow it later as the nearer name, or as the autoload as GDScript does?
- How third-party C++ extensions declare non-null results and narrower types once a project in 0.3 needs them (spec §10.2, §10.3). Candidates are an external metadata file and upstream `ClassDB` metadata.
- How to test the gain in maintenance. Use the language in a real project through several rounds of changing requirements. See how many problems it points out ahead of renames, interface changes and refactorings across files. The cost of adoption includes migrating in step by step, mixing and leaving. With cross-language inheritance restricted, the unit of migration may be an inheritance cluster or a subsystem.
  - Record the share of edits that the compiler locates during a change. Also record how defects fall across editing, instantiation, runtime and silent wrong behavior.
- After 1.0: how this language coexists with Godot's shading language, which is statically typed itself. The gap is where a script names a uniform by a string, as `material.set_shader_parameter("tint", c)`. An unknown name is stored without an error (`scene/resources/material.cpp:419-433`, `ed1daf0`). Corpus v2 has 1651 such calls with a literal name, in 318 files of 72 projects. Candidates, smallest first:
  - check the name and the value's type against the shader's uniforms, as literal names are checked (spec §10.4). The material's shader comes from scenes or `preload`, as for `PackedScene[T]`;
  - a typed handle generated from the shader, as `material.params.tint`;
  - shaders written in a language of this toolchain.
