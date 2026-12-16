# Changelog

Every user-visible change to Petrichor, newest first. Releases with more to tell also have an announcement on their [GitHub release](https://github.com/YYF233333/Petrichor/releases).

<!--
Writing entries:
- Each merge adds its user-visible changes under Unreleased. A release renames the section to "## [0.N.0] - YYYY-MM-DD" and links the version to its GitHub release.
- Sections in this order, empty ones left out: Breaking changes, Fixed to match the spec, Added, Changed, Deprecated, Removed, Fixed.
- Breaking changes list every change in what legal code does and in how the tools are used.
- One sentence per entry. It starts with its area (Language, Runtime, Editor, CLI, Migration, Export or Platforms) and ends with a link to the commit that makes the change.
- Leave out tests, CI and refactorings that users cannot see. Known limitations belong in announcements and the README.
-->

## Unreleased

### Breaking changes

- Editor: A class's static initialization runs when the class is first used, also by `new()`, a static function's call, a static variable it inherits read through its name, or the engine making its instance for a node, with its base's file first and its inner classes after it as in the game, where only a read or write of its own static variable ran it ([39f3782e](https://github.com/YYF233333/Petrichor/commit/39f3782e)).
- Platforms: Godot 4.5 or newer is required; Godot 4.4 is no longer supported ([faedd9a1](https://github.com/YYF233333/Petrichor/commit/faedd9a1)).
- Editor: `new()` and static functions of a class of this language run in the editor, also from GDScript tool code, as in GDScript, where `new()` made a placeholder and static variables read their defaults ([9fb6d12a](https://github.com/YYF233333/Petrichor/commit/9fb6d12a)).
- Language: A function named as a property of the engine class that its class extends, such as `func zoom(step)` in a class that extends `Camera2D`, is a compile error, as a variable of that name already was ([ebd68aa6](https://github.com/YYF233333/Petrichor/commit/ebd68aa6)).
- Runtime: `map()`, `filter()`, `reduce()`, `any()`, `all()`, `sort_custom()`, `bsearch_custom()`, `find_custom()` and `rfind_custom()` stop with a program error at a callback they cannot call, where they printed an error and gave a default result ([911ce6dd](https://github.com/YYF233333/Petrichor/commit/911ce6dd)).
- Runtime: Member initializers run with the class's script already on the object, so `get_script()`, `has_method()` and calls by name see it, and `new()` no longer emits `script_changed` or `property_list_changed`, as in GDScript ([890eb7e6](https://github.com/YYF233333/Petrichor/commit/890eb7e6), [fd41075a](https://github.com/YYF233333/Petrichor/commit/fd41075a)).
- Runtime: A program error in the initializers or the `_init()` that `new()` runs ends the caller's chain and frees the object, as in GDScript, where the caller went on with an object initialized in part; GDScript's `new()` gets null ([902a1513](https://github.com/YYF233333/Petrichor/commit/902a1513)).
- Runtime: A `Dictionary` literal copies its container keys once all its keys and values are evaluated, as GDScript builds it, so a later value that changes an earlier key's container changes the key too ([a8e6538a](https://github.com/YYF233333/Petrichor/commit/a8e6538a)).
- Runtime: In an exported game a script reports no property defaults, as in GDScript, so `PackedScene.pack()` and `ResourceSaver.save()` store every export, also one equal to its default ([c7a4896e](https://github.com/YYF233333/Petrichor/commit/c7a4896e)).
- Runtime: `_ready()` called in code, on self, on another object or through a method value, first runs the `@onready` initializers of the object's whole class chain again, as in GDScript; `super._ready()` does not ([5f7501ed](https://github.com/YYF233333/Petrichor/commit/5f7501ed)).

### Fixed to match the spec

- Language: In a file with CRLF line breaks, a backslash that ends a line inside a string keeps that line's `\n` in the value, as GDScript does, where it dropped it ([ed9307fb](https://github.com/YYF233333/Petrichor/commit/ed9307fb)).
- Runtime: `Some(None)` of `int??` no longer arrives as `None` through `callv()`, `bind()` or a rest parameter, nor where a function value, override or coroutine has one Option more or fewer than the type it is called as ([b112ea03](https://github.com/YYF233333/Petrichor/commit/b112ea03)).
- Runtime: A struct passed to a rest parameter is copied as other arguments are, sharing its containers instead of decoding new ones, so nesting past 100 levels is no longer a program error there ([b112ea03](https://github.com/YYF233333/Petrichor/commit/b112ea03)).
- Runtime: In an Android debug export, a recursive call that exceeds 1024 nested calls now reports a stack overflow where it could crash the game ([ca640681](https://github.com/YYF233333/Petrichor/commit/ca640681)).
- Runtime: `get(key, default)` on a read-only `Dictionary` that lacks the key hands back the caller's own packed array, no longer a copy of it ([5e2488a2](https://github.com/YYF233333/Petrichor/commit/5e2488a2)).
- Runtime: `map()`, `filter()`, `reduce()`, `any()` and `all()` of an `Array` run to its current end with a copy of each element, which `filter()` keeps, and no longer crash when the callback makes the array longer ([a3c37d64](https://github.com/YYF233333/Petrichor/commit/a3c37d64)).
- Runtime: An object read from a container as an interface type it does not implement is a program error, also as `I?`, from `find_key()` and in a `for` loop ([a0c91d0f](https://github.com/YYF233333/Petrichor/commit/a0c91d0f)).
- Runtime: `find_key()` of `Dictionary[Variant, V]` gives `Some(null)` for a null key that has the value, and a `None` key that an untyped view put in `Dictionary[Node, V]` is a program error there, as in `keys()` ([eea00691](https://github.com/YYF233333/Petrichor/commit/eea00691)).
- Runtime: `pop_front()` and `pop_back()` of `Array[Node]` give `None` only for an empty array, and a `None` element that an untyped view put in is a program error, as in `a[i]` ([dd4d1a66](https://github.com/YYF233333/Petrichor/commit/dd4d1a66)).
- Runtime: `assign()`, `append_array()`, `merge()` and `merged()` from an untyped container check what it holds against the whole type of the container they fill, inner container types, enum values and interfaces included ([c9858f3b](https://github.com/YYF233333/Petrichor/commit/c9858f3b)).
- Runtime: `get_or_add()` through an untyped view checks its default only for a key the `Dictionary` lacks, the only one the engine uses it for ([c9858f3b](https://github.com/YYF233333/Petrichor/commit/c9858f3b)).
- Runtime: `assign()` from a container typed otherwise whose elements fit takes them, where the engine refused the whole container and the target stayed as it was ([a169481d](https://github.com/YYF233333/Petrichor/commit/a169481d)).
- Runtime: A freed object that `assign()`, `append_array()` or `merge()` takes from an untyped container into a typed one is a program error, where the engine refused it and the call went on ([9e3c4b25](https://github.com/YYF233333/Petrichor/commit/9e3c4b25)).
- Runtime: An autoload's name stays the node the engine registered for it, also once that node is renamed or another node takes its name, where it followed the name under the root ([e369c561](https://github.com/YYF233333/Petrichor/commit/e369c561)).
- Runtime: A container typed with a GDScript inner class no longer passes for one typed with its engine class, in `is`, as an argument or for a write through an untyped view ([e369c561](https://github.com/YYF233333/Petrichor/commit/e369c561)).
- Runtime: A hot reload of function bodies keeps the values of the class's constants, so a constant's `Array` or `Dictionary` is the same one before and after it ([dea9cedd](https://github.com/YYF233333/Petrichor/commit/dea9cedd)).

### Added

- Language: A method that overrides a `pub` method is `pub` without writing `pub`, where it had to repeat it; writing `pub` over a method that is not `pub` stays a compile error ([bf6a4521](https://github.com/YYF233333/Petrichor/commit/bf6a4521)).
- Language: Strings in single or double quotes span lines, as in GDScript, where they were a compile error, and a syntax error right after such a string names the line it starts on ([32b9d684](https://github.com/YYF233333/Petrichor/commit/32b9d684)).
- Language: `$"/root/X"` and `get_node("/root/X")` of an autoload `X` have the autoload's class, with the hint `autoload_by_path` to write `X`, where they were a compile error; a node of another class at that place is a program error ([40887e4c](https://github.com/YYF233333/Petrichor/commit/40887e4c)).
- Editor: Quick fixes of hints are listed with those of errors, in the script editor and the language server ([40887e4c](https://github.com/YYF233333/Petrichor/commit/40887e4c)).
- Migration: Where the compiler only suggested alternatives, quick fixes and `pet migrate` now replace `Color8()` with `Color.from_rgba8()`, also in constants and `match` patterns, and `type_exists()` with `ClassDB.class_exists()` where a method call is allowed, when the receiver is in scope, and converting back writes `Color8()` in constants and patterns again ([74123945](https://github.com/YYF233333/Petrichor/commit/74123945), [ca5b9cb0](https://github.com/YYF233333/Petrichor/commit/ca5b9cb0), [8922108a](https://github.com/YYF233333/Petrichor/commit/8922108a), [876a8068](https://github.com/YYF233333/Petrichor/commit/876a8068)).
- Language: `Color.from_rgba8()` is a constant expression, computed once as the class loads, so constants and `match` patterns take it, where it was a compile error ([8922108a](https://github.com/YYF233333/Petrichor/commit/8922108a)).
- Platforms: Godot 4.8 and later take the new addon `godot-4.8`, where they took `godot-4.7`, which is now for Godot 4.7 alone, and the demo needs Godot 4.8, where it needed 4.7 ([83587b3b](https://github.com/YYF233333/Petrichor/commit/83587b3b)).
- Language: With the addon for Godot 4.8, `bool` values compare by `<=` and `>=`, as GDScript of 4.8 allows, where they were a compile error ([83587b3b](https://github.com/YYF233333/Petrichor/commit/83587b3b)).
- Editor: Scripts with `@tool` run in the editor with the code of their bases, as do `new()`, static functions and `@export_tool_button`, and tool code reads, writes and changes in place the `@export` members of other nodes' placeholders ([9fb6d12a](https://github.com/YYF233333/Petrichor/commit/9fb6d12a), [24bcbbbf](https://github.com/YYF233333/Petrichor/commit/24bcbbbf)).
- Editor: Saving a `@tool` script swaps in new function bodies, other changes turn its objects into placeholders whose scenes a warning and a toast name, and static variables keep their values only when a save changes nothing but function bodies ([9fb6d12a](https://github.com/YYF233333/Petrichor/commit/9fb6d12a), [dea9cedd](https://github.com/YYF233333/Petrichor/commit/dea9cedd), [a625aefd](https://github.com/YYF233333/Petrichor/commit/a625aefd)).
- CLI: The addon carries the guide and the language specification of its version in `addons/petrichor/docs/`, which `pet --help` names, so that an agent in the project reads the rules of the version installed ([8efbd04b](https://github.com/YYF233333/Petrichor/commit/8efbd04b)).
- Editor: Connecting a signal to a method the script lacks writes the method at its end, as a `pub func` with the signal's arguments typed ([92152c71](https://github.com/YYF233333/Petrichor/commit/92152c71)).
- Editor: The dialog that creates a script offers an empty template, and a project's own templates in `script_templates/`, where it showed "No suitable template." ([8803f201](https://github.com/YYF233333/Petrichor/commit/8803f201)).
- Editor: The help shows a class reference for `CoroutineTask` and `PetScript` ([c661dd74](https://github.com/YYF233333/Petrichor/commit/c661dd74)).
- Editor: A property that `Object` lacks, written on an `Object?`, has the quick fix "Set … by name", which writes `o.unwrap().set("foo", 1)` as the migration does ([6a0fea98](https://github.com/YYF233333/Petrichor/commit/6a0fea98)).

### Changed

- Migration: `pet migrate` keeps strings that span lines and literal paths to autoloads as written, where it rewrote them in triple quotes and as the autoload's name, and no longer writes `pub` on an override of a method it makes `pub` ([32b9d684](https://github.com/YYF233333/Petrichor/commit/32b9d684), [40887e4c](https://github.com/YYF233333/Petrichor/commit/40887e4c), [bf6a4521](https://github.com/YYF233333/Petrichor/commit/bf6a4521)).
- Migration: `pet migrate` now includes scripts marked `@tool` and their inheritance trees under the same rules as other scripts, where it previously left the whole tree in GDScript ([7c1dd06b](https://github.com/YYF233333/Petrichor/commit/7c1dd06b)).
- Editor: With the addon for Godot 4.8, an empty `##` line in a documentation comment starts a new paragraph in the help, as GDScript of 4.8 shows it, where the lines around it were joined by a space ([079fc305](https://github.com/YYF233333/Petrichor/commit/079fc305)).
- Runtime: `x = d[k]`, `x as T`, `T.new()` and container literals store straight into the local, and a literal is built at once: per turn 66.7 to 45.7 ns, 66.5 to 38.6 and, for `[i, 1]`, 133.0 to 119.7 ([a8e6538a](https://github.com/YYF233333/Petrichor/commit/a8e6538a)).
- Runtime: An `async` function runs as a synchronous call until it first suspends, so `await f()` of one that returns at once makes no task: per turn 353.2 to 54.3 ns, where GDScript takes 64.8 ([a821222a](https://github.com/YYF233333/Petrichor/commit/a821222a)).
- Runtime: Another object's members and methods, other classes' static functions and `Class.new()` are looked up once, not at every use, so a static call takes 39 ns instead of 2,179 and `Class.new()` 1,215 instead of 3,720 ([c78cc8d7](https://github.com/YYF233333/Petrichor/commit/c78cc8d7)).
- Runtime: Class checks and other classes' static variables link once, so `x is Piece` takes 23 ns instead of 193, an element of `Array[Piece]` in a loop 60 instead of 244 and a static variable 17 instead of 1,229 ([e369c561](https://github.com/YYF233333/Petrichor/commit/e369c561)).
- Runtime: Calls and temporaries no longer make an empty `Array`, `Dictionary` or packed array that nothing reads, so building and dropping a small `Array` takes 145 ns instead of 212, and a `Dictionary` 238 instead of 314 ([30faf4fc](https://github.com/YYF233333/Petrichor/commit/30faf4fc)).
- Runtime: `d[key]` on an untyped `Dictionary` looks the key up once and checks it only against a `Dictionary` that has types, so it takes 66 ns instead of 130 ([e6b555fe](https://github.com/YYF233333/Petrichor/commit/e6b555fe)).
- Runtime: `Class.new()` sets the instance on the object directly, as GDScript does, so making an object in place of another takes 807 ns instead of 1,165 ([890eb7e6](https://github.com/YYF233333/Petrichor/commit/890eb7e6)).

### Fixed

- Language: A statement that calls `get_node_or_null()` with a literal path and leaves its result unused, such as `get_node_or_null("Hud")`, compiles, where since 0.1.0 it crashed the compiler and with it the editor or the `pet` command ([761644af](https://github.com/YYF233333/Petrichor/commit/761644af)).
- Runtime: Errors name a class of a file with `class_name` as code writes it, as `Player` or `Player.Shot` for an inner class, where many printed its path, as `res://player.pet::Shot`, and a class of a file without `class_name` by its path, as `res://enemies/unit.pet`, also where errors about static variables gave only the file's name, which files of one name in different folders share ([6c381612](https://github.com/YYF233333/Petrichor/commit/6c381612), [d00dfcae](https://github.com/YYF233333/Petrichor/commit/d00dfcae), [4da237c1](https://github.com/YYF233333/Petrichor/commit/4da237c1)).
- Runtime: Errors name an object of a GDScript inner class, which has no path, by its engine class and its script's language, as in "Array[Node (a GDScript without a path)] holds Node (a GDScript without a path), not Node.", where it read as the engine class alone, as in "Array[Node] holds Node, not Node." ([6c381612](https://github.com/YYF233333/Petrichor/commit/6c381612)).
- Runtime: Where an object was freed or made, which file changed under a function value and why a placeholder does not run are given by the file also for code in an inner class, as `res://player.pet:12`, where messages gave `res://player.pet::Shot:12` ([d00dfcae](https://github.com/YYF233333/Petrichor/commit/d00dfcae), [4da237c1](https://github.com/YYF233333/Petrichor/commit/4da237c1)).
- Language: An inheritance cycle among inner classes is reported with their names as other compile errors give them, as `player.pet.Shot`, where it gave the path `res://player.pet::Shot` ([d00dfcae](https://github.com/YYF233333/Petrichor/commit/d00dfcae)).
- Editor: For an LSP client that takes a quick fix's edit together with the list of fixes, a fix in another file, such as `Make "armor" pub`, edits the declaration at its present place, where it edited the place the declaration had before lines were added above it ([cbfb1564](https://github.com/YYF233333/Petrichor/commit/cbfb1564)).
- Runtime: `find_key()` that finds no value no longer prints an engine error on a `Dictionary` whose keys are of a builtin type, such as `Dictionary[String, V]` ([2712786e](https://github.com/YYF233333/Petrichor/commit/2712786e)).
- Runtime: The images of an inner class that extends the class around it, and the scripts their links hold, are freed, where each hot reload of such a file leaked them ([dc8cb25f](https://github.com/YYF233333/Petrichor/commit/dc8cb25f)).
- Editor: Petrichor's shortcuts act only in tabs of `.pet` scripts, so F2 in a GDScript tab renames with Godot 4.8's own Rename Symbol ([124daa1e](https://github.com/YYF233333/Petrichor/commit/124daa1e)).
- Runtime: `assign()`, `append_array()` and the like from an untyped container no longer format a message for each element they check, which made them about 47 times slower ([26926a0b](https://github.com/YYF233333/Petrichor/commit/26926a0b)).
- Editor: Saving a script whose file cannot be written, as on a full disk, fails, where the tab was marked saved ([f2a6e1f3](https://github.com/YYF233333/Petrichor/commit/f2a6e1f3)).
- CLI: `pet build` fails when it cannot write a script's bytecode, where it succeeded on a full disk ([f2a6e1f3](https://github.com/YYF233333/Petrichor/commit/f2a6e1f3)).
- Editor: Hover in the language server shows the BBCode of `##` comments as Markdown, as GDScript's server does ([9cb7c807](https://github.com/YYF233333/Petrichor/commit/9cb7c807)).
- Editor: "Fix all" also applies a fix nested in another of its kind, as the `Callable` in `connect("died", Callable(self, "_on_died"))` ([b274af83](https://github.com/YYF233333/Petrichor/commit/b274af83)).
- Editor: A `##` comment above a class's first member still documents it once the editor's [Ignore] puts a `@warning_ignore` between them, where it documented the class ([24f9484c](https://github.com/YYF233333/Petrichor/commit/24f9484c)).
- Editor: The debugger lists only the locals in scope at the line, where same-named locals of blocks side by side were both listed and the evaluator took the first ([50a62bed](https://github.com/YYF233333/Petrichor/commit/50a62bed)).
- Language: A flag of `@export_flags` whose value is padded with zeros past ten digits, as `"Fire:00000000004"`, compiles, as in GDScript, where it was a compile error ([0f17f342](https://github.com/YYF233333/Petrichor/commit/0f17f342)).

Releases before 0.5 are described on their [GitHub releases](https://github.com/YYF233333/Petrichor/releases).
