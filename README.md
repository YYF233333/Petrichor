<!-- Generated from README.zh.md, git blob 0f7e34763a66c35026f1f0af71b37c6cd9907d3e -->

# Petrichor

Petrichor is a statically typed scripting language for Godot 4 that keeps GDScript's syntax. It ships as a standard GDExtension: it installs into the official editor, exports with the official templates, and needs no custom engine build. Aside from a few differences listed in the specification, code written as in GDScript either behaves the same or produces a compile error with a suggested fix.

Current version: **0.5.0** (0.x preview; see [Status and Roadmap](#status-and-roadmap)) · 中文：[README.zh.md](README.zh.md)

![When a node path in a script matches no node, the scene dock marks the error on the node that uses it](docs/images/scene-error.png)

## Why Petrichor

As a Godot project grows, refactoring relies more and more on running the game to catch errors. GDScript is gradually typed, so node paths, signal connections, and exported properties stay dynamic in scenes even when every script carries type annotations. Object references are also nullable by default, and after a runtime error the caller often receives a fallback value and keeps running. C# brings static typing, but its bridge across the engine has many pitfalls ([survey](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/pitfalls.md)).

Petrichor extends static checking into scenes: node paths, signal connections, and exported properties are checked at compile time. Nullability and whether a function can fail are part of the type system, and the compiler checks both at every use.

These rules cannot be added to GDScript as patches, so Petrichor is a separate language. GDScript has to stay compatible with existing dynamic scripts. Making non-null objects, `bool`-only conditions, exhaustive `match`, and mandatory error handling the default would break existing projects. Whole-project scene checking and bytecode-only export also require a different analyzer and virtual machine.

Petrichor ships as a standard GDExtension and needs no custom engine build. It runs in the official editor, exports with the official templates, and lets its semantics iterate quickly before 1.0. Existing GDScript plugins and C# code in a project keep working alongside it. The migration tool, `pet migrate`, converts a project's GDScript to Petrichor and back. Any script that avoids Petrichor-only features can return to GDScript at any time.

## At a Glance

### Scene-typed node paths and non-null by default

This GDScript passes static checks, but fails at run time if `Camera` is renamed in the scene or if `target` is null:

```gdscript
@onready var camera: Camera3D = $Head/Camera
var target: Node3D

func aim():
    camera.look_at(target.global_position)
```

In Petrichor, `camera` takes its type straight from the scene the script is attached to. Renaming the node in the scene dock updates the path, and a broken path is a compile error. Object types are non-null by default. A nullable reference is written `Node3D?` and cannot be used until narrowed by a null check:

```gdscript
@onready var camera = $Head/Camera     # inferred as Camera3D from the attached scene
var target: Node3D?                    # explicitly nullable; a plain Node3D is non-null

func aim():
    # camera.look_at(target.global_position)
    # ^ compile error: The value may be None (Node3D?); check it before reading "global_position".
    var t := target                    # members do not narrow; bind to a local first
    if t != None:                      # also checks that it was not freed (a freed object reads as None through T?)
        camera.look_at(t.global_position)
```

Signal connections and exported properties are checked against scenes the same way, and errors are marked directly on the affected scene nodes.

### Value-type `struct`, `enum` with payloads, exhaustive `match` and `Result`

Expected failures are expressed with `Option` and `Result[T, E]`, with postfix `?` for early returns. Combined with value-type `struct`, `enum` with payloads, and exhaustive `match`, data validation at the engine boundary is checked completely at compile time:

```gdscript
struct Hit:
    var damage: int
    var crit: bool = false

enum Action { BLOCK, STRIKE(hit: Hit) }

func apply_action(raw: Variant) -> Result[int, ConversionError]:
    match Action.try_from(raw)?:       # when validation fails, ? returns Err early
        Action.BLOCK:
            return Ok(0)
        Action.STRIKE(var hit):        # exhaustive: leaving out any branch is a compile error
            return Ok(hit.damage * 2 if hit.crit else hit.damage)
```

The language also provides interfaces and nested typed containers.

### Owned async `Task` and automatic cancellation

An `async func` returns an owned `Task`. When the owning object is freed, the coroutine is cancelled automatically. When a task is cancelled, the subtasks it started directly with `await f()` are cancelled with it. A waiter never hangs forever:

```gdscript
var current_cast: Task[void]?

async func cast(enemy: Node3D):
    var first := await Task.any([Task.delay(1.5), Task.of(enemy.tree_exiting)])
    if first == 0:
        print("Hit ", enemy.name)

func restart_cast(enemy: Node3D):
    var prev := current_cast
    if prev != None:
        prev.cancel()                  # cancels the old cast and its owned subtasks
    current_cast = cast(enemy)         # also cancelled automatically when this node is freed
```

### Tooling, performance and real projects

Built-in editor support covers completion, hover types, go to definition, find references, rename, quick fixes, formatting, breakpoints, and function-body hot reload. Renaming or moving a node in the scene dock also updates paths to it in scripts. Besides the built-in editor, Petrichor ships a VS Code extension, the `pet` CLI, and an LSP bridge. It works directly alongside GDScript plugins and C# code in a project. See the [language specification](docs/language-spec.md) for the full rules.

In microbenchmarks, pure computation runs 1.2 to 3.5 times as fast as GDScript, and reading and writing engine properties runs about 1.6 times as fast. Engine method calls, signal emissions, and object creation spend most of their time inside Godot, so both languages perform similarly there, and project startup time is the same ([benchmarks](https://github.com/YYF233333/Petrichor/blob/6fddfd68f736fceb4ff35ece6b3af3b4870ee351/docs/architecture.md#4-性能), in Chinese).

Whole-program results are mixed so far. We converted the 46 benchmarks of [GDNC](https://github.com/anomaleigh/gdnc) (ten of them from [Grit](https://github.com/DasDarki/grit)) with `pet migrate`, fixed remaining compile errors by hand, and ran them in an exported game (2026-12-05, before 0.4). Thirteen ran faster than GDScript and 33 ran slower, with Petrichor taking about 1.8 times as long in the geometric mean. Typed numeric loops ran 2.0 to 2.5 times as fast as GDScript. Workloads heavy on arrays, dictionaries, strings, script objects, and untyped values ran slower, down to a tenth of GDScript's speed. Version 0.4 addressed two of the causes (shared packed arrays and faster member access), and 0.5 speeds up cross-class calls and type checks. Those 46 benchmarks have not been re-measured since.

Three real projects run end to end after migration and again after converting back to GDScript: Kenney's FPS starter kit, the breakout minigame from Ring, and deck_builder_tutorial. Each was converted with `pet migrate`, with remaining compile errors fixed by hand. The [migration tool survey](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/tool-migration.md) records which errors remained in each game and why.

## Trying It

Petrichor requires an official Godot 4.5 or later editor (standard or .NET). Prebuilt libraries support editing on Windows, Linux, and macOS, and exporting to those three platforms, Android, and the Web. Download what you need from the [Releases](https://github.com/YYF233333/Petrichor/releases) page:

- **Demo (`petrichor-<version>-demo.zip`)**: Kenney's FPS starter kit with migrated scripts, built for Godot 4.8. Unpack it and open it in Godot to run.
- **Addon (`petrichor-<version>-godot-4.<m>-addon.zip`)**: Choose the package matching your editor version, such as `godot-4.5` for Godot 4.5.x or `godot-4.8` for 4.8 and later. Unpack it into your project root to create `addons/petrichor/`, then restart the editor to create `.pet` scripts.

If your project is on Godot 4.4 or earlier, upgrade to 4.5 first.

The macOS libraries are not notarized, so clear the system quarantine attribute after unpacking; see [macOS quarantine](docs/getting-started.md#macos-quarantine).

To see what a migration would do to your own project, unpack the addon into it and open the project once in Godot. Then commit the project to git and run:

```sh
addons/petrichor/pet migrate --dry-run
```

The dry run writes no files and only prints a report showing what the tool would change and where compile errors would remain for you to decide. [Migrating from GDScript](docs/getting-started.md#migrating-from-gdscript) in Getting Started explains how to read the report and what to do next.

See [**Getting Started**](docs/getting-started.md) for full installation and upgrade steps, supported platforms, VS Code integration, the `pet` CLI, and building from source.

## Status and Roadmap

Petrichor is in 0.x preview, starting from its first public release, 0.1. The goal is to gather feedback on the language semantics before 1.0.

- **Suited to**: projects that already rely heavily on typed GDScript and can accommodate code changes as semantics evolve during 0.x.
- **Mobile and the Web**: since 0.4, games export to Android (7.0 and later) and the Web, with CI running them on emulators and in a browser. The ARM Android libraries have not been run on hardware yet. The addon package also includes iOS libraries, but they are untested, so iOS is not supported yet.
- **Stability**: before 0.9, semantics may still change, and every incompatible change is listed in the [CHANGELOG](CHANGELOG.md). From 0.9 onward, upgrades will not silently change what existing code means: when a rule changes, the old form becomes a compile error.
- **Differences from GDScript**: a few forms are written as in GDScript yet behave differently without raising a compile error. The [specification](docs/language-spec.md#12-relation-to-gdscript) lists each one, and all remain open for discussion until 0.9.
- **Bytecode and lints**: bytecode is not compatible across builds, so every script must be recompiled after an upgrade. Editor lints and standard-library extensions are not included yet. Neither is tied to a specific release; each will ship as soon as it is ready.
- **Migration and the way back**: `pet migrate` leaves a compile error with quick fixes wherever a change needs your judgment. Since 0.5, `@tool` scripts and their inheritance trees migrate by the same rules as other scripts. Scripts without Petrichor-only features can return to GDScript at any time. Files using features such as `struct` or `Result` are skipped, and the tool lists each place.
- **Engine versions**: Godot 4.5 and later are supported. Before 4.7, Godot does not report which scenes have unsaved changes, so a few editor features behave differently; see [Older Godot versions](docs/getting-started.md#older-godot-versions).

Roadmap at a glance:

- **0.2.x**: The core static language, scene checking, built-in editor and VS Code/LSP tooling, the `pet` CLI, and prebuilt libraries for the three desktop platforms.
- **0.3.x**: The two-way GDScript migration tool, faster tooling on large projects of around a thousand scripts, and builds for Godot 4.4–4.6.
- **0.4**: Android and Web exports, double-precision engine support, packed arrays shared as in GDScript, and faster member access.
- **0.5 (current)**: Godot 4.8 support, `@tool` scripts running in the editor, and faster cross-class calls and type tests. The minimum supported version rises to Godot 4.5.

Planned next:

- **0.6**: Lower memory usage during migration and checking, lower compiler stack usage, a minimal native test framework, and a first experiment compiling the same bytecode to native code. Also a persistent `pet` process between commands, and the remaining export platforms.
- **0.7**: Resolving open questions that affect what legal code means, such as NaN in containers.
- **0.8**: Implementing the warnings defined in the specification and closing gaps in the debugger, profiler, and editor. The project will then stay on 0.8 until at least two external projects have migrated with the tool and reported feedback. User-defined generics and native code will land during that period.
- **0.9 (language freeze)**: All of 1.0's technical scope. The stability promise above takes effect with this release.

The full roadmap is in [Architecture](docs/architecture.md#5-推进顺序) (in Chinese), and open items are in [BACKLOG.md](BACKLOG.md).

## How It Is Built

The maintainer designs the language and decides every rule in the specification. AI coding agents handle most of the implementation, tests, documentation, and corpus surveys, following [AGENTS.md](AGENTS.md). Generated code is not reviewed line by line by a human; four constraints keep it correct instead:

- The specification is the single source of truth. Whenever the implementation disagrees with it, the implementation changes.
- Tests are derived from the specification and from Godot's actual behavior, not reverse-engineered from the implementation.
- Every engine behavior relied on is verified against Godot's source code, citing the commit hash and line number.
- The migrated scripts of three real projects run end to end in the engine, and run again after converting back to GDScript.

The maintainer is responsible for fixing whatever breaks. At present, the repository accepts issues but not pull requests, because the codebase moves fast enough that external pull requests usually go stale before review. Report bugs in [Issues](https://github.com/YYF233333/Petrichor/issues) and share ideas about language rules in [Discussions](https://github.com/YYF233333/Petrichor/discussions); both receive a reply within 48 hours. Pull requests will open as 1.0 approaches.

## Documentation

### User guides

- [Getting Started](docs/getting-started.md): installing, upgrading, supported platforms, VS Code integration, the `pet` command line, and building from source
- [Language specification](docs/language-spec.md): the complete language rules, generated from the [Chinese edition](docs/language-spec.zh.md)

### Design and internals (in Chinese)

- [Architecture](docs/architecture.md): the compiler, the virtual machine, benchmarks and the roadmap
- [Design notes](docs/design-notes.md): the trade-offs behind the rules, corpus counts and rejected alternatives
- [Engine facts](docs/engine-facts.md): the engine behaviors relied on, with their sources
- [Corpus surveys](https://github.com/YYF233333/petrichor-corpus): surveys of corpus v1 (20 Godot 4 projects) and v2 (200 projects), with reproduction scripts and an index from rules to evidence

During development the Chinese documents are authoritative. The English guides and specification are generated when a release is frozen.

## License

[MIT](LICENSE)
