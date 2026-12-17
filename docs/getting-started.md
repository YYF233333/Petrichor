<!-- Generated from docs/getting-started.zh.md, git blob e38e015d2e94e0c63e31d8ef5acceab453be19be -->

# Getting Started

中文：[getting-started.zh.md](getting-started.zh.md)

This guide covers Petrichor's requirements, installation, upgrades, editor scripts, VS Code integration, the `pet` CLI, migrating from GDScript, and building from source. For the project's motivation, main features, and release roadmap, see the [README](../README.md).

## Requirements and Supported Platforms

Petrichor requires an official Godot 4.5 or later editor (standard or .NET). Projects still on Godot 4.4 or earlier must upgrade to 4.5 first. Engines built with `precision=double` require building the libraries from source; see [Double-precision Godot builds](#double-precision-godot-builds).

Every release is tested end to end in CI with the official Godot editor and export templates, covering editing, running, and debug and release exports. Godot 4.8 is tested on all three desktop platforms, and the latest patch release of each of 4.5 through 4.7 is tested on Linux.

| Platform | Library | Tested on |
|---|---|---|
| Windows | x86_64 | Windows Server 2022 |
| Linux | x86_64 (requires glibc 2.35 or later) | Ubuntu 22.04 |
| macOS | universal binary (x86_64 and arm64; requires macOS 11 or later) | macOS 15 (arm64; x86_64 through Rosetta) |

The same addon package also exports games to Android and the Web:

| Export platform | Library | Tested on |
|---|---|---|
| Android | arm64, arm32, x86_64, x86 (requires Android 7.0 or later) | Emulators: x86_64 and x86 on Godot 4.7 and 4.8, x86_64 only on 4.5 |
| Web | wasm32, with and without threads | Headless Chromium, Godot 4.5 to 4.8 |

For the Web, enable **Extensions Support** in the Web export preset. Godot's Web templates load extensions only in that mode; when it is off, Petrichor reports an error and stops the export. Android requires 7.0 (API 24) or later on every Godot version. The ARM Android libraries have not been run on hardware yet, because CI has no ARM emulator. The addon package also includes iOS libraries, but they have not been run on a device or simulator, so iOS is not supported yet.

## Installing and Running

Download the prebuilt package you need from the [Releases](https://github.com/YYF233333/Petrichor/releases) page, which also hosts the VS Code extension described below:

- **Demo (`petrichor-<version>-demo.zip`)**: Kenney's FPS starter kit with migrated scripts, built for Godot 4.8. Unpack it, open it in Godot, and run it once the import finishes.
- **Addon (`petrichor-<version>-godot-4.<m>-addon.zip`)**: Unpack it into your project root to create `addons/petrichor/`, then restart the editor to create `.pet` scripts.

Each Godot minor version has its own addon package. Download the package matching your editor version, for example `godot-4.5` for Godot 4.5.x, `godot-4.7` for 4.7.x, and `godot-4.8` for 4.8 and later. If you install a package built for a newer version by mistake, Godot refuses to load it at startup and reports the version it requires.

### Opening a project for the first time

The Godot editor normally loads Petrichor at startup. The first time it opens a project, however, it loads Petrichor only after starting, such as with a freshly unpacked demo or a new repository clone. The same happens the first time you open an existing project after installing the addon. The Output panel then prints a warning:

```
WARNING: This Godot editor loaded Petrichor only after it started: ...
```

In that session, scripts referencing Petrichor classes may report spurious errors, and check results may be inaccurate. Commands that `pet` hands off to that editor refuse to run, exit with code `2`, and explain why. Restart the editor, and the warning will not reappear.

To avoid this on a fresh clone, run `addons/petrichor/pet check` once in the project root (which imports the project), or run `godot --headless --import`, before opening the editor.

On Windows, the warning also appears if you start the editor while another Godot process has the same project open, such as while a `pet` command is running. Wait for that process to exit, then restart the editor.

When this warning appears, Godot may also disable plugins that reference Petrichor classes and save that change to `project.godot`. After restarting, those plugins remain disabled until you re-enable them.

### Older Godot versions

Godot reports which scenes have unsaved changes to extensions starting in 4.7. On 4.5 and 4.6, Godot shows a warning about this at startup, and a few editor behaviors differ:

- Renaming inside Godot saves every affected open scene first, not only those with unsaved changes. The preview lists them under "Saved first".
- Renaming from VS Code or another editor, and running `pet format` or `pet migrate` while Godot is open, refuse to modify any scene currently open in Godot. Before 4.6 they also refuse to modify any resource Godot has loaded. Close it in Godot first, or rename inside Godot.
- Checks read open scenes as they exist on disk, without unsaved changes.
- When another tool modifies an open scene on disk, Godot asks what to do once it regains focus. Until you reload or save the scene in Godot, renaming refuses to proceed rather than saving it first.
- An export form unsupported by that engine version's GDScript or Inspector is a compile error naming the minimum version required, such as arguments on `@export_multiline` before 4.6.

### Double-precision Godot builds

The libraries in the release packages work only with standard builds of Godot. If your engine is built with `precision=double`, Godot keeps running without loading Petrichor and reports this error:

```
ERROR: This Godot is built with precision=double, and this Petrichor library is not. Build Petrichor with precision=double for it, as the getting-started guide tells.
```

In that case, build the libraries for your engine from source using the toolchain in [Building from Source](#building-from-source):

1. Dump your engine's API. In an empty directory, run your double-precision editor:

   ```sh
   <your Godot editor> --headless --dump-extension-api
   ```

   This writes `extension_api.json` in that directory.

2. Clone Petrichor at the version of the release package you installed, and build its three libraries against that file:

   ```sh
   git clone --branch v<version> https://github.com/YYF233333/Petrichor
   cd Petrichor
   git submodule update --init
   scons precision=double custom_api_file=<path>/extension_api.json
   scons precision=double custom_api_file=<path>/extension_api.json target=template_debug
   scons precision=double custom_api_file=<path>/extension_api.json target=template_release
   ```

   For Godot 4.5 to 4.7, add `api_version=4.<m>` to each `scons` command. The libraries land in `build/godot-4.<m>-double/bin/`.

3. Copy them into your project's `addons/petrichor/bin/`. Then add three lines to the `[libraries]` section of `addons/petrichor/petrichor.gdextension`, in this order. On Windows:

   ```ini
   windows.editor.x86_64.double = "bin/petrichor.windows.editor.double.x86_64.dll"
   windows.debug.x86_64.double = "bin/petrichor.windows.template_debug.double.x86_64.dll"
   windows.release.x86_64.double = "bin/petrichor.windows.template_release.double.x86_64.dll"
   ```

   On Linux the keys are `linux.editor.x86_64.double` and so on, for `libpetrichor.linux.<target>.double.x86_64.so`. On macOS they are `macos.editor.double`, `macos.debug.double` and `macos.release.double`, for `libpetrichor.macos.<target>.double.universal.dylib`.

Restart the editor. The `pet` binary from the release package does not need to be replaced and works as usual. After upgrading Petrichor or moving your engine to another commit, dump the API again and rebuild.

### macOS quarantine

On macOS, the prebuilt libraries are ad-hoc signed and not notarized, so macOS quarantines them when downloaded through a browser and refuses to load them. After unpacking, run this command in your project directory to clear the quarantine attribute:

```sh
xattr -dr com.apple.quarantine addons/petrichor
```

## Upgrading the Addon

Compiled bytecode is not compatible across builds, so upgrade the addon in three steps:

1. Close the Godot editor first.
2. Replace the old `addons/petrichor/` in your project with the one from the new release.
3. Reopen the project and run it once from the editor so every script recompiles.

When upgrading from 0.4, make sure to choose the matching addon package. Starting in 0.5, Godot 4.8 and later use the new `godot-4.8` package, and the `godot-4.7` package now targets 4.7 only. If you previously used the `godot-4.7` package on Godot 4.8, switch to `godot-4.8`. If your project is still on Godot 4.4, upgrade to 4.5 first.

## Scripts That Run in the Editor

Add `@tool` at the top of a file to run the script in the editor, just like a GDScript tool script. Attach the script below to a `Node2D` in a scene, and the circle appears in the editor viewport:

```gdscript
@tool
extends Node2D

@export var radius := 32.0:
	set(value):
		radius = value
		queue_redraw()
@export_tool_button("Random radius") var reroll := pick_radius


func pick_radius() -> void:
	radius = randf_range(8.0, 64.0)


func _draw() -> void:
	draw_circle(Vector2.ZERO, radius, Color.CORNFLOWER_BLUE)
```

Change `radius` in the Inspector, or click the **Random radius** button, and the circle redraws immediately. The button comes from `@export_tool_button`, and clicking it invokes the member's callable with no arguments. It is only allowed in files with `@tool`; anywhere else it is a compile error.

Whether a node runs script code in the editor depends only on the script attached to it. When that script has `@tool`, the node gets a real instance, and its base classes run with it even if a base class lacks `@tool`. A subclass does not inherit `@tool` from its base class. A script without `@tool` gets a placeholder instance in the editor. The Inspector edits its `@export` members as usual, and tool code can read and write them, but calling its methods is a program error.

Whether or not a class has `@tool`, `new()` and static functions run in the editor as usual, including when called from GDScript tool code. A class runs its static initialization the first time it is used, in the same order as in the game. The entire editor session counts as a single run, so switching or reopening scenes does not reset static variables. A program error in the editor aborts that call and prints the error and its call stack to the Output panel while the editor keeps running.

When you save a script, instances already in scenes update as follows:

- Only function bodies changed: instances switch to the new code directly, and members keep their values.
- Members, signatures, constants, or class structure changed: instances first become placeholder instances, and the editor lists the scenes to reopen. Calling a method value or lambda created before the save is a program error. The class's static variables re-initialize from scratch.

Three more details differ from GDScript tool scripts:

- The editor does not run static initialization when loading a script, waiting instead until the class is first used. Tool code that registers itself only in `_static_init()` therefore runs later.
- While checking scripts, the editor loads the project's scene and resource files. If tool code retains one of those resources (for example, in a static variable), objects in that resource remain placeholder instances. They recover once the reference is released and every scene using it is closed, or after an editor restart.
- When multiple nodes are selected, `@export_tool_button` does not invoke the callable for each node. Starting in Godot 4.6 the button is disabled for multi-selection, and in 4.5 it invokes only the first selected node's callable.

## Editing in VS Code

To edit `.pet` scripts in VS Code, download `petrichor-<version>.vsix` from the same [Releases](https://github.com/YYF233333/Petrichor/releases) page. Install it in VS Code via **Extensions: Install from VSIX…**.

Open the project in the Godot editor first, then open the same project folder in VS Code. VS Code connects to the running editor automatically and provides diagnostics and every language tool except breakpoints. Saving a script in VS Code also hot reloads a running game.

Keep a few details in mind when using VS Code:

- Static checking reads scenes and classes through the engine, so without an open Godot editor you get syntax highlighting only. When the active tab is a `.pet` script, the bottom status bar shows the connection state.
- After undoing a rename in VS Code, save the reverted files manually. VS Code saves automatically after a rename, but not after undoing one.
- In the background, Godot sleeps 100 ms per frame by default, which can delay completion and other requests by up to 100 ms. If responses feel sluggish, lower **Interface → Editor → Timers → Unfocused Low Processor Mode Sleep (µsec)** in editor settings, at the cost of higher background power use.

## The pet Command-Line Tool

Run `pet` in the project root to check, build, format or migrate the whole project, or to start the LSP bridge:

```sh
addons/petrichor/pet check            # check the files on disk without writing bytecode
addons/petrichor/pet build            # check and write bytecode
addons/petrichor/pet format --check   # list unformatted scripts; without --check, format them in place
addons/petrichor/pet migrate          # convert GDScript scripts to Petrichor; see "Migrating from GDScript" below
addons/petrichor/pet lsp              # bridge LSP clients such as Neovim and Helix over stdio
addons/petrichor/pet --version        # print the version, which a defect report should include
```

On Windows, the command is `addons\petrichor\pet`. If a Godot editor has the project open, `pet` runs the command in that editor process instead of starting another instance. Otherwise `pet` starts a headless Godot from the path recorded when the project was last opened. If there is no record, as in CI, pass the path with `--godot <path>`:

```sh
addons/petrichor/pet build --godot <godot>
addons/petrichor/pet format --check --godot <godot>
```

Each diagnostic prints on a single line, such as `player.pet:12:5: error: ...`. Exit code `0` means success, `1` means errors or unformatted scripts, and `2` means the command could not run normally. Because `pet check` reads current files on disk, an AI coding agent can run it right after editing code and get up-to-date results.

On Windows, only one `pet` command at a time starts a headless Godot for a project. A second command prints `pet: waiting for the other pet command on the project to end.` and proceeds once the earlier one exits. When a Godot editor has just started and is not ready yet, `pet` waits for it too and then forwards the command to it. If the process holding the project does not take over within 60 seconds, `pet` explains why and exits with `2`.

Headless Godot output goes to `.godot/petrichor/pet.log`, which holds the log from the most recent completed `pet` command.

The addon ships this version's guide and language specification in `addons/petrichor/docs/`, and `pet --help` points there so agents working in your project read the rules for the installed version. Godot ignores that folder during scanning, and exports omit it.

On a fresh clone (such as in CI), the first headless Godot run with this addon completes its work but may then crash on exit instead of returning `0` (on Windows, with `0xC0000005`). The first run after switching Godot builds, such as to the .NET editor or another patch release, can do the same. This is an engine bug ([godot#111048](https://github.com/godotengine/godot/issues/111048)), and `pet` already handles it. If you export directly with Godot, run `godot --headless --import` once first and ignore its exit code; subsequent runs exit normally.

## Migrating from GDScript

`pet migrate` converts a project's GDScript scripts to Petrichor. It renames each `.gd` file to `.pet`, adds the types it can infer from your code and scenes, and updates paths referencing those scripts. Where it cannot be sure, it does not guess: it leaves a compile error for you to resolve one by one with the editor's quick fixes. If you decide to switch back after a trial, `pet migrate --reverse` converts the code back to GDScript.

```sh
addons/petrichor/pet migrate [--reverse] [--dry-run] [--allow-dirty] [<path>...]
```

A migration takes four steps:

1. Commit the project to git, then save and close the scripts you are migrating.
2. Do a dry run and read the report.
3. Run the migration.
4. Work through the compile errors it leaves.

### Step 1: Prepare

A migration renames scripts and rewrites paths in scenes, resources, and `project.godot`. Commit the project to git first so you can easily restore everything if you do not like the result.

If any file the migration would touch has uncommitted changes or is untracked in git, the tool refuses to run and lists those files. If you do not want to commit, or the project is not in a git repository, pass `--allow-dirty` to skip this check.

Next, save any unsaved changes in Godot and other editors, and close the scripts you are migrating in Godot's script editor. Otherwise the tool writes nothing and lists the blocking files. Godot itself can stay open, because it reloads the project after migration.

### Step 2: Dry run

With `--dry-run`, the tool prints its report and writes no files:

```sh
addons/petrichor/pet migrate --dry-run
```

Here is the dry-run report for Kenney's FPS starter kit, shortened with `...`:

```text
objects/enemy.gd → objects/enemy.pet
objects/player.gd → objects/player.pet
...
8 × Write the type
2 slot(s) received both int and float, which a use tells apart.
objects/enemy.pet:30:17: hint: "amount" is left without a type, as no type fits all the values it receives: int (res://objects/enemy.pet:68), float (res://objects/player.pet:205).
...
5 × Make it pub
5 × Write .unwrap()
...
objects/enemy.pet:30:17: error: Parameter "amount" needs a type.
...
petrichor migrate: 7 script(s), 0 added, 0 left out, 8 type(s), 3 withdrawn, 16 fix(es), 9 path(s) renamed, 5 error(s), dry run
```

The report has five kinds of lines, and its last line holds the totals:

| Line | Meaning |
|---|---|
| `a.gd → a.pet` | The file will be migrated. A line ending in `added:` names a file that you did not name but that has to migrate too, followed by the reason |
| `a.gd: left out: …` | The file stays in GDScript, for the reason after the colon |
| `N × …` | One kind of change that the tool makes by itself and how many times, such as writing a type or adding `pub` |
| `hint:` | A place worth reviewing |
| `error:` | A compile error left after the migration, in the format of `pet check` |

Each `hint:` is worth reading. There are four kinds:

- a variable or parameter that got no type, followed by the type and location of each value it receives;
- a type inferred from incomplete evidence, for example only from calls by name;
- a member still accessed dynamically by name. GDScript works this way, so the tool keeps the code as it is, and the compiler cannot check those accesses;
- a conversion written as `x as T`. It gives `None` when `x` is not a `T`, where a debug build of GDScript reports an error.

Take `amount` in the report above. `damage(amount)` receives an `int` from the enemy and a `float` from the player. Subtracting it from an integer health produces different behavior for the two types, so the tool cannot choose for you. It omits the type and leaves a `hint:` with the reason plus an `error:` for you to resolve. The line `2 slot(s) received both int and float` counts cases like this.

### Step 3: Migrate

If the report holds no surprises, run the command again without `--dry-run`. The tool either writes all files or writes none.

```sh
addons/petrichor/pet migrate                       # migrate the whole project
addons/petrichor/pet migrate objects/enemy.gd ui   # migrate only these files and folders
```

Paths are relative to the project root. When migrating part of a project, some additional files must migrate along with it; see "Migrating part of a project" below.

Starting in 0.5, `pet migrate` no longer skips `@tool` scripts and their inheritance trees. Migration preserves `@tool`. A script attached to a node runs in the editor only when the script itself carries `@tool`, and subclasses do not inherit `@tool` from base classes.

The tool also updates script paths in scripts, text scenes (`.tscn`), text resources (`.tres`), and `project.godot`. Three kinds of paths are left untouched:

- paths in binary scenes and resources (`.scn`, `.res`). These still locate scripts by UID, and the report flags them with a `warning:`;
- paths in C# code;
- paths constructed at run time, such as `"res://levels/" + name + ".gd"`.

Compile errors left in the code are not treated as failures, and neither are skipped files with a reason: the exit code is `0`. When the tool refuses to run or a write fails, it writes nothing and exits with `1`. It also exits with `1` when the given paths contain nothing to migrate. A dry run returns the same exit code as a real migration, so exit code `0` confirms the migration will not be refused.

### Step 4: Fix the compile errors

Wherever a change needs your judgment, the tool leaves a compile error. Open the project in Godot or run `pet check` to work through them one by one. Resolving one error can surface the next: once you write `amount: float`, the compiler also checks `health -= amount` and asks for an explicit conversion there.

In Godot's script editor, click the light bulb beside an error line, press Alt+Enter, or choose **Quick Fix...** from the context menu to list available fixes. When a script has two or more errors that the same automatic fix can resolve, **Fix all '…' in file** applies them all at once. In VS Code, the same fixes appear as code actions.

The tool introduces three null-related forms worth reviewing after migration:

- **`.unwrap()`**: the original code used this value without checking for null. If the value actually is null, the program reports an error at `.unwrap()`, which may be earlier than where GDScript fails. Where null is a real possibility, replace it with a check.
- **`T?`**: the value may be null, such as an export assigned by no scene, a member with no initial value, or a variable assigned `null`.
- **`@late T`**: when a member is assigned only after creation and every read would otherwise need `.unwrap()`, the tool emits `@late` instead so reads need no `.unwrap()`. Reading the member before assignment still reports an error at the read.

The tool does not reformat code, so run `pet format` when you are done.

### Files that stay in GDScript

Even when migrating the whole project, these files stay in GDScript, each with a `left out:` line in the report:

- plugins under `res://addons/`, one line per plugin. To migrate a plugin, pass a path inside its folder;
- script templates used by the editor to create new scripts, located in the folder set by `editor/script/templates_search_path` (`res://script_templates` by default);
- any script that already has a `.pet` file of the same name in its folder, together with its whole inheritance tree;
- any script that one of the files above accesses directly through its class name.

The last rule exists because of GDScript's interop limits. GDScript can instantiate a Petrichor class and call its instance methods, but it cannot call static methods or read enum values through the class name, nor use the class's enums, constants, or inner classes as types. When a GDScript file relying on those stays in GDScript, the target class must stay too.

### Migrating part of a project

Pass files or folders to `pet migrate` to migrate only those paths. The tool automatically includes any additional files that must migrate alongside them, marking each with `added:` in the report:

- scripts in the same inheritance tree, because neither language can extend the other's classes;
- GDScript files that access these classes directly through their class names, for the reason above.

For example, migrating only `boss.gd` also migrates its base class, reported as `enemy.gd → enemy.pet, added: in the inheritance tree of res://boss.gd`. Other GDScript files are left unchanged, except for updating their paths to the renamed scripts.

### Converting back to GDScript

`pet migrate --reverse` converts `.pet` files back to `.gd`. It follows the same workflow: commit to git first, run a dry run if you want to preview, and pass paths to convert only part of the project.

Reverse migration is meant for Petrichor code written after an earlier migration, such as when a team decides to switch back after trying Petrichor. If you only want to undo a migration you just ran, restoring with git is simpler.

During reverse migration, the tool strips forms GDScript lacks, such as `pub`, `async`, `@late`, `.unwrap()`, and the `?` after object types, keeping each type to the precision GDScript can express.

Two kinds of files cannot be converted back and stay `.pet` files together with their whole inheritance trees:

- files with compile errors;
- files using a feature GDScript lacks, such as `struct`, enums with payloads, interfaces, or `Result`.

The report marks such files with `left out:` and lists each blocker with a `hint:`, such as `hint: GDScript has no struct.` Skipping a file is not a failure: the command exits with `0` even if no file can be converted back.

When converting back part of a project, the tool again includes required dependencies: the inheritance trees of the files you pass, and the inheritance trees of any `.pet` classes they access directly by class name. Remaining `.pet` files now face GDScript classes, so the tool re-checks them and lists any new errors (for example, an object member on a converted class now reads as `T?`). Those errors do not block writing and are left for you to address. GDScript files calling the converted code are not checked, and Godot reports any issues when loading them.

Before writing, the tool re-parses each converted file and compares it against the original `.pet` file. Any discrepancy indicates a converter bug. In that case, the tool writes nothing, exits with `1`, and asks you to report the output in [Issues](https://github.com/YYF233333/Petrichor/issues). A dry run performs the same verification and returns the same exit code.

## Building from Source

Building requires Python 3, SCons, and a C++17 toolchain (MSVC on Windows). Clone the repository, initialize its submodule, and build:

```sh
git clone https://github.com/YYF233333/Petrichor.git
cd Petrichor
git submodule update --init
scons
```

The first build also compiles godot-cpp and takes a few minutes. It outputs the editor extension library and the `pet` tool to `tests/engine/project/bin/`. Before rebuilding, close any Godot editor that has loaded the library: Godot cannot reload an extension, and Windows locks libraries in use against overwriting.

`scons -h` lists all build options. In particular, `target=template_debug` and `target=template_release` build the libraries for exported games, and `api_version=4.5` (up to `4.7`) builds for an older Godot version into `build/godot-<version>/bin/`.

Run the compiler tests and the default engine tests. The default engine test groups include export tests, which require both export libraries built first.

```sh
scons compiler_tests
tests/compiler/bin/compiler_tests
scons target=template_debug
scons target=template_release
python tests/engine/run.py <path to a Godot 4.8 editor> [group...]
```

The compiler tests need no Godot binary. The engine tests run a test project headless with the editor you pass; the top of `tests/engine/run.py` lists all groups and supported versions.

Before your first commit, enable the local commit hooks:

```sh
pip install pre-commit
git config core.hooksPath tools/hooks
```

These local hooks check commit messages and changed documentation lines, format code, and catch common C++ mistakes. On push, if the latest CI run on the target branch failed, the hook prints a link to that run while letting the push proceed (requiring an authenticated `gh` CLI). These checks run locally only.

## Next Steps

- Read the [language specification](language-spec.md) for the full syntax, type rules, and differences from GDScript.
- Report bugs in [Issues](https://github.com/YYF233333/Petrichor/issues) and share ideas about language rules in [Discussions](https://github.com/YYF233333/Petrichor/discussions); both receive a reply within 48 hours.
