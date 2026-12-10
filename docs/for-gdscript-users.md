# For GDScript Users

中文：[for-gdscript-users.zh.md](for-gdscript-users.zh.md)

Petrichor keeps GDScript's syntax and changes what the compiler checks. This page says why it is a separate language, what you will meet when your code moves over, where it behaves differently, and how to migrate and go back.

## Why a separate language

As a Godot project grows, refactoring leans more and more on runtime errors to catch breakage. GDScript is gradually typed, so node paths, signal connections, and exported properties stay dynamic in scenes even when every script carries type annotations. Object references are also nullable by default, and after a runtime error the caller often still gets a fallback value and keeps running.

Petrichor extends static checking into scenes, and writes into types whether an object can be null and whether a function can fail. These rules cannot be added to GDScript as patches. GDScript has to stay compatible with existing dynamic scripts, and non-null by default, `bool`-only conditions, exhaustive `match`, and mandatory failure handling would break existing projects if they became its defaults. Checking a whole project's scenes and exporting only bytecode also need a different analyzer and VM.

## What stays the same

The syntax is GDScript's: indentation, `func`, `var`, `extends`, `signal`, `@export`, `$Node` and the rest, and new constructs follow the same style. Petrichor installs into the official editor as a GDExtension, and GDScript plugins and C# code keep working beside it in the same project.

One rule covers everything you already know: code written as in GDScript either behaves as in GDScript or is a compile error with a suggested fix. The few exceptions are listed [below](#where-behavior-differs).

## What the compiler asks for

This GDScript passes its static checks. It fails when the scene runs if `Camera` was renamed in the scene, and when `aim()` is called while `target` is null:

```gdscript
@onready var camera: Camera3D = $Head/Camera
var target: Node3D

func aim():
    camera.look_at(target.global_position)
```

In Petrichor the path is checked against the scene the script is attached to, so the rename is a compile error:

```text
main.pet:2:33: error: res://main.tscn: the root has no node at "Head/Camera".
```

A reference that may be missing is declared `Node3D?`, and the compiler asks for a check before each use:

```gdscript
@onready var camera = $Head/Camera     # inferred as Camera3D from the scene
var target: Node3D?                    # nullable; plain Node3D is non-null

func aim():
    var t := target                    # members do not narrow; bind to a local
    if t != None:                      # also checks that t has not been freed
        camera.look_at(t.global_position)
```

Moving existing code over, you will meet these requirements most often:

- **Everything has a type.** A variable takes its type from its initial value, as in `var speed = 5.0`, and needs one written where there is none; parameters need theirs written. The migration tool writes the types it can infer from your code and scenes.
- **Objects are non-null.** A plain `Node3D` is never null. A value that may be missing is `Node3D?` and has to be checked before use. `.unwrap()` states that it is present and fails at that point when it is not, and `@late` marks a member that is assigned after creation.
- **Conditions are `bool`.** `if node:` becomes `if node != None:`.
- **`match` is exhaustive.** A missing branch is a compile error.
- **Failures are handled.** A function that can fail returns `Option` or `Result[T, E]`, and the caller handles the failure or passes it on with a postfix `?`.
- **Members seen from outside are `pub`.** A member without `pub` is visible only in its file and in subclasses, and reflection by name does not see it.

The [specification](language-spec.md) has the full rules.

## Where behavior differs

Where GDScript fails at run time, or silently gives a wrong result such as a default value or a hang, Petrichor reports a program error or does what the code meant. Beyond that, these constructs compile in both languages and behave differently:

- An array or dictionary literal without a target type takes its type from its elements.
- Members without `pub` are invisible to reflection by name.
- Object types are non-null, so a null passed in by the engine or another language is a program error.
- Calls in the target of an assignment run after the right side.
- The receiver of a call is evaluated before its arguments.
- A variable is read where it appears. A later call or `await` that changes it does not change the value already read.
- A `preload` constant that appears only in type positions does not load the script it names.
- Reading and writing a property of an engine class calls its getter and setter directly, not the `_get` and `_set` of the object's script.

The list is from the specification's [Relation to GDScript](language-spec.md#12-relation-to-gdscript), which is the authority. It stays open for feedback until 0.9.

## Migrating

`pet migrate` converts a project's GDScript to Petrichor. It renames each `.gd` file to `.pet`, writes the types it can infer, and updates the paths that point to the scripts. Where a change needs your judgment it does not guess: it leaves a compile error, with quick fixes in the editor to settle it.

Start with a dry run, which writes nothing and prints what the tool would change:

```sh
addons/petrichor/pet migrate --dry-run
```

You can migrate a whole project or only some files and folders. A few files stay in GDScript: scripts with `@tool` until 0.5, plugins under `addons/`, and scripts that those files use through their class names. [Migrating from GDScript](getting-started.md#migrating-from-gdscript) walks through the four steps and the report.

## Going back

`pet migrate --reverse` converts `.pet` files back to `.gd`. It removes what GDScript has no syntax for, such as `pub`, `async`, `@late`, `.unwrap()` and the `?` after object types, and writes each type as far as GDScript can express it.

A file that uses a feature GDScript lacks, such as `struct`, payload enums, interfaces or `Result`, is not converted, and the tool lists each place. So code that keeps to GDScript's features can return to GDScript at any time; [Converting back](getting-started.md#converting-back) has the details.
