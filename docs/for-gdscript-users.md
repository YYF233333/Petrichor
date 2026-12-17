<!-- Generated from docs/for-gdscript-users.zh.md, git blob 4da7f79b4f690e127c921d2928ecfc3226ae3128 -->

# For GDScript Users

中文：[for-gdscript-users.zh.md](for-gdscript-users.zh.md)

Petrichor keeps GDScript's syntax and changes what the compiler checks. This page explains why it is a separate language, what to expect when migrating existing code, where behavior differs, and how to migrate and convert back.

## Why a separate language

As a Godot project grows, refactoring relies more and more on running the game to catch errors. GDScript is gradually typed, so node paths, signal connections, and exported properties stay dynamic in scenes even when every script carries type annotations. Object references are also nullable by default, and after a runtime error the caller often receives a fallback value and keeps running.

Petrichor extends static checking into scenes, and encodes nullability and expected failures in the type system. These rules cannot be added to GDScript as patches. GDScript has to stay compatible with existing dynamic scripts. Making non-null objects, `bool`-only conditions, exhaustive `match`, and mandatory error handling the default would break existing projects. Whole-project scene checking and bytecode-only export also require a different analyzer and virtual machine.

## What stays the same

The syntax is still GDScript's: indentation, `func`, `var`, `extends`, `signal`, `@export`, `$Node`, and the rest work as before, and new constructs follow the same style. Petrichor installs into the official editor as a GDExtension, and existing GDScript plugins and C# code in a project keep working alongside it.

One rule covers all the forms you already know: code written as in GDScript either behaves the same or produces a compile error with a suggested fix. The few exceptions are listed [below](#where-behavior-differs).

## What the compiler asks for

This GDScript passes its static checks. If `Camera` is renamed in the scene, it fails as soon as the scene runs; if `target` is null, it fails when `aim()` is called:

```gdscript
@onready var camera: Camera3D = $Head/Camera
var target: Node3D

func aim():
    camera.look_at(target.global_position)
```

In Petrichor, the path is checked against the scene the script is attached to, so renaming the node produces a compile error:

```text
main.pet:2:33: error: res://main.tscn: the root has no node at "Head/Camera".
```

A reference that may be missing is written `Node3D?`, and the compiler requires a null check before each use:

```gdscript
@onready var camera = $Head/Camera     # inferred as Camera3D from the attached scene
var target: Node3D?                    # explicitly nullable; a plain Node3D is non-null

func aim():
    var t := target                    # members do not narrow; bind to a local first
    if t != None:                      # also checks that the object was not freed
        camera.look_at(t.global_position)
```

When migrating existing code, these are the requirements you will run into most often:

- **Everything has a type.** A variable infers its type from its initial value, as in `var speed = 5.0`. Without an initial value, the type must be written explicitly, and the same applies to parameters. The migration tool fills in the types it can infer from your code and scenes.
- **Objects are non-null by default.** A plain `Node3D` is never null. A value that may be missing is written `Node3D?` and must be checked before use. `.unwrap()` asserts that the value is present and reports an error at that point if it is not; `@late` marks a member assigned after creation.
- **Conditions must be `bool`.** `if node:` must be written `if node != None:`.
- **`match` must be exhaustive.** Omitting a branch is a compile error.
- **Failures must be handled.** A function that can fail returns `Option` or `Result[T, E]`, and the caller must either handle the failure or propagate it with a postfix `?`.
- **Members for external use need `pub`.** A member without `pub` is visible only in its own file and in subclasses, and reflection by name does not see it either.

See the [language specification](language-spec.md) for the full rules.

## Where behavior differs

Where GDScript fails at run time, or silently produces a wrong result such as a fallback value or hanging forever, Petrichor reports a program error or follows the code's intent. Apart from that, the following forms compile in both languages but behave differently:

- An array or dictionary literal without a target type infers its type from its elements.
- Reflection by name does not see members without `pub`.
- Object types are non-null, so receiving null from the engine or another language is also a program error.
- Calls on the left side of an assignment run after the right-hand side is evaluated.
- The receiver of a call is evaluated before its arguments.
- A variable is read where it appears. If a later call or `await` modifies it, the value already read does not change.
- A `preload` constant that appears only in type positions does not load the script it points to.
- Reading and writing a property of an engine class calls its getter and setter directly, bypassing the object script's `_get` and `_set`.

This list is summarized from [Relation to GDScript](language-spec.md#12-relation-to-gdscript) in the language specification, which prevails. All of these remain open for discussion until 0.9.

## Migrating

`pet migrate` converts a project's GDScript to Petrichor. It renames each `.gd` file to `.pet`, adds the types it can infer, and updates paths referencing those scripts. Where a change needs your judgment, it does not guess. It leaves a compile error instead, and the editor provides quick fixes to resolve each one.

Start with a dry run. A dry run writes no files and only prints what the tool would change:

```sh
addons/petrichor/pet migrate --dry-run
```

You can migrate the whole project or only selected files and folders. Starting in 0.5, `@tool` scripts and their inheritance trees migrate by the same rules as other scripts. Plugins under `res://addons/` stay in GDScript by default. To migrate a plugin, pass a path inside its folder. [Migrating from GDScript](getting-started.md#migrating-from-gdscript) in Getting Started walks through the four steps and explains how to read the report.

## Going back

`pet migrate --reverse` converts `.pet` files back to `.gd`. It strips forms GDScript does not have, such as `pub`, `async`, `@late`, `.unwrap()`, and the `?` after object types, and keeps each type to the precision GDScript can express.

Files that use a feature GDScript lacks, such as `struct`, enums with payloads, interfaces, or `Result`, are left in Petrichor, and the tool lists each place. As long as your code stays within GDScript's feature set, it can return to GDScript at any time. See [Converting back to GDScript](getting-started.md#converting-back-to-gdscript) for details.
