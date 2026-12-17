<!-- Generated from docs/tour.zh.md, git blob 0c5235df4198ae8c9faea8e218f21d9188bcdba9 -->

# A Tour of Petrichor

中文：[tour.zh.md](tour.zh.md)

This tour is for developers who know GDScript. It walks through what Petrichor adds, one feature at a time, with a complete script for each. Every script here was compiled with `pet check`, and every error shown is its actual output. See the [language specification](language-spec.md) for the full rules.

## Types everywhere, written rarely

Every variable has a static type. Most of the time you omit it, because a variable infers its type from its initial value. You write the type only when there is no value to infer from, such as for parameters and empty containers.

```gdscript
extends Node

var speed = 5.0                   # float, from the initial value
var hp = 10                       # int
var names: Array[String] = []     # an empty container needs its type written

func damage(amount: int) -> bool:
    hp -= amount
    return hp <= 0
```

Conditions must be `bool`. GDScript lets any value act as a condition and decides by its type what counts as true; Petrichor requires an explicit comparison.

```gdscript
extends Node

var hp = 10

func is_alive() -> bool:
    if hp:
        return true
    return false
```

```text
main.pet:6:8: error: A condition must be bool, found int. Test it explicitly, for example x != 0.
```

## Objects that are never null

A plain object type such as `Node3D` is never null. A value that may be missing has the type `Node3D?`, and the compiler requires a check before use. Null checks narrow only local variables, so read a member into a local first.

```gdscript
extends Node3D

var target: Node3D?

func aim():
    var t := target               # members do not narrow; read into a local first
    if t != None:
        look_at(t.global_position)

func distance() -> float:
    var t := target
    if t == None:
        return 0.0
    return global_position.distance_to(t.global_position)

func must_aim():
    look_at(target.unwrap().global_position)
```

`t != None` also checks whether the object has been freed: a freed object reads as `None` through a `T?`. `.unwrap()` asserts that a value is present and aborts at that line if it is missing.

## Nodes typed by the scene

`$Path` takes its type from the scene the script is attached to, so `camera` below is a `Camera3D` without an annotation. A path missing from the scene is a compile error. For a node present only in some scenes, use `get_node_or_null`, which returns `T?`.

<!-- On the scene of tests/acceptance/tour. -->
```gdscript
extends Node3D

@export var bullet_scene: PackedScene[Node3D]

@onready var camera = $Head/Camera                     # Camera3D, from the scene
@onready var trail = get_node_or_null("Head/Trail")    # GPUParticles3D?

func fire():
    var bullet = bullet_scene.instantiate()            # Node3D
    add_child(bullet)
    bullet.global_position = camera.global_position
    var t = trail
    if t != None:
        t.restart()
```

An exported scene is written `PackedScene[T]`, and `instantiate()` returns `T`. Exported property values stored in scenes are checked too: this script compiles only if its scene assigns `bullet_scene`.

Calling `get_node("…")` on a node returned by `$Path` combines both paths for typing: `$Head.get_node("Camera")` is a `Camera3D`, just like `$Head/Camera`. When a variable has a script class attached in scenes, calling `get_node("…")` on it uses those scenes for its type. For example, `enemy.get_node("Sprite")` on a parameter `enemy: Enemy` takes the node's class from `Enemy`'s scenes. If those scenes disagree on the class, or none contains the node, the type falls back to `Node`.

When `X` is an autoload, `$"/root/X"` and `get_node("/root/X")` take the class of that autoload. The editor suggests using the global name `X` instead: if the autoload is renamed or replaced, a path can match another node, whereas `X` stays bound to the original one.

## struct

A `struct` is a value type, like `Vector3`: assigning or passing it makes a copy. It is constructed with named arguments and compared field by field.

```gdscript
extends Node

struct Hit:
    var damage: int
    var crit: bool = false

    func total() -> int:
        return damage * 2 if crit else damage

var last_hit = Hit(damage = 3)

func _ready():
    var copy = last_hit
    copy.damage = 10
    print(last_hit.total())               # 3: last_hit did not change
    print(copy == Hit(damage = 10))       # true
```

## enum with payloads, and match

A variant of an `enum` can carry named fields. `match` extracts those fields and must cover every variant.

```gdscript
extends Node3D

enum Command { IDLE, MOVE(target: Vector3), ATTACK(target: Node3D, power: int) }

func describe(command: Command) -> String:
    match command:
        Command.IDLE:
            return "idle"
        Command.MOVE(var target):
            return "move to " + str(target)
        Command.ATTACK(power = 0, ..):
            return "taunt"
        Command.ATTACK(..):
            return "attack"
```

Leave out a variant, and the compiler names it:

```gdscript
extends Node3D

enum Command { IDLE, MOVE(target: Vector3), ATTACK(target: Node3D, power: int) }

func run(command: Command):
    match command:
        Command.IDLE:
            print("idle")
        Command.MOVE(var target):
            print("move to ", target)
```

```text
main.pet:6:11: error: This match over res://main.pet.Command does not handle ATTACK(..); handle them or add a `_` branch.
```

## Failures in the type

A function that can fail declares so in its return type. `T?` holds a value or `None` when no error detail is needed. `Result[T, E]` holds `Ok(value)` or `Err(error)` and cannot be discarded unhandled.

Every engine function that returns an empty value on failure, such as `FileAccess.open`, has a `try_` counterpart returning `Result`. A postfix `?` propagates a failure to the caller, and `match` handles it directly.

```gdscript
extends Node

func read_save() -> Result[String, Error]:
    var file = FileAccess.try_open("user://save.txt", FileAccess.READ)?
    return Ok(file.get_as_text())

func _ready():
    match read_save():
        Ok(var text):
            print(text)
        Err(var error):
            print("no save: ", error)

var ages: Dictionary[String, int] = {"ann": 3}

func age_of(name: String) -> int:
    return ages.get(name).unwrap_or(0)    # get gives int?, which is None for a missing key
```

Ignoring a returned `Result` is a compile error:

```gdscript
extends Node

func save_game() -> Result[int, String]:
    return Err("disk full")

func _exit_tree():
    save_game()
```

```text
main.pet:7:5: error: A Result cannot be discarded: handle its error, or ignore it with .ok().
```

## Interfaces

An `interface` lists the members a class must provide. A class declares which interfaces it implements, and a function can then accept an interface instead of a concrete base class.

```gdscript
extends Node

pub interface Damageable:
    var hp: int
    func take_damage(amount: int)

class Crate implements Damageable:
    pub var hp: int = 5

    pub func take_damage(amount: int):
        hp -= amount

func hit(target: Damageable):
    target.take_damage(1)
```

## Tasks that end with their owning object

A function containing `await` is written `async func`. Calling it starts the coroutine and returns a `Task` that you can await, store, or cancel. Each task has an owning object and is cancelled automatically when that object is freed; in the example below, the owning object is the node on which `cast` was called.

```gdscript
extends Node3D

var current_cast: Task[void]?

async func cast(enemy: Node3D):
    var first := await Task.any([Task.delay(1.5), Task.of(enemy.tree_exiting)])
    if first == 0:
        print("Hit ", enemy.name)

func restart_cast(enemy: Node3D):
    var prev := current_cast
    if prev != None:
        prev.cancel()             # cancels the old cast and the tasks it awaits
    current_cast = cast(enemy)    # also cancelled when this node is freed

func cast_and_forget(enemy: Node3D):
    cast(enemy).detach()
```

A task cannot be dropped by accident: calling `cast(enemy)` and ignoring the returned `Task` is a compile error, and calling `.detach()` makes it explicit that you do not intend to wait.

## pub

A member without `pub` is visible only in its own file and in subclasses. Write `pub` on members that other files use.

```gdscript
class_name Health extends Node

var regen = 1.0                   # only this file and subclasses can use it
pub var hp = 10

pub func take(amount: int):
    hp -= amount
```

Engine callbacks such as `_ready` and exported variables are implicitly `pub`. So is any method that overrides a `pub` method.

## Where to go next

- [For GDScript Users](for-gdscript-users.md) lists where Petrichor behaves differently from GDScript, and explains how to migrate a project and convert it back.
- [Getting Started](getting-started.md) covers installation, the editor, and the `pet` CLI.
- See the [language specification](language-spec.md) for every rule.
