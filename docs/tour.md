# A Tour of Petrichor

中文：[tour.zh.md](tour.zh.md)

This tour is for people who write GDScript. It walks through what Petrichor adds, one feature at a time, with a complete script for each. Every script here was compiled with `pet check`, and every error message is what it printed. The [specification](language-spec.md) has the full rules.

## Types everywhere, written rarely

Every variable has a static type. Most of the time you do not write it: a variable takes its type from its initial value. You write the type where there is no value to take it from, as for a parameter or an empty container.

```gdscript
extends Node

var speed = 5.0                   # float, from the value
var hp = 10                       # int
var names: Array[String] = []     # an empty container needs its type written

func damage(amount: int) -> bool:
    hp -= amount
    return hp <= 0
```

Conditions are `bool`. GDScript lets any value stand in a condition and decides by its type what counts as true; Petrichor asks you to write the comparison you mean.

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

## Objects that cannot be null

A plain object type such as `Node3D` is never null. A value that may be missing has the type `Node3D?`, and the compiler asks for a check before you use it. A check narrows a local variable, so a member is first read into one.

```gdscript
extends Node3D

var target: Node3D?

func aim():
    var t := target               # members do not narrow; read into a local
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

The check `t != None` also tells whether the object has been freed: a freed object reads as `None` through a `T?`. `.unwrap()` says that the value is there, and stops the program at that line when it is not.

## Nodes typed by the scene

`$Path` takes its type from the scene the script is attached to, so `camera` below is a `Camera3D` without an annotation. A path that no scene has is a compile error. A node that only some scenes have is read with `get_node_or_null`, which gives a `T?`.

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

An exported scene is written `PackedScene[T]`, and `instantiate()` gives a `T`. The values a scene stores for exports are checked too: this script compiles only when its scene assigns `bullet_scene`.

## struct

A `struct` is a value, like `Vector3`: assigning it or passing it makes a copy. It is constructed with named arguments, and compares field by field.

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

A variant of an `enum` can carry named fields. `match` takes them apart, and it has to cover every variant.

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

Leave a variant out, and the compiler names it:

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
main.pet:6:11: error: This match over Command does not handle ATTACK(..); handle them or add a `_` branch.
```

## Failures in the type

A function that can fail says so in its return type. `T?` is a value or `None`, for a failure that needs no explanation. `Result[T, E]` is `Ok(value)` or `Err(error)`, and cannot be thrown away.

Engine functions that return an empty value on failure, such as `FileAccess.open`, have a `try_` form that returns a `Result`. A postfix `?` passes a failure on to the caller, and `match` handles it.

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
    return ages.get(name).unwrap_or(0)    # get gives int?, None for a missing key
```

Calling a function that returns a `Result` and ignoring what it returns is a compile error:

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

An `interface` lists the members a class must have. A class says which interfaces it implements, and a function can then ask for the interface instead of a base class.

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

## Tasks that end with their owner

A function that contains `await` is written `async func`. Calling it starts it and gives a `Task`, which you can await, keep, or cancel. A task has an owner and is cancelled when the owner is freed; below, the owner is the node whose `cast` was called.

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

A task cannot be dropped by accident: calling `cast(enemy)` and ignoring the `Task` is a compile error, and `.detach()` says that you mean it.

## pub

A member without `pub` is visible in its own file and in subclasses. Write `pub` on what other files use.

```gdscript
class_name Health extends Node

var regen = 1.0                   # this file and subclasses only
pub var hp = 10

pub func take(amount: int):
    hp -= amount
```

Methods that the engine calls by name, such as `_ready`, and exported variables are `pub` without your writing it.

## Where to go next

- [For GDScript Users](for-gdscript-users.md) lists where Petrichor behaves differently from GDScript, and how to migrate a project and go back.
- [Getting Started](getting-started.md) covers installing, the editor and the `pet` command-line tool.
- The [specification](language-spec.md) has every rule.
