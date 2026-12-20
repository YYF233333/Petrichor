# Petrichor 语言导览

English: [v0.5.0](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/tour.md)

这份导览写给会 GDScript 的人。它逐项介绍 Petrichor 新增的东西，每项配一个完整的脚本。文中每个脚本都用 `pet check` 编译过，每条报错都是它实际打印的内容。完整规则见[语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md)。

## 处处有类型，很少要写

每个变量都有静态类型。大多数时候不用写：变量的类型取自它的初始值。没有值可取的地方才要写出类型，比如参数和空容器。

```gdscript
extends Node

var speed = 5.0                   # float，取自初始值
var hp = 10                       # int
var names: Array[String] = []     # 空容器要写出类型

func damage(amount: int) -> bool:
    hp -= amount
    return hp <= 0
```

条件必须是 `bool`。GDScript 允许任何值当条件，再按类型决定什么算真；Petrichor 要你把想做的比较写出来。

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

## 不会为空的对象

`Node3D` 这样的普通对象类型不会是空值。可能缺失的值类型是 `Node3D?`，使用之前编译器要求先判空。判空只收窄局部变量，所以成员要先读进局部变量。

```gdscript
extends Node3D

var target: Node3D?

func aim():
    var t := target               # 成员不收窄，先读进局部变量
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

`t != None` 同时检查对象有没有被释放：已释放的对象经 `T?` 读出来是 `None`。`.unwrap()` 表示断定这里有值，没有时程序就停在这一行。

## 节点的类型来自场景

`$Path` 的类型取自脚本所挂的场景，所以下面的 `camera` 不用标注就是 `Camera3D`。哪个场景都没有的路径是编译错误。只有部分场景才有的节点用 `get_node_or_null` 读，得到的是 `T?`。

<!-- On the scene of tests/acceptance/tour. -->
```gdscript
extends Node3D

@export var bullet_scene: PackedScene[Node3D]

@onready var camera = $Head/Camera                     # Camera3D，来自场景
@onready var trail = get_node_or_null("Head/Trail")    # GPUParticles3D?

func fire():
    var bullet = bullet_scene.instantiate()            # Node3D
    add_child(bullet)
    bullet.global_position = camera.global_position
    var t = trail
    if t != None:
        t.restart()
```

导出的场景写成 `PackedScene[T]`，`instantiate()` 得到 `T`。场景里为导出属性存的值也会检查：这个脚本只有在场景给 `bullet_scene` 赋了值时才能通过编译。

在 `$Path` 取到的节点上再调用 `get_node("…")`，两段路径接起来定型：`$Head.get_node("Camera")` 和 `$Head/Camera` 一样是 `Camera3D`。变量的类型是挂在场景上的脚本类时，`get_node("…")` 按这个类所在的场景定型。例如参数 `enemy: Enemy` 上的 `enemy.get_node("Sprite")`，类型是 Enemy 的场景里这个节点的类。这些场景给出的类不一致，或都没有这个节点时，类型仍是 `Node`。

`X` 是 autoload 时，`$"/root/X"` 和 `get_node("/root/X")` 的类型是这个 autoload 的类。编辑器会提示改写成全局名 `X`：autoload 被改名或替换后，路径会找到别的节点，`X` 仍是原来那个。

## struct

`struct` 是值，和 `Vector3` 一样：赋值和传参都会复制。构造时用具名参数，比较时逐个字段比。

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
    print(last_hit.total())               # 3：last_hit 没有变
    print(copy == Hit(damage = 10))       # true
```

## 带载荷的 enum 和 match

`enum` 的成员可以带具名字段。`match` 把字段取出来，而且必须覆盖每个成员。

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

漏掉一个成员，编译器会指出是哪个：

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

## 失败写进类型

可能失败的函数把这一点写在返回类型里。`T?` 是一个值或者 `None`，用于不需要解释原因的失败。`Result[T, E]` 是 `Ok(值)` 或 `Err(错误)`，不能丢掉不管。

引擎里失败时返回空值的函数（如 `FileAccess.open`）都有一个带 `try_` 前缀、返回 `Result` 的版本。后缀 `?` 把失败传给调用方，`match` 处理它。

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
    return ages.get(name).unwrap_or(0)    # get 得到 int?，键不存在时是 None
```

调用返回 `Result` 的函数而不理会返回值，是编译错误：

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

## 接口

`interface` 列出一个类必须有的成员。类写明自己实现了哪些接口，函数就可以要求接口，而不是某个基类。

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

## 随归属对象结束的任务

含有 `await` 的函数要写成 `async func`。调用它会启动它并得到一个 `Task`，可以等待、保存或取消。任务有归属对象，归属对象被释放时任务被取消；下面的例子里，归属对象是被调用 `cast` 的那个节点。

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
        prev.cancel()             # 取消旧的施法和它等待的任务
    current_cast = cast(enemy)    # 当前节点被释放时也会取消

func cast_and_forget(enemy: Node3D):
    cast(enemy).detach()
```

任务不会被无意中丢掉：调用 `cast(enemy)` 而不理会返回的 `Task` 是编译错误，写 `.detach()` 表示你就是不想等。

## pub

不带 `pub` 的成员只在本文件和子类里可见。给别的文件用的成员要写 `pub`。

```gdscript
class_name Health extends Node

var regen = 1.0                   # 只有本文件和子类能用
pub var hp = 10

pub func take(amount: int):
    hp -= amount
```

引擎按名字调用的方法（如 `_ready`）和导出的变量不用写也是 `pub`。覆盖 `pub` 方法的方法也是。

## 接下来读什么

- [给 GDScript 用户](for-gdscript-users.zh.md)列出 Petrichor 与 GDScript 行为不同的地方，以及怎么迁移项目、怎么转回去。
- [上手指南](getting-started.zh.md)讲安装、编辑器和 `pet` 命令行。
- [语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md)有每一条规则。
