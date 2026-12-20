# 给 GDScript 用户

English: [v0.5.0](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/for-gdscript-users.md)

Petrichor 沿用 GDScript 的语法，改变的是编译器检查什么。本页说明它为什么是一门独立的语言，你的代码搬过来会遇到什么，哪些地方行为不同，以及怎么迁移、怎么转回去。

## 为什么另起一门语言

Godot 项目变大之后，重构越来越依赖运行游戏才能暴露报错。GDScript 采用渐进类型，即便写满类型注解，场景里的节点路径、信号连接和导出属性依然是动态的。对象引用也默认可为空，运行时出错后调用方往往还会拿到一个兜底值继续执行。

Petrichor 把静态检查延伸进场景，并把对象是否可能为空、函数是否可能失败写进类型。这些规则没法作为补丁加进 GDScript。GDScript 要兼容现有的动态脚本，而默认非空、条件必须是 `bool`、`match` 必须穷尽、失败必须处理，这几条一旦成为默认规则，就会破坏现有项目。检查整个项目的场景、导出时只带字节码，也需要另一套分析器和虚拟机。

## 哪些不变

语法还是 GDScript 的：缩进、`func`、`var`、`extends`、`signal`、`@export`、`$Node` 等都照旧，新增的写法也沿用同样的风格。Petrichor 以 GDExtension 装进官方编辑器，项目里的 GDScript 插件和 C# 代码照常混用。

你已经熟悉的写法都受同一条规则约束：按 GDScript 习惯写出的代码，要么行为与 GDScript 一致，要么报编译错误并给出修改建议。少数例外列在[下文](#哪些地方行为不同)。

## 编译器要求什么

下面这段 GDScript 能通过它的静态检查。如果场景里的 `Camera` 改了名，场景一运行就出错；如果 `target` 为空，调用 `aim()` 时出错：

```gdscript
@onready var camera: Camera3D = $Head/Camera
var target: Node3D

func aim():
    camera.look_at(target.global_position)
```

在 Petrichor 里，路径会对照脚本所挂的场景检查，所以改名之后是编译错误：

```text
main.pet:2:33: error: res://main.tscn: the root has no node at "Head/Camera".
```

可能缺失的引用写成 `Node3D?`，每次使用之前编译器都要求先判空：

```gdscript
@onready var camera = $Head/Camera     # 从挂载场景推导为 Camera3D
var target: Node3D?                    # 显式可空；普通 Node3D 默认非空

func aim():
    var t := target                    # 成员字段不自动收窄，先绑定到局部变量
    if t != None:                      # 同时检查对象未被释放
        camera.look_at(t.global_position)
```

把现有代码搬过来时，最常遇到下面几条要求：

- **处处有类型。** 变量的类型从初始值推导，如 `var speed = 5.0`；没有初始值就要写出类型，参数的类型也要写出。迁移工具会写上它能从代码和场景推断出的类型。
- **对象默认非空。** 普通的 `Node3D` 不会是空值。可能缺失的值写成 `Node3D?`，使用前必须判空。`.unwrap()` 表示断定它有值，没有时就在这里报错；`@late` 标记创建之后才赋值的成员。
- **条件必须是 `bool`。** `if node:` 要写成 `if node != None:`。
- **`match` 必须穷尽。** 漏写分支是编译错误。
- **失败必须处理。** 可能失败的函数返回 `Option` 或 `Result[T, E]`，调用方要么处理失败，要么用后缀 `?` 把它传出去。
- **给外部用的成员要写 `pub`。** 不带 `pub` 的成员只在本文件和子类里可见，按名字的反射也看不到它。

完整规则见[语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md)。

## 哪些地方行为不同

GDScript 在运行时出错，或者悄悄给出错误结果（比如默认值，或者永远挂起）的地方，Petrichor 报程序错误，或者按代码的本意执行。除此之外，下面这些写法在两门语言里都能编译，行为却不同：

- 没有目标类型的数组和字典字面量，类型取自它的元素。
- 不带 `pub` 的成员，按名字的反射看不到。
- 对象类型非空，所以引擎或其他语言传进来的空值也是程序错误。
- 赋值目标里的调用在右侧求值之后才执行。
- 调用的接收者先于参数求值。
- 变量在它出现的地方读取。之后的调用或 `await` 改了它，已经读到的值不变。
- 只出现在类型位置的 `preload` 常量，不会加载它指向的脚本。
- 读写引擎类的属性时直接调用它的 getter 和 setter，不经过对象脚本的 `_get` 和 `_set`。

这份清单出自语言规范的[与 GDScript 的关系](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md#12-与-gdscript-的关系)，以规范为准。0.9 之前这些都可以讨论。

## 迁移

`pet migrate` 把项目的 GDScript 转成 Petrichor。它把每个 `.gd` 文件改名为 `.pet`，写上能推断出的类型，并更新指向这些脚本的路径。需要你判断的地方它不猜，而是留下编译错误，编辑器里有快速修复可以逐个处理。

先做一次预演。预演不写任何文件，只打印工具会改什么：

```sh
addons/petrichor/pet migrate --dry-run
```

可以迁移整个项目，也可以只迁移一部分文件和文件夹。0.5 起，带 `@tool` 的脚本和它的继承树也按普通脚本的规则迁移。`res://addons/` 下的插件默认留在 GDScript。想迁移某个插件，把它目录里的路径传给命令。四个步骤和报告的读法见上手指南的[从 GDScript 迁移](getting-started.zh.md#从-gdscript-迁移)。

## 转回去

`pet migrate --reverse` 把 `.pet` 文件转回 `.gd`。它去掉 GDScript 没有的写法，比如 `pub`、`async`、`@late`、`.unwrap()` 和对象类型后面的 `?`，类型只写到 GDScript 能表达的程度。

用到 GDScript 没有的特性（如 `struct`、带载荷的 enum、接口或 `Result`）的文件不会转回，工具会列出每一处。所以只要代码不超出 GDScript 的特性，随时可以转回 GDScript。细节见[转回 GDScript](getting-started.zh.md#转回-gdscript)。
