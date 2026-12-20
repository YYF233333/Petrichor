# Petrichor

Petrichor 是面向 Godot 4 的静态类型脚本语言，沿用 GDScript 的语法。它以标准 GDExtension 交付，装进官方编辑器即可使用，导出也复用官方模板，无需自编译引擎。除规范明确列出的几处差异外，按 GDScript 习惯写出的代码要么行为一致，要么在编译期报错并给出修改建议。

当前版本：**0.5.0**（0.x 预览阶段，详见[状态与路线图](#状态与路线图)） · English: [v0.5.0](https://github.com/YYF233333/Petrichor/blob/v0.5.0/README.md)

![脚本中的节点路径对不上节点时，场景面板会在对应节点上标出错误](docs/images/scene-error.png)

## 为什么选择 Petrichor

Godot 项目变大之后，重构越来越依赖运行游戏才能暴露报错。GDScript 采用渐进类型，即便写满类型注解，场景里的节点路径、信号连接和导出属性依然是动态的。对象引用也默认可为空，运行时出错后调用方往往还会拿到一个兜底值继续执行。C# 虽然带来静态类型，但跨引擎桥接层暗坑不少（[调查](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/pitfalls.md)）。

Petrichor 把静态检查延伸进场景：节点路径、信号连接和导出属性都在编译时核对。对象是否可能为空、函数是否可能失败，也写在类型里，由编译器在使用处检查。

这些规则没法作为补丁加进 GDScript，所以 Petrichor 是一门独立的语言。GDScript 要兼容现有的动态脚本。默认非空、条件必须是 `bool`、`match` 必须穷尽、失败必须处理，这几条一旦成为默认规则，就会破坏现有项目。检查整个项目的场景、导出时只带字节码，也需要另一套分析器和虚拟机。

它以标准 GDExtension 交付，不需要定制引擎：装进官方编辑器就能用，导出也用官方模板。这也让语义能在 1.0 之前快速迭代。项目里现有的 GDScript 插件和 C# 代码可以照常混用。迁移工具 `pet migrate` 能把项目的 GDScript 转成 Petrichor，也能转回来。没有用到独有特性的脚本，随时可以转回 GDScript。

## 核心特性一览

### 场景路径定型与默认非空

下面这段 GDScript 能通过静态检查，但如果场景里的 `Camera` 改了名，或者 `target` 为空，运行时就会出错：

```gdscript
@onready var camera: Camera3D = $Head/Camera
var target: Node3D

func aim():
    camera.look_at(target.global_position)
```

在 Petrichor 里，`camera` 的类型直接从挂载的场景推导。在场景面板重命名节点时路径同步更新，路径断链则直接报编译错误。对象类型默认非空，可空引用写成 `Node3D?`，未经判空收窄无法直接访问：

```gdscript
@onready var camera = $Head/Camera     # 从挂载场景推导为 Camera3D
var target: Node3D?                    # 显式可空；普通 Node3D 默认非空

func aim():
    # camera.look_at(target.global_position)
    # ^ 编译错误：The value may be None (Node3D?); check it before reading "global_position".
    var t := target                    # 成员字段不自动收窄，先绑定到局部变量
    if t != None:                      # 同时检查对象未被释放（已释放对象经 T? 读出为 None）
        camera.look_at(t.global_position)
```

信号连接和导出属性同样按场景做静态检查，报错直接标在对应的场景节点上。

### 值语义 `struct`、载荷 `enum`、穷尽 `match` 与 `Result`

预期内的失败用 `Option` 和 `Result[T, E]` 表达，配合后缀 `?` 提前返回。结合值语义 `struct`、带载荷 `enum` 与穷尽 `match`，引擎边界的数据校验在编译期就能闭合：

```gdscript
struct Hit:
    var damage: int
    var crit: bool = false

enum Action { BLOCK, STRIKE(hit: Hit) }

func apply_action(raw: Variant) -> Result[int, ConversionError]:
    match Action.try_from(raw)?:       # 校验失败时经 ? 提前返回 Err
        Action.BLOCK:
            return Ok(0)
        Action.STRIKE(var hit):        # 穷尽检查：漏写任何分支都会报编译错误
            return Ok(hit.damage * 2 if hit.crit else hit.damage)
```

语言同时提供接口与嵌套带类型容器。

### 有归属的异步 `Task` 与自动取消

`async func` 返回有归属的 `Task`。所属对象被释放时协程自动取消；上层取消时，以 `await f()` 直接启动的子任务一并取消。等待方不会永久挂起：

```gdscript
var current_cast: Task[void]?

async func cast(enemy: Node3D):
    var first := await Task.any([Task.delay(1.5), Task.of(enemy.tree_exiting)])
    if first == 0:
        print("Hit ", enemy.name)

func restart_cast(enemy: Node3D):
    var prev := current_cast
    if prev != None:
        prev.cancel()                  # 取消旧施法及其归属子任务
    current_cast = cast(enemy)         # 当前节点释放时也会自动取消
```

### 工具链、性能与真实项目验证

内置编辑器支持补全、悬停类型、跳转定义、查找引用、重命名、快速修复、格式化、断点和函数体热重载。在场景面板重命名或移动节点时，脚本里的对应路径也会同步更新。除内置编辑器外，还提供 VS Code 扩展、`pet` 命令行工具和 LSP 桥接，并可与项目里的 GDScript 插件和 C# 代码直接混用。完整规则见[语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md)。

在微基准测试中，纯计算比 GDScript 快 1.2 到 3.5 倍，引擎属性读写快约 1.6 倍。调用引擎方法、发信号和创建对象主要耗时在引擎内部，两者表现相近，项目启动时间也持平（[基准数据](https://github.com/YYF233333/Petrichor/blob/6fddfd68f736fceb4ff35ece6b3af3b4870ee351/docs/architecture.md#4-性能)）。

整段程序的结果目前有快有慢。[GDNC](https://github.com/anomaleigh/gdnc) 的 46 项基准（其中 10 项取自 [Grit](https://github.com/DasDarki/grit)）先由 `pet migrate` 转换，留下的编译错误由人工处理，然后在导出的游戏里运行（2026-12-05，早于 0.4）。结果是 13 项快于 GDScript，33 项慢于 GDScript；按几何平均算，Petrichor 的耗时约为 GDScript 的 1.8 倍。带类型的数值循环，速度是 GDScript 的 2.0 到 2.5 倍。大量使用数组、字典、字符串、脚本对象和无类型值的代码更慢，最慢的一项只有 GDScript 的十分之一。0.4 已经处理了其中两个原因（packed 数组改为共享，成员访问更快），0.5 接着处理跨类的调用和类型判断。这 46 项之后还没有重测。

三个真实项目迁移后能完整运行，转回 GDScript 后也能：Kenney FPS 起步工程、Ring 打砖块小游戏和 deck_builder_tutorial。它们先由 `pet migrate` 转换，留下的编译错误再由人工处理。工具在三个游戏里留下哪些错误、各因为什么，见[迁移工具调查](https://github.com/YYF233333/petrichor-corpus/blob/main/surveys/tool-migration.md)。

## 试用

运行 Petrichor 需要 4.5 及以上的官方 Godot 编辑器（标准版或 .NET 版均可）。预编译库支持在 Windows、Linux 和 macOS 上编辑，并能导出到这三个平台以及 Android 和 Web。从 [Releases](https://github.com/YYF233333/Petrichor/releases) 页面按需下载：

- **演示包（`petrichor-<版本>-demo.zip`）**：含 Kenney FPS 起步工程与迁移脚本，面向 Godot 4.8，解压后用 Godot 打开即可运行。
- **插件包（`petrichor-<版本>-godot-4.<m>-addon.zip`）**：按编辑器版本选，例如 Godot 4.5.x 用 `godot-4.5`，4.8 及更新的版本用 `godot-4.8`。解压到项目根目录生成 `addons/petrichor/`，重启编辑器即可新建 `.pet` 脚本。

Godot 4.4 及更早版本的项目，请先升级到 4.5。

macOS 预编译库未经公证，解压后需解除系统隔离标记，详见[macOS 解除隔离](docs/getting-started.zh.md#macos-解除隔离)。

想看看迁移会把自己的项目改成什么样，先把插件包解压进项目，用 Godot 打开一次。再把项目提交到 git，然后运行：

```sh
addons/petrichor/pet migrate --dry-run
```

预演不写任何文件，只打印报告：工具会改哪些地方，哪些地方留作编译错误等你判断。报告怎么读、之后怎么做，见上手指南的[从 GDScript 迁移](docs/getting-started.zh.md#从-gdscript-迁移)。

完整的安装、升级、支持平台、VS Code 集成、`pet` 命令行与从源码构建步骤，请参阅[**上手指南**](docs/getting-started.zh.md)。

## 状态与路线图

Petrichor 处于 0.x 预览阶段（自首个公开版 0.1 起），目标是在 1.0 之前收集语言语义反馈。

- **适合**：已大量使用带类型 GDScript、能接受 0.x 期间代码随语义调整的项目。
- **移动端与 Web**：0.4 起可以导出到 Android（7.0 及以上）和 Web，CI 在模拟器和浏览器中运行它们；ARM 架构的 Android 设备还没有实际运行过。插件包里也有 iOS 的库，但还没测过，暂不支持 iOS。
- **稳定承诺**：0.9 之前语义还可能调整，不兼容的改动都列在 [CHANGELOG](CHANGELOG.md) 里。从 0.9 起，升级不会悄悄改变现有代码的含义：规则有变时，旧写法会报编译错误。
- **与 GDScript 的差异**：少数写法与 GDScript 相同、行为却不同，也不报编译错误。[语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md#12-与-gdscript-的关系)逐条列出了它们，0.9 之前都可以讨论。
- **字节码与 lint**：字节码不跨构建版本兼容，升级后需要重编全部脚本。编辑器 lint 和标准库扩展还没有加入，也不绑定哪一版，做好了就随下一版发布。
- **迁移与退路**：`pet migrate` 把需要你判断的地方都留作编译错误，并附上快速修复。0.5 起，带 `@tool` 的脚本和它的继承树也按普通脚本的规则迁移。没有用到独有特性的脚本随时可以转回 GDScript。用到 `struct`、`Result` 等特性的文件不会转回，工具列出每一处。
- **引擎版本**：支持 Godot 4.5 及之后的版本。4.7 之前 Godot 不告知哪些场景有未保存的改动，所以有几项编辑器功能的做法不同，见[旧版本 Godot](docs/getting-started.zh.md#旧版本-godot)。

路线图速览：

- **0.2.x**：核心静态语言、场景检查、内置编辑器与 VS Code/LSP 工具、`pet` 命令行及桌面三平台预编译库。
- **0.3.x**：GDScript 双向迁移工具，上千个脚本的大项目里工具链的速度，以及面向 Godot 4.4–4.6 的构建。
- **0.4**：Android 和 Web 导出，双精度引擎，packed 数组与 GDScript 一样共享，成员访问更快。
- **0.5（当前）**：Godot 4.8，在编辑器里运行的 `@tool` 脚本，以及类与类之间更快的调用和类型判断。最低支持的版本提高到 Godot 4.5。

接下来的计划：

- **0.6**：重写编译器，借此降低迁移与检查占用的内存和编译器占用的栈，同时尝试用同一份字节码生成原生代码。新编译器替换旧编译器之后，再做最小形态的原生测试框架和在两次命令之间常驻的 `pet`。常驻的 `pet` 若赶不上 0.6，就移到 0.7。另有其余导出平台。
- **0.7**：定下会改变合法代码含义的待定问题，如容器中的 NaN。
- **0.8**：规范中描述的警告，以及调试器、性能分析器和编辑器的缺口。之后项目停在 0.8，直到至少两个外部项目用迁移工具跑通并反馈结果；用户定义泛型和原生代码在停留期间到来。
- **0.9（语言冻结）**：交付 1.0 的全部技术内容。上面的稳定承诺从这一版生效。

完整路线图见[实现架构](docs/architecture.md#5-推进顺序)，未完成事项见 [BACKLOG.md](BACKLOG.md)。

## 开发方式

语言设计与规范中的每条规则都由维护者决定，实现、测试、文档和语料调查主要由 AI 编码代理按照 [AGENTS.md](AGENTS.md) 完成。生成的代码不靠人工逐行审阅，正确性由四条约束来保障：

- 语言规范是唯一权威来源，实现一旦与规范不符，改的永远是实现。
- 测试直接从规范和 Godot 引擎行为推导，不照着实现反推。
- 依赖的每一条引擎行为都对照 Godot 源码，并注明提交哈希与行号。
- 三个真实项目迁移后的脚本在引擎里实际跑通，转回 GDScript 后再跑一遍。

出现问题由维护者负责修复。目前仓库只接受 issue、暂不接受 PR，因为当前迭代很快，外部 PR 等到审阅时多半已经过时。遇到缺陷请提 issue，对语言规则有想法请发到 Discussions，两边都会在 48 小时内回复。随着 1.0 临近，仓库会开放 PR。

## 文档

### 用户文档

- [上手指南](docs/getting-started.zh.md)：安装、升级、支持平台、VS Code 集成、`pet` 命令行与从源码构建
- [语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md)：完整语言规则（另附[英文版](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.md)）

### 设计与实现

- [实现架构](docs/architecture.md)：编译器、虚拟机实现、性能基准与推进路线
- [设计说明](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/design-notes.md)：规则背后的取舍、语料计数与被否决的方案
- [引擎事实](docs/engine-facts.md)：所依赖的引擎行为及源码出处
- [语料调查](https://github.com/YYF233333/petrichor-corpus)：覆盖语料 v1（20 个 Godot 4 项目）与 v2（200 个项目），附复现脚本与规则依据索引

开发期间以中文文档为准。英文指南和规范在发版冻结时生成。

## 许可证

[MIT](LICENSE)
