# 上手指南

English: [v0.5.0](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/getting-started.md)

本文涵盖 Petrichor 的环境要求、安装、升级、在编辑器中运行的脚本、VS Code 集成、`pet` 命令行、从 GDScript 迁移与从源码构建步骤。语言定位、核心特性与版本路线图见 [README.md](../README.md)。

## 环境要求与支持平台

运行 Petrichor 需要 4.5 及以上的官方 Godot 编辑器（标准版或 .NET 版均可）。仍在用 Godot 4.4 或更早版本的项目请先升级到 4.5。用 `precision=double` 编译的引擎需要自己编库，见[双精度构建的 Godot](#双精度构建的-godot)。

每次发布都会在 CI 中使用官方编辑器和官方导出模板做完整验证，覆盖编辑、运行以及 debug / release 导出。Godot 4.8 在三个平台上验证，4.5 到 4.7 各取最新补丁版在 Linux 上验证。

| 平台 | 库 | 测试环境 |
|---|---|---|
| Windows | x86_64 | Windows Server 2022 |
| Linux | x86_64（需要 glibc 2.35 及以上） | Ubuntu 22.04 |
| macOS | 通用二进制（x86_64 与 arm64，需要 macOS 11 及以上） | macOS 15（arm64；x86_64 经 Rosetta 运行） |

同一个插件包还能把游戏导出到 Android 和 Web：

| 导出平台 | 库 | 测试环境 |
|---|---|---|
| Android | arm64、arm32、x86_64、x86（需要 Android 7.0 及以上） | 模拟器上，Godot 4.7 和 4.8 测 x86_64 和 x86，4.5 只测 x86_64 |
| Web | wasm32，带线程与不带线程 | 无头 Chromium，Godot 4.5 到 4.8 |

导出到 Web 时，在 Web 导出预设里勾选 **Extensions Support**。Godot 的 Web 模板只在这个模式下加载扩展。没勾选时 Petrichor 会在导出时报错，但导出不会因此停止，导出的游戏也运行不了 `.pet` 脚本。Android 在各 Godot 版本上都需要 7.0（API 24）及以上。ARM 架构的 Android 库还没有实际运行过，因为 CI 没有 ARM 模拟器。插件包里也有 iOS 的库，但还没在真机或模拟器上跑过，所以暂不支持 iOS。

## 安装与运行

从 [Releases](https://github.com/YYF233333/Petrichor/releases) 页面按需下载预编译包（同一页面也提供下文的 VS Code 扩展）：

- **演示包（`petrichor-<版本>-demo.zip`）**：包含 Kenney FPS 起步工程与迁移后的脚本，面向 Godot 4.8。解压后用 Godot 打开，等资源导入完成就能直接运行。
- **插件包（`petrichor-<版本>-godot-4.<m>-addon.zip`）**：解压到项目根目录生成 `addons/petrichor/`，重启编辑器即可新建 `.pet` 脚本。

每个 Godot 小版本都有对应的插件包，请按自己的编辑器版本下载，例如 Godot 4.5.x 选 `godot-4.5`，4.7.x 选 `godot-4.7`，4.8 及以上选 `godot-4.8`。如果误装了面向更高版本的包，Godot 会在启动时拒绝加载并提示所需的版本。

### 第一次打开项目

Godot 编辑器通常在启动时加载 Petrichor。第一次打开某个项目时，它要到启动之后才加载，刚解压的演示包和新克隆的仓库都是这样。给已有的项目装上插件后第一次打开，也是这样。在 Windows 上，另一个 Godot 进程开着同一项目时启动编辑器，例如 `pet` 命令正在运行时，也会这样。

这时编辑器扫描完项目后会弹出对话框，请你重启编辑器。输出面板里也有一条警告：

```
WARNING: This Godot editor loaded Petrichor only after it started: ...
```

这次会话里，用到 Petrichor 类的脚本加载失败，用到这些脚本的 autoload 和插件也都没有加载。Godot 还会另弹提示，说它停用了这些插件，不过 Petrichor 会把它们留在项目设置的启用列表里。检查结果也可能不对。`pet` 交给这个编辑器的命令不会执行，而是以 `2` 退出并说明原因。

在对话框里点 Restart，编辑器就重新打开项目，和“项目 > 重新加载当前项目”一样，有未保存的改动时会先询问。重启后 Petrichor 在启动时加载，这些脚本、autoload 和插件都恢复正常。另一个 Godot 进程不用关。

点 Continue 也可以留在这次会话里，下次打开时一切照常。只是这期间如果在“项目 > 项目设置 > 插件”里启用或停用了插件，Godot 会按当时已加载的插件改写启用列表。这些插件因此记成停用，下次打开后要在那里重新启用。

想在新克隆上避开这一步，就先在项目根目录运行一次 `addons/petrichor/pet check`（它会先导入项目），或者 `godot --headless --import`，再打开编辑器。

在 Windows 上，如果在编辑器设置里关掉了 `filesystem/on_save/safe_save_on_backup_then_rename`，另一个 Godot 进程开着同一项目时，编辑器这次根本不会加载 Petrichor，也就没有对话框和警告。等那个进程结束，再重启编辑器。

### 旧版本 Godot

Godot 从 4.7 起才告知扩展哪些场景有未保存的改动。在 4.5 和 4.6 上，Godot 启动时会给出相应的警告，有几处编辑器行为不同：

- 在 Godot 内执行重命名时，受影响的已打开场景都会先保存，不只是有未保存改动的那些。预览在 "Saved first" 下列出它们。
- 从 VS Code 等其他编辑器发起重命名，以及在 Godot 开着时运行 `pet format` 或 `pet migrate`，都会拒绝修改正在 Godot 中打开的场景，4.6 之前也会拒绝修改 Godot 已加载的资源。先在 Godot 里关掉它，或者改在 Godot 内重命名。
- 检查按磁盘上的文件读取已打开的场景，看不到其中未保存的改动。
- 其他工具改了磁盘上某个已打开的场景时，Godot 获得焦点后会询问怎么处理。在 Godot 里重新加载或保存它之前，重命名不会先保存它，而是拒绝。
- 当前引擎版本的 GDScript 或检查器尚未支持的导出写法会在编译时直接报错，并写明所需的版本，例如 4.6 之前 `@export_multiline` 的参数。

### 双精度构建的 Godot

发布包里的库只适用于标准构建的 Godot。如果你的引擎是用 `precision=double` 编译的，Godot 会照常运行，但不加载 Petrichor，并报错：

```
ERROR: This Godot is built with precision=double, and this Petrichor library is not. Build Petrichor with precision=double for it, as the getting-started guide tells.
```

这时需要为你的引擎自己编库，工具链与[从源码构建](#从源码构建)相同：

1. 导出引擎的 API。在一个空目录里运行你的双精度编辑器：

   ```sh
   <你的 Godot 编辑器> --headless --dump-extension-api
   ```

   它会在该目录写出 `extension_api.json`。

2. 克隆与你安装的发布包同一版本的 Petrichor，按这个文件编出三个库：

   ```sh
   git clone --branch v<版本> https://github.com/YYF233333/Petrichor
   cd Petrichor
   git submodule update --init
   scons precision=double custom_api_file=<路径>/extension_api.json
   scons precision=double custom_api_file=<路径>/extension_api.json target=template_debug
   scons precision=double custom_api_file=<路径>/extension_api.json target=template_release
   ```

   Godot 4.5 到 4.7 在每条 `scons` 命令后加上 `api_version=4.<m>`。编出的库在 `build/godot-4.<m>-double/bin/`。

3. 把它们复制到项目的 `addons/petrichor/bin/`，再在 `addons/petrichor/petrichor.gdextension` 的 `[libraries]` 一节按下面的顺序加三行。Windows 上是：

   ```ini
   windows.editor.x86_64.double = "bin/petrichor.windows.editor.double.x86_64.dll"
   windows.debug.x86_64.double = "bin/petrichor.windows.template_debug.double.x86_64.dll"
   windows.release.x86_64.double = "bin/petrichor.windows.template_release.double.x86_64.dll"
   ```

   Linux 上的键是 `linux.editor.x86_64.double` 等，对应 `libpetrichor.linux.<target>.double.x86_64.so`。macOS 上的键是 `macos.editor.double`、`macos.debug.double` 和 `macos.release.double`，对应 `libpetrichor.macos.<target>.double.universal.dylib`。

重启编辑器即可。发布包里的 `pet` 不用换，照常可用。升级 Petrichor 或引擎换了提交之后，重新导出 API 再编一次。

### macOS 解除隔离

macOS 上的预编译库仅做了临时签名、未经公证，浏览器下载后会被系统打上隔离标记而拒绝加载。解压后在项目目录下执行以下命令即可解除隔离：

```sh
xattr -dr com.apple.quarantine addons/petrichor
```

## 升级插件

编译产物字节码不跨构建版本兼容，升级插件时请按以下步骤操作：

1. 先关闭 Godot 编辑器。
2. 用新版本的 `addons/petrichor/` 覆盖项目中的旧目录。
3. 重新打开项目并从编辑器运行一次，让全部脚本重新编译。

从 0.4 升级时，还要注意插件包的选择：0.5 起，Godot 4.8 及以上用新的 `godot-4.8` 包，`godot-4.7` 包只用于 4.7。在 Godot 4.8 上用过 `godot-4.7` 包的项目，要换成 `godot-4.8`。仍在用 Godot 4.4 的项目，先升级到 4.5。

## 在编辑器中运行的脚本

文件开头写上 `@tool`，脚本就在编辑器里运行，和 GDScript 的 tool 脚本一样。把下面的脚本挂到场景里的一个 `Node2D` 上，圆就画在编辑器的视口里：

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

在检查器里改 `radius`，或者点 **Random radius** 按钮，圆都会立刻重画。按钮来自 `@export_tool_button`，按下时不带实参调用成员的值。它只能写在带 `@tool` 的文件里，否则是编译错误。

节点在编辑器里运行哪些代码，只看所挂的脚本。脚本带 `@tool` 时，节点得到真实例，基类的代码也随之运行，基类不带 `@tool` 也一样。子类不继承基类的 `@tool`。不带 `@tool` 的脚本在编辑器里得到占位实例：检查器照常编辑它的 `@export` 成员，tool 代码也能读写这些成员，但调用它的方法会报程序错误。

不论类带不带 `@tool`，`new()` 和静态函数在编辑器里都照常运行，GDScript 的 tool 代码调用它们也一样。类在第一次被用到时运行静态初始化，顺序与游戏中相同。整个编辑器进程算作一次运行，切换或重开场景不会重置静态变量。编辑器里的程序错误会中止这次调用，错误和调用栈记入输出面板，编辑器照常运行。

保存脚本后，场景里已有的实例这样更新：

- 只改了函数体：实例直接换上新代码，成员的值保持不变。
- 改了成员、签名、常量或类的结构：实例先变成占位实例，编辑器列出需要重开的场景。保存之前创建的方法值和 lambda，再调用时报程序错误。这个类的静态变量从头初始化。

和 GDScript 的 tool 脚本相比，还有三点不同：

- 编辑器加载脚本时不运行静态初始化，要等第一次用到这个类。只在 `_static_init()` 里登记的 tool 代码，会因此晚一些运行。
- 编辑器检查脚本时会载入项目里的场景和资源文件。tool 代码要是在这时把其中的资源留住，比如存进静态变量，这份资源里的对象会一直是占位实例。留住它的代码放手、用到它的场景都关闭后就会恢复，重启编辑器也可以。
- 同时选中多个节点时，`@export_tool_button` 的按钮不会对每个节点各调用一次：Godot 4.6 起不可用，4.5 只调用第一个选中节点的值。

## 在 VS Code 中编辑

如果想在 VS Code 里写 `.pet` 脚本，从同一个 [Releases](https://github.com/YYF233333/Petrichor/releases) 页面下载 `petrichor-<版本>.vsix`。在 VS Code 中执行 **Extensions: Install from VSIX…** 即可安装。

先用 Godot 编辑器打开项目，再在 VS Code 中打开同一项目目录。VS Code 会自动连上该编辑器，提供诊断以及除断点外的全部语言工具。在 VS Code 中保存脚本，同样会触发运行中游戏的热重载。

使用 VS Code 时有几点需要注意：

- 静态检查要通过引擎读取场景和类，所以未打开 Godot 编辑器时只有语法高亮。当前标签页为 `.pet` 脚本时，底部状态栏会显示连接状态。
- 在 VS Code 中撤销重命名后需要手动保存被改回的文件（VS Code 重命名后会自动保存，但撤销重命名不会）。
- Godot 切到后台后默认每帧休眠 100 毫秒，补全等请求可能产生对应延迟。觉得响应偏慢时，可调低编辑器设置 **Interface → Editor → Timers → Unfocused Low Processor Mode Sleep (µsec)**，代价是后台更耗电。

## 命令行工具 pet

在项目根目录运行 `pet`，可以对整个项目做检查、构建、格式化和迁移，也可以启动 LSP 桥接：

```sh
addons/petrichor/pet check            # 检查磁盘上的文件，不写出字节码
addons/petrichor/pet build            # 检查并写出字节码
addons/petrichor/pet format --check   # 列出未格式化的脚本；不带 --check 则直接就地格式化
addons/petrichor/pet migrate          # 把 GDScript 脚本转成 Petrichor，见下文“从 GDScript 迁移”
addons/petrichor/pet lsp              # 经 stdio 桥接 Neovim、Helix 等 LSP 客户端
addons/petrichor/pet --version        # 打印版本号，报告缺陷时请附上
```

Windows 下命令路径为 `addons\petrichor\pet`。如果 Godot 编辑器正开着当前项目，`pet` 会直接复用该编辑器进程执行，不另起实例。否则 `pet` 会按上次打开该项目时记录的路径启动无界面 Godot。如果没有记录（例如在 CI 中），用 `--godot <path>` 手动指定即可：

```sh
addons/petrichor/pet build --godot <godot>
addons/petrichor/pet format --check --godot <godot>
```

每条诊断占一行（如 `player.pet:12:5: error: ...`）。退出码 `0` 表示通过，`1` 表示存在错误或未格式化脚本，`2` 表示未能正常执行。由于 `pet check` 直接读取磁盘上的当前文件，AI 编码代理改完代码后运行它，就能立刻拿到最新检查结果。

在 Windows 上，同一项目同时只有一个 `pet` 命令启动无界面 Godot。后来的命令先打印 `pet: waiting for the other pet command on the project to end.`，等前一个结束再运行。Godot 编辑器刚启动、还没准备好时，`pet` 也会等它，然后把命令交给它执行。如果占着项目的进程 60 秒内都没有接手，`pet` 会说明原因并以 `2` 退出。

无界面 Godot 的输出记在 `.godot/petrichor/pet.log` 里，内容是最近一次跑完的 `pet` 命令。

插件在 `addons/petrichor/docs/` 里附带本版本的上手指南和语言规范，`pet --help` 也指向这里，所以在项目里工作的代理读到的就是你所装版本的规则。Godot 不扫描这个文件夹，导出时也不会带上它。

在全新的克隆上（例如 CI 中），带着本插件第一次以无界面方式运行 Godot 时，工作会照常完成，但进程可能随后崩溃，而不是以 `0` 退出（Windows 上退出码为 `0xC0000005`）。用过另一个 Godot 构建（如 .NET 版编辑器或另一个补丁版本）之后的第一次运行也可能这样。这是引擎的缺陷（[godot#111048](https://github.com/godotengine/godot/issues/111048)），`pet` 已经自行处理。如果直接用 Godot 导出，先运行一次 `godot --headless --import` 并忽略它的退出码，之后的运行都会正常退出。

## 从 GDScript 迁移

`pet migrate` 把项目里的 GDScript 脚本转成 Petrichor。它把 `.gd` 改名为 `.pet`，写下能从代码和场景推断出的类型，并改好指向这些脚本的路径。拿不准的地方它不猜，而是留作编译错误，由你用编辑器的快速修复逐个处理。试用后想退出，`pet migrate --reverse` 可以把代码转回 GDScript。

```sh
addons/petrichor/pet migrate [--reverse] [--dry-run] [--allow-dirty] [<路径>...]
```

迁移分四步：

1. 把项目提交到 git，保存并关闭要迁移的脚本。
2. 预演一遍，读报告。
3. 正式迁移。
4. 处理留下的编译错误。

### 第一步：准备

迁移会给脚本改名，还会改写场景、资源和 `project.godot` 里的路径。所以先把项目提交到 git，结果不满意时可以整体还原。

迁移要改动的文件里，只要有一个带着未提交的修改，或者没有被 git 跟踪，工具就拒绝运行并列出这些文件。确实不想提交，或者项目不在 git 仓库里，可以加 `--allow-dirty` 跳过这项检查。

然后把 Godot 和其他编辑器里没保存的修改存盘，并在 Godot 的脚本编辑器里关掉要迁移的脚本。否则工具同样什么都不写，只列出是哪些文件挡住了它。Godot 本身不用关，迁移后它会重新读取项目。

### 第二步：预演

加上 `--dry-run`，工具只输出报告，不写任何文件：

```sh
addons/petrichor/pet migrate --dry-run
```

下面是 Kenney FPS 起步工程的预演报告，`...` 处有删节：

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

报告里有五种行，最后一行是各项的总数：

| 行 | 含义 |
|---|---|
| `a.gd → a.pet` | 这个文件将被迁移。行尾带 `added:` 的是你没有点名、但必须一起迁移的文件，后面写着原因 |
| `a.gd: left out: …` | 这个文件留在 GDScript，冒号后是原因 |
| `N × …` | 工具自动做的一种修改和它的次数，如写下类型、补上 `pub` |
| `hint:` | 请你过目的地方 |
| `error:` | 迁移后留下的编译错误，格式与 `pet check` 相同 |

`hint:` 值得逐条看，它有四种：

- 没能写出类型的变量或参数，后面列出它收到的每个值的类型和位置；
- 依据不完整的类型，例如只凭按名字的调用推断出来的；
- 仍按名字动态访问的成员。GDScript 原本如此，工具照原样保留，编译器检查不到它们；
- 写成 `x as T` 的转换。`x` 不是 `T` 时结果是 `None`，而 GDScript 的 debug 构建会在这里报错。

以报告中的 `amount` 为例。`damage(amount)` 从敌人那里收到 `int`，从玩家那里收到 `float`。从整数生命值里减去它时，两种类型的结果不同，工具无法替你选。于是它不写类型，留下一条说明原因的 `hint:` 和一条 `error:`，等你来定。`2 slot(s) received both int and float` 一行数的就是这种位置。

### 第三步：迁移

报告没有意外，就去掉 `--dry-run` 再运行一次。所有文件要么全部写入，要么一个都不写。

```sh
addons/petrichor/pet migrate                       # 迁移整个项目
addons/petrichor/pet migrate objects/enemy.gd ui   # 只迁移这些文件和目录
```

路径从项目根目录算起。只迁移一部分时，有些文件必须跟着一起迁移，见下文“只迁移一部分”。

0.5 起，`pet migrate` 不再因为脚本带 `@tool` 就把整棵继承树留在 GDScript。迁移后保留 `@tool`。把脚本挂到节点上时，只有脚本自己带 `@tool` 才在编辑器中运行。子类不会继承基类的 `@tool`。

脚本、文本场景（`.tscn`）、文本资源（`.tres`）和 `project.godot` 中写明的脚本路径，工具会一并改好。有三种路径它不改：

- 二进制场景和资源（`.scn`、`.res`）里的路径。它们靠 uid 仍能找到脚本，报告用一条 `warning:` 列出；
- C# 代码里的路径；
- 运行时拼出来的路径，如 `"res://levels/" + name + ".gd"`。

留下编译错误不算失败，报告里写明原因留下的文件也不算：退出码是 `0`。被拒绝或写入失败时什么都不写，退出码是 `1`。所给路径下找不到可迁移的文件时，退出码也是 `1`。预演的退出码与真正迁移时相同，所以预演以 `0` 退出，就说明迁移不会被拒绝。

### 第四步：处理编译错误

凡是需要你判断的地方，工具都留作编译错误。在 Godot 中打开项目，或运行 `pet check`，就能逐个处理。处理掉一个错误，可能会冒出下一个：写上 `amount: float` 之后，编译器也会检查 `health -= amount`，并要求在那里显式转换。

在 Godot 的脚本编辑器里，点错误行旁的灯泡、按 Alt+Enter，或在右键菜单里选 **Quick Fix...**，都能列出这一处可用的修复。一个脚本里有两处以上错误能用同一种自动修复时，**Fix all '…' in file** 会一次全部应用。VS Code 里，同样的修复出现在代码操作中。

工具围绕 null 写下了三种写法，迁移后值得看一遍：

- **`.unwrap()`**：原代码没有判空就用了这个值。值真是 null 时，程序在 `.unwrap()` 这里报错，位置可能比 GDScript 早。确实可能为 null 的地方，请改成判空。
- **`T?`**：这个值可能为 null，例如没有场景给它赋值的导出、没有初始值的成员，或被赋过 `null` 的变量。
- **`@late T`**：成员在创建之后才赋值，而每处读取都要补 `.unwrap()` 时，工具改用 `@late`，读取处就不必再写 `.unwrap()`。赋值之前读它，仍在读取处报错。

工具不调整格式，收尾后可以运行 `pet format`。

### 留在 GDScript 的文件

即使迁移整个项目，下面几种文件也留在 GDScript，报告里各有一行 `left out:`：

- `res://addons/` 下的插件，每个插件一行。想迁移某个插件，把它目录里的路径传给命令；
- 脚本模板，也就是编辑器新建脚本时用的文件。它们在项目设置 `editor/script/templates_search_path` 所指的目录里，默认是 `res://script_templates`；
- 同一目录下已有同名 `.pet` 的脚本和它的整棵继承树；
- 被以上文件通过类名直接使用的脚本和它的整棵继承树。

最后一条的原因在 GDScript 一侧。GDScript 可以创建 Petrichor 类的实例并调用实例的方法，但不能通过类名调用它的静态方法或读它的 enum 值。它也不能把 Petrichor 类的 enum、常量或内部类用作类型。所以这样使用某个类的 GDScript 文件留下时，这个类也得留下。

因此留下的文件，报告在它的 `left out:` 行下列出用到它的每一处，带文件和行号。随后一段汇总这样留下的文件：它们占 `addons/` 以外的脚本的多少，各被哪个插件拖住。测试框架 GUT 和 gdUnit4 会标出来。下面是一个用 GUT 写测试的项目：

```text
scripts/input/action_router.gd: left out: GDScript left out accesses it at class level
  test/input/test_action_router.gd:15: calls the static method is_mkb() of it
...
5 file(s) stay in GDScript as GDScript left out accesses them at class level, with their trees: 5 of the project's 48 own GDScript file(s), outside addons/ (10.4%). By what keeps them:
  addons/gut (GUT, a test framework): 5 file(s)
```

插件里有文件继承或用到 `addons/` 以外的类时，这个插件很可能是项目自己写的。报告为它写一行 `hint:`，指出是哪个文件的哪一行。把插件的路径传给命令，它就和项目一起迁移。

### 点名带走留下的文件

想让上面这样留下的文件也迁移，就把它自己的路径传给命令，如 `pet migrate scripts/input/action_router.gd`。它和它的继承树照常迁移，用到它的 GDScript 文件则留下并因此出错。只传它所在的目录不算点名。它的继承树上有插件或已有 `.pet` 的文件时，它仍然留下。

报告为每一处出错的地方写一行 `warning:`，说明它怎样出错：

- 把这个类的 enum、常量或内部类用作类型或用在常量表达式里，或经类名读 enum 的值：GDScript 编译不了这个脚本，脚本里的代码都不会运行；
- 调用没有 `pub` 的静态方法：同上；
- 调用有 `pub` 的静态方法：脚本能编译，但调用不会执行。debug 构建运行到这里时报错，release 构建跳过这次调用；
- 把用这个脚本的 autoload 用作类型：GDScript 把它当作无类型，`is` 判断对任何值都成立。

方法有没有 `pub` 按迁移后的代码算。只被 GDScript 调用的静态方法，迁移不会给它补 `pub`。

### 只迁移一部分

把文件或目录传给 `pet migrate`，就只迁移它们。必须一起迁移的文件，工具会自动加入，并在报告里用 `added:` 标出：

- 同一棵继承树上的脚本，因为两种语言的类不能互相继承；
- 通过类名直接使用这些类的 GDScript 文件，原因见上一节。

例如只迁移 `boss.gd` 时，它的基类也会迁移，报告里是 `enemy.gd → enemy.pet, added: in the inheritance tree of res://boss.gd`。其余的 GDScript 文件，工具只读不改，唯一的例外是把其中指向已改名脚本的路径改过来。

### 转回 GDScript

`pet migrate --reverse` 把 `.pet` 转回 `.gd`。它的用法与迁移相同：同样先提交到 git，同样可以预演，也可以只给一部分路径。

转回是为迁移之后新写的 Petrichor 代码准备的，比如团队试用一段时间后决定退出。如果只是想撤销刚做的迁移，用 git 还原更直接。

转回时，工具去掉 GDScript 没有的写法，如 `pub`、`async`、`@late`、`.unwrap()` 和对象类型后的 `?`。类型只写到 GDScript 能表达的程度。

有两种文件转不回去，它们连同整棵继承树保持为 `.pet`：

- 有编译错误的文件；
- 用了 GDScript 没有的特性的文件，如 `struct`、带载荷的 enum、接口和 `Result`。

报告给这样的文件一行 `left out:`，并用 `hint:` 列出每一处，例如 `hint: GDScript has no struct.`。留下文件不算失败：即使一个文件都转不回，命令也以 `0` 退出。

只转回一部分时，工具同样会加入必须一起转回的文件：所给文件的继承树，以及这些文件通过类名直接使用的 `.pet` 类的继承树。留下的 `.pet` 文件从此面对的是 GDScript 类，工具会重新检查它们，列出因此新出现的错误。例如转回的类的对象成员，此后读出来是 `T?`。这些错误不妨碍写入，留给你处理。调用转回代码的 GDScript 文件不在检查之列，有问题时由 Godot 在加载时报告。

写入之前，工具把每个转回的文件重新解析一遍，与原来的 `.pet` 比对。两者不一致说明转换器有缺陷。这时它什么都不写，以 `1` 退出，并请你把输出提交到 [Issues](https://github.com/YYF233333/Petrichor/issues)。预演做同样的比对，退出码也相同。

## 从源码构建

构建需要 Python 3、SCons 和 clang（C++17）：Linux 和 macOS 上用 `clang++`，Windows 上用 `clang-cl`。`clang-cl` 借用 MSVC 的链接器和运行库，所以 Windows 上也要装 Visual Studio 的 C++ 工具。构建时用启动 `scons` 时 PATH 上最先找到的 `clang-cl`，找不到再用 Visual Studio 的 Clang 组件带的那一个。CI 用的是 LLVM 发布的 clang 22.1.6。

构建还需要 Lean。一部分标量运算用 Lean 写在 `lean/Ops` 里，构建时由 Lean 的构建工具 Lake 编成 C，再编进库中。所需版本由 `lean/lean-toolchain` 指定，目前是 Lean 4.34.1。PATH 上要有这个版本的 `lake`，有两种办法：

- 装 [elan](https://github.com/leanprover/elan)，它会按 `lean/lean-toolchain` 自动取这个版本；
- 把这个版本发布包里的 `bin` 目录放到 PATH 上，CI 就是这样做的。

PATH 上没有 `lake` 时，构建报错并停止，错误以 `Building needs Lean:` 开头。

克隆仓库并取得子模块后构建：

```sh
git clone https://github.com/YYF233333/Petrichor.git
cd Petrichor
git submodule update --init
scons
```

首次构建会顺带编译 godot-cpp，需要几分钟。产物是编辑器扩展库和 `pet` 工具，在 `tests/engine/project/bin/` 下。再次构建前，先关掉已加载这个库的 Godot 编辑器：Godot 不能重新加载扩展，Windows 上也无法覆盖正在使用的库。

构建选项用 `scons -h` 查看。其中 `target=template_debug` 和 `target=template_release` 构建导出游戏用的库，`api_version=4.5`（到 `4.7`）为旧版 Godot 构建，产物在 `build/godot-<版本>/bin/`。

运行编译器测试和默认的引擎测试。默认分组包含导出测试，需要先构建两种导出库。

```sh
scons compiler_tests
tests/compiler/bin/compiler_tests
scons target=template_debug
scons target=template_release
python tests/engine/run.py <Godot 4.8 编辑器的路径> [分组...]
```

编译器测试不需要 Godot。引擎测试用你给的编辑器无界面运行测试项目，分组和可用的其他版本写在 `tests/engine/run.py` 开头。

第一次提交前，打开每次提交时运行的检查：

```sh
pip install pre-commit
git config core.hooksPath tools/hooks
```

本地钩子会检查提交信息和文档里改动的行，格式化代码，并检查几类 C++ 错误。
推送时，如果目标分支上一次 CI 失败，钩子会给出那次运行的链接，推送照常进行。这一步需要已登录的 `gh`。
这些检查只在本地运行。

## 下一步

- 阅读[语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md)，了解完整语法、类型规则以及与 GDScript 的差异。
- 遇到缺陷请在 [Issues](https://github.com/YYF233333/Petrichor/issues) 反馈，对语言规则有想法请发到 [Discussions](https://github.com/YYF233333/Petrichor/discussions)，两边都会在 48 小时内回复。
