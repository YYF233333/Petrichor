# 开发方式

English: [v0.5.0](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/how-it-is-built.md)

Petrichor 的大部分代码由 AI 编码代理写成，没有人逐行读过。本页说明谁做什么，正确性靠什么建立，出了缺陷谁负责，以及哪些地方还没有验证。

## 谁做什么

维护者设计这门语言，[语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md)里的每条规则都由维护者决定。路线图也由维护者决定，还有一切改了就无法兼容地改回去的事：合法代码运行时的含义、存储格式和对用户的承诺。

实现、测试、文档和[语料调查](https://github.com/YYF233333/petrichor-corpus)主要由 AI 编码代理完成。它们按 [AGENTS.md](../AGENTS.md) 里的规则工作，改动由别的代理审查。生成的代码没有人逐行审阅。

## 正确性靠什么建立

下面每一项都可以在克隆的仓库里重跑，环境的搭法见[从源码构建](getting-started.zh.md#从源码构建)。

- **以规范为准。** 规范是唯一的权威来源。实现与规范不符时，改实现；规则本身要改时，先在单独的提交里改规范。
- **测试从规范和引擎推导。** 测试照着规则和 Godot 的实际行为写，不照着实现反推。`tests/compiler/bin/compiler_tests` 不启动 Godot，检查编译期的规则。`python tests/engine/run.py <Godot 编辑器>` 在无界面运行的引擎里检查其余部分。
- **引擎行为注明出处。** 实现依赖的每一条引擎行为都记在[引擎事实](engine-facts.md)里，带上读到它的 Godot 提交和 `path:line`。
- **真实项目能跑。** Kenney FPS 起步工程、Ring 打砖块小游戏和 deck_builder_tutorial 换上迁移后的脚本在引擎里运行，转回 GDScript 后再运行一遍。迁移后的运行只能报告原项目也报告的错误。重跑的命令是 `python tests/engine/run.py <Godot 编辑器> fps ring deck`。
- **优化和自己比。** 按种子生成的程序在全部优化打开、每项单独关闭和全部关闭时各跑一遍，输出必须相同。重跑的命令是 `python tests/engine/run.py <Godot 编辑器> differential`。
- **改坏的源码不能让编译器崩溃。** `tests/compiler/bin/compiler_tests --fuzz=<种子>:<个数>` 把每个测试源码的 token 和行删除、重复或交换，再逐个编译。

推送到 `dev` 或 `main` 的改动涉及教程或 Markdown 以外的文件时，会触发 [Fast CI](../.github/workflows/ci.yml)。
它在 Linux 上跑编译器测试，还用 sanitizer 检查编译器。
引擎部分用 Godot 4.8 跑 `game` 和 `language` 两组测试，再用打包的插件检查教程示例。

[完整矩阵](../.github/workflows/full-matrix.yml)由每晚测试 `dev` 的[夜间任务](../.github/workflows/nightly.yml)调用，推送 `v*` 标签或手动启动也会运行。
它在 Windows、Linux 和 macOS 上跑编译器测试，覆盖多个引擎版本，还用官方编辑器和模板验收导出。
要确认某次改动通过了哪些检查，可以在[公开记录](https://github.com/YYF233333/Petrichor/actions)里按提交号查看对应任务。

## 出了缺陷谁负责

出现问题由维护者负责修复。遇到缺陷请提 [issue](https://github.com/YYF233333/Petrichor/issues)，对语言规则有想法请发到 [Discussions](https://github.com/YYF233333/Petrichor/discussions)，两边都会在 48 小时内回复。修复缺陷的提交会写明缺陷是怎么发现的，知道是哪个提交引入的也会写上。

目前仓库只接受 issue、暂不接受 PR，因为代码变动很快，外部 PR 等到审阅时多半已经过时。随着 1.0 临近，仓库会开放 PR。

## 哪些还没有验证

- 没有人逐行读过代码。
- ARM 架构的 Android 库从未运行过：CI 只有 x86 的模拟器。
- 插件包里的 iOS 库没有在真机或模拟器上跑过，所以暂不支持 iOS。
- 第三方的 46 项基准是在 0.4 之前测的，之后没有重测。
- 少数写法与 GDScript 相同、行为却不同，也不报编译错误。[语言规范](https://github.com/YYF233333/Petrichor/blob/v0.5.0/docs/language-spec.zh.md#12-与-gdscript-的关系)逐条列出了它们，0.9 之前都可以讨论。

已知的缺陷和未完成的工作见 [BACKLOG.md](../BACKLOG.md)。
