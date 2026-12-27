# GREY-0003 · 导览里哪段脚本会挂到验收场景上？

## 处置

复查 0.5 的导览验收时，在报错的那份导览中找到使用 `$Head/Camera` 的示例。把场景标记放在该示例的 `gdscript` 起始围栏正上一行，中间不留空行。用 `--tour` 复验，确认场景挂载的脚本包含这段示例。

````markdown
<!-- On the scene of tests/acceptance/tour. -->
```gdscript
extends Node3D
````

## 边界

- 找不到目标示例时，先对照同版[中文导览](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/docs/tour.zh.md)确认是否漏了一段脚本。把标记移到另一段 `Node3D` 脚本前也能让提示消失，却会挂错脚本。
- 标记已紧贴示例时，检查起始围栏的语言名。写成 `pet` 的代码块不会被提取，调整空行无效。
- 已提取出脚本，`$Head/Camera` 仍报没有场景使用它时，对照[场景根节点](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/acceptance/tour/main.tscn)引用的路径和[提取器](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/acceptance/run.py#L168)写入的文件名。

## 材料索引

- [验收场景](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/acceptance/tour/main.tscn)　脚本路径和节点层级。
- [导览验收对照](acceptance.md)　标记位置、代码块语言、示例是否存在、退出码和编号输出。

## 本号入口

[0f84ecdd](https://github.com/YYF233333/Petrichor/commit/0f84ecdd3c6e65c8e3838f13d2aa2aa9f49c8d99) 移除了 0.5 的示例提取器和验收场景。0.6 没有这处入口。

旧[导览验收](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/acceptance/run.py#L168)未能从一份导览中提取出 `scene.pet` 时，在失败标题下方输出本号。
