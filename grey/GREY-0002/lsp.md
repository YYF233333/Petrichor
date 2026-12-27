# 直接取得编辑和选中后解析的对照

在 Windows 上用 Godot 4.7.2、已有的编辑器插件和 [LspClient](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/engine/run.py#L1384) 连接临时项目的语言服务器。两种客户端各用一条连接。第二次启动编辑器后交换连接顺序，结果相同。

## 输入

在 [LSP 测试项目](https://github.com/YYF233333/Petrichor/tree/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/engine/lsp)的副本根目录增加两个文件。使用 LF，保留行尾换行。`door.pet` 的第一版在 `extends Node` 和声明之间有三行空行。

`caller.pet`

```gdscript
extends Node

func f(d: Door) -> void:
	print(d.code)
```

`door.pet` 第一版

```gdscript
class_name Door
extends Node



var code := 1
```

`door.pet` 第二版

```gdscript
class_name Door
extends Node

# var code := 1
var code := 1
```

## 操作

两者都声明支持 `quickfix` 和 `workspaceEdit.documentChanges`。选中后才取编辑的客户端还在 `textDocument.codeAction.resolveSupport.properties` 中列出 `edit`。

1. 打开两个文档，版本均为 1。在 `d.code` 处请求 `textDocument/codeAction`，取得 `Make "code" pub` 的编辑后取消，不应用。
2. 通过 `didChange` 将打开的 `door.pet` 改为第二版，不保存。在调用处重新请求同一修复。
3. 一种客户端读取列表中动作的 `edit`。另一种把选中的动作发给 `codeAction/resolve`，取回复的 `edit`。将返回的范围和替换文本应用到第二版的内存副本。

## 返回

第一次两者都指向偏移 32 的声明。第二次两者均返回 `door.pet` 版本 2，替换文本均为 `pub var code`。行、列和字节偏移从 0 起算。

| 编辑来源 | 范围 | 字节偏移 | 替换后的行 |
|---|---|---:|---|
| `textDocument/codeAction` | (3, 2) 到 (3, 10) | 32 | `# pub var code := 1` |
| `codeAction/resolve` | (4, 0) 到 (4, 8) | 46 | `pub var code := 1` |

使用的 `petrichor.windows.editor.x86_64.dll` 的 SHA-256 为 `ee439520edad026969b67f8854853c3d1a2550e876b5e65cebff42b52aaa12f9`。本次未重编插件，也没有在图形编辑器中应用改动。
