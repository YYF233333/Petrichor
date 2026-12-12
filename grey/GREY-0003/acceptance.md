# 导览场景示例的验收对照

在 Godot 4.7.2 上用 Windows 插件对中文导览副本运行 `tests/acceptance/run.py` 的 `--tour`。每份副本只作下表所列的改动。

| 相对原文的改动 | 退出码 | 输出 GREY-0003 | 含 `$Head/Camera` 的示例 |
|---|---:|---|---|
| 无 | 0 | 否 | 写入 `scene.pet` |
| 在标记下插入空行 | 1 | 是 | 写入 `s04.pet`，报没有场景使用该脚本 |
| 将标记移到第一段脚本前 | 1 | 否 | 写入 `s04.pet`，报没有场景使用该脚本 |
| 删除标记和整段示例 | 1 | 是 | 已删除 |
| 将该示例的围栏语言由 `gdscript` 改为 `pet` | 1 | 是 | 未提取 |

初次对照的输出摘录

```text
FAILED  tour: the scripts of tour.zh.md check as it says
tour.zh.md: no script follows the scene marker immediately. See grey/GREY-0003/README.md
```

普通脚本的文件序号随示例顺序变化。英文导览另行提取，本组没有运行英文版。早期缺标记录见提交 `7f0ff523`。

## 提取文件名与场景路径

将场景脚本改名为 `player.pet`，分别修改提取器、场景引用和检查。下表为隔离副本，使用初次对照的检查。

| 提取器给带标记示例取的名字 | 场景引用 | 检查查找 | 标记下有空行 | 退出码 | 输出 GREY-0003 |
|---|---|---|---|---:|---|
| scene.pet | scene.pet | scene.pet | 有 | 1 | 是 |
| scene.pet | player.pet | scene.pet | 有 | 1 | 是 |
| scene.pet | player.pet | scene.pet | 无 | 1 | 否 |
| player.pet | player.pet | scene.pet | 无 | 1 | 是 |
| player.pet | player.pet | player.pet | 无 | 0 | 否 |

前两行输出相同。第三行已生成 `scene.pet`，仍报没有场景使用这段脚本。第四行示例已通过编译，只有文件名检查失败。

## 提取和检查共用文件名后的复验

原名和改名后的副本均通过。在标记下加空行，两份均退出 1，提示分别列出 `scene.pet` 和 `player.pet`。原名下将围栏语言改为 `pet`，得到与空行相同的提示。

```text
tour.zh.md: no example was extracted as scene.pet. See grey/GREY-0003/README.md
```
