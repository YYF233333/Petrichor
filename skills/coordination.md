# 主控

## 管理原则

所有子代理启动和恢复时一律开放完全权限和完整工具集，包括只读审查者。

独立初读隔离已有结论和反例，包括暗示它们的提示与链接。

[核实已有发现](review.md#核实已有发现) · [会话督导](supervise.md)

## 并行租约

[dispatch.py](../tools/dispatch.py) 按槽名检查同批占用，识别不了别名和计划外占用。

```json
{"base":"HEAD","tasks":{"load":{"worktree":"build/load","slot":"linux-load","write":["tests/editor"],"checks":["project-load"]}}}
```

集成任务用 `"integration": true, "write": []`。可选的 `deadline` 和 `reserve_minutes` 属于顶层。

```sh
python tools/dispatch.py prepare build/round.json
python tools/dispatch.py close build/round.lanes/load --result "$run/result.json"
```

## 规范核对

语言规则变更先单独提交规范。四方独立核对时，首轮材料按下表隔离。

| 职责 | 材料 |
|---|---|
| 实现检查器 | 完整源码和规则 |
| [Lean 形式化](statements.md) | 独立稀疏检出 `docs/spec/`、`docs/engine-facts.md`、`lean/Types/` 的关系、Core-E 的语法与语义 |
| 编写预期用例 | `docs/spec/` |
| 独立复核 | 形式化陈述和 `docs/spec/` |
