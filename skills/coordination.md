# 主控

## 派工

一份委托写四件事：要得到的结果，依据的条款或原始输入，交付什么，在哪里工作。写的人看[实现](implementation.md)，查的人看[审查](review.md)。

所有子代理启动和恢复时一律开放完全权限和完整工具集，包括只读审查者。

独立初读隔离已有结论和反例，包括暗示它们的提示与链接。

## 结对

一人写，一人查，在同一个工作树里盯同一项委托，各自在原会话里继续。查的人先从规范写出预期，再检查实现。两人意见不同时，用一个能区分的输入实跑。主控写[提交](commits.md)，在合并后的树上跑全量，再[合入](merge.md)。每项委托开一个新的主控会话，结束前写好交接。

## 分诊

每条发现先在当前树上重跑，再按根因合并。成立的分两级：

- **Interrupt**：合法脚本上的崩溃、内存破坏或类型保证被破，再罕见也算。立即处理。
- **Batch**：其他值得现在修的，排进批次。

其余每条留一行理由。要维护者决定的附 `.pet` 例子，见[项目原则](../docs/principles.md) E4.2。

还原一段协作里谁在何时知道什么，用[会话督导](supervise.md)。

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
