# 文档与工作指引

先弄清读者要做什么决定。写清触发条件、实际发生的事和可观察的结果。会改变决定的前提，在第一次用到时交代，附上读者可查的原件。文字按[文风指南](doc-style.md)检查。

## 工作指引

给每个读者最少而足够的材料：他要做的事、依据和交付条件。结论和猜测会左右判断，只交给需要它的人。直接写该怎么做。[公共入口](../AGENTS.md)直接写出多数角色做判断时需要的设计品味，再按任务指向指南。各角色的说明随任务交付。只在某种输入下需要的经验，让能识别该输入的工具在当场给出[差异和出处](grey.md)。

用两个职责不同的实际任务检查接手人看到的内容。各自凭收到的材料就能说清下一步、职责边界和交付条件。

## 面向用户

开发分支维护中文原稿。[用户文档与发行说明](user-text.md)写清用户会看到的变化。[发行翻译](spec-translation.md)用于生成 `main` 上的英文版本。

- `docs/getting-started.zh.md` 介绍安装、编辑器、命令行和日常操作。
- `docs/tour.zh.md` 用脚本示例介绍语言。逐一用 `pet check` 编译示例。
- `docs/for-gdscript-users.zh.md` 说明语言差异、迁入与回退。
- `docs/status.zh.md` 说明当前适用范围、已有版本和后续计划。

## 规则与实现

变更语言含义时，先按[规范变更流程](statements.md#when-the-spec-changes)单独提交规则和能区分新旧行为的用例。只改写表述时，逐条交代移走或删去的规范性陈述现在由哪里承接。待定选择按 E4.2 在报告中列给主控。

- `docs/philosophy.md` 说明信念和语言愿景。`docs/principles.md` 记录约束和工程规则。保留已有编号，Lean 会检查引用。
- `docs/spec/` 解释 Lean 规范，从目录中的 `README.md` 进入。
- `docs/engine-facts.md` 记录引擎依据。更换引擎提交时运行 `tools/update_engine_facts.py`，逐处重读它列出的源码。
- `docs/how-it-is-built.zh.md` 说明职责、依据和验证边界。`docs/architecture.md` 说明实现决策、约束、源码结构（§2.5）和路线图（§5）。未完工作记在 `BACKLOG.md`。
