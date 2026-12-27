# GREY-0002 · 声明移动后，跨文件快速修复还能沿用旧位置吗？

## 处置

复查 0.5 的跨文件快速修复时，核对交付编辑所用的位置是否来自目标文件的当前内容。LSP 客户端若随列表直接取得编辑，查 `textDocument/codeAction` 的返回值。若选中后才取，查 `codeAction/resolve` 的返回值。

复验时，在旧位置留一行含原声明的注释，再从调用方请求将字段改为公开成员。将收到的编辑应用到当前文本，只有声明行应增加 `pub`。

## 边界

- 同一用例中，若移动前取得的版本也没能识别文件变化，先查[工作区如何登记目标文件的变化](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/src/compiler/workspace.cpp)。此时尚不能把原因归到复用后的取值。
- 旧日志里若同时报告未复用编译结果，先核对新编辑是否已经指向移动后的声明。位置正确时，剩下的是缓存复用问题，无需再次重算。
- 客户端选中后才取编辑时，若返回范围已指向新声明，列出动作时复用了旧结果也无需再重算。

## 材料索引

- [两文件用例](witness.cpp)　声明移动前后的源码、请求修复的时刻和预期文本。
- [编译器对照](observations.txt)　原实现、改用验证版本和每次重编三种情况下的编辑偏移及断言结果。
- [列出修复](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/src/adapter/editor/pet_editor_plugin.cpp)与[应用修复](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/src/adapter/editor/script_compiler.cpp)　两文件用例模拟的两个步骤。
- [LSP 复现](lsp.md)　客户端能力、两次请求和应用后的文本。
- [语言服务器](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/src/adapter/editor/lsp_server.cpp)　`on_code_action`、`on_resolve_action` 和 `edit_of`。

## 本号入口

[0f84ecdd](https://github.com/YYF233333/Petrichor/commit/0f84ecdd3c6e65c8e3838f13d2aa2aa9f49c8d99) 移除了 0.5 的快速修复实现和下面两项测试。0.6 没有这两处入口。[两文件用例](witness.cpp)保留为复现材料。

旧[编译器测试](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/compiler/test_analysis.cpp#L504)复用旧结果后才取得版本。若此版本未能识别文件变化，断言失败并输出本号。

旧 [LSP 测试](https://github.com/YYF233333/Petrichor/blob/0cde8eaaf389e4d50be59df6305fab00fe278f17/tests/engine/run.py#L2844)用不声明 `resolveSupport` 的客户端，在声明移动后再次列出修复。随列表返回的编辑若不指向移动后的声明，失败时输出本号。
