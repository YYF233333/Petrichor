# GREY-0006 · 并行任务是否会改到同一份输入？

## 处置

同一时段，两组共用检出、可写构建目录或改动同一路径时，派工人先确定唯一写者。共用接口先落一个提交，让依赖方从该提交出发。互不相干的构建各给一棵工作树和一个独立槽位。

## 边界

共享只读输入没有冲突。工具只能看见计划声明的路径和槽名，别名、计划外占用和横跨多个文件的同一个语义决定仍由主控核实。确需共用输出时，把工作排成先后两批。

## 材料索引

- [派工对照](https://github.com/YYF233333/Petrichor/blob/cdd3a2011aa2011a3dd33a8700b200bf424a28e9/tests/tools/test_dispatch.py) 独立工作树、重复占用、目录与文件重叠。
- [派工命令](https://github.com/YYF233333/Petrichor/blob/cdd3a2011aa2011a3dd33a8700b200bf424a28e9/tools/dispatch.py) 取检出位置、分支和计划中的写入范围。

## 本号入口

现行结对流程按委托分配独立工作树并在合入工作树串行集成，已移除未再使用的 `tools/dispatch.py`。仓库当前没有这处代码入口。

旧[派工命令](https://github.com/YYF233333/Petrichor/blob/cdd3a2011aa2011a3dd33a8700b200bf424a28e9/tools/dispatch.py) `prepare` 在登记同批租约前检查占用，两组领到同一目录、槽位或重叠写入范围时输出两组名称、路径和本号。
