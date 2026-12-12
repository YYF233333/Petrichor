# 大项目基准的两份输入

提交 `77273674` 的基准含 1000 个脚本、300 个场景。[预算程序](../../benchmarks/large.py)在 `fe020c2a` 上接收两份模拟构建输出。两份输入都报告分析外编译 0 次、场景加载 590 次、检查 1299 次，只有下列摘要不同。

```text
petrichor build: 1000 script(s), 300 scene(s), 0 resource file(s), 0 with errors
petrichor build: 999 script(s), 300 scene(s), 0 resource file(s), 0 with errors
```

两次均退出 0，输出同一条建议。

```text
checks: 1299, budget 1300: under; lower BUDGET in benchmarks/large.py to 1299
```

在隔离副本中，生成建议前增加了对预期脚本数和场景数的比较。第一份输入仍得到原建议，第二份输入在比较预算前退出 1。这个试验只验证了报告的处理方式，没有运行引擎，也没有发现实际漏扫。
