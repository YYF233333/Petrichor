# Builds and test runs

- Setup is in `docs/getting-started.zh.md` (从源码构建), build options in `scons -h`, test and benchmark commands in their scripts. Machine notes go in the ignored `AGENTS.local.md`, or in the file under `local/` that the task index names for their work. Close the editor before rebuilding because the extension does not reload.
- Run `scons library` for the extension and its Lean library. SCons uses up to 16 jobs and the godot-cpp bindings in `tools/test-bindings.json`. A new method may require its parameter and return types there too. Override with `-jN` or `build_profile=` for all bindings.
- Run every check with `python tools/check_all.py --godot EXE` when a large feature finishes. Independent groups run together, with up to four projects or compiler processes per group.
- With current binaries and samples, rerun the compiler tests and both Lean readers with `python tools/check_all.py --godot EXE --only compiler-tests,syntax-check,front-check`. The compiler group alone uses up to 16 processes. Set `PETRICHOR_TEST_JOBS=1` to run each group's work in order.
- Bisect regressions and cut build or test time where it slows development.
