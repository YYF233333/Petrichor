# Builds and test runs

- Setup is in `docs/getting-started.zh.md` (从源码构建), build options in `scons -h`, test and benchmark commands in their scripts. Machine notes go in the ignored `AGENTS.local.md`, or in the file under `local/` that the task index names for their work. Close the editor before rebuilding because the extension does not reload.
- Run the full engine suite when a large feature finishes, not before every commit; bisect regressions, and cut build or test time where it slows development.
