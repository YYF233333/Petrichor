# Builds and test runs

- Setup is in `docs/getting-started.zh.md` (Building from Source), build options in `scons -h`, test and benchmark commands in their scripts. Use the ignored `AGENTS.local.md` for machine notes. Close the editor before rebuilding because the extension does not reload.
- Run the full engine suite when a large feature finishes, not before every commit; bisect regressions, and cut build or test time where it slows development.
