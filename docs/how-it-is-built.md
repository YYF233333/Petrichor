<!-- Generated from docs/how-it-is-built.zh.md, git blob e04be87ffae1320a56f27d1faffb7e050a80a015 -->

# How It Is Built

中文：[how-it-is-built.zh.md](how-it-is-built.zh.md)

AI coding agents wrote most of Petrichor's code, and no human has read it line by line. This page explains who does what, what correctness rests on, who answers for defects, and what has not been verified yet.

## Who does what

The maintainer designs the language and decides every rule in the [language specification](language-spec.md). The maintainer also decides the roadmap and anything that cannot be changed later without breaking compatibility: the run-time meaning of legal code, stored formats, and user-facing guarantees.

AI coding agents handle most of the implementation, tests, documentation, and [corpus surveys](https://github.com/YYF233333/petrichor-corpus). They follow the rules in [AGENTS.md](../AGENTS.md), and other agents review their changes. No human reviews the generated code line by line.

## What correctness rests on

Each of these checks can be rerun in a clone of the repository; see [Building from Source](getting-started.md#building-from-source) for setup.

- **The specification decides.** The specification is the single source of truth. When the implementation disagrees with it, the implementation changes. When a rule itself must change, the specification changes first in its own commit.
- **Tests come from the specification and the engine.** Tests are derived from the rules and from Godot's actual behavior, not reverse-engineered from the implementation. `tests/compiler/bin/compiler_tests` checks compile-time rules without starting Godot. `python tests/engine/run.py <Godot editor>` checks the rest in a headless engine.
- **Engine behavior is cited.** Every engine behavior the implementation relies on is recorded in [engine facts](engine-facts.md) (in Chinese), citing the exact Godot commit and `path:line` where it was verified.
- **Real projects run.** Kenney's FPS starter kit, the breakout minigame from Ring, and deck_builder_tutorial run end to end with migrated scripts, and run again after converting back to GDScript. A migrated run may report only errors that the original project also reports. Rerun them with `python tests/engine/run.py <Godot editor> fps ring deck`.
- **Optimizations are differential-tested.** Generated programs run with all optimizations on, with each optimization disabled in turn, and with all optimizations off, and every run must produce identical output. Rerun them with `python tests/engine/run.py <Godot editor> differential`.
- **Damaged source must not crash the compiler.** `tests/compiler/bin/compiler_tests --fuzz=<seed>:<count>` deletes, repeats, or swaps tokens and lines in each test source and compiles every mutated result.

A push to `dev` or `main` that changes the tour or any file other than Markdown triggers [Fast CI](../.github/workflows/ci.yml). It runs the compiler tests on Linux, including sanitizer builds. For the engine, it runs the `game` and `language` test groups on Godot 4.8, then verifies the tour examples against the packaged addon.

The [full matrix](../.github/workflows/full-matrix.yml) runs from the [nightly job](../.github/workflows/nightly.yml) on `dev` every night, on every `v*` tag push, and when triggered manually. It runs compiler tests on Windows, Linux, and macOS, covers multiple engine versions, and runs export acceptance tests with the official editor and templates. To check which runs a commit passed, inspect the [public record](https://github.com/YYF233333/Petrichor/actions).

## Who answers for defects

The maintainer is responsible for fixing whatever breaks. Report bugs in [Issues](https://github.com/YYF233333/Petrichor/issues) and share ideas about language rules in [Discussions](https://github.com/YYF233333/Petrichor/discussions); both receive a reply within 48 hours. Each bug-fix commit notes how the defect was found and, when known, which commit introduced it.

At present, the repository accepts issues but not pull requests, because the codebase moves fast enough that external pull requests usually go stale before review. Pull requests will open as 1.0 approaches.

## What has not been verified

- No human has read the code line by line.
- The ARM Android libraries have not been run on hardware yet: CI has x86 emulators only.
- The iOS libraries in the addon package have not been run on a device or simulator, so iOS is not supported yet.
- The 46 third-party benchmarks were measured before 0.4 and have not been re-measured since.
- A few forms are written as in GDScript yet behave differently without raising a compile error. The [language specification](language-spec.md#12-relation-to-gdscript) lists each one, and all remain open for discussion until 0.9.

Known defects and unfinished work are tracked in [BACKLOG.md](../BACKLOG.md).
