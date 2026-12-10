# How It Is Built

中文：[how-it-is-built.zh.md](how-it-is-built.zh.md)

AI coding agents write most of Petrichor, and nobody has read its code line by line. This page says who does what, what correctness rests on instead, who answers for defects, and what has not been verified yet.

## Who does what

The project maintainer designs the language and decides every rule in the [specification](language-spec.md). The maintainer also decides the roadmap, and whatever cannot be changed back compatibly: what legal code does at run time, stored formats, and promises to users.

AI coding agents write most of the implementation, the tests, the documentation and the [corpus surveys](https://github.com/YYF233333/petrichor-corpus). They work by the rules in [AGENTS.md](../AGENTS.md), and agents review each other's changes. Generated code is not reviewed line by line by a person.

## What correctness rests on

Each of these checks can be rerun from a clone of the repository; [Building from Source](getting-started.md#building-from-source) has the setup.

- **The specification decides.** It is the single source of truth. When the implementation disagrees with it, the implementation changes; when a rule itself has to change, the specification changes first, in a commit of its own.
- **Tests come from the specification and the engine.** They are derived from the rules and from what Godot actually does, not from the implementation. `tests/compiler/bin/compiler_tests` checks the compile-time rules without Godot. `python tests/engine/run.py <Godot editor>` checks the rest in a headless engine.
- **Engine behavior is cited.** Each engine behavior the implementation relies on is recorded in [engine-facts.md](engine-facts.md) (Chinese), with the Godot commit and the `path:line` it was read from.
- **Real projects run.** Kenney's FPS starter kit, the breakout minigame from Ring, and deck_builder_tutorial run inside the engine with migrated scripts, and again after converting back to GDScript. A migrated run may report only the errors that the original project reports. Rerun them with `python tests/engine/run.py <Godot editor> fps ring deck`.
- **Optimizations are compared with themselves.** Generated programs run with every optimization on, with each one off, and with all of them off, and must print the same. Rerun them with `python tests/engine/run.py <Godot editor> differential`.
- **Damaged sources must not crash the compiler.** `tests/compiler/bin/compiler_tests --fuzz=<seed>:<count>` compiles variants of every test source in which tokens and lines are deleted, repeated or swapped.

[CI](https://github.com/YYF233333/Petrichor/actions) runs these on every push, and its results are public. It runs the compiler tests on Windows, Linux and macOS and again under sanitizers, and the engine tests on each supported Godot version. It also installs the release packages into the official editor and exports with the official templates.

## Who answers for defects

The maintainer is responsible for fixing whatever breaks. File defects in [Issues](https://github.com/YYF233333/Petrichor/issues) and share language feedback in [Discussions](https://github.com/YYF233333/Petrichor/discussions); both receive a reply within 48 hours. A commit that fixes a defect says how the defect was found and, when known, which commit brought it.

At present the repository accepts issues but not pull requests, because the code moves fast enough that outside pull requests usually go stale before review. Pull requests will open as 1.0 approaches.

## What has not been verified

- No person has read the code line by line.
- The Android libraries for ARM have never run: CI has emulators for x86 only.
- The iOS libraries in the package have not run on a device or a simulator, so iOS is not supported.
- The 46 third-party benchmarks were measured before 0.4 and have not been measured again.
- A few constructs behave differently from GDScript without a compile error. The [specification](language-spec.md#12-relation-to-gdscript) lists them, and they stay open for feedback until 0.9.

Known defects and unfinished work are in [BACKLOG.md](../BACKLOG.md).
