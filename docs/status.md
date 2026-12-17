<!-- Generated from docs/status.zh.md, git blob d10d6212485ef9f498ac911da1d2dde13c486e44 -->

# Status and Roadmap

中文：[status.zh.md](status.zh.md)

Petrichor is in 0.x preview, starting from its first public release, 0.1. The goal is to gather feedback on the language semantics before 1.0. This page explains which projects it suits today, what each release so far has added, and what upcoming releases plan to cover.

## What to expect today

Petrichor suits projects that already rely heavily on typed GDScript and can accommodate code changes as semantics evolve during 0.x.

- **Stability.** Before 0.9, semantics may still change, and every incompatible change is listed in the [CHANGELOG](../CHANGELOG.md). From 0.9 onward, upgrades will not silently change what existing code means: when a rule changes, the old form becomes a compile error.
- **Differences from GDScript.** A few forms are written as in GDScript yet behave differently without raising a compile error. The [language specification](language-spec.md#12-relation-to-gdscript) lists each one, and all remain open for discussion until 0.9.
- **Engine versions.** Godot 4.5 and later are supported. Before 4.7, Godot does not report which scenes have unsaved changes, so a few editor features behave differently; see [Older Godot versions](getting-started.md#older-godot-versions).
- **Mobile and the Web.** Since 0.4, games export to Android (7.0 and later) and the Web, with CI running them on emulators and in a browser. The ARM Android libraries have not been run on hardware yet. The addon package also includes iOS libraries, but they are untested, so iOS is not supported yet.
- **Migration and the way back.** `pet migrate` leaves a compile error with quick fixes wherever a change needs your judgment. Since 0.5, `@tool` scripts and their inheritance trees migrate by the same rules as other scripts. Scripts without Petrichor-only features can return to GDScript at any time, even if Petrichor stops being maintained. Files using features such as `struct` or `Result` are skipped, and the tool lists each place.
- **Bytecode.** Bytecode is not compatible across builds, so every script must be recompiled after an upgrade.
- **Not in yet.** Editor lints and standard-library extensions are not included yet. Neither is tied to a specific release; each will ship as soon as it is ready.

## Releases so far

- **0.2.x**: The core static language, scene checking, built-in editor and VS Code/LSP tooling, the `pet` CLI, and prebuilt libraries for the three desktop platforms.
- **0.3.x**: The two-way GDScript migration tool, faster tooling on large projects of around a thousand scripts, and builds for Godot 4.4–4.6.
- **0.4**: Android and Web exports, double-precision engine support, packed arrays shared as in GDScript, and faster member access.
- **0.5 (current)**: Godot 4.8 support, `@tool` scripts running in the editor, and faster cross-class calls and type tests. The minimum supported version rises to Godot 4.5.

## Planned next

- **0.6**: Lower memory usage during migration and checking, lower compiler stack usage, a minimal native test framework, and a first experiment compiling the same bytecode to native code. Also a persistent `pet` process between commands, and the remaining export platforms.
- **0.7**: Resolving open questions that affect what legal code means, such as NaN in containers.
- **0.8**: Implementing the warnings defined in the specification and closing gaps in the debugger, profiler, and editor. The project will then stay on 0.8 until at least two external projects have migrated with the tool and reported feedback. User-defined generics and native code will land during that period.
- **0.9 (language freeze)**: All of 1.0's technical scope. The stability promise above takes effect with this release.

The full roadmap is in [Architecture](architecture.md#5-推进顺序) (in Chinese), and open items are in [BACKLOG.md](../BACKLOG.md).
