# Status and Roadmap

中文：[status.zh.md](status.zh.md)

Petrichor is in its 0.x preview series to gather feedback on the language semantics before 1.0. This page says what it is fit for today, what each release so far brought, and what the next ones plan.

## What to expect today

Petrichor suits projects that already rely heavily on typed GDScript and can accommodate code changes during 0.x.

- **Stability.** Before 0.9, language semantics may still change, and the [changelog](../CHANGELOG.md) lists every breaking change. From 0.9 onward, upgrades do not silently change what existing code means; any breaking semantic change turns the old form into a compile error.
- **Differences from GDScript.** A few constructs deliberately behave differently from GDScript without a compile error. The [specification](language-spec.md#12-relation-to-gdscript) lists each one, and they stay open for feedback until 0.9.
- **Engine versions.** Petrichor supports Godot 4.4 and later. Before 4.7, Godot does not tell which scenes have unsaved changes, so a few editor features work differently; see [Older Godot versions](getting-started.md#older-godot-versions).
- **Mobile and the Web.** Exports to Android (7.0 and later) and the Web are new in 0.4. They run in CI on emulators and in a browser; Android on ARM devices has not run yet. iOS libraries are in the package but untested, so iOS is not yet supported.
- **Migration and the way back.** `pet migrate` leaves a compile error wherever a change needs your judgment, with quick fixes to settle it. Scripts with `@tool` stay in GDScript until 0.5. Files sticking to GDScript-compatible features convert back to GDScript even if Petrichor is discontinued. Files using Petrichor-only features such as `struct` or `Result` are not converted back, and the tool lists each place.
- **Bytecode.** Compiled bytecode is not compatible across builds, so upgrading recompiles every script.
- **Not in yet.** Editor lints and standard-library extensions are not in yet. Neither is tied to a release; each ships with whichever 0.x it is ready for.

## Releases so far

- **0.2.x**: Core static language, scene checking, built-in editor and LSP/VS Code tooling, `pet` CLI, and prebuilt desktop libraries.
- **0.3.x**: The two-way GDScript migration tool, toolchain speed on projects with a thousand scripts, and builds for Godot 4.4–4.6.
- **0.4 (current)**: Android and Web exports, double-precision engines, packed arrays shared as in GDScript, and faster member access.

## Planned next

- **0.5**: Godot 4.8, `@tool`, and faster calls and type tests between classes.
- **0.6**: A first native-code build of the same bytecode, a `pet` that stays running between commands, and the remaining export platforms.
- **0.7**: The open questions that would change what legal code means, such as NaN in containers.
- **0.8**: The warnings the spec describes, and the gaps in the debugger, the profiler and the editor. The project then stays at 0.8 until at least two outside projects have migrated with the tool and reported back. User-defined generics and native code arrive during that stay.
- **0.9 (language freeze)**: All of 1.0's technical content. The upgrade guarantee above takes effect with this release.

The detailed roadmap is in [Architecture](architecture.md#5-推进顺序) (Chinese), and open items are in [BACKLOG.md](../BACKLOG.md).
