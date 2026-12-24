# Documentation

- Spec and documentation changes go straight to `dev`, which keeps only the Chinese documentation sources (`README.md`, `docs/*.zh.md` and the internal Chinese `docs/*.md`). `main` holds the latest release snapshot with all seven generated English editions (`skills/spec-translation.md`).
- While the shared tree is on a brief's branch (`git branch --show-current`), commit documentation from a worktree of `dev` in your scratchpad.
- Write `AGENTS.md`, skills, agent definitions and persistent notes for a fresh session, as positive rules with explicit scope.
- A change of what the spec means follows [Statements of the spec](statements.md#when-the-spec-changes): it brings a case that tells the old from the new, and says for each changed rule what was worked out anew.
- List each open question in your report as a pending choice (`docs/principles.md` E4.2) for the lead to collect, rather than adding it to `docs/spec/`.
- A rewrite of the spec that is meant to keep its rules has no size target. Its acceptance lists each normative statement it removes or moves and where that statement now stands.
- When moving to a newer engine commit, run `tools/update_engine_facts.py` and re-read the facts it lists.

## What belongs in each document

- `docs/getting-started.zh.md` covers setup, the editor, the CLI and the user workflow.
- `docs/tour.zh.md` teaches the language feature by feature to GDScript users. Compile every script with `pet check`.
- `docs/for-gdscript-users.zh.md` explains why the language is separate, how GDScript code changes and how to migrate or go back.
- `docs/status.zh.md` describes what the current release is fit for and lists the releases so far and the planned ones.
- `docs/how-it-is-built.zh.md` explains who does what, what correctness rests on, who answers for defects and what is not yet verified.
- `docs/philosophy.md` describes the beliefs and qualities that guide language design.
- `docs/principles.md` holds the numbered language constraints and conventions, then the engineering rules. Keep numbers stable when editing. Lean checks references to them.
- `docs/spec/` holds the language specification. Start at its `README.md`.
- `docs/engine-facts.md` holds engine citations.
- `docs/architecture.md` holds implementation decisions, the constraints they keep, the source tree (§2.5) and the roadmap (§5), without progress notes.
- `BACKLOG.md` holds unfinished work.
