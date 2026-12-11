# AGENTS.md

## Project

Petrichor is a statically typed scripting language for Godot that keeps GDScript's syntax, delivered as a GDExtension.

`docs/language-spec.zh.md` is the single source of truth for language rules. When the implementation runs into a problem with a rule, change the spec in a separate commit rather than relaxing it in code.

The target engine is Godot 4.7. Check engine behavior against the Godot source commit pinned in `docs/engine-facts.md`, never from memory, and cite the commit and `path:line` for every engine fact recorded. When moving to a newer engine commit, run `tools/update_engine_facts.py` and re-read the facts it lists.

## Design

- A design models facts it can name: lifetimes and aliasing, who can run code, the engine's behavior, measured costs, the code users write. Where the facts allow every option, taste decides, and the choice says so. How a fact bears on a choice stays open to argument at any time: a check can show that a fact's source changed, never that a choice still holds or no longer does.
- A restriction must prevent a wrong meaning or keep a later design open. Allow what has a determined meaning; style belongs to lints. Refusing such code requires real code that meets it (a corpus count or migrated script), or it waits in `BACKLOG.md` as a question. Never restrict users or work around a design to save implementation work, and do not optimize for hypothetical needs (the goals of spec §1 and §13 are real).
- Each stage is part of the final design. A shortcut taken now must not show users behavior that the final design changes.
- Where unsure, choose a default consistent with the defaults around it. Before proposing a design or surveying real Godot projects, read `skills/proposal.md`.

## Documentation

- Each document holds one kind of content:
  - `docs/getting-started.zh.md`: user-facing setup, editor, CLI and workflow guide;
  - `docs/tour.zh.md`: the language feature by feature for people who write GDScript, every script compiled with `pet check`;
  - `docs/for-gdscript-users.zh.md`: why a separate language, what changes for GDScript code, migrating and going back;
  - `docs/status.zh.md`: what the current release is fit for, the releases so far and the planned ones;
  - `docs/how-it-is-built.zh.md`: who does what, what correctness rests on, who answers for defects and what is not yet verified;
  - `docs/language-spec.zh.md`: concise normative rules, without review history;
  - `docs/design-notes.md`: detailed rationales, corpus counts, post-v1 designs and rejected alternatives;
  - `docs/tradeoffs.md`: non-trivial trade-offs, with the facts on each side, the direction taken and when to reopen it; consult it before deciding a similar case;
  - `docs/engine-facts.md`: engine citations;
  - `docs/architecture.md`: implementation decisions, the constraints they keep, the source tree (§2.5) and the roadmap (§5), without progress notes;
  - `BACKLOG.md`: unfinished work and open questions;
  - `CHANGELOG.md`: one line per user-visible change, added under Unreleased by the merge that brings it (format in its header).
- Development happens on `dev`, which keeps only the Chinese documentation sources (`README.md`, `docs/*.zh.md` and the internal Chinese `docs/*.md`); `main` holds the latest release snapshot with all seven generated English editions (`skills/spec-translation.md`).
- When a rule changes first-version scope or open questions, update spec §14. Follow the house style in `skills/doc-style.md`.

## Code and tests

- Setup is in `docs/getting-started.zh.md` (Building from Source), build options in `scons -h`, test and benchmark commands in their scripts. Machine notes go in the ignored `AGENTS.local.md`, named only here. Close the editor before rebuilding: the extension does not reload.
- Derive tests from the spec, the engine and real code, not from the implementation (architecture §3). Keep a test only when it protects a spec rule or real script defect that no other test covers; remove tests of engine behavior, implementation details or duplicates.
- Run each new test on the commit before the change it covers, and show in the report that it fails there at the check it adds.
- Do not rerun tests needlessly. Run the full engine suite when a large feature finishes, not before every commit; bisect regressions and cut slow build or test paths.
- Code is a liability: keep only real complexity.
  - Remove dead paths, duplicated rules, single-use abstractions, unused generality and checks for impossible states. Replace rare, hard-to-test fallbacks with definite errors.
  - Restructure to unify split concepts or entry points, narrow mutable state, remove code or make it easier to find.
  - Let the engine compute what it defines; keep any repeated engine behavior in step by construction or a check.
  - Look for an existing helper in the repository, standard library or dependencies before writing a general-purpose one.
  - Write no comment that the code is understood without.

## Commits

- Other sessions share the working tree and index. Commit only your own files, by path (`git commit -m … -- <paths>`).
- Spec and documentation changes go straight to `dev`. While the shared tree is on a brief's branch (`git branch --show-current`), commit them from a worktree of `dev` in your scratchpad.
- Work for a brief goes on the branch the brief names, in the shared tree or the clone the brief names, and is pushed to that branch only. Do not rebase or force-push; conflicts are resolved in the merge.
- The session that wrote the brief reads the report and the diff and has review findings fixed on the branch. It then merges the branch into `dev` with `git merge --no-ff` and pushes, first switching the shared tree back to `dev` if the branch was there; a branch of one commit fast-forwards. The merge's subject has the usual form, and any measurements belong in a structured Perf field.
- Hooks in `tools/hooks/` and CI run `tools/pre-commit-config.yaml`.
- Write commit messages in English. A commit that changes only `BACKLOG.md` takes the area `Backlog`. Omit the body when the subject, diff and updated docs already explain the change. Use at most eight nonempty body lines, each beginning with Why, Cite, Perf, Break, Fixes or Found-by followed by a colon and a space. The commit hook prints a complete example.
- A commit that fixes a defect ends with `Found-by:`, saying how the defect was found, and with `Fixes:` and the commit that brought it, when known. The hook lists the values.

## Workflow

- Slow iteration is worse than more bugs. Implement with confidence and push work into real use; fix ordinary defects by impact, while crashes, memory corruption or broken type guarantees on legal scripts are always high priority. Fix small gaps in the area at hand and clean up debt in touched code; when fitting a change cleanly requires a structural adjustment first, pause and propose it rather than patching around the existing shape.
- When communicating with another agent, treat it as a peer of equal intelligence that differs only in context: supply the context it needs rather than lecturing, behavioral rules or subjective opinions, and watch for XY problems.
- Ask the owner first, proposing the smallest option, about:
  - what cannot be changed back compatibly: run-time meaning of legal code, stored formats and user-facing promises;
  - the roadmap (`docs/architecture.md` §5 and `BACKLOG.md`);
  - any new component, pass or process.
- Decide the rest yourself and list it in the report for the owner to overrule: cases settled by the spec, cases left open (as compile errors recorded as open questions) and details of an agreed design.
- Work on the current release's gating list first (`docs/architecture.md` §5, `BACKLOG.md`). Do not close a step or propose a milestone instead; report when its acceptance measure stops moving.
- Each minor release includes a simplification pass (guided by Mode C of `skills/review.md` and `BACKLOG.md`'s First) that unifies split concepts and removes debt without adding features.
- End-of-day report covers: release-list movement and blockers, work outside the list, self-made decisions (each new rule with real code that meets it) and items waiting for the owner.
- Task workflows live in `skills/`: design proposals (`skills/proposal.md`), documentation style (`skills/doc-style.md`), release translation (`skills/spec-translation.md`), code and structural review (`skills/review.md`), upstream Godot scans (`skills/watch.md`) and periodic clean-context transcript supervision (`skills/supervise.md`). Treat root `review-*.md`, `watch-*.md` and supervision findings as leads to verify rather than tasks to argue one by one, and propose deleting a findings file once nothing remains.
  - A behavioral defect stands on a reproduction that was run; without one it is a guess. Rejecting a finding takes the same: its reproduction run at the current commit, or the test that covers the case. A point about the spec is settled by a concrete case worked through. Structural reviews use the independently verified source evidence of Mode C in `skills/review.md`.
