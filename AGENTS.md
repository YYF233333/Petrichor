# AGENTS.md

## Project

Petrichor is a statically typed scripting language for Godot that keeps GDScript's syntax, delivered as a GDExtension.

`docs/language-spec.zh.md` is the single source of truth for language rules. When the implementation runs into a problem with a rule, change the spec in a separate commit rather than relaxing it in code.

The default build takes the extension interface of Godot 4.7 (`DEFAULT_API` in `SConstruct`). Check engine behavior against the Godot source commit pinned in `docs/engine-facts.md`, which may be of a newer release, never from memory, and cite the commit and `path:line` for every engine fact recorded. When moving to a newer engine commit, run `tools/update_engine_facts.py` and re-read the facts it lists.

## Design

- A design models facts it can name: lifetimes and aliasing, who can run code, the engine's behavior, measured costs, the code users write. Where the facts allow every option, taste decides, and the choice says so. How a fact bears on a choice stays open to argument at any time: a check can show that a fact's source changed, never that a choice still holds or no longer does.
- A restriction must prevent a wrong meaning or keep a later design open. Allow what has a determined meaning; style belongs to lints. Refusing such code requires real code that meets it (a corpus count or migrated script), or it waits in `BACKLOG.md` as a question. Never restrict users or work around a design to save implementation work, and do not optimize for hypothetical needs (the goals of spec §1 and §13 are real).
- Each stage is part of the final design. A shortcut taken now must not show users behavior that the final design changes.
- Where unsure, provide the default rather than refuse, and keep it consistent with the defaults around it. Before proposing a design or surveying real Godot projects, read `skills/proposal.md`.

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
- A rewrite of the spec that is meant to keep its rules has no size target. Its acceptance lists each normative statement it removes or moves and where that statement now stands.

## Code and tests

- Setup is in `docs/getting-started.zh.md` (Building from Source), build options in `scons -h`, test and benchmark commands in their scripts. Machine notes go in the ignored `AGENTS.local.md`, named only here. Close the editor before rebuilding: the extension does not reload.
- Derive tests from the spec, the engine and real code, not from the implementation (architecture §3). Keep a test only when it protects a spec rule or real script defect that no other test covers and is worth its run time and upkeep; remove tests of engine behavior, implementation details or duplicates.
- Run each new test on the commit before the change it covers, and show in the report that it fails there at the check it adds. This shows that the test tells the two versions apart, not that its expectation is right: the expectation comes from the spec or the engine.
- Run the full engine suite when a large feature finishes, not before every commit; bisect regressions, and cut build or test time where it slows development.
- Code is a liability: keep only real complexity.
  - Remove dead paths, duplicated rules, single-use abstractions, unused generality and checks for impossible states. Replace a rare, hard-to-test fallback with a definite error where one would do.
  - Restructure to unify split concepts or entry points, narrow mutable state, remove code or make it easier to find.
  - Let the engine compute what it defines; keep any repeated engine behavior in step by construction or a check.
  - Look for an existing helper in the repository, standard library or dependencies before writing a general-purpose one.
  - Write no comment that the code is understood without.

## Commits

- Other sessions share the working tree and index. Commit only your own files, by path (`git commit -m … -- <paths>`).
- Spec and documentation changes go straight to `dev`. While the shared tree is on a brief's branch (`git branch --show-current`), commit them from a worktree of `dev` in your scratchpad.
- Work for a brief goes on the branch the brief names, in the shared tree or the clone the brief names, and is pushed to that branch only. Do not rebase or force-push; conflicts are resolved in the merge.
- The session that wrote the brief reads the report and the diff and has review findings fixed on the branch. It then merges the branch into `dev` with `git merge --no-ff` and pushes, first switching the shared tree back to `dev` if the branch was there; a branch of one commit fast-forwards. The merge's subject has the usual form, and any measurements belong in a structured Perf field.
- Write commit messages in English. A commit that changes only `BACKLOG.md` takes the area `Backlog`. Omit the body when the subject, diff and updated docs already explain the change. The local commit hook checks the format and prints an example (`tools/check_commit_msg.py`).
- A commit that fixes a defect ends with `Found-by:`, saying how the defect was found, and with `Fixes:` and the commit that brought it, when known. The hook lists the values.

## Workflow

- Slow iteration is worse than more bugs. Push work into real use, and do not keep proving that nothing goes wrong in uses that do not exist yet; fix ordinary defects by impact. A crash, memory corruption or a broken type guarantee on a legal script is never ordinary, however rare its path. Fix a small gap or make a cheap fix in the area at hand now rather than deferring it, and clean up debt in touched code; when fitting a change cleanly requires a structural adjustment first, pause and propose it rather than patching around the existing shape.
- Prefer a design that rules out the error at its source. For repeatable checks use the existing hooks and CI (`tools/pre-commit-config.yaml`). Show what ran and where the result differed. Leave the design judgment to the reader.
- Make every piece of writing self-contained for its reader, neither assuming chat context the reader lacks nor explaining codebase facts they already have:
  - user docs and `CHANGELOG.md` (for GDScript users who have not read the implementation): name the concrete construct, condition and observable before-and-after behavior, without internal terms or vague summaries;
  - reports, commit `Why:` lines and internal docs (for a developer who knows the repository, not the session): state the trigger, mechanism and changed outcome rather than attribution labels like "fixed state race" or "improved cache invalidation";
  - briefs to another agent (a peer of equal intelligence that lacks only the current chat): supply the goal, constraints and concrete referents without lecturing, behavioral rules, subjective opinions or facts readable from the tree, and watch for XY problems;
  - `AGENTS.md`, `skills/` and persistent notes (for a fresh session): state positive rules with explicit scope and no conversational shorthand.
- Ask the owner first about:
  - what cannot be changed back compatibly: run-time meaning of legal code, stored formats and user-facing promises;
  - the roadmap (`docs/architecture.md` §5 and `BACKLOG.md`);
  - any new component, pass or process.
- Decide the rest yourself and list it in the report for the owner to overrule: cases settled by the spec, cases left open (as compile errors recorded as open questions) and details of an agreed design.
- Lead with what could change the owner's decision. Show where observations differ from expectations and what the owner may have missed. Identify your own assumptions as yours. Approval covers the choice presented, including its scope.
- Work on the current release's gating list first (`docs/architecture.md` §5, `BACKLOG.md`). Do not close a step or propose a milestone instead; report when its acceptance measure stops moving.
- Each minor release includes a simplification pass (guided by Mode C of `skills/review.md` and `BACKLOG.md`'s First) that unifies split concepts and removes debt without adding features.

### Working together

- For shared work, tell the implementer what decision is open and what depends on it. When a finding changes the expected benefit, scope or next action, send the observation and its source while the choice is still open. Continue work that stands either way.
- To check a claim, share the claim and how it was reached. To discover what you missed, start with work someone already needs to do, such as trying the documented workflow. Give a fresh session the goal, settled constraints and how to reach the original sources. Show how to reach cases outside any sample you supply. Let the reader choose where to start and what to count. Compare your predictions with their observations after the first reading.
- The receiver of a brief or a report checks what it states against the tree and the session record before acting on it, and reads the decisive input, code or raw output firsthand. Check what actually ran before interpreting a zero. A rerun with the same filter cannot reveal what the filter left out.
- Record facts as they emerge where they belong. Keep the original inputs and outputs reachable. Share what the recipient needs for the decision at hand.
- For engineering experience worth surfacing when a problem recurs, see [Grey](skills/grey.md).

### Taking over as orchestrator

The session coordinating the project reads and updates the local `ORCHESTRATOR.md` in the primary checkout. This follows the role across models. Independent readers start from their brief and the original sources.

When a decision or commitment changes, replace the relevant note then. Keep only what the next lead cannot recover from the project, such as an open choice, a promise to the owner or an unfinished experiment and where to pick it up. Remove settled items. Check the size with `git hook run pre-commit -- orchestrator`, even during work that produces no commit.

### Review

- See `skills/review.md` for code and structure, `skills/watch.md` for upstream scans and `skills/supervise.md` for session review. Treat root `review-*.md`, `watch-*.md` and supervision findings as leads to verify, and propose deleting a findings file once nothing remains.
- A behavioral defect stands on a reproduction that was run. To reject one, run the reproduction at the current commit or show the covering test. Work through a concrete case to settle a spec question. A structural claim gives its counting unit and the query or source positions it rests on, so that anyone can rerun them. Where a build, a test or a measurement can tell it true from false, run that. What none can tell rests on independently verified source evidence (Mode C).
