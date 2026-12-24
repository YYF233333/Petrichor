# AGENTS.md

## Project

Petrichor is a statically typed scripting language for Godot that keeps GDScript's syntax, delivered as a GDExtension. The current development target is Godot 4.8. Check `DEFAULT_API` in the target checkout's `SConstruct` for its build default.

The 0.6 rebuild is developed on `rebuild-0.6`, which replaces `dev` once it is accepted. Until then, read `dev` in the guides as `rebuild-0.6`.

The Lean specification defines the language (E5.1). Start at [docs/spec/](docs/spec/README.md) for the Chinese text and [lean/Basis](lean/Basis/README.md) for the recorded reasons. Flag gaps in formal coverage. If a rule proves unworkable, change the spec in a separate commit. Never relax it in code.

Check engine behavior against the Godot source commit pinned in `docs/engine-facts.md`, which can differ from the build target, never from memory. Cite the commit and `path:line` for every engine fact recorded.

## Design

The [design philosophy](docs/philosophy.md) describes the language we want. The [numbered principles](docs/principles.md) cover language constraints and conventions (`A`) and engineering rules (`E`). For what E3.1 asks of code, see [Implementation](skills/implementation.md).

## Writing

Make every text self-contained for its reader, including replies, agent instructions and messages between agents. Start from what the reader knows and what they need to decide or do.

- Give each missing premise in full where the reader first needs it. Include facts that could change their decision, even if they would not know to ask for them.
- Leave out what the reader already knows, does not need or may not see. Keep drafting history, authorial intent and guesses about the reader out of instructions.
- Keep shared startup documents useful to every reader. List task-specific instructions in the index below.
- Anyone can question a premise. Keep the original sources available to authorized readers and supply omitted context on request within those limits.
- Write reports and internal docs for a developer who knows the repository but missed the discussion. State the trigger, mechanism and changed outcome rather than attribution labels like "fixed state race" or "improved cache invalidation".

## Workflow

- Fix a small gap or make a cheap fix in the area at hand now rather than deferring it, and clean up debt in touched code. When fitting a change cleanly requires a structural adjustment first, pause and propose it rather than patching around the existing shape.
- To reject a behavioral defect, run its reproduction at the current commit or show the covering test.
- Decide what follows from the numbered principles and facts, including results users can perceive. Apply an established convention to every case in its scope. Report the decision for the owner to overrule, with the principle's number and the evidence that would reopen it. List a case left open as a compile error as a pending choice (`docs/principles.md` E4.2).
- The owner answers for the principles. Ask first, through the lead, only about:
  - a principle that is missing, conflicts with another or needs changing. Merge the cases that share a root and ask about the principle, not the cases;
  - whether evidence is strong enough (E3.2), and which of several maximal consistent sets to take (E4.1);
  - an act that cannot be undone or that outsiders see, such as a push to a branch not yet cleared, a release or an announcement.
- Lead with what could change the owner's decision. Show where observations differ from expectations and what the owner may have missed. Identify your own assumptions as yours. Approval covers the choice presented, including its scope.
- Tell collaborators what decision is open and what depends on it. When a finding changes the expected benefit, scope or next action, send the observation and its source while the choice is still open. Continue work that stands either way.
- The receiver of a brief or a report checks what it states against the tree and the session record before acting on it, and reads the decisive input, code or raw output firsthand. Check what actually ran before interpreting a zero. A rerun with the same filter cannot reveal what the filter left out.
- Record facts where they belong as they emerge. Keep original inputs and outputs reachable. When a result depends on a revision or a particular input, identify it alongside the result.
- Show what ran and where the result differed. Leave the design judgment to the reader.

## Task index

Before you start, read the guides for every part of your assignment. Return to this index when the work changes and read any newly relevant guides before proceeding. Your brief sets the limits on what you may run, change, push or merge.

| Work | Read |
|---|---|
| Check release priorities, brief a collaborator or accept work | [Coordination](skills/coordination.md) |
| Propose a design or survey real Godot projects | [Proposals and corpus surveys](skills/proposal.md) |
| Change code or tests, or deliver a branch | [Implementation and tests](skills/implementation.md) |
| Build, test or benchmark | [Builds and test runs](skills/build.md) |
| Prepare a commit | [Commits](skills/commits.md) |
| Merge an accepted branch | [Merge](skills/merge.md) |
| State a rule of the spec in Lean, compare the checker with one, or change what the spec means | [Statements of the spec](skills/statements.md) |
| Write specifications, documentation or agent instructions | [Documentation](skills/documentation.md) and [style](skills/doc-style.md) |
| Write for users, including release notes and changelog entries | [User-facing text](skills/user-text.md) |
| Generate English release documentation | [Translation and release checks](skills/spec-translation.md) |
| Review behavior or structure, or verify reported findings | [Review and triage](skills/review.md) |
| Record a recurring problem or change a Grey trigger | [Grey](skills/grey.md) |
| Scan a Godot release | [Upstream changes](skills/watch.md) |
| Review a project session against its original records | [Session review](skills/supervise.md) |

On the owner's laptop, also read the relevant files in the primary checkout. Public clones omit these files.

| Local work | Read |
|---|---|
| Run processes, use temporary files or take measurements | `local/run.md` |
| Build or compare timings | `local/build.md` |
| Commit on Windows | `local/commit.md` |
| Read CI runs | `local/ci.md` |
| Launch Codex | `local/codex.md` |
| Read the engine source, or locate tools, session records, corpus data or original results | `AGENTS.local.md` |
| Find private project files or maintain the lead's startup and handoff | `local/README.md` |
