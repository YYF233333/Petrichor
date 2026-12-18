# AGENTS.md

## Project

Petrichor is a statically typed scripting language for Godot that keeps GDScript's syntax, delivered as a GDExtension. The current development target is Godot 4.8. Check `DEFAULT_API` in the target checkout's `SConstruct` for its build default.

`docs/language-spec.zh.md` is the single source of truth for language rules. If a rule proves unworkable, change the spec in a separate commit. Never relax it in code.

Check engine behavior against the Godot source commit pinned in `docs/engine-facts.md`, which can differ from the build target, never from memory. Cite the commit and `path:line` for every engine fact recorded.

## Design

- Code is a liability: keep only real complexity. For what that asks of code, see [Implementation](skills/implementation.md).
- Prefer a design that rules out the error at its source.
- When a language rule is hard to implement, question both the rule and the implementation design.
- A design models facts it can name: lifetimes and aliasing, who can run code, the engine's behavior, measured costs, the code users write. Where the facts allow every option, taste decides, and the choice says so. How a fact bears on a choice stays open to argument at any time: a check can show that a fact's source changed, never that a choice still holds or no longer does.
- A restriction must prevent a wrong meaning or keep a later design open. Allow what has a determined meaning. Style belongs to lints. Refusing such code requires real code that meets it (a corpus count or migrated script), or it waits as a question in spec §14.3. Never restrict users or work around a design to save implementation work, and do not optimize for hypothetical needs (the goals of spec §1 and §13 are real).
- Each stage is part of the final design. A shortcut taken now must not show users behavior that the final design changes.
- Where unsure, provide the default rather than refuse, and keep it consistent with the defaults around it. Consult `docs/tradeoffs.md` before deciding a similar case.

## Writing (SCP)

Make every text self-contained for its reader, including replies, agent instructions and messages between agents. Start from what the reader knows and what they need to decide or do.

- Give each missing premise in full where the reader first needs it. Include facts that could change their decision, even if they would not know to ask for them.
- Leave out what the reader already knows, does not need or may not see. Keep drafting history, authorial intent and guesses about the reader out of instructions.
- Keep shared startup documents useful to every reader. List task-specific instructions in the index below.
- Anyone can question a premise. Keep the original sources available to authorized readers and supply omitted context on request within those limits.
- Write reports and internal docs for a developer who knows the repository but missed the discussion. State the trigger, mechanism and changed outcome rather than attribution labels like "fixed state race" or "improved cache invalidation".

## Workflow

- Slow iteration is worse than more bugs. Push work into real use, and do not keep proving that nothing goes wrong in uses that do not exist yet; fix ordinary defects by impact. A crash, memory corruption or a broken type guarantee on a legal script is never ordinary, however rare its path. Fix a small gap or make a cheap fix in the area at hand now rather than deferring it, and clean up debt in touched code; when fitting a change cleanly requires a structural adjustment first, pause and propose it rather than patching around the existing shape.
- A behavioral defect stands on a reproduction that was run. To reject one, run the reproduction at the current commit or show the covering test.
- Ask the owner first about:
  - what cannot be changed back compatibly: run-time meaning of legal code, stored formats and user-facing promises;
  - the roadmap (`docs/architecture.md` §5 and `BACKLOG.md`);
  - any new component, pass or process.
- Decide the rest yourself and list it in the report for the owner to overrule: cases settled by the spec, cases left open (as compile errors recorded as open questions in spec §14.3) and details of an agreed design.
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
| Verify reported findings through isolated reproductions | `local/review-filter.md` |
| Locate tools, session records, corpus data or original results | `AGENTS.local.md` |
| Find private project files or maintain the lead's startup and handoff | `local/README.md` |
