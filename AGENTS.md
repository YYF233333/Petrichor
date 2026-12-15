# AGENTS.md

## Project

Petrichor is a statically typed scripting language for Godot that keeps GDScript's syntax, delivered as a GDExtension. The current development target is Godot 4.8. Check `DEFAULT_API` in the target checkout's `SConstruct` for its build default.

`docs/language-spec.zh.md` is the single source of truth for language rules. If a rule proves unworkable, change the spec in a separate commit. Never relax it in code.

Check engine behavior against the Godot source commit pinned in `docs/engine-facts.md`, which can differ from the build target. Cite the commit and `path:line` for every engine fact recorded.

## Design

- A design models facts it can name: lifetimes and aliasing, who can run code, the engine's behavior, measured costs, the code users write. Where the facts allow every option, taste decides, and the choice says so. How a fact bears on a choice stays open to argument at any time: a check can show that a fact's source changed, never that a choice still holds or no longer does.
- A restriction must prevent a wrong meaning or keep a later design open. Allow what has a determined meaning. Style belongs to lints. Refusing such code requires real code that meets it (a corpus count or migrated script), or it waits in `BACKLOG.md` as a question. Never restrict users or work around a design to save implementation work, and do not optimize for hypothetical needs (the goals of spec §1 and §13 are real).
- Each stage is part of the final design. A shortcut taken now must not show users behavior that the final design changes.
- Where unsure, provide the default and keep it consistent with the defaults around it. Consult `docs/tradeoffs.md` before deciding a similar case. Follow the [proposal guide](skills/proposal.md) before proposing a design or surveying real Godot projects.

## Writing (SCP)

Make every text self-contained for its reader, including replies, agent instructions and messages between agents. Start from what the reader knows and what they need to decide or do.

- Give each missing premise in full where the reader first needs it. Include facts that could change their decision, even if they would not know to ask for them.
- Leave out what the reader already knows, does not need or may not see. Keep drafting history, authorial intent and guesses about the reader out of instructions.
- Automatically give each role the instructions it always needs. Include material in shared startup documents only if everyone who receives it can use it.
- Anyone can question a premise. Keep the original sources available to authorized readers and supply omitted context on request within those limits.
- Write reports and internal docs for a developer who knows the repository but missed the discussion. State the trigger, mechanism and changed outcome.

## Workflow

- Fix ordinary defects by impact. A crash, memory corruption or a broken type guarantee on a legal script is never ordinary, however rare its path.
- Ask the owner first about:
  - what cannot be changed back compatibly: run-time meaning of legal code, stored formats and user-facing promises;
  - the roadmap (`docs/architecture.md` §5 and `BACKLOG.md`);
  - any new component, pass or process.
- Decide the rest yourself and list it in the report for the owner to overrule: cases settled by the spec, cases left open (as compile errors recorded as open questions) and details of an agreed design.
- Lead with what could change the owner's decision. Show where observations differ from expectations and what the owner may have missed. Identify your own assumptions as yours. Approval covers the choice presented, including its scope.
- Tell collaborators what decision is open and what depends on it. When a finding changes the expected benefit, scope or next action, send the observation and its source while the choice is still open. Continue work that stands either way.
- The receiver of a brief or a report checks what it states against the tree and the session record before acting on it, and reads the decisive input, code or raw output firsthand. Check what actually ran before interpreting a zero. A rerun with the same filter cannot reveal what the filter left out.
- Record facts where they belong as they emerge. Keep original inputs and outputs reachable. When a result depends on a revision or a particular input, identify it alongside the result.
- Show what ran and where the result differed. Leave the design judgment to the reader.

[Coordination](skills/coordination.md) covers release priorities, briefs and acceptance. Project instructions are grouped by [implementation](skills/implementation.md), [builds](skills/build.md), [commits](skills/commits.md), [merges](skills/merge.md), [documentation](skills/documentation.md) and [review](skills/review.md).
