# Briefs and acceptance

- Work on the current release's gating list first (`docs/architecture.md` §5, `BACKLOG.md`). When its acceptance measure stops moving, report that fact. Leave the step open and milestone proposals to the owner.
- Each minor release includes a simplification pass (guided by Mode C of `skills/review.md` and `BACKLOG.md`'s First) that unifies split concepts and removes debt without adding features.
- Brief another agent as a peer. Give the goal, constraints and concrete referents missing from the tree. Distinguish the problem from any proposed solution. Omit coaching, behavioral rules and personal opinions. Give the implementer the agreed design and its limits. For a language rule change, dispatch the implementation after the agreed spec change is committed.
- Checking a known claim and looking for what you missed need different briefs. The opening of [Review and triage](review.md) says what each one gives the reader and what it holds back.
- Brief the author of a statement of the spec by [Statements of the spec](statements.md): what they may read, a checkout without the checker, and that known defects are kept from them.
- In a code review brief, name the mode in `skills/review.md`: A for behavior, B for one property across many entry points, C for structure. Upstream scans follow `skills/watch.md`, and session reviews `skills/supervise.md`.
- Read the report and branch diff. Check code and text from other models against the project instructions as well as for correctness. Handle findings by [分诊](review.md#分诊), which also says when an independent check is needed and who may do it. Have the implementer fix them on the branch.
- Ask of every reported run what it tests independently and what it cannot notice ([Tests](implementation.md#tests)), and pass both on to the owner with the number.
- Check the applicable CI runs before accepting the result. Distinguish a skipped workflow from a pass. Name any checks still pending.
