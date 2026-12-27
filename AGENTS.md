# Petrichor

Petrichor compiles typed Godot scripts in Lean and runs them through a C++ GDExtension. Work in the checkout and branch named by your assignment. Check the base and local changes first. The 0.6 rebuild is awaiting acceptance. In older guides, `dev` means the rebuild line. Use the actual checkout for its branch and `SConstruct` for its target.

## Start with your task

A dispatched brief includes your role. Follow it directly. Otherwise pick the matching row below. Read additional guides when the work reaches them. A guide or a review document cannot authorize a write, delegation, merge, push or release.

| When you need to | Open |
|---|---|
| Plan, assign, accept or change priorities | [Lead](skills/coordination.md) |
| Work in a pair without a generated brief | [Writer](skills/pair/writer.md) or [Reviewer](skills/pair/reviewer.md) |
| Test a combined candidate or check omissions | [Integration](skills/pair/integration.md) or [Gap review](skills/pair/gaps.md) |
| Change code or tests | [Implementation](skills/implementation.md) |
| Run a build, test or measurement | [Builds](skills/build.md) |
| Commit your work or land accepted branches | [Commit](skills/commits.md) or [Merge](skills/merge.md) |
| Investigate a report, review code or review a session | [Review and triage](skills/review.md) or [Session review](skills/supervise.md) |
| Propose a design, survey games or check an engine release | [Proposals](skills/proposal.md) or [Upstream](skills/watch.md) |
| Formalize a rule, compare readings or change semantics | [Spec statements](skills/statements.md) before reading any implementation |
| Write docs, instructions, release text or translations | [Documentation](skills/documentation.md), then [user text](skills/user-text.md) or [translation](skills/spec-translation.md) if applicable |
| Record a recurring problem or change a failure hint | [Grey](skills/grey.md) |

Machine-specific commands, when needed, come from the brief or the local checkout’s `local/README.md`. Public clones need neither a private handoff nor a session hook.

## Shared ground

- The [Lean specification](lean/Basis/README.md) defines the language. Use the [Chinese account](docs/spec/README.md) and examples to identify gaps. Apply the [numbered principles](docs/principles.md) and established choices. Change a rule separately before implementing a different meaning.
- Check engine behavior at the revision pinned in [engine facts](docs/engine-facts.md). Cite that revision and `path:line` when recording a fact.
- Follow one real input to the decision and its consumers. Keep a single authority for each fact. Escalate a missing or conflicting premise with the smallest distinguishing input.
- Give the next reader the outcome, evidence and limits they need. Verify the original input and what actually ran. Flag a changed premise while it can still affect the decision.
