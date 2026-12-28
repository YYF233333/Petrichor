# Implementation

1. Read the clause that the task names in `docs/spec/`, and the cases that cite it in `tests/cases/`. Work out from them what each input gives.
2. Make the change. [Builds and test runs](build.md) says what to observe first for each kind of change.
3. Hand over a [commit](commits.md), the inputs that show the change with their output before and after, and what is still open.

## The change

- Work within the assigned paths. Fix nearby cheap defects, including stale instructions. When a clean fix needs a structural change beyond the brief, bring the affected interface and a distinguishing example to the lead first. Report user documentation needs with the change.
- For repeatable checks use the existing hooks and CI (`tools/pre-commit-config.yaml`).
- Keep only real complexity (`docs/principles.md` E3.1):
  - Remove dead paths, duplicated rules, single-use abstractions, unused generality and checks for impossible states. Replace a rare, hard-to-test fallback with a definite error where one would do.
  - Restructure to unify split concepts or entry points, narrow mutable state, remove code or make it easier to find.
  - Let the engine compute what it defines; keep any repeated engine behavior in step by construction or a check.
  - Look for an existing helper in the repository, standard library or dependencies before writing a general-purpose one.
  - Default to no comment. Express a constraint with a type, a shared definition, a proof or a check where someone can act on the result ([Grey](grey.md)). Keep a brief explanation when the reader still needs an external fact or a reason the code cannot show. Preserve licenses and machine inputs such as expected messages and audited citations.
  - Correct misleading instructions promptly. Remove redundant comments as you work on the surrounding code. Aim for comments on fewer than 10% of new or changed nonblank source lines. The pre-commit check reports the share across the staged change without blocking it. Run `python -B tools/comment_share.py --all` for the current tree. The estimate covers Lean, C/C++ and Python in `lean/`, `src/` and `tools/`.
- Repair a rule and not an example (`docs/principles.md` E3.3). Find every place where the rule applies, bring them to one, and name in the commit which others had it wrong.

- In the compiler, Check decides behavior once. Build consumes that decision. Keep representation optimizations separate from semantics. Check both the producer and the consumer, including the corresponding headers. A Lean proof answers only its stated question.
- For host binding changes, trace additions in [binding metadata](../src/compiler/binding_metadata.txt) to the pinned engine and [§6.2](../docs/spec/06-godot-and-project.md). Preserve the evidence for ranges the dumped API omits. Exercise a version switch when changing shared generated rows.

## Tests

- Derive tests from the spec, the engine and real code, not from the implementation (architecture §3). Keep a test only when it protects a spec rule or real script defect that no other test covers and is worth its run time and upkeep. Remove tests of engine behavior, implementation details or duplicates.
- Run each new test on the commit before the change it covers, and show in the report that it fails there at the check it adds. This distinguishes the versions. The spec or the engine justifies the expectation.
- Report a run by what it can show. A green run is not a proof that the change is right.
  - Keep two numbers apart: how many checks ran (assertions, random programs, spellings of one scene), and how many independent points they test. A point is a rule or mechanism that can be wrong while the others hold, and that the run would then notice. Name the points, or say what they are counted by, such as the clauses that the cases cite.
  - Say where each expectation comes from: worked out from the spec, the engine, a GDScript twin, or an earlier output of the same code. The last one shows a change and not a mistake.
  - Put two numbers side by side only when the same test counted the same set on two named commits. Otherwise give the new number alone and say why there is no earlier one. Report the results that speak against the change with the others, and say what a number stands in for: "admitted" is not "runs right".
  - Say what the run cannot notice: what was skipped or is not written yet, what the expectation shares with the code, and the platform, sizes, orders and states that it did not try.
