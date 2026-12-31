# Implementation

1. Read the clause that the task names in `docs/spec/`, and the cases that cite it in `tests/cases/`. Work out from them what each input gives.
2. Make the change. [Builds and test runs](build.md) says what to observe first for each kind of change.
3. Hand over the change, the inputs that show the change with their output before and after, and what is still open.

Where a clean fix reaches beyond the task, bring the lead the affected interface and an example that shows the difference.

## About this code

- Check decides behavior once, and Build consumes that decision. A change to what crosses between Lean and C++ has a producer, a consumer and their headers.
- A host binding added to [binding metadata](../src/compiler/binding_metadata.txt) is traced to the pinned engine and [§6.2](../docs/spec/06-godot-and-project.md), with the evidence for ranges that the dumped API omits. A change to shared generated rows is tried with two API versions.
- Comment only when the code cannot explain why. The pre-commit check reports the share of comments. New code aims below 10%.

## Tests

- An expectation comes from the spec, the engine or real code. A test stays when it protects a rule or a real defect that no other test covers.
- A new test fails on the commit before the change, at the check that it adds.
- The report says what ran, where the expectations come from, and what the run could not notice.
