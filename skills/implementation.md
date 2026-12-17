# Implementation

- Work on the branch named in the brief, in the shared tree or the specified clone. Until the lead accepts that work, push only to the named branch. Report as soon as you push, without waiting for CI. Stop there unless the brief also assigns the next step. List the changes needed in user guides for the documentation author. Leave the guides to that author.
- Slow iteration is worse than more bugs. Push work into real use and stop repeating checks for uses that do not exist yet. Fix a small gap or make a cheap fix in the area at hand now, and clean up debt in touched code. If a clean change needs a structural adjustment first, pause and propose it.
- Prefer a design that rules out the error at its source. For repeatable checks use the existing hooks and CI (`tools/pre-commit-config.yaml`).
- Keep only real complexity (`AGENTS.md`, Design):
  - Remove dead paths, duplicated rules, single-use abstractions, unused generality and checks for impossible states. Replace a rare, hard-to-test fallback with a definite error where one would do.
  - Restructure to unify split concepts or entry points, narrow mutable state, remove code or make it easier to find.
  - Let the engine compute what it defines; keep any repeated engine behavior in step by construction or a check.
  - Look for an existing helper in the repository, standard library or dependencies before writing a general-purpose one.
  - Write no comment that the code is understood without.

## Tests

- Derive tests from the spec, the engine and real code, not from the implementation (architecture §3). Keep a test only when it protects a spec rule or real script defect that no other test covers and is worth its run time and upkeep. Remove tests of engine behavior, implementation details or duplicates.
- Run each new test on the commit before the change it covers, and show in the report that it fails there at the check it adds. This distinguishes the versions. The spec or the engine justifies the expectation.
