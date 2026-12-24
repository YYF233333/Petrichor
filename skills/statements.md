# Statements of the spec in Lean

A Lean statement defines a rule of the language, such as a relation on types, what counts as a valid answer from the checker, or the meaning of a program. Compare the checker with it by proof or by running both on many programs. The comparison can miss an error shared by both. Keep the statement small enough to read and independent of the checker.

What the rules themselves rest on, such as principles, choices and answers of Godot, stands clause by clause in [lean/Basis](../lean/Basis/README.md).

## Four readings

A misreading that one reading makes can show where another reads differently. That needs an input that both were tried on, so four readings lower the risk and do not exclude it: two that share a wrong relation, and two that never met the input, let it through. Each reading has an author of its own.

| Reading | Reads | Does not read |
|---|---|---|
| the checker, `lean/Front/Check` | everything | |
| the statement | `docs/spec`, `docs/engine-facts.md`, the relations in `lean/Types`, Core-E's syntax and semantics | the checker, its commit messages, reports on its defects |
| the cases, `tests/cases` | `docs/spec` | what the checker or the statement gives |
| the review, by a model of another maker | the statement and `docs/spec` | the authors' reasons |

- Give the author of a statement a checkout without `lean/Front/Check` (`git sparse-checkout`). Tell them that defects of the checker are known and will be used to test the statement, and not which ones.
- A statement that runs gives the results of the cases first. Only then may it judge the checker.
- Where the spec says that Godot does the same, a GDScript twin that runs in Godot is one more reading.
- Where two readings differ, take it that the spec allows both until its text shows otherwise. Settle it in the spec. Do not adjust one side until both agree.

## A verifier checks and does not search

The checker hands over its answer: at each node the type, the operation and the conversions that it chose. The verifier says of each whether the rules allow it.

| The verifier's | Not the verifier's |
|---|---|
| which conversions a place allows | where a type is inferred from |
| that the chosen candidate fits and that none in the table is better, each looked at once | how the candidates are found |
| that a name's declaration can be seen and may be used | texts, places, recovery and completion |
| that a fact holds on each way into a place where ways meet | how the fact was found |
| that the answer without its additions is the source: nothing lost, nothing twice | whether a table is right |

Three stops:

1. Each rule names its clause in the spec. One that cannot is not written.
2. Where a rule would search, backtrack or infer, stop and let the checker hand over more.
3. Report when the verifier needs more than 4,000 lines of human review. Include
   all definitions that decide whether a tree is allowed. Show shared rules,
   evaluation, evidence and proofs separately, including any dependencies of
   static checking on evaluation. A proof must state which obligation it discharges.

**Acceptance means that the source is a legal program and the tree is its meaning.** For a source that the language refuses, no tree passes. That a verifier accepts right trees says nothing by itself: one that ignores the source accepts them too. So its share of accepted programs decides nothing. Three trials do:

- The source stays and the tree changes. At each node every other type, operation, conversion and declaration that could be claimed there is refused.
- The tree stays and only the source changes: each field of each node by itself, declarations and written types included. The nodes keep their numbers, since a shifted number is refused for the wrong reason. A refusal counts where it stands at the node that changed.
- Both change alike, so that they still agree, into a program that is an error whatever stands around it, such as a name that nothing declares. Every claim that the tree could make there is refused.

Report all three by the kind of change. A change that is accepted is a hole, or it stands on a list with the clause that makes it mean the same, as with parentheses. Whoever writes the trials does not write the verifier.

**A rule looks at what is claimed.** "Local number `x` is named `n`, and no later one is" has no case for "not found". A search has one, and a default there (an index past the end, a subtraction that stops at zero, `getD`) turns nothing into something.

**A local rule can compute its answer.** When the source, declarations and facts
already established determine a result, use the same rule wherever it is needed.
Give the clause for every default. Where the rule needs a choice, the checker
supplies the candidate and the rule checks it against all alternatives allowed
by the source. A missing premise leaves that question open.

**Check a candidate against the whole source.** `Meaning.Program.report` lists both
violations and parts outside the verifier's coverage. `Report.accepted` requires
both lists to be empty. Independent cases, Godot comparisons, deliberate changes
and review test whether the rules themselves have the intended meaning.

**A source error needs evidence that no legal reading exists.** State why the
relevant premises hold for every reading. A rejected candidate, absent candidate
or incomplete check establishes no such conclusion. A negative case also needs
the expected clause and source position, no unrelated report and an accepted
control with the error removed.

A table is data. A missing line makes a wrong choice look like the best one, which no rule can notice. Compare the finite set with the engine, each function with each type, and list with its sentence what the spec has otherwise on purpose.

## When the spec changes

The Lean specification defines the language (E5.1). Keep its Chinese account and the cases aligned with it. Where formalization is still open, use the text and examples to recover the intended rule and report the gap. A convention chosen under E4.2 binds the checker just as a derived rule does.

- **Tied both ways.** Each definition of a statement names its clause and the fingerprint of the text that it was written from. A clause whose text has changed fails the build until its definitions are confirmed. A clause without a definition stands in a list with the reason. A definition without a clause does not exist.
- **A change of meaning brings a case that tells the old from the new.** The author of the cases works it out from the new text, not whoever changes the statement. It fails on the old statement. A change of wording leaves the result of every case as it was.
- **One rule at a time.** `tests/cases/index.py` names the cases of each rule that reads differently. `--accept RULE WHY` takes one rule: WHY says which cases were worked out anew, or that only the wording changed, and stands behind the rule in rules.txt. The commit says the same.
- **What is behind is listed.** Clauses that the spec has and a statement does not follow yet are printed with every run. The list is empty before a release.

## What this does not find

- All readers took the text as it stands, and the text is not what the owner meant. Only use shows that.
- A misreading in `lean/Types`, which the checker and the verifier share. The cases and the review look there.
- Mistakes behind Core-E: the lowering and admission have their own theorems, and the run time in C++ its tests.
