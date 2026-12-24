# Statements of the spec in Lean

A statement says in Lean what the spec says: a relation on types, a verifier of what the checker decided, the meaning of a program. The checker is compared with it by proof, or by running both on many programs. That finds a difference which nobody thought of, but only if the statement is not wrong in the same way as the checker, stays small enough to be read, and follows the spec. The owner set these limits on 2026-12-23.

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
3. When what a person has to vouch for in the verifier passes 4,000 lines, stop and report to the lead (owner, 2026-12-24, to be set anew when the first package is handed back). That is `Verify`, `Rules`, `Slice` and `Source` in `lean/Meaning`, 2,572 lines at `ba7a1fed`, and each function of `Judge/` until what is asked of it below is proved and its answers go through the one entry. What reads a reading and fills it in is counted apart, as the verifier still takes or refuses the tree that comes of it. So are the evaluation, the reasons, the checks and what is only tried out.

**Acceptance means that the source is a legal program and the tree is its meaning.** For a source that the language refuses, no tree passes. That a verifier accepts right trees says nothing by itself: one that ignores the source accepts them too. So its share of accepted programs decides nothing. Three trials do:

- The source stays and the tree changes. At each node every other type, operation, conversion and declaration that could be claimed there is refused.
- The tree stays and only the source changes: each field of each node by itself, declarations and written types included. The nodes keep their numbers, since a shifted number is refused for the wrong reason. A refusal counts where it stands at the node that changed.
- Both change alike, so that they still agree, into a program that is an error whatever stands around it, such as a name that nothing declares. Every claim that the tree could make there is refused.

Report all three by the kind of change. A change that is accepted is a hole, or it stands on a list with the clause that makes it mean the same, as with parentheses. Whoever writes the trials does not write the verifier.

**A rule looks at what is claimed.** "Local number `x` is named `n`, and no later one is" has no case for "not found". A search has one, and a default there (an index past the end, a subtraction that stops at zero, `getD`) turns nothing into something.

**Or it is a function with three answers.** Where the source, the declarations and the parts already settled decide in one pass, without trying one candidate after another, the rule can be a function. It gives the answer, `refused` with the clause and the place, or `unsettled` with the form and the place. Only `refused` says that the language refuses the source. `unsettled` is neither accepted nor refused, and every run counts it. Where a rule would search, state the condition and let the reading give the answer. The rule lists the candidates from the source, never the reading.

- No default is silent. One that the spec sets names its clause beside it.
- Prove of each function, once: where it answers, the verifier takes no other answer, and where it refuses, none at all. That its answer is legal is not proved but checked: every program goes through the whole verifier, by one entry, and a theorem says of that entry that whatever it takes was accepted with nothing refused and nothing left outside. Without that entry the answer alone shows nothing: with no legal reading at all, a function that answers everything still gives the only answer.
- An answer that the verifier does not take, or does not cover, is no refusal of the source. It becomes one only by the theorem that no other answer can be taken.
- What such a function fills in and then checks is not checked. That it is right shows in cases that another author worked out, in Godot, in a mistake made on purpose that a check notices, and in the review.

**A program is refused** where the clause and the place are those of its mark, no reading at all passes (by such a function, or by a proof of its own), the same program without the mistake is accepted, and nothing else is reported. That one reading is refused, or that none was found, says nothing.

A table is data. A missing line makes a wrong choice look like the best one, which no rule can notice. Compare the finite set with the engine, each function with each type, and list with its sentence what the spec has otherwise on purpose.

## When the spec changes

The spec alone says what the language is. A statement follows it.

- **Tied both ways.** Each definition of a statement names its clause and the fingerprint of the text that it was written from. A clause whose text has changed fails the build until its definitions are confirmed. A clause without a definition stands in a list with the reason. A definition without a clause does not exist.
- **A change of meaning brings a case that tells the old from the new.** The author of the cases works it out from the new text, not whoever changes the statement. It fails on the old statement. A change of wording leaves the result of every case as it was.
- **One rule at a time.** `tests/cases/index.py` names the cases of each rule that reads differently. `--accept RULE WHY` takes one rule: WHY says which cases were worked out anew, or that only the wording changed, and stands behind the rule in rules.txt. The commit says the same.
- **What is behind is listed.** Clauses that the spec has and a statement does not follow yet are printed with every run. The list is empty before a release.

## What this does not find

- All readers took the text as it stands, and the text is not what the owner meant. Only use shows that.
- A misreading in `lean/Types`, which the checker and the verifier share. The cases and the review look there.
- Mistakes behind Core-E: the lowering and admission have their own theorems, and the run time in C++ its tests.
