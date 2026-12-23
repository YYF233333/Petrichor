/-
What the soundness of Core-K admission states, apart from its proof
(`CoreK/Proof/Soundness.lean`): the conditions of a call from outside, and what
a frame holds when it reaches an `end`.

What it does not state. The semantics goes on where one of these happens, so the
theorem would not show a mistake that `check` made there:
- An `Unowned` is used after its object has gone, also one viewed from a value
  that the frame held and has released. The preconditions of Σ's rows guard that.
- An argument, a stored value or a result is of another type than Σ says. The
  invariant of the proof has the types of all variables (`EnvOk`).
- A `park` or an `end stop` runs in `sync(i)`, or a `park` outside a task. A `call`
  enters a final entry, or one that does not accept the context. An entry gives a
  `Ctx` as its result.
- A block uses a variable that its contract does not list. The value is there.
- A value of a type that contains itself is never released. Nothing in the value
  is counted, though an executor keeps it in memory of its own.

CoreK/Check.lean lists who keeps each clause of §8.2.3, those that no rule looks at
too.
-/
import CoreK.Semantics

namespace CoreK

/-- A `Ctx` value is context `x`; other values are not contexts. -/
def Value.inCtx (x : ExecCtx) : Value → Bool
  | .ctx k _ => k == x
  | _ => true

/-- The call `eid(vs)` from outside meets the entry contract λ: the arguments
have its input types, the run is in a context λ accepts and every `Ctx`
argument is that context, and every slot holds a value of its content type.
The frame starts with the holdings λ takes.

What λ only borrows (`&A`) the caller keeps until the entry returns: in the
semantics that loan never ends (`Frame.lent`). A `call` does so by `inv2/moved`.
For an entry that the engine calls it is the adapter, which owns the arguments
until it has the result. A task borrows no input (`sigma/borrow`). -/
def Ready (p : Program) (eid : Nat) (vs : List Value) (store : Store) : Prop :=
  eid < p.entries.size ∧
  (∃ c, p.contractOf (p.entry eid).name = some c ∧ p.hasTys vs c.inputs.toList = true ∧
    ∃ x ∈ c.ctxs, vs.all (·.inCtx x) = true) ∧
  p.storeOk store

/-- The holdings a frame has when it reaches an `end`: exactly those the exit
gives with its results and those its `hand` list hands to the finisher. -/
def ExitClean (p : Program) (fr : Frame) : Prop :=
  let c := (p.contractOf (p.entry fr.entry).name).getD default
  match (fr.blk p).edge with
  | .endOk vals hand => ∃ vs x handed, evalAtoms fr.env vals.toList = some vs ∧
      x ∈ c.exits ∧ x.kind = .ok ∧ handOf fr hand = some handed ∧ (c.final = false → handed = []) ∧
      eraseAll fr.held (pickTokens vs (p.ownPos c.outputs) ++ handed) = some []
  | .endFault _ hand | .endStop _ hand => ∃ handed, handOf fr hand = some handed ∧ (c.final = false → handed = []) ∧
      eraseAll fr.held handed = some []
  | _ => True

end CoreK
