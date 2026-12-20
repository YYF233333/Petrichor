/-
What the soundness of Core-K admission states, apart from its proof
(`CoreK/Proof/Soundness.lean`): the conditions of a call from outside, and what
a frame holds when it reaches an `end`.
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
The frame starts with the holdings λ takes. -/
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
