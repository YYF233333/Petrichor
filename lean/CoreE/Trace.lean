/-
Core-K runs with the same events and the same kind of host as Core-E runs,
so that a Core-E program and its lowering can be compared step for step.
-/
module

public import CoreE.Semantics

public section

namespace CoreE
open CoreK

section
variable (p : Program)

/-- The event of the top frame's next step, known before the host answers. -/
def eventK (st : CoreK.State) : Option Event :=
  match st.status, st.stack with
  | .run, fr :: _ =>
    let blk := fr.blk p
    if h : fr.pc < blk.stmts.size then
      match blk.stmts[fr.pc] with
      | .load _ _ op args => (evalAtoms fr.env args.toList).map fun vs => .load op.ref vs (oldAt st.store (op.ref, vs))
      | .swap _ _ op args new =>
        match evalAtoms fr.env args.toList, new with
        | some vs, none => some (.swap op.ref vs none (oldAt st.store (op.ref, vs)))
        | some vs, some a => (evalAtom fr.env a).map fun v => .swap op.ref vs (some v) (oldAt st.store (op.ref, vs))
        | none, _ => none
      | .pure .. | .check .. => none
    else
      match blk.edge with
      | .ask o args _ _ => (evalAtoms fr.env args.toList).map (.ask o.ref ·)
      | .park a .. => (evalAtom fr.env a).map .park
      | _ => none
  | _, _ => none

/-- Whether the top frame's next step needs the host's answer. -/
def waitsK (st : CoreK.State) : Bool :=
  match st.status, st.stack with
  | .run, fr :: _ =>
    let blk := fr.blk p
    if fr.pc < blk.stmts.size then false
    else
      match blk.edge with
      | .ask .. | .park .. => true
      | _ => false
  | _, _ => false

def runK (host : THost) (fuel : Nat) (st : CoreK.State) : CoreK.State × List Event :=
  traced (step p) (eventK p) (waitsK p) (fun s => s.status matches .run) host fuel (st, [])

end

end CoreE
