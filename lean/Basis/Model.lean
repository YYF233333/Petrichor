import Basis.Convert
import Basis.Stands
import Basis.Whole
import Basis.EngineTypes
import Basis.EngineConvert
import Basis.EngineCrossing
import Basis.EngineLexical
import Basis.EngineRanks
import Basis.EngineAble
import Basis.EngineInfer
import Basis.EngineOps
import Basis.EngineKeys
import Basis.EngineContainers
import Basis.EngineEvaluation
import Basis.EngineLifecycle
import Basis.EngineTasks
import Basis.EngineMatch
import Basis.EngineConstruct
import Basis.Test

/-
All premises together can hold: an engine, inside of Lean, that gives every
answer that was recorded and meets what is supposed. Without it a theorem from
premises that exclude each other would say nothing.
-/

namespace Basis
open Lean Elab Command Term Meta
open Types (Builtin)

/-- Defines `scriptAnswer`, the recorded answer to each script that a premise speaks of. -/
elab "answers_of_scripts" : command => do
  let all := ((premises.getState (← getEnv)).flatMap (·.scripts)).qsort (·.1 < ·.1)
  for (a, b) in all.zip (all.extract 1 all.size) do
    if a.1 == b.1 then throwError "two scripts have the number {a.1}"
  let rec tree (lo hi fuel : Nat) : CommandElabM Term := do
    match fuel, all[lo]? with
    | fuel + 1, some (n, out) =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        let some (m, _) := all[mid]? | return Syntax.mkStrLit ""
        let below ← tree lo mid fuel
        let above ← tree mid hi fuel
        `(if $(mkIdent `n) < $(Syntax.mkNumLit (toString m)) then $below else $above)
      else `(if $(mkIdent `n) = $(Syntax.mkNumLit (toString n)) then $(Syntax.mkStrLit out) else "")
    | _, _ => return Syntax.mkStrLit ""
  let body ← tree 0 all.size 64
  elabCommand (← `(def $(mkIdent `scriptAnswer) ($(mkIdent `n) : Nat) : String := $body))

answers_of_scripts

/-- An engine as a function. -/
def answer : Question → String
  | .script n _ => scriptAnswer n
  | .takes s t => takesAnswer (s, t)
  | .makes s t => makesAnswer (s, t)
  | .loses s t _ _ => if s ≠ .bool ∧ (s, t) ∈ losses.map (·.types) then "true" else "false"
  | .copies .. => "true"
  | .tries .. => "0 lost"
  | .compares .. => ""
  | .stands s t => if s.same t || s.unproved t then "compiles" else "refused"
  | .writes _ => "true"

namespace Model

theorem Takes : Takes answer := ⟨fun _ _ => rfl⟩
theorem Godot.Constructs : Godot.Constructs answer := ⟨fun _ _ => rfl⟩
theorem Loses : Loses answer := ⟨by decide +kernel⟩
theorem Copies : Copies answer := ⟨fun _ _ => rfl⟩
theorem BoolKept : BoolKept answer := ⟨by decide +kernel⟩
theorem Writes : Writes answer := ⟨fun _ _ => rfl⟩
theorem Godot.EditedRoot : Godot.EditedRoot answer := ⟨by decide +kernel⟩
theorem Godot.OverPairs : Godot.OverPairs answer := ⟨fun _ _ => rfl⟩
theorem Kept : Kept answer := ⟨fun p m a b => by
  have : ∀ p ∈ kept, answer (.loses p.1 p.2 a b) = "false" := by
    have no : ∀ p ∈ kept, ¬ (p.1 ≠ .bool ∧ (p.1, p.2) ∈ losses.map (·.types)) := by decide +kernel
    exact fun p m => ite_eq_right (no p m)
  rw [this p m]; decide⟩

end Model

/-- `together Name`: states that some `gives` meets every premise that is registered, and proves it by `answer`. The proof for a
premise is the theorem of its name in `Model`, or else computing. -/
elab "together " id:ident : command => liftTermElabM do
  let all := premises.getState (← getEnv)
  let engine ← mkArrow (Lean.mkConst ``Question) (Lean.mkConst ``String)
  let model := Lean.mkConst ``answer
  let parts ← all.mapM fun p => do
    let says := mkApp (Lean.mkConst p.name) model
    let own := `Basis.Model ++ p.name.replacePrefix `Basis .anonymous
    if (← getEnv).contains own then return (says, Lean.mkConst own)
    let proof ← elabTermEnsuringType (← `(⟨by first | rfl | decide +kernel⟩)) says
    synthesizeSyntheticMVarsNoPostponing
    return (says, ← instantiateMVars proof)
  let rec both (parts : Array (Expr × Expr)) (fuel : Nat) : MetaM (Expr × Expr) := do
    match fuel, parts with
    | _, #[one] => return one
    | fuel + 1, _ =>
      let mid := parts.size / 2
      let (s, p) ← both (parts.extract 0 mid) fuel
      let (t, q) ← both (parts.extract mid parts.size) fuel
      return (mkAnd s t, mkApp4 (Lean.mkConst ``And.intro) s t p q)
    | _, _ => throwError "no premise"
  let (says, proof) ← both parts 64
  let body ← withLocalDeclD `gives engine fun g => mkLambdaFVars #[g] (says.replace fun e => if e == model then some g else none)
  let u ← getLevel engine
  let type := mkApp2 (Lean.mkConst ``Exists [u]) engine body
  let value := mkApp4 (Lean.mkConst ``Exists.intro [u]) engine body model proof
  addDecl (.thmDecl { name := (`Basis).append id.getId, levelParams := [], type := type, value := value })

-- **The premises can hold together.**
together premises_together

/-! Examples of theorems about the engine, which take the engine from here. -/

theorem table_met : Types.Widens SpecAudit.H (.builtin .bool) (.builtin .int) ↔ Rule answer
    (fun p => (rounds Model.Takes Model.Loses).taken p || (tidies Model.Takes Model.Loses).taken p) (truthsApart Model.Takes Model.BoolKept).taken .bool .int :=
  table_derived Model.Takes Model.Loses Model.Copies Model.BoolKept Model.Kept (by decide)
met table_derived by table_met

theorem conv_meant_met : (∃ k, Types.Conv SpecAudit.H [] {} SpecAudit.int (.option SpecAudit.flt) k) ↔
    Meant answer SpecAudit.H Excused False {} SpecAudit.int (.option SpecAudit.flt) :=
  conv_meant Model.Takes Model.Loses Model.Copies Model.BoolKept Model.Kept (.builtin _)
met conv_meant by conv_meant_met

theorem stands_met : Types.Enters SpecAudit.H [] (Tried.enum false).ty (Tried.own .int).ty :=
  (stands_derived Model.Godot.OverPairs (.enum false, .own .int) (by decide +kernel)).mpr
    ⟨rfl, assigned (tried_native _).1 ((enters_tried _ _).mpr rfl)⟩
met stands_derived by stands_met

end Basis
