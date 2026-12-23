import Basis.Determined
import Basis.EngineInfer

/- What types follow from the place or from the parts (03 §3.2). -/

namespace Basis
open Types

/-- A key is a name before `=`, or a text before `:`. -/
inductive KeyForm where
  | name | text
  deriving DecidableEq

/-- What the literal itself allows: the key is a text of either kind, and one in quotes before `:` has the type that it has everywhere. -/
def KeyBase (r : KeyForm → Builtin) : Prop := (∀ k, r k = .string ∨ r k = .stringName) ∧ r .text = .string

/-- The type of a key that no target says (03 §3.2.1). -/
def keyRule : KeyForm → Builtin := fun _ => .string

def textKeys : Choice KeyForm Builtin KeyBase where
  what := "Without a target the key of {a = 1} is a String, so that {a = 1} and {\"a\": 1} have one type. GDScript infers a bare Dictionary, so there is nothing to follow."
  reopen := "Godot infers a typed dictionary from a literal"
  taken := keyRule
  other | .name => .stringName | .text => .string
  taken_meets := ⟨fun _ => .inl rfl, rfl⟩
  other_meets := ⟨fun | .name => .inr rfl | .text => .inl rfl, rfl⟩
  source
    | .name => "func f() -> int:\n\tvar d := {a = 1}\n\tvar e: Dictionary[String, int] = d\n\treturn e.size()\n"
    | .text => "func f() -> int:\n\tvar d := {\"a\": 1}\n\tvar e: Dictionary[String, int] = d\n\treturn e.size()\n"
  example_ := .name
  apart := by decide
  bears := [`Basis.keyRule]

/-- The base is `KeyBase` (one line) and the choice. -/
theorem key_determined : Determined KeyBase [⟨textKeys, id⟩] keyRule where
  holds := ⟨textKeys.taken_meets, by simp [Entry.Says, textKeys]⟩
  only r p c := by
    have n : r .name = .string := c _ (.head _) .name (by decide)
    funext k
    cases k with
    | name => exact n
    | text => exact p.2
  needed i l := by
    obtain rfl : i = 0 := by simpa using l
    refine ⟨textKeys.other, textKeys.other_meets, fun j e h n => ?_, fun e => textKeys.apart (congrFun e _).symm⟩
    cases j with
    | zero => exact (n rfl).elim
    | succ => simp at h

end Basis
