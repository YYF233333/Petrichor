/-
What a function that is a rule gives: its answer, the clause that the source goes against and where, or the form that it has no answer for.
-/
import Meaning.Verify

namespace Meaning

/-- §1.4.2 `node` is a number of the source's tree. `refused` says that the language refuses the source, unless a reading had a part in it:
then it says that this reading is none (`Why.misread`). -/
inductive J (α : Type) where
  | is (a : α)
  | refused (rule : String) (node : UInt32)
  | unsettled (form : String) (node : UInt32)
  deriving Repr, Inhabited

namespace J
variable {α β : Type}

/-- §1.4.2 What rests on one answer. -/
def bind : J α → (α → J β) → J β
  | .is a, f => f a
  | .refused r n, _ => .refused r n
  | .unsettled w n, _ => .unsettled w n

/-- §1.4.2 -/
def map (f : α → β) : J α → J β
  | .is a => .is (f a)
  | .refused r n => .refused r n
  | .unsettled w n => .unsettled w n

/-- §1.4.2 Two parts of one program: what the language refuses in one it refuses whatever the other is. -/
def both : J α → J β → J (α × β)
  | .is a, .is b => .is (a, b)
  | .refused r n, _ => .refused r n
  | _, .refused r n => .refused r n
  | .unsettled w n, _ => .unsettled w n
  | _, .unsettled w n => .unsettled w n

/-- §1.4.2 -/
def all : List (J α) → J (List α)
  | [] => .is []
  | x :: xs => (x.both (all xs)).map fun (a, as) => a :: as

/-- §1.4.2 What the rest of the program sees where there is no answer. The missing answer is a lack of its own (`Judge.lack`). -/
def or (a : α) : J α → α
  | .is b => b
  | _ => a

/-- §1.4.2 -/
def toOption : J α → Option α
  | .is a => some a
  | _ => none

end J
end Meaning
