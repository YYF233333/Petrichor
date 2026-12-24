/-
The forms that the proofs are about, as propositions, and that `Judge.covered` tells them.
-/
import Meaning.Judge.Covered

namespace Meaning.Proof
open SyntaxKinds (BinaryOp)

mutual

/-- The forms that the theorem is about. -/
def Small : Syntax.Expr → Prop
  | .literal .. => True
  | .paren _ e | .unary _ _ e => Small e
  | .binary _ e es => Small e ∧ SmallOps es
  | .postfix _ (.name ..) [.call _ args] => SmallArgs args
  | _ => False

def SmallOps : List (BinaryOp × Syntax.Expr) → Prop
  | [] => True
  | (_, e) :: es => Small e ∧ SmallOps es

def SmallArgs : List Syntax.Arg → Prop
  | [] => True
  | .value e :: es | .named _ _ e :: es => Small e ∧ SmallArgs es

end

/-- What the list of the engine's names has to say. No proof reads `engine.txt`: `Judge.coveredFile` does. -/
def Listed : Prop := isPreset "print" ∧ isPreset "str"

/-- The statements that the theorem is about. -/
def SmallStmt : Syntax.Stmt → Prop
  | .expr _ e | .return_ _ (some e) => Small e
  | .return_ _ none | .pass _ => True
  | _ => False

/-- The functions that the theorem is about. The annotations of the slice are left out, as they say nothing of a body. -/
def SmallItem : Syntax.Item → Prop
  | .func _ none _ _ _ _ _ _ _ body => ∀ l ss, body = some (.present l ss) → ∀ s ∈ ss, SmallStmt s
  | _ => False

mutual

theorem small_of : ∀ e : Syntax.Expr, Judge.covered e = true → Small e
  | .literal .., _ => trivial
  | .paren _ e, h | .unary _ _ e, h => small_of e h
  | .binary _ e es, h => let h := Bool.and_eq_true_iff.mp h; ⟨small_of e h.1, small_ops_of es h.2⟩
  | .postfix _ (.name ..) [.call _ args], h => small_args_of args h

theorem small_ops_of : ∀ es : List (BinaryOp × Syntax.Expr), Judge.coveredOps es = true → SmallOps es
  | [], _ => trivial
  | (_, e) :: es, h => let h := Bool.and_eq_true_iff.mp h; ⟨small_of e h.1, small_ops_of es h.2⟩

theorem small_args_of : ∀ es : List Syntax.Arg, Judge.coveredArgs es = true → SmallArgs es
  | [], _ => trivial
  | .value e :: es, h | .named _ _ e :: es, h => let h := Bool.and_eq_true_iff.mp h; ⟨small_of e h.1, small_args_of es h.2⟩

end

theorem small_stmt_of {s : Syntax.Stmt} (h : Judge.coveredStmt s = true) : SmallStmt s := by
  unfold Judge.coveredStmt at h
  split at h <;> first | exact small_of _ h | trivial | cases h

theorem small_item_of {i : Syntax.Item} (h : Judge.coveredItem i = true) : SmallItem i := by
  unfold Judge.coveredItem at h
  split at h
  · intro l ss e s m
    cases e
    exact small_stmt_of (List.all_eq_true.mp h s m)
  · rename_i no
    intro l ss e
    subst e
    exact (no _ _ rfl).elim
  · cases h

end Meaning.Proof
