/-
What is proved of one function of `Meaning.Judge`: its answer is the only tree of the source without a breach, and where it refuses the source
there is none. That the answer itself has none, the verifier sees each time (`accepted_means`).
-/
import Meaning.Proof.Body

namespace Meaning.Proof
open Types (Ty)

/-- `ok` is what a tree without a breach has. -/
def Sound {α : Type} (ok : α → Prop) (j : J α) : Prop :=
  match j with
  | .is a => ∀ b, ok b → b = a
  | .refused .. => ∀ b, ¬ ok b
  | .unsettled .. => True

theorem sound {α : Type} {ok : α → Prop} {j : J α} (h : ∀ b, ok b → Holds (· = b) j) : Sound ok j := by
  cases j with
  | is a => exact fun b k => (h b k).symm
  | refused => exact fun b k => h b k
  | unsettled => trivial

variable {f : Fill} {c d : Ctx}

/-- What stands for the expression `e`, where `want` is asked for or nothing is. -/
def Stands (f : Fill) (d : Ctx) (want : Option Ty) (e : Syntax.Expr) (t : Expr) : Prop :=
  Same (exprNode f.text e) (.chain 0 (t.links d.P.text d.root)) ∧ Clear (t.check d want)

theorem expression_sound (S : Sight f c d) {e : Syntax.Expr} (q : Judge.covered e) {want : Option Ty} : Sound (Stands f d want e) ((Judge.term f c e).build want) :=
  sound fun t h => by
    have := (fixed S e q).build want want t h.1 h.2 (.inl rfl)
    revert this
    cases (Judge.term f c e).build want <;> first | exact id | exact fun h => h.1

theorem literal_sound (S : Sight f c d) {l : Syntax.Loc} (n : l.id ≠ 0xFFFFFFFF) {v : Syntax.Literal} {want : Option Ty} :
    Sound (Stands f d want (.literal l v)) (Judge.literal c l.id v want) :=
  expression_sound S (e := .literal l v) (by simpa [Judge.covered, Judge.numberedNode] using n)

/-- A body of variables, assignments, expressions and `return`. -/
theorem body_sound {has : Types.NameId → Bool} (I : Inside f has c d) {ss : List Syntax.Stmt} (q : ss.all (Judge.coveredStmt has)) :
    Sound (fun ts => Sames (ss.map (stmtNode f.text)) (ts.map (Stmt.node d.P.text d.root)) ∧ Clear (checkBody d ts)) (Judge.body f c ss) :=
  sound fun ts h => body_only ss ts I q h.1 h.2

end Meaning.Proof
