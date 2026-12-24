/-
What the verifier says where nothing is wrong: no breach, and at most something that lies outside of the slice.

A refusal is only one of the source if every tree has a breach. So the proofs begin at a tree without one, also where the verifier leaves something in it open.
-/
import Meaning.Verify

namespace Meaning.Proof

/-- §1.4.1.2a No breach. -/
def Clear (bs : List Breach) : Prop := ∀ b ∈ bs, b.rule = "outside"

variable {c : Ctx} {r : String} {l : At} {b o : Bool}

@[simp] theorem clear_nil : Clear [] := nofun
@[simp] theorem clear_append {a b : List Breach} : Clear (a ++ b) ↔ Clear a ∧ Clear b := by simp only [Clear, List.mem_append, or_imp, forall_and]
@[simp] theorem clear_flat {α : Type} {xs : List α} {f : α → List Breach} : Clear (xs.flatMap f) ↔ ∀ x ∈ xs, Clear (f x) := by
  simp only [Clear, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h x m b k => h b x m k, fun h b x m k => h x m b k⟩
@[simp] theorem clear_out : Clear (c.leftOut l) := by simp [Clear, Ctx.leftOut]
@[simp] theorem clear_need (n : r ≠ "outside") : Clear (c.need r l b) ↔ b = true := by cases b <;> simp [Ctx.need, Clear, n]
@[simp] theorem clear_unless (n : r ≠ "outside") : Clear (c.needUnless o r l b) ↔ b = true ∨ o = true := by
  cases b <;> cases o <;> simp [Ctx.needUnless, n]

theorem clear_filter {bs : List Breach} : (bs.partition (·.rule == "outside")).2 = [] ↔ Clear bs := by
  rw [List.partition_eq_filter_filter]
  simp [List.filter_eq_nil_iff, Clear]

end Meaning.Proof
