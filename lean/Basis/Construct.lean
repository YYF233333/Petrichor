import Basis.Whole
import Basis.EngineConstruct
import Types.Proof.Dec.Conv

/- What `T(e)` does: that Godot was asked about the rule itself, and what follows from it (03 §3.1.2). -/

namespace Basis
open Types

variable {H : Hier} {Δ : Env} {o : Origin}

theorem goes_iff (wf : Shaped H) (free : o.held = false) (s t : Types.Builtin) : (conv H Δ o (.builtin s) (.builtin t)).isSome = goes s t := by
  have w : (TyN.builtin s : Ty) ≠ .void → ShapedTy H Δ (.builtin s) := fun _ => .builtin _
  have own : (∃ k, conv H Δ o (.builtin s) (.builtin t) = some k) ↔ t = s ∨ Types.Widens H (.builtin s) (.builtin t) := by
    simpa only [conv_iff wf Δ o _ _ _ w] using own_goes (H := H) (Δ := Δ) free
  rw [Bool.eq_iff_iff, Option.isSome_iff_exists, own]
  simp only [goes, Bool.or_eq_true, decide_eq_true_eq]
  refine or_congr eq_comm ⟨fun h => by cases h <;> rfl, fun h => ?_⟩
  unfold Types.Conv.widens at h
  split at h <;> first | (rename_i a b; cases a; cases b; constructor) | (rename_i a _; cases a; done) | cases h

/-- Between two of the engine's own types the rule is `constructs`, for which Godot was asked about each pair (`Constructs`). -/
theorem constructs_is (wf : Shaped H) (free : o.held = false) (s t : Types.Builtin) : (construct H Δ o (.builtin s) (.builtin t)).isSome = constructs s t := by
  have w : (TyN.builtin s : Ty) ≠ .void → ShapedTy H Δ (.builtin s) := fun _ => .builtin _
  have g (u : Types.Builtin) := goes_iff (Δ := Δ) wf free s u
  unfold construct constructs
  simp only [reduceCtorEq, ↓reduceIte]
  split
  · rename_i same
    have e : s = t := by
      cases t <;> simp only [Ty.sameBare] at same <;> first | cases same | skip
      all_goals (cases s <;> first | rfl | cases same)
    subst e
    have enc : encodes H Δ o (.builtin s) = true := by
      refine (encodes_iff wf Δ o _ w).mpr ⟨?_, fun ps h => by cases h⟩
      cases s <;> first | exact has_yes (by simp) rfl | cases same
    simp [enc, goes]
  · have fits : (t.madeFrom.find? fun p => (conv H Δ o (.builtin s) (.builtin p)).isSome).isSome = t.madeFrom.any (goes s) := by
      rw [List.isSome_find?]; congr 1; funext u; exact g u
    rw [← g t, ← fits]
    split
    · rename_i e; simp [e]
    · rename_i e; simp [e]

theorem constructs_met : (construct SpecAudit.H [] {} (.builtin .string) (.builtin .int)).isSome = constructs .string .int := constructs_is SpecAudit.shaped rfl _ _
met constructs_is by constructs_met

/-- No class, interface or struct is made by `T(e)`: what stands behind the name decides, and not the argument. -/
theorem no_class {s t : Ty} (h : construct H Δ o s t ≠ none) : t = .variant ∨ (∃ b, t = .builtin b) ∨ ∃ e as, t = .enum_ e as ∧ H.isPlainEnum e = true := by
  cases t <;> first
    | exact .inl rfl
    | exact .inr (.inl ⟨_, rfl⟩)
    | exact absurd rfl h
    | skip
  rename_i e as
  refine .inr (.inr ⟨e, as, rfl, ?_⟩)
  cases p : H.isPlainEnum e
  · simp [construct, p] at h
  · rfl

/-- Where the assignment exists, writing `T(e)` does nothing else. Only `Array(xs)` of an array and `Dictionary(d)` of a dictionary encode. -/
theorem written_is_assigned {s : Ty} {b : Types.Builtin} {k : ConvKind} (c : conv H Δ o s (.builtin b) = some k) (nv : s ≠ .variant) (n : Ty.sameBare b s = false) :
    construct H Δ o s (.builtin b) = some (.assign k) := by
  simp [construct, nv, n, c]

theorem written_met : construct SpecAudit.H [] {} (.builtin .int) (.builtin .float) = some (.assign .widen) :=
  written_is_assigned ((conv_iff SpecAudit.shaped [] {} _ _ _ fun _ => .builtin _).mpr (.widen rfl .int)) (by simp) rfl
met written_is_assigned by written_met

theorem class_met : (.builtin .float : Ty) = .variant ∨ (∃ b, (.builtin .float : Ty) = .builtin b) ∨ ∃ e as, (.builtin .float : Ty) = .enum_ e as ∧ SpecAudit.H.isPlainEnum e = true :=
  no_class (Δ := []) (o := {}) (s := .builtin .int) (by rw [written_met]; simp)
met no_class by class_met

end Basis
