module

public import Front.Decls
import all Front.Decls

public section

/-! `nativeBase` is the first class of the engine on the way up. -/

namespace Front
open Types

theorem native_unique {H : Hier} {c : ClassRef} {m n : NameId} (a : NativeBase H c m) (b : NativeBase H c n) : m = n := by
  induction a with
  | engine => cases b; rfl
  | up h hb _ ih =>
    cases b with
    | up h' hb' b =>
      rw [h] at h'; cases h'
      rw [hb] at hb'; cases hb'
      exact ih b

theorem nativeFrom_ok {H : Hier} (s : Shaped H) (k : Nat) : ∀ {c : ClassRef} {e : ClassEntry}, H.cls? c = some e →
    e.depth ≤ k → NativeBase H c (nativeFrom H k c) := by
  induction k with
  | zero =>
    intro c e h l
    cases c with
    | engine n => exact .engine n
    | script d =>
      have root := (s.classes _ _ h).root
      cases hb : e.base with
      | none => have := root.mp hb; cases this
      | some b =>
        obtain ⟨_, _, _, lt⟩ := (s.classes _ _ h).base b hb
        omega
  | succ k ih =>
    intro c e h l
    cases c with
    | engine n => exact .engine n
    | script d =>
      cases hb : e.base with
      | none => have := (s.classes _ _ h).root.mp hb; cases this
      | some b =>
        obtain ⟨_, x, hx, lt⟩ := (s.classes _ _ h).base b hb
        simp only [nativeFrom, h, Option.bind_some, hb]
        exact .up h hb (ih hx (by omega))

/-- `nativeBase` finds the one there is, for every class that is declared. -/
theorem nativeBase_iff {H : Hier} (s : Shaped H) {c : ClassRef} (h : (H.cls? c).isSome = true) (n : NameId) :
    NativeBase H c n ↔ nativeBase H c = n := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  have := nativeFrom_ok s e.depth he (Nat.le_refl _)
  have eq : nativeBase H c = nativeFrom H e.depth c := by simp [nativeBase, he]
  exact ⟨fun a => by rw [eq]; exact native_unique this a, fun a => by rw [← a, eq]; exact this⟩

end Front
