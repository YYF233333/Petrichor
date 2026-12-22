import SpecAudit.Project

/-
The sample project has a legal shape: the premise of the theorems can be met,
by a project with recursive structs and enums, generics and an interface.
-/

namespace SpecAudit
open Types

theorem shaped_cls {Δ : Env} {c : ClassRef} {e : ClassEntry} (h : H.cls? c = some e)
    (p : e.typeParams = []) : ShapedTy H Δ (.cls c []) := .cls h (by simp [p]) (by simp)

theorem no_params : ShapedEnv H [] := ⟨by simp, by simp⟩

theorem up {Δ : Env} {c b : ClassRef} {e : ClassEntry} (h : H.cls? c = some e)
    (p : e.typeParams = []) (hb : e.base = some ⟨b, []⟩) : Sub H Δ (.cls c []) (.cls b []) := by
  have := Sub.base (Δ := Δ) (args := []) h (by simp [p]) hb
  simpa [ClassApp.ty] using this

theorem shaped_class (c : ClassRef) (e : ClassEntry) (h : H.cls? c = some e) :
    ShapedClass H c e := by
  simp only [H, classes] at h
  split at h <;> cases h
  case h_13 =>
    refine ⟨⟨by simp, by simp [par]⟩, by simp [H, did], ?_, by simp, by simp⟩
    intro b hb
    cases hb
    exact ⟨shaped_cls rfl rfl, _, rfl, by decide⟩
  all_goals
    refine ⟨no_params, by simp [H, did], ?_, ?_, ?_⟩
    · intro b hb
      first
      | (cases hb; done)
      | (cases hb; exact ⟨shaped_cls rfl rfl, _, rfl, by decide⟩)
    · first
      | (intro i m; cases m; done)
      | (intro i m; rw [List.mem_singleton.mp m]; exact ⟨.iface rfl rfl (by simp), _, rfl, by decide⟩)
    · intro n e
      first
      | (cases e; done)
      | exact ⟨rfl, rfl, by intro b hb; first | (cases hb; done) | (cases hb; exact ⟨_, rfl⟩)⟩

theorem shaped_link {d : DeclId} {tail : Ty} (h : ShapedTy H [par d 0] tail) :
    ShapedEnum H (linkOf d tail) := by
  refine ⟨⟨by simp [linkOf], by simp [linkOf, par]⟩, fun cs e => ?_⟩
  cases e
  have p : ShapedTy H [par d 0] (pOf d 0) := .param (by simp [Env.bound?, par])
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl) <;> simp only [List.mem_cons, List.not_mem_nil, or_false, false_implies,
    implies_true]
  rintro f (rfl | rfl)
  · exact p
  · exact h

theorem shaped : Shaped H where
  classes := shaped_class
  ifaces i e h := by
    simp only [H] at h
    split at h <;> cases h
    all_goals exact ⟨no_params, by intro i m; cases m⟩
  structs s e h := by
    simp only [H] at h
    split at h <;> cases h
    · refine ⟨no_params, fun f m => ?_⟩
      rw [List.mem_singleton.mp m]
      exact ⟨str, rfl, .builtin _⟩
    · refine ⟨no_params, fun f m => ?_⟩
      rw [List.mem_singleton.mp m]
      exact ⟨Loop, rfl, .struct_ rfl rfl (by simp)⟩
    · refine ⟨⟨by simp [par], by simp [par]⟩, fun f m => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨_, rfl, .param (by simp [Env.bound?, par])⟩
      · exact ⟨_, rfl, .param (by simp [Env.bound?, par])⟩
  enums d e h := by
    have p (d : DeclId) : ShapedTy H [par d 0] (pOf d 0) := .param (by simp [Env.bound?, par])
    simp only [H] at h
    split at h <;> cases h
    · exact ⟨no_params, by simp⟩
    · exact shaped_link (.enum_ rfl rfl (by simpa using p _))
    · exact shaped_link (.enum_ rfl rfl (by
        simp only [List.mem_singleton, forall_eq]; exact .task fun _ => p _))
    · exact ⟨no_params, by simp⟩
  object := rfl
  refCounted := up rfl rfl rfl
  resource := up rfl rfl rfl
  scene := up rfl rfl rfl
  node := up rfl rfl rfl
  conversionError := ⟨60, rfl, rfl⟩
  cancelReason := ⟨70, 71, 72, rfl, rfl, rfl, rfl⟩
  count := by
    refine ⟨[did 1, did 30, did 31, did 2, did 40, did 41, did 42], by decide, fun d h => ?_⟩
    simp only [H] at h
    rcases h with h | h <;> split at h <;> simp_all [did]

end SpecAudit
