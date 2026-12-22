import Front.Transcript
import Front.Proof.Facts

/-
A transcript in which `front-check` finds nothing wrong tells of a project of which
`FactsOk` holds. So what is left to trust of C++ is that a transcript has all the
facts that there are.
-/

namespace Front.Transcript
open Types

variable {t : Transcript}

instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg _ (eq_of_beq (α := Array UInt8) h)
  rfl {a} := by
    show (a.data == a.data) = true
    simp

theorem question_inj {p q : Question} (h : Wire.question.encode p = Wire.question.encode q) : p = q := by
  have a := Codec.decode_encode Wire.question p
  rw [h, Codec.decode_encode] at a
  exact (Option.some.inj a).symm

/-- A fact that the transcript does not have is "nothing there". -/
theorem listed {f : Fact} (n : t.project.fact f ≠ default) (h : ∀ s, f ≠ .name s) (h' : ∀ n, f ≠ .text n) :
    ∃ a, (⟨.inl f, a⟩ : Answered) ∈ t.facts := by
  have e : t.project.fact f = ((table t.facts)[Wire.question.encode (.inl f)]?.bind (Wire.answer f).decode).getD default := by
    cases f <;> first | rfl | exact absurd rfl (h _) | exact absurd rfl (h' _)
  refine Classical.byContradiction fun c => n ?_
  rw [e]
  have : (table t.facts)[Wire.question.encode (.inl f)]? = none := by
    refine Std.HashMap.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.mpr fun m => c ?_)
    simp only [List.contains_iff_mem, List.mem_map] at m
    obtain ⟨_, ⟨⟨q, a⟩, hm, rfl⟩, hq⟩ := m
    cases question_inj hq
    exact ⟨a, hm⟩
  rw [this]; rfl

theorem covers : t.seen.Covers t.project where
  decls d h := by
    obtain ⟨a, m⟩ := listed (f := .decl d) h nofun nofun
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  outer d h := by
    obtain ⟨a, m⟩ := listed (f := .members d) h nofun nofun
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  named d n h := by
    obtain ⟨a, m⟩ := listed (f := .named d n) h nofun nofun
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  globals n h := by
    obtain ⟨a, m⟩ := listed (f := .global n) h nofun nofun
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  hosts c h := by
    obtain ⟨a, m⟩ := listed (f := .hostClass c) h nofun nofun
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  members h n k := by
    obtain ⟨a, m⟩ := listed (f := .hostMember h n) k nofun nofun
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  resources w p h := by
    obtain ⟨a, m⟩ := listed (f := .resource w p) h nofun nofun
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩

theorem facts_ok (h : t.wrong = []) : FactsOk t.project := by
  simp only [wrong, List.append_eq_nil_iff] at h
  exact facts_check _ _ covers h.1.1.1 h.1.1.2

end Front.Transcript
