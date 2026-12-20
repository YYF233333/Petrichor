import Problems.Goals

namespace CoreE.Problems
open CoreK

theorem p02 : RerecordGoal := by
  intro σ hE hS t t' w f x z hr hd ht hx hlt hz
  have newTag : renameAt σ t' z t' = z := ite_eq_left rfl
  have old (h : HoldE) (hm : h ∈ hE) : renameAt σ t' z h.tag = σ h.tag :=
    ite_eq_right (Nat.ne_of_lt (hlt h hm))
  constructor
  · obtain ⟨h₀, hm₀, rfl⟩ : ∃ h ∈ hE, h.tag = t := by simpa using ht
    have hr' : LRel (fun h s => h ∈ hE ∧ HoldRel σ h s) hE hS :=
      hr.imp fun _ hm _ _ hs => ⟨hm, hs⟩
    unfold rerecord refineS
    refine LRel.map ?_ hr'
    rintro h s ⟨hm, hs⟩
    have same : s.2 = x ↔ h.tag = h₀.tag := by
      rw [← hs.2, ← hx]
      exact ⟨hd h hm h₀ hm₀, congrArg σ⟩
    simp only [HoldRel, beq_iff_eq, same]
    split
    · exact ⟨hs.1, newTag⟩
    · exact ⟨hs.1, (old h hm).trans hs.2⟩
  · rw [← hr.vars] at hz
    have fresh (h : HoldE) (hm : h ∈ hE) : σ h.tag ≠ z :=
      fun e => hz (List.mem_map.mpr ⟨h.tag, List.mem_map_of_mem hm, e⟩)
    simp only [Distinct, rerecord, List.forall_mem_map]
    intro a ha b hb
    split <;> split <;> simp [newTag, old a ha, old b hb, fresh a ha, (fresh b hb).symm]
    exact hd a ha b hb

end CoreE.Problems
