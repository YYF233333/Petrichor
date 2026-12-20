import Problems.Goals

namespace CoreE.Problems
open CoreK

private theorem held_map {σ : Nat → VarId} {hE : List HoldE} {hS : List (Nat × VarId)} :
    LRel (HoldRel σ) hE hS ↔ hS = hE.map (fun h => (h.level, σ h.tag)) := by
  constructor
  · intro hr
    induction hr with
    | nil => rfl
    | cons h _ ih => simp [ih, h.1, h.2]
  · rintro rfl
    induction hE with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ⟨rfl, rfl⟩ ih

theorem p01 : ReplaceGoal := by
  intro σ hE c tn to hn ho r xk hr hd hfo hfn hx hrn _
  have hmo := List.mem_of_find?_eq_some hfo
  have hmn := List.mem_of_find?_eq_some hfn
  have hto : ho.tag = to := by simpa using List.find?_some hfo
  have htn : hn.tag = tn := by simpa using List.find?_some hfn
  subst xk r to tn
  constructor
  · have matchOld (h : HoldE) (hm : h ∈ hE) : (h.tag == ho.tag) = (σ h.tag == σ ho.tag) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨congrArg σ, hd h hm ho hmo⟩
    have old : LRel (HoldRel σ) (hE.filter (·.tag == ho.tag)) (c.held.filter (·.2 == σ ho.tag)) := by
      refine hr.filterMem fun h hm s hs => ?_
      rw [← hs.2, matchOld h hm]
    have level : (c.held.find? (·.2 == σ ho.tag)).map (·.1) = some ho.level := by
      rw [← List.head?_filter, held_map.mp old, List.head?_map, List.head?_filter, hfo]
      rfl
    have keep := held_map.mp (takeTag_rel hr hd (t := hn.tag) (List.any_eq_true.mpr ⟨hn, hmn, by simp⟩))
    rw [held_map]
    unfold replaceHeld replaceHeldE
    simp only [level, Option.getD_some, keep, List.map_append, List.map_map]
    apply congrArg (· ++ [(ho.level, σ ho.tag)])
    refine List.map_congr_left fun h hm => ?_
    simp only [Function.comp_apply, matchOld h (List.mem_filter.mp hm).1]
    split <;> rfl
  · have source (h : HoldE) (hm : h ∈ replaceHeldE hE hn.tag ho.tag hn ho) : ∃ a ∈ hE, a.tag = h.tag := by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        split
        · exact ⟨hn, hmn, rfl⟩
        · exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩
      · exact ⟨ho, hmo, by rw [List.mem_singleton.mp hm]⟩
    intro a ha b hb
    obtain ⟨a', ha', ea⟩ := source a ha
    obtain ⟨b', hb', eb⟩ := source b hb
    rw [← ea, ← eb]
    exact hd a' ha' b' hb'

end CoreE.Problems
