import Problems.NamesGoals
import Front.Check.Proof.Names

namespace Problems.P70

theorem p70_inherited : InheritedGoal := by
  intro v s n c args ok dc
  refine Check.inherited_iff ok.facts ok.items s n args dc fun c' h d e up hd k => ?_
  subst h
  exact ok.bases c' (.head _) d e up hd k

theorem p70_inherits_one : InheritsOneGoal := by
  intro v n c args m m' h h'
  exact h.unique h'

theorem Sound.based {v ds} (ok : Sound v ds) (c) (hc : c ∈ ds) : Check.Based v (.script c) := by
  intro c' h
  cases h
  exact ok.bases c hc

theorem p70_mayUse : MayUseGoal := by
  intro v s p d ok hd _
  refine Check.mayUse_iff ok.facts ok.items s p d (fun c h => ok.based c (by simp [h])) ?_ hd
  intro e m he _ parent
  refine ok.based m (List.mem_append_right _ ?_)
  rw [Front.around_cons ok.facts he parent]
  exact .tail _ (Front.around_self m)

theorem p70_finds_one : FindsOneGoal := by
  intro v p n f g h h'
  exact Check.First.unique (ls := Check.scopes v p) (n := n) (v := v) h h'

theorem p70_bare : BareGoal := by
  intro v s p at_ n ok hp
  obtain ⟨later, search⟩ := Check.bare_iff ok.facts ok.items s p at_ n ok.based ok.whole hp
  exact ⟨later, fun early => (search early).1⟩

theorem p70_outside : OutsideGoal := by
  intro v s p at_ n ok hp early no
  have search := (Check.bare_iff ok.facts ok.items s p at_ n ok.based ok.whole hp).2 early
  obtain ⟨hit, miss⟩ := search.2 no
  refine ⟨hit, fun absent clear => ?_⟩
  obtain ⟨instance_, undeclared⟩ := miss absent clear
  refine ⟨instance_, fun empty => undeclared ?_⟩
  rintro ⟨d, mem, e, m, hd, hm⟩
  exact empty d mem e m hd hm

end Problems.P70
