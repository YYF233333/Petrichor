import Problems.Goals

namespace CoreE.Problems
open CoreK

theorem p00 : HaltedGoal := by
  intro cx ke T W eid es h x y hR hrun
  obtain ⟨st, tr⟩ := x
  obtain ⟨y1, ytr⟩ := y
  obtain ⟨htr, hst, hsto, hm⟩ := hR
  simp only at hrun htr hst hsto
  have hE : (st.status matches .run) = false := by
    cases hs : st.status <;> simp_all
  have hK : (y1.status matches .run) = false := by rw [← hst]; exact hE
  refine Or.inr ⟨0, ?_, ?_⟩
  · have e1 : tE cx.p cx.e h (st, tr) = (st, tr) :=
      traced_halted (stepE cx.p cx.e) (eventE cx.p) (waitsE cx.p) _ h (x := (st, tr)) hE 1
    have e2 : iter (tK (kprog cx es) h) 1 (y1, ytr) = (y1, ytr) :=
      traced_halted (step (kprog cx es)) (eventK (kprog cx es)) (waitsK (kprog cx es))
        (fun s => s.status matches .run) h (x := (y1, ytr)) hK 1
    rw [e1, e2]
    exact ⟨htr, hst, hsto, hm⟩
  · intro i hi
    have : i = 0 := by omega
    subst this
    refine ⟨Or.inl rfl, fun h' => ?_⟩
    change y1.status = .run at h'
    rw [h'] at hK
    cases hK

end CoreE.Problems
