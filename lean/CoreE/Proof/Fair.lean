/-
Theorem 2: what theorem 1 gives for a Core-K run whose assumptions hold.

A `Fair` state is one that such a run can be in: it satisfies theorem 1's
invariant, so its values have the types of the variables they are bound to, and
from here on the host keeps to Σ. The steps of the simulation take it as an
assumption, and every later state of the run is fair again.
-/
import CoreE.Proof.Simulation
import CoreK.Proof.Soundness

namespace CoreE
open CoreK

/-- The answer that the host gives in state `y`. -/
def answerAt (k : Program) (h : THost) (y : CoreK.State × List Event) : Input :=
  h (y.2 ++ (eventK k y.1).toList)

structure Fair (k : Program) (h : THost) (y : CoreK.State × List Event) : Prop where
  checked : check k = .ok ()
  inv : ∃ ec, CoreK.Inv k ec y.1
  host : ∀ n, answerOk k (iter (tK k h) n y).1 (answerAt k h (iter (tK k h) n y))

variable {k : Program} {h : THost} {y : CoreK.State × List Event}

theorem tK_run (hr : y.1.status = .run) : (tK k h y).1 = step k y.1 (answerAt k h y) := by
  obtain ⟨st, tr⟩ := y
  simp only at hr
  simp [tstep, traced, hr, answerAt]

theorem tK_halted (hr : y.1.status ≠ .run) : tK k h y = y := by
  obtain ⟨st, tr⟩ := y
  simp only at hr
  cases hs : st.status <;> simp_all [tstep, traced]

theorem Fair.step (F : Fair k h y) : Fair k h (tK k h y) := by
  refine ⟨F.checked, ?_, fun n => F.host (n + 1)⟩
  by_cases hr : y.1.status = .run
  · obtain ⟨ec, hi⟩ := F.inv
    exact ⟨ec, by rw [tK_run hr]; exact step_inv F.checked hi (F.host 0)⟩
  · rw [tK_halted hr]; exact F.inv

theorem Fair.later : ∀ (n : Nat) {y : CoreK.State × List Event}, Fair k h y → Fair k h (iter (tK k h) n y)
  | 0, _, F => F
  | n + 1, _, F => Fair.later n F.step

/-- A call within the assumptions starts fair. -/
theorem fair_start {p : EProgram} {eid : Nat} {vs : List Value} {store : Store} (A : Assumed p eid vs store h) :
    Fair (lowerE p) h (start (lowerE p) eid vs store, []) :=
  ⟨A.lowered, start_inv A.lowered A.ready, fun n => by
    have := A.host n
    simp only [runK, traced_iter] at this
    exact this⟩

/-- Nothing gets stuck in such a run. -/
theorem Fair.not_stuck (F : Fair k h y) (why : Stuck) : y.1.status ≠ .stuck why := by
  obtain ⟨ec, hi⟩ := F.inv
  intro e
  simp [CoreK.Inv, e] at hi

end CoreE
