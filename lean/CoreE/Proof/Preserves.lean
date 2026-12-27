/-
Theorem 2: a Core-E program `checkE` accepts and its lowering show the same
observations (`LoweringPreserves`), from the single-frame step lifted over
the callers, the call, the return, the start, and the witness of every entry.
-/
module

public import CoreE.Proof.Single
public import CoreE.Proof.Lift
public import CoreE.Proof.Call
public import CoreE.Proof.Return
public import CoreE.Proof.Witness
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

private theorem check_sigma {p : EProgram} (hc : checkE p = .ok ()) : checkSigma p.sigma = .ok () := by
  cases hs : checkSigma p.sigma with
  | ok u => cases u; rfl
  | error v =>
    cases he : p.sigma.entries.isEmpty <;> simp [checkE, lowerChecked, he, hs] at hc <;> cases hc

private def NotDone : Status → Prop
  | .done .. => False
  | _ => True

private theorem goOn_not_done (p : EProgram) (e : EEntry) (s : State) (n : PlanNext)
    (hr : NotDone s.status) : NotDone (goOn p e s n).status := by
  dsimp only [goOn, doReturn, exitWith]
  repeat' first | exact hr | exact trivial | split

private theorem checked_not_done (p : EProgram) (e : EEntry) (s : State) (n : PlanNext)
    (hr : NotDone s.status) : NotDone (checked p e s n).status := by
  unfold checked
  split
  · exact hr
  · exact goOn_not_done _ _ _ _ hr

-- Only the last cleanup step can deliver an exit to a suspended caller.
private theorem stepE_not_done (p : EProgram) (e : EEntry) (s : State) (inp : Input)
    (hr : s.status = .run) (ne : ¬ ∃ k vs g a, s.ctl = .clean [] (.exit k vs g a)) :
    NotDone (stepE p e s inp).status := by
  have hs : NotDone s.status := by rw [hr]; exact trivial
  simp only [stepE, hr]
  dsimp only [evalE, retTo, execE, makeE, resumeValue, acquire, cleanE, takeOver, doJump, raise, exitAll, exitWith]
  repeat' first
    | exact hs
    | exact trivial
    | apply checked_not_done
    | apply goOn_not_done
    | split
  subst_vars
  exact False.elim (ne ⟨_, _, _, _, by assumption⟩)

private theorem top_step (p : EProgram) (h : THost) (r : Run) (tr : List Event)
    (hr : r.top.status = .run) (nc : ∀ o args, r.top.ctl = .exec o args → o.calls = false)
    (nr : r.calls ≠ [] → ¬ ∃ k vs g a, r.top.ctl = .clean [] (.exit k vs g a)) :
    let z := tE p (p.entry r.entry) h (r.top, tr)
    tP p h (r, tr) = ({ r with top := z.1 }, z.2) ∧ (r.calls ≠ [] → NotDone z.1.status) := by
  have hn (inp : Input) (hc : r.calls ≠ []) := stepE_not_done p (p.entry r.entry) r.top inp hr (nr hc)
  have no : r.top.call? = none := by
    unfold State.call?
    split
    · rename_i o args _ hc
      rw [nc o args hc]; rfl
    · rfl
  have hstep (inp : Input) : stepP p r inp = { r with top := stepE p (p.entry r.entry) r.top inp } := by
    simp only [stepP, no]
    split
    · rename_i he hc
      have hd := hn inp (by rw [hc]; simp)
      rw [he] at hd
      exact False.elim hd
    · rfl
  simp only [tP, tE, tstep, traced, hr, ↓reduceIte, hstep]
  exact ⟨trivial, hn _⟩

private def extend (rest : List CoreK.Frame) (v : CoreK.State × List Event) : CoreK.State × List Event :=
  ({ v.1 with stack := v.1.stack ++ rest }, v.2)

private theorem lift_top {p : EProgram} {es : Array Entry} {wit : Nat → Wit} {h : THost}
    {r : Run} {tr : List Event} {y : CoreK.State × List Event}
    (H : StackSetting p es wit) (F : Fair { p.sigma with entries := es } h y) (rel : SimRelP p wit (r, tr) y) (hr : r.top.status = .run)
    (nc : ∀ o args, r.top.ctl = .exec o args → o.calls = false)
    (nr : r.calls ≠ [] → ¬ ∃ k vs g a, r.top.ctl = .clean [] (.exit k vs g a)) :
    SimOneP p es wit h (r, tr) y := by
  let w := wit r.entry
  let kp : Program := { p.sigma with entries := es }
  let v := ({ y.1 with stack := y.1.stack.take 1 }, y.2)
  let rest := y.1.stack.drop 1
  have hy : extend rest v = y := by simp only [extend, v, rest, List.take_append_drop]
  have hv : v.1.status = .run := rel.2.1.2.1.symm.trans hr
  obtain ⟨hp, he, hc, hke, low⟩ := H.wit r.entry rel.1
  have he' : w.cx.e = p.entry r.entry := by simp [w, EProgram.entry, rel.1, he]
  have setting : Setting w.cx w.ke w.T w.W r.entry es := by
    refine ⟨low, hke, ?_, ?_⟩ <;> unfold w LCx.sig <;> rw [hp]
    · rwa [he]
    · exact H.sigma
  have fair : Fair (kprog w.cx es) h v := by
    obtain ⟨_, fr, hs, _⟩ := rel.2.1.2.2.2 hr
    have hs : y.1.stack.take 1 = [fr] := hs
    have hs' : y.1.stack = fr :: rest := by
      have := List.take_append_drop 1 y.1.stack
      rw [hs] at this
      exact this.symm
    unfold kprog LCx.sig
    rw [show w.cx.p = p from hp]
    have := F.top hs'
    simpa only [v, hs] using this
  have one := step_single w.cx w.ke w.T w.W r.entry es h (r.top, tr) v setting fair rel.2.1 hr nc
  unfold SimOne Follows kprog LCx.sig at one
  rw [he', show w.cx.p = p from hp] at one
  obtain ⟨htop, hnd⟩ := top_step p h r tr hr nc nr
  generalize tE p (p.entry r.entry) h (r.top, tr) = z at one htop hnd

  -- With the same entry and callers, only the top match needs to be renewed.
  have finish {u : CoreK.State × List Event} (hs : SimRel w.cx w.ke w.T w.W r.entry z u) :
      SimRelP p wit ({ r with top := z.1 }, z.2) (extend rest u) := by
    refine ⟨rel.1, ⟨hs.1, hs.2.1, hs.2.2.1, fun hr' => ?_⟩, fun hr' => ?_⟩
    · obtain ⟨c, fr, hstack, hm⟩ := hs.2.2.2 hr'
      exact ⟨c, fr, by simp [extend, hstack], hm⟩
    · obtain ⟨_, fr, hstack, _⟩ := hs.2.2.2 hr'
      simpa [extend, hstack, rest] using rel.2.2 hr
  unfold SimOneP
  rw [htop]
  rcases one with ⟨hs, hlt⟩ | ⟨k, hs, pre⟩
  · exact Or.inl ⟨hy ▸ finish hs, hlt⟩

  -- SimOne covers steps 0 through k. `lift_iter` also needs step k + 1, covered by SimRel.
  have bounds (i : Nat) (hi : i ≤ k + 1) :
      ((iter (tK kp h) i v).1.status = .run ∨ (iter (tK kp h) i v).1.status = z.1.status) ∧
      ((iter (tK kp h) i v).1.status = .run → (iter (tK kp h) i v).1.stack.length = 1) := by
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · obtain ⟨obs, len⟩ := pre i (Nat.le_of_lt_succ hlt)
      exact ⟨obs.imp (fun eq => (congrArg Prod.fst eq).trans hv) (congrArg Prod.fst), len⟩
    · refine ⟨Or.inr hs.2.1.symm, fun run => ?_⟩
      obtain ⟨_, fr, hstack, _⟩ := hs.2.2.2 (hs.2.1.trans run)
      rw [hstack]
      rfl
  have lifted (i : Nat) (hi : i ≤ k + 1) :
      iter (tK kp h) i y = extend rest (iter (tK kp h) i v) := by
    rw [← hy]
    by_cases empty : r.calls = []
    · have tail : rest = [] := by
        have callers := rel.2.2 hr
        simp only [empty] at callers
        unfold rest
        generalize y.1.stack.drop 1 = l at callers ⊢
        cases callers
        rfl
      simp [tail, extend]
    refine lift_iter kp h i v.1 v.2 rest ((bounds 0 (Nat.zero_le _)).2 hv)
      (fun j hj => (bounds j (Nat.le_trans hj hi)).2) ?_
    intro j hj k' vals g a done
    rcases (bounds j (Nat.le_trans hj hi)).1 with run | after
    · cases run.symm.trans done
    · have hd := hnd empty
      rw [← after, done] at hd
      exact hd
  refine Or.inr ⟨k, ?_, ?_⟩
  · rw [lifted _ (Nat.le_refl _)]
    exact finish hs
  · intro i hi
    rw [lifted i (Nat.le_succ_of_le hi)]
    exact (pre i hi).1

private theorem halted {p : EProgram} {es : Array Entry} {wit : Nat → Wit} {h : THost}
    {x : Run × List Event} {y : CoreK.State × List Event}
    (rel : SimRelP p wit x y) (hr : x.1.top.status ≠ .run) : SimOneP p es wit h x y := by
  let kp : Program := { p.sigma with entries := es }
  have hx : (x.1.top.status matches .run) = false := by
    cases eq : x.1.top.status with
    | run => exact False.elim (hr eq)
    | stuck | done => rfl
  have hy : (y.1.status matches .run) = false := by
    rw [← show x.1.top.status = y.1.status from rel.2.1.2.1]
    exact hx
  have ex : tP p h x = x :=
    traced_halted (stepP p) (fun r => eventE p r.top) (fun r => waitsE p r.top)
      (fun r => r.top.status matches .run) h (x := x) hx 1
  have ey : iter (tK kp h) 1 y = y :=
    traced_halted (step kp) (eventK kp) (waitsK kp) (fun s => s.status matches .run) h (x := y) hy 1
  refine Or.inr ⟨0, ?_, ?_⟩
  · rwa [ex, ey]
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact Or.inl rfl

/-- One step from a related pair in a covered run. -/
private theorem sim_step {p : EProgram} {es : Array Entry} {wit : Nat → Wit} {h : THost}
    (H : StackSetting p es wit) {x : Run × List Event} {y : CoreK.State × List Event}
    (rel : SimRelP p wit x y) (F : Fair { p.sigma with entries := es } h y) : SimOneP p es wit h x y := by
  by_cases hr : x.1.top.status = .run
  case neg => exact halted rel hr
  by_cases hcall : ∃ o args, x.1.top.ctl = .exec o args ∧ o.calls = true
  · exact step_call p es wit h x y H rel F hr hcall
  by_cases hret : x.1.calls ≠ [] ∧ ∃ k vs g a, x.1.top.ctl = .clean [] (.exit k vs g a)
  · exact step_return p es wit h x y H rel hr hret.1 hret.2
  exact lift_top H F rel hr (fun o args eq => Bool.eq_false_iff.mpr fun call => hcall ⟨o, args, eq, call⟩)
    (fun cs e => hret ⟨cs, e⟩)

/-- Theorem 2: a Core-E program and its lowering show the same observations. -/
theorem lowering_preserves : LoweringPreserves := by
  intro p eid vs store h A
  obtain ⟨es, wit, lower, hsize, hw⟩ := witness p A.source
  have F := fair_start A
  have ready := A.ready
  rw [lower] at F ready ⊢
  obtain ⟨hid, hl, hctx⟩ := ready_fits hw hsize ready
  have start := start_rel p es wit eid vs store hw hid hl hctx
  have := sim_obs (tP p h) (tK { p.sigma with entries := es } h) (fun x => (x.1.top.status, x.2)) (fun y => (y.1.status, y.2))
    (fun x y => SimRelP p wit x y ∧ Fair { p.sigma with entries := es } h y) μP
    (fun x y rel => (sim_step ⟨hw, hsize, check_sigma A.source⟩ rel.1 rel.2).imp (fun r => ⟨⟨r.1, rel.2⟩, r.2⟩)
      fun ⟨k, r, pre⟩ => ⟨k, ⟨r, rel.2.later (k + 1)⟩, pre⟩)
    (fun x y rel => Prod.ext rel.1.2.1.2.1 rel.1.2.1.1) ⟨start, F⟩
  simp only [obsE, obsK, runP, runK, traced_iter]
  exact this

/-- Both theorems together: under theorem 2's assumptions neither run gets stuck. -/
theorem never_stuck : NeverStuck := by
  intro p eid vs store h A n why
  have low (m : Nat) : (obsK (lowerE p) eid h vs store m).1 ≠ .stuck why := by
    have := ((fair_start A).later m).not_stuck why
    simp only [obsK, runK, traced_iter]
    exact this
  obtain ⟨m, hm⟩ := (lowering_preserves p eid vs store h A).1 n
  exact ⟨by rw [← hm]; exact low m, low n⟩

end CoreE
