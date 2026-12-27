/-
Theorem 2, step 4: Core-K steps of one frame that neither leave it nor finish
are the same steps with more frames below it.
-/
module

public import CoreE.Proof.Case
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Trace

public section

namespace CoreE
open CoreK

private def appendStack (st : CoreK.State) (rest : List CoreK.Frame) : CoreK.State :=
  { st with stack := st.stack ++ rest }

private def NotDone (st : CoreK.State) : Prop :=
  ∀ k vs given handed, st.status ≠ .done k vs given handed

private theorem lift_stmt (kp : Program) (st : CoreK.State) (fr : CoreK.Frame)
    (more rest : List CoreK.Frame) (s : Stmt) :
    execStmt kp (appendStack st rest) fr (more ++ rest) s = appendStack (execStmt kp st fr more s) rest := by
  dsimp only [execStmt, appendStack]
  repeat' first | rfl | split

private theorem lift_deliver (kp : Program) (st : CoreK.State) (more rest : List CoreK.Frame) (k : ExitKind)
    (vs given handed : List Value) (hn : NotDone (deliver kp st more k vs given handed)) :
    deliver kp (appendStack st rest) (more ++ rest) k vs given handed =
      appendStack (deliver kp st more k vs given handed) rest := by
  cases more with
  | nil => exact (hn _ _ _ _ rfl).elim
  | cons cf more =>
    dsimp only [deliver, List.cons_append, appendStack]
    repeat' first | rfl | split

private theorem lift_edge (kp : Program) (st : CoreK.State) (fr : CoreK.Frame)
    (more rest : List CoreK.Frame) (inp : Input) :
    NotDone (execEdge kp st fr more inp) →
      execEdge kp (appendStack st rest) fr (more ++ rest) inp = appendStack (execEdge kp st fr more inp) rest := by
  dsimp only [execEdge, execCall, finish, appendStack]
  repeat' first | exact fun _ => rfl | exact lift_deliver kp st more rest _ _ _ _ | split

private theorem lift_step (kp : Program) (fr : CoreK.Frame) (store : Store)
    (more rest : List CoreK.Frame) (inp : Input) :
    NotDone (step kp ⟨fr :: more, store, .run⟩ inp) →
      step kp ⟨fr :: (more ++ rest), store, .run⟩ inp = appendStack (step kp ⟨fr :: more, store, .run⟩ inp) rest := by
  simp only [step]
  split
  · exact fun _ => lift_stmt kp ⟨fr :: more, store, .run⟩ fr more rest _
  · exact lift_edge kp ⟨fr :: more, store, .run⟩ fr more rest inp

private theorem lift_tK (kp : Program) (h : THost) (st : CoreK.State) (tr : List Event)
    (rest : List CoreK.Frame) (hlen : st.status = .run → st.stack ≠ [])
    (hdone : NotDone (tK kp h (st, tr)).1) :
    tK kp h (appendStack st rest, tr) =
      (appendStack (tK kp h (st, tr)).1 rest, (tK kp h (st, tr)).2) := by
  obtain ⟨stack, store, status⟩ := st
  cases status with
  | stuck | done => rfl
  | run =>
    obtain ⟨fr, more, rfl⟩ := List.exists_cons_of_ne_nil (hlen rfl)
    -- Both eventK and waitsK ignore the tail, so the host input and trace agree by reduction.
    refine Prod.ext ?_ rfl
    exact lift_step kp fr store more rest (h (tr ++ (eventK kp ⟨fr :: more, store, .run⟩).toList)) hdone

/-- Core-K steps of one frame that neither leave it nor finish are the
same steps with more frames below it. -/
theorem lift_iter :
    ∀ (kp : Program) (h : THost) (n : Nat) (st : CoreK.State) (tr : List Event) (rest : List CoreK.Frame),
      st.stack.length = 1 →
      (∀ i ≤ n, (iter (tK kp h) i (st, tr)).1.status = .run → (iter (tK kp h) i (st, tr)).1.stack.length = 1) →
      (∀ i ≤ n, ∀ k vs given handed, (iter (tK kp h) i (st, tr)).1.status ≠ .done k vs given handed) →
      iter (tK kp h) n ({ st with stack := st.stack ++ rest }, tr) =
        ({ (iter (tK kp h) n (st, tr)).1 with stack := (iter (tK kp h) n (st, tr)).1.stack ++ rest },
          (iter (tK kp h) n (st, tr)).2) := by
  intro kp h n st tr rest _ hlen hdone
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i hi => hlen i (Nat.le_succ_of_le hi))
      (fun i hi => hdone i (Nat.le_succ_of_le hi))
    have last := hdone (n + 1) (Nat.le_refl _)
    rw [Nat.add_comm n 1, iter_add] at last ⊢
    rw [iter_add, prev]
    exact lift_tK kp h _ _ rest (fun hr e => by simpa [e] using hlen n (Nat.le_succ n) hr) last

theorem iter_last {α : Type} (f : α → α) (n : Nat) (x : α) : iter f (n + 1) x = f (iter f n x) := by
  rw [Nat.add_comm n 1, iter_add]; rfl

/-- What the host may answer depends on the top frame only. -/
private theorem answerOk_top {k : Program} {h : THost} {v : CoreK.State × List Event} {rest : List CoreK.Frame}
    (hne : v.1.stack ≠ []) (ha : answerOk k (appendStack v.1 rest) (answerAt k h (appendStack v.1 rest, v.2))) :
    answerOk k v.1 (answerAt k h v) := by
  obtain ⟨⟨stack, store, status⟩, tr⟩ := v
  obtain ⟨top, more, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases status <;> exact ha

private theorem answerOk_halted {k : Program} {st : CoreK.State} {inp : Input} (hr : st.status ≠ .run) :
    answerOk k st inp := by
  have : awaits k st = .nothing := by
    unfold awaits; cases hs : st.status <;> simp_all
  unfold answerOk
  rw [this]
  cases inp <;> trivial

/-- The top frame of a fair run, run by itself, is fair: up to its end the host
sees the same, and then nothing asks it. -/
theorem Fair.top {k : Program} {h : THost} {st : CoreK.State} {tr : List Event} {fr : CoreK.Frame}
    {rest : List CoreK.Frame} (F : Fair k h (st, tr)) (hs : st.stack = fr :: rest) :
    Fair k h ({ st with stack := [fr] }, tr) := by
  let v (n : Nat) := iter (tK k h) n (({ st with stack := [fr] }, tr) : CoreK.State × List Event)
  have alone (n : Nat) : (∃ ec, CoreK.Inv k ec (v n).1) ∧
      ((v n).1.status = .run → iter (tK k h) n (st, tr) = (appendStack (v n).1 rest, (v n).2)) := by
    induction n with
    | zero =>
      refine ⟨?_, fun _ => by simp [v, iter, appendStack, ← hs]⟩
      obtain ⟨ec, hi⟩ := F.inv
      refine ⟨ec, ?_⟩
      cases hr : st.status with
      | run =>
        simp only [v, iter, CoreK.Inv, hr, hs, StackOk] at hi ⊢
        exact ⟨hi.1, hi.2.1, trivial⟩
      | _ => simp_all [v, iter, CoreK.Inv]
    | succ n ih =>
      have next : v (n + 1) = tK k h (v n) := iter_last ..
      by_cases hr : (v n).1.status = .run
      case neg => rw [next, tK_halted hr]; exact ⟨ih.1, fun h => absurd h hr⟩
      obtain ⟨⟨ec, hi⟩, same⟩ := ih
      have hne : (v n).1.stack ≠ [] := fun e => by simp [CoreK.Inv, hr, e, StackOk] at hi
      have ha := F.host n
      rw [same hr] at ha
      refine ⟨⟨ec, ?_⟩, fun hr' => ?_⟩
      · rw [next, tK_run hr]
        exact step_inv F.checked hi (answerOk_top hne ha)
      · rw [iter_last, same hr, next]
        refine lift_tK k h (v n).1 (v n).2 rest (fun _ => hne) fun k' vs g a e => ?_
        rw [next] at hr'
        exact absurd (hr'.symm.trans e) (by simp)
  refine ⟨F.checked, (alone 0).1, fun n => ?_⟩
  change answerOk k (v n).1 (answerAt k h (v n))
  by_cases hr : (v n).1.status = .run
  · obtain ⟨⟨ec, hi⟩, same⟩ := alone n
    have ha := F.host n
    rw [same hr] at ha
    exact answerOk_top (fun e => by simp [CoreK.Inv, hr, e, StackOk] at hi) ha
  · exact answerOk_halted hr

end CoreE
