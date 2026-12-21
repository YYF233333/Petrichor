/-
Theorem 2, step 4: Core-K steps of one frame that neither leave it nor finish
are the same steps with more frames below it.
-/
import CoreE.Proof.Case

namespace CoreE
open CoreK

private def appendStack (st : CoreK.State) (rest : List CoreK.Frame) : CoreK.State :=
  { st with stack := st.stack ++ rest }

private def NotDone (st : CoreK.State) : Prop :=
  ∀ k vs given handed, st.status ≠ .done k vs given handed

private theorem lift_stmt (kp : Program) (st : CoreK.State) (fr : CoreK.Frame)
    (rest : List CoreK.Frame) (s : Stmt) :
    execStmt kp (appendStack st rest) fr rest s = appendStack (execStmt kp st fr [] s) rest := by
  dsimp only [execStmt, appendStack]
  repeat' first | rfl | split

private theorem lift_edge (kp : Program) (st : CoreK.State) (fr : CoreK.Frame)
    (rest : List CoreK.Frame) (inp : Input) :
    NotDone (execEdge kp st fr [] inp) →
      execEdge kp (appendStack st rest) fr rest inp = appendStack (execEdge kp st fr [] inp) rest := by
  dsimp only [execEdge, finish, appendStack]
  repeat' first | exact fun _ => rfl | split
  -- Only successful exits remain. With no caller, deliver sets the status to done.
  all_goals exact fun h => (h _ _ _ _ rfl).elim

private theorem lift_step (kp : Program) (fr : CoreK.Frame) (store : Store)
    (rest : List CoreK.Frame) (inp : Input) :
    NotDone (step kp ⟨[fr], store, .run⟩ inp) →
      step kp ⟨fr :: rest, store, .run⟩ inp = appendStack (step kp ⟨[fr], store, .run⟩ inp) rest := by
  simp only [step]
  split
  · exact fun _ => lift_stmt kp ⟨[fr], store, .run⟩ fr rest _
  · exact lift_edge kp ⟨[fr], store, .run⟩ fr rest inp

private theorem lift_tK (kp : Program) (h : THost) (st : CoreK.State) (tr : List Event)
    (rest : List CoreK.Frame) (hlen : st.status = .run → st.stack.length = 1)
    (hdone : NotDone (tK kp h (st, tr)).1) :
    tK kp h (appendStack st rest, tr) =
      (appendStack (tK kp h (st, tr)).1 rest, (tK kp h (st, tr)).2) := by
  obtain ⟨stack, store, status⟩ := st
  cases status with
  | stuck | done => rfl
  | run =>
    obtain ⟨fr, rfl⟩ := List.length_eq_one_iff.mp (hlen rfl)
    -- Both eventK and waitsK ignore the tail, so the host input and trace agree by reduction.
    refine Prod.ext ?_ rfl
    exact lift_step kp fr store rest (h (tr ++ (eventK kp ⟨[fr], store, .run⟩).toList)) hdone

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
    exact lift_tK kp h _ _ rest (hlen n (Nat.le_succ n)) last

end CoreE
