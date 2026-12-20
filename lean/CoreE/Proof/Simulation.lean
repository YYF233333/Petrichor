/-
From a stuttering simulation to equal observations.

`traced` runs a machine one step at a time. If a relation `R` between the
traced Core-E and Core-K configurations (state and trace) gives equal
observations, and from related configurations either Core-E takes a step
Core-K does not mirror while a measure on Core-E falls, or Core-E takes one
step and Core-K some positive number of steps each of whose intermediate
observations is Core-E's before or after its step, then every observation of
one run is one of the other. (Core-K may read a slot, the step's event, and
then branch on what it read.)
-/
import CoreE.Proof.Statement

namespace CoreE
open CoreK

/-- `f` applied `n` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_add {α : Type} (f : α → α) : ∀ (m n : Nat) (x : α), iter f (m + n) x = iter f m (iter f n x)
  | _, 0, _ => rfl
  | m, n + 1, x => by rw [← Nat.add_assoc]; exact iter_add f m n (f x)

section
variable {σ : Type} (step : σ → Input → σ) (ev : σ → Option Event) (waits : σ → Bool)
  (running : σ → Bool) (host : THost)

/-- One step of `traced`. -/
def tstep (x : σ × List Event) : σ × List Event := traced step ev waits running host 1 x

theorem traced_halted {x : σ × List Event} (h : running x.1 = false) :
    ∀ n, traced step ev waits running host n x = x
  | 0 => rfl
  | _ + 1 => by obtain ⟨st, tr⟩ := x; simp_all [traced]

theorem traced_iter : ∀ (n : Nat) (x : σ × List Event),
    traced step ev waits running host n x = iter (tstep step ev waits running host) n x
  | 0, _ => rfl
  | n + 1, ⟨st, tr⟩ => by
    show _ = iter _ n _
    rw [← traced_iter n]
    by_cases h : running st
    · simp [traced, tstep, h]
    · have h' : running st = false := by simpa using h
      rw [show tstep step ev waits running host (st, tr) = (st, tr) from traced_halted step ev waits running host h' 1,
        traced_halted step ev waits running host h' (n + 1), traced_halted step ev waits running host h' n]

end

section
variable {α β O : Type} (tA : α → α) (tB : β → β) (oA : α → O) (oB : β → O) (R : α → β → Prop) (μ : α → Nat)

/-- What one related pair of configurations must allow. -/
def SimStep : Prop :=
  ∀ x y, R x y → (R (tA x) y ∧ μ (tA x) < μ x) ∨
    ∃ k, R (tA x) (iter tB (k + 1) y) ∧ ∀ i ≤ k, oB (iter tB i y) = oB y ∨ oB (iter tB i y) = oA (tA x)

theorem sim_fwd (hs : SimStep tA tB oA oB R μ) : ∀ (n : Nat) (x : α) (y : β), R x y → ∃ m, R (iter tA n x) (iter tB m y)
  | 0, _, _, h => ⟨0, h⟩
  | n + 1, x, y, h => by
    show ∃ m, R (iter tA n (tA x)) _
    rcases hs x y h with ⟨h1, -⟩ | ⟨k, h1, -⟩
    · exact sim_fwd hs n _ _ h1
    · obtain ⟨m, hm⟩ := sim_fwd hs n _ _ h1
      exact ⟨m + (k + 1), by rwa [iter_add]⟩

theorem sim_bwd (hs : SimStep tA tB oA oB R μ) (hobs : ∀ x y, R x y → oA x = oB y) :
    ∀ (m : Nat) (x : α) (y : β), R x y → ∃ n, oB (iter tB m y) = oA (iter tA n x) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro x
    induction hμ : μ x using Nat.strongRecOn generalizing x with
    | ind u ihu =>
      intro y h
      rcases hs x y h with ⟨h1, hlt⟩ | ⟨k, h1, hpre⟩
      · obtain ⟨n, hn⟩ := ihu _ (hμ ▸ hlt) (tA x) rfl y h1
        exact ⟨n + 1, hn⟩
      · by_cases hm : m ≤ k
        · rcases hpre m hm with e | e
          · exact ⟨0, by rw [e, ← hobs x y h]; rfl⟩
          · exact ⟨1, by rw [e]; rfl⟩
        · obtain ⟨n, hn⟩ := ihm (m - (k + 1)) (by omega) (tA x) (iter tB (k + 1) y) h1
          refine ⟨n + 1, ?_⟩
          rw [show m = (m - (k + 1)) + (k + 1) by omega, iter_add]
          exact hn

/-- Related start configurations reach the same observations. -/
theorem sim_obs (hs : SimStep tA tB oA oB R μ) (hobs : ∀ x y, R x y → oA x = oB y) {x : α} {y : β} (h : R x y) :
    (∀ n, ∃ m, oB (iter tB m y) = oA (iter tA n x)) ∧ (∀ m, ∃ n, oB (iter tB m y) = oA (iter tA n x)) := by
  refine ⟨fun n => ?_, fun m => sim_bwd tA tB oA oB R μ hs hobs m x y h⟩
  obtain ⟨m, hm⟩ := sim_fwd tA tB oA oB R μ hs n x y h
  exact ⟨m, (hobs _ _ hm).symm⟩

end

/-- One traced step of Core-E. -/
abbrev tE (p : EProgram) (e : EEntry) (h : THost) : State × List Event → State × List Event :=
  tstep (stepE p e) (eventE p) (waitsE p) (fun s => s.status matches .run) h

/-- One traced step of a Core-E run, calls included. -/
abbrev tP (p : EProgram) (h : THost) : Run × List Event → Run × List Event :=
  tstep (stepP p) (fun r => eventE p r.top) (fun r => waitsE p r.top) (fun r => r.top.status matches .run) h

/-- One traced step of Core-K. -/
abbrev tK (k : Program) (h : THost) : CoreK.State × List Event → CoreK.State × List Event :=
  tstep (step k) (eventK k) (waitsK k) (fun s => s.status matches .run) h

/-- The theorem follows from a stuttering simulation of every well-formed
entry's run by its lowering's, started together. -/
theorem preserves_of_sim
    (hsim : ∀ (p : EProgram) (eid : Nat) (he : eid < p.entries.size) (vs : List Value) (store : Store) (h : THost),
      checkE p = .ok () → vs.length = p.entries[eid].params.length → CtxFits p eid vs → THost.ok p.sigma h →
      ∃ (R : Run × List Event → CoreK.State × List Event → Prop) (μ : Run × List Event → Nat),
        R (startP p eid vs store, []) (start (lowerE p) eid vs store, []) ∧
        (∀ x y, R x y → (x.1.top.status, x.2) = (y.1.status, y.2)) ∧
        SimStep (tP p h) (tK (lowerE p) h) (fun x => (x.1.top.status, x.2)) (fun y => (y.1.status, y.2)) R μ) :
    LoweringPreserves := by
  intro p eid he vs store h hc hlen hctx hh
  obtain ⟨R, μ, h0, hobs, hs⟩ := hsim p eid he vs store h hc hlen hctx hh
  have := sim_obs (tP p h) (tK (lowerE p) h) (fun x => (x.1.top.status, x.2)) (fun y => (y.1.status, y.2))
    R μ hs hobs h0
  simp only [obsE, obsK, runP, runK, traced_iter]
  exact this

end CoreE
