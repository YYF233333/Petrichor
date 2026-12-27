/-
Theorem 2 and what is only lent. Both semantics get stuck where an op lends a
value on, or names a slot by it, that nobody holds. Core-K does not in a run that
theorem 1 covers (`Fair.guard`), and Core-E asks the same of the same values with
the same holders (`lends_of`).
-/
module

public import CoreE.Proof.Case
import all CoreK.Semantics
import all CoreE.Semantics

public section

namespace CoreE
open CoreK

/-- What a step of a covered run tests, holds. -/
theorem Fair.guard {k : Program} {h : THost} {y : CoreK.State × List Event} (F : Fair k h y) {g : Bool}
    (hrun : y.1.status = .run) (dead : g = false → ∀ inp, (CoreK.step k y.1 inp).status = Status.stuck Stuck.dead) : g = true := by
  cases hg : g with
  | true => rfl
  | false =>
    refine absurd ?_ (F.step.not_stuck .dead)
    simp [tK, tstep, traced, hrun, dead hg]

/-- What the lowering forgets when the loans from slots end was only lent. -/
theorem Agrees.passed {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
    {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar}
    (A : Agrees cx ke T W eid σ st c fr vs) : Agrees cx ke T W eid σ st c.passed fr vs :=
  { A with agree := agree_forget A.agree _ }

theorem lentTokens_entries (sig : Program) (es : Array Entry) (ts : List TyId) (vs : List Value) :
    ({ sig with entries := es } : Program).lentTokens ts vs = sig.lentTokens ts vs := by
  simp only [Program.lentTokens, kindOf_entries]

section

variable {x : Ctx} {st : State} {fr : CoreK.Frame} {evs : List EV} {as : List Atom} {slots : Bool} {pos : List Nat}

/-- Where Core-K may lend the operands, Core-E may. -/
theorem lends_of (hl : st.lent = fr.lent) (hs : st.loans = fr.loans)
    (hh : fr.held.Perm (st.held.flatMap (·.val.tokens))) (hv : LRel (VAgree x) evs as)
    (h : fr.lends slots as.toArray (evs.map EV.v) pos = true) : st.lends slots evs pos = true := by
  refine List.all_eq_true.mpr fun j hj => ?_
  have hj := List.all_eq_true.mp h j hj
  cases he : evs[j]? with
  | none => rfl
  | some ev =>
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp he
    have h2 : j < as.length := hv.length_eq ▸ h1
    have R := hv.get j h1 h2
    simp only [List.getElem?_toArray, List.getElem?_eq_getElem h2, List.getElem?_map, he, Option.map_some] at hj
    simp only [Option.all_some, State.reaches, Bool.or_eq_true]
    cases ha : as[j] with
    | lit l => exact (R.2.3 l ha).imp_right fun e => by rw [e]; rfl
    | var y =>
      right
      simp only [ha, Frame.reaches, List.all_eq_true] at hj
      refine List.all_eq_true.mpr fun t ht => ?_
      have := hj t ht
      rwa [hh.contains_eq, ← hl, ← hs] at this

end

end CoreE
