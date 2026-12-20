/-
Goals for outside provers. Frozen: each problem proves one `Prop` defined
here, in its own file `Problems/Pxx.lean`, and `tools/accept_problem.py`
checks that the proof has exactly this type.
-/
import CoreE

namespace CoreE.Problems
open CoreK

/-- The Core-K program of a lowered entry list: Σ with the lowered entries. -/
abbrev kprog (cx : LCx) (es : Array Entry) : Program := { cx.sig with entries := es }

/-- What is observed of a traced Core-K state. -/
def obsY (y : CoreK.State × List Event) : Status × List Event := (y.1.status, y.2)

/-- What `SimStep` asks of one related pair: Core-E steps alone and the measure
falls, or Core-K follows with `k + 1` steps whose first `k` show nothing new. -/
def SimOne (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  (SimRel cx ke T W eid (tE cx.p cx.e h x) y ∧ μE (tE cx.p cx.e h x) < μE x) ∨
  ∃ k, SimRel cx ke T W eid (tE cx.p cx.e h x) (iter (tK (kprog cx es) h) (k + 1) y) ∧
    ∀ i ≤ k, obsY (iter (tK (kprog cx es) h) i y) = obsY y

/-- P00: a related pair whose Core-E run has finished or is stuck stays related. -/
def HaltedGoal : Prop :=
  ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event),
    SimRel cx ke T W eid x y → x.1.status ≠ .run → SimOne cx ke T W eid es h x y

/-- The holdings Core-E keeps after `replace(x, e)` returns: the new holding
(tag `tn`, found as `hn`) takes the position and level of `x`'s (tag `to`,
found as `ho`), and `ho` goes last, to be released. (`retTo` on a `.replace`
frame.) -/
def replaceHeldE (held : List HoldE) (tn to : Nat) (hn ho : HoldE) : List HoldE :=
  ((held.filter (·.tag != tn)).map fun h => if h.tag == to then { hn with level := ho.level } else h) ++ [ho]

/-- P01: Core-E's and the lowering's holdings after `replace` agree. -/
def ReplaceGoal : Prop :=
  ∀ (σ : Nat → VarId) (hE : List HoldE) (c : Cfg) (tn to : Nat) (hn ho : HoldE) (r xk : VarId),
    LRel (HoldRel σ) hE c.held → Distinct σ hE →
    hE.find? (·.tag == to) = some ho → hE.find? (·.tag == tn) = some hn →
    σ to = xk → σ tn = r → to ≠ tn →
    LRel (HoldRel σ) (replaceHeldE hE tn to hn ho) (replaceHeld c r xk) ∧ Distinct σ (replaceHeldE hE tn to hn ho)

/-- The renaming after a holding with tag `t` is re-recorded under the fresh
tag `t'` and the static side moves it to variable `z`. -/
def renameAt (σ : Nat → VarId) (t' : Nat) (z : VarId) : Nat → VarId := fun u => if u = t' then z else σ u

/-- P02: re-recording a holding (`case` onto its payload, `Full` onto its
result) agrees with the lowering's moving it to the new variable. -/
def RerecordGoal : Prop :=
  ∀ (σ : Nat → VarId) (hE : List HoldE) (hS : List (Nat × VarId)) (t t' : Nat) (w : Value)
    (f : TyId → TyId) (x z : VarId),
    LRel (HoldRel σ) hE hS → Distinct σ hE → hE.any (·.tag == t) = true → σ t = x →
    (∀ h ∈ hE, h.tag < t') → z ∉ hS.map (·.2) →
    LRel (HoldRel (renameAt σ t' z)) (rerecord hE t t' w f) (refineS hS x [z]) ∧
      Distinct (renameAt σ t' z) (rerecord hE t t' w f)

end CoreE.Problems
