/-
Goals for outside provers. Frozen: each problem proves one `Prop` defined
here, in its own file `Problems/Pxx.lean`, and `tools/accept_problem.py`
checks that the proof has exactly this type.
-/
import CoreE
import CoreK.Statement

namespace CoreE.Problems
open CoreK

/-- P00: a related pair whose Core-E run has finished or is stuck stays related. -/
def HaltedGoal : Prop :=
  ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event),
    SimRel cx ke T W eid x y → x.1.status ≠ .run → SimOne cx ke T W eid es h x y

/-- P03: Core-K admission is sound on the subset: an admitted program, called
within its contract and run against any host that answers within Σ, is never
stuck (`CoreK.soundness` before holdings were decided by type). -/
def SoundnessGoal : Prop :=
  ∀ {p : CoreK.Program}, CoreK.check p = .ok () → ∀ {eid : Nat} {vs : List CoreK.Value} {store : CoreK.Store},
    CoreK.Ready p eid vs store → ∀ {host : CoreK.Host}, host.ok p → ∀ (fuel : Nat) (why : CoreK.Stuck),
    (CoreK.run p host fuel (CoreK.start p eid vs store)).status ≠ .stuck why

/-- P03: a frame of an admitted program that reaches an `end` holds exactly
what that exit gives and hands over (`CoreK.exits_clean`). -/
def ExitsCleanGoal : Prop :=
  ∀ {p : CoreK.Program}, CoreK.check p = .ok () → ∀ {eid : Nat} {vs : List CoreK.Value} {store : CoreK.Store},
    CoreK.Ready p eid vs store → ∀ {host : CoreK.Host}, host.ok p → ∀ (fuel : Nat) {fr : CoreK.Frame} {rest : List CoreK.Frame},
    (CoreK.run p host fuel (CoreK.start p eid vs store)).status = .run →
    (CoreK.run p host fuel (CoreK.start p eid vs store)).stack = fr :: rest →
    ¬ fr.pc < (fr.blk p).stmts.size → CoreK.ExitClean p fr

end CoreE.Problems
