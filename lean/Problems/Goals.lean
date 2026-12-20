/-
Goals for outside provers. Frozen: each problem proves one `Prop` defined
here, in its own file `Problems/Pxx.lean`, and `tools/accept_problem.py`
checks that the proof has exactly this type.
-/
import CoreE
import CoreK.Statement

namespace CoreE.Problems
open CoreK

/-- The Core-K program of a lowered entry list: Σ with the lowered entries. -/
abbrev kprog (cx : LCx) (es : Array Entry) : Program := { cx.sig with entries := es }

/-- What is observed of a traced Core-K state. -/
def obsY (y : CoreK.State × List Event) : Status × List Event := (y.1.status, y.2)

/-- What is observed of a traced Core-E state. -/
def obsX (x : State × List Event) : Status × List Event := (x.1.status, x.2)

/-- What `SimStep` asks of one related pair: Core-E steps alone and the measure
falls, or Core-K follows with `k + 1` steps, each of whose first `k` shows
what Core-E showed before its step or after it and, while running, keeps one
frame. -/
def SimOne (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  (SimRel cx ke T W eid (tE cx.p cx.e h x) y ∧ μE (tE cx.p cx.e h x) < μE x) ∨
  ∃ k, SimRel cx ke T W eid (tE cx.p cx.e h x) (iter (tK (kprog cx es) h) (k + 1) y) ∧
    ∀ i ≤ k, (obsY (iter (tK (kprog cx es) h) i y) = obsY y ∨
        obsY (iter (tK (kprog cx es) h) i y) = obsX (tE cx.p cx.e h x)) ∧
      ((iter (tK (kprog cx es) h) i y).1.status = .run → (iter (tK (kprog cx es) h) i y).1.stack.length = 1)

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

/-! ## Theorem 2: the case problems -/

/-- What a single-frame case assumes: `ke`, entry `eid` of `es`, is the
lowering of `cx.e` with witness `W` and types `T`; `cx.c` is the entry's
contract; Σ passes its check; the host keeps to Σ. -/
structure Setting (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (es : Array Entry) (h : THost) : Prop where
  lowered : Lowered cx ke T W
  entry : es[eid]? = some ke
  contract : cx.sig.contractOf cx.e.name = some cx.c
  sigma : checkSigma cx.sig = .ok ()
  host : THost.ok cx.sig h

/-- A single-frame case: every related pair whose running Core-E state `P`
picks allows one step of the simulation. -/
def CaseGoal (P : LCx → State → Prop) : Prop :=
  ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event),
    Setting cx ke T W eid es h → SimRel cx ke T W eid x y → x.1.status = .run → P cx x.1 →
    SimOne cx ke T W eid es h x y

/-- P07: Core-K steps of one frame that neither leave it nor finish are the
same steps with more frames below it. -/
def LiftGoal : Prop :=
  ∀ (kp : Program) (h : THost) (n : Nat) (st : CoreK.State) (tr : List Event) (rest : List CoreK.Frame),
    st.stack.length = 1 →
    (∀ i ≤ n, (iter (tK kp h) i (st, tr)).1.status = .run → (iter (tK kp h) i (st, tr)).1.stack.length = 1) →
    (∀ i ≤ n, ∀ k vs given handed, (iter (tK kp h) i (st, tr)).1.status ≠ .done k vs given handed) →
    iter (tK kp h) n ({ st with stack := st.stack ++ rest }, tr) =
      ({ (iter (tK kp h) n (st, tr)).1 with stack := (iter (tK kp h) n (st, tr)).1.stack ++ rest },
        (iter (tK kp h) n (st, tr)).2)

/-- P08: a run and its lowering's, started together, are related. -/
def StartGoal : Prop :=
  ∀ (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (eid : Nat) (vs : List Value) (store : Store),
    WitOk p es wit → eid < p.entries.size → vs.length = (p.entry eid).params.length → CtxFits p eid vs →
    SimRelP p wit (startP p eid vs store, []) (start { p.sigma with entries := es } eid vs store, [])

/-- P09: where Core-E returns from inside a `case` to what follows it, Core-K
first jumps to the case's merge block, alone, with no event. -/
def MergeGoal : Prop :=
  ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (σ : Nat → VarId) (sE : State) (c : Cfg) (fr : CoreK.Frame) (vs : List EVar)
    (st : CoreK.State) (tr : List Event) (as : List Atom) (b : BlockId) (live0 : List Atom),
    Setting cx ke T W eid es h → Match cx ke T W eid σ sE c fr vs → st.stack = [fr] → st.status = .run →
    sE.status = .run → c.ctl = .ret as → c.sk = [.out b live0] → (∀ defs k, sE.kont ≠ .join defs :: k) →
    ∃ σ' c' fr' vs', tK (kprog cx es) h (st, tr) = ({ st with stack := [fr'] }, tr) ∧
      Match cx ke T W eid σ' sE c' fr' vs'

/-- P10: a primitive with a precondition: Core-K checks it first. -/
def PrimPreGoal : Prop :=
  CaseGoal fun _ st => ∃ q args pr, st.ctl = .exec (.prim q) args ∧ q.pre = some pr

/-- P11: the stop self-check of task `t`. -/
def PlanGoal : Prop :=
  CaseGoal fun _ st => ∃ s t n, st.ctl = .plan s t n

/-- P12: a wait. -/
def ParkGoal : Prop :=
  CaseGoal fun _ st => ∃ t, st.ctl = .park t

end CoreE.Problems
