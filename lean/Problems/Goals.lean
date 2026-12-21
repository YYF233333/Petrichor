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

/-! ## Theorem 2: the second wave of case problems -/

/-- P13: the pushes not yet proven: `case`, `join`, `replace`, `scope`,
`values []`, `op o []`. Core-K stays; the measure falls. -/
def PushGoal : Prop :=
  CaseGoal fun _ st => ∃ e, st.ctl = .eval e ∧
    ((∃ x arms, e = .case x arms) ∨ (∃ defs x, e = .join defs x) ∨ (∃ x y, e = .replace x y) ∨
      (∃ n x, e = .scope n x) ∨ e = .values [] ∨ ∃ o l, e = .op o [] l)

/-- A pop case: from a `Match` whose static continuation does not start with
a merge jump, which `SingleGoal` first runs (MergeGoal). -/
def PopGoal (P : LCx → State → Prop) : Prop :=
  ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (σ : Nat → VarId) (sE : State) (tr : List Event) (c : Cfg) (fr : CoreK.Frame) (vs : List EVar)
    (y : CoreK.State × List Event),
    Setting cx ke T W eid es h → Match cx ke T W eid σ sE c fr vs → y.1.stack = [fr] → y.2 = tr →
    y.1.status = .run → y.1.store = sE.store → sE.status = .run → (∀ b l k, c.sk ≠ .out b l :: k) →
    P cx sE → SimOne cx ke T W eid es h (sE, tr) y

/-- The frames a value returns to with Core-K silent and no holding moving. -/
def silentFrame : Frame → Prop
  | .values .. | .op .. | .seq _ | .let_ .. => True
  | .jump _ _ (_ :: _) | .ret _ (_ :: _) => True
  | _ => False

/-- P14: silent pops, and a cleanup with nothing left before a return. -/
def SilentPopGoal : Prop :=
  PopGoal (fun _ st => ∃ vs f k, st.ctl = .ret vs ∧ st.kont = f :: k ∧ silentFrame f) ∧
    CaseGoal fun _ st => ∃ vs, st.ctl = .clean [] (.ret vs)

/-- The frames whose pop moves holdings or ends the expression. -/
def holdingFrame : Frame → Prop
  | .scope | .replace _ | .fail | .await => True
  | .jump _ _ [] | .ret _ [] => True
  | _ => False

/-- P15: pops that move holdings or end the body, a value with no frame left,
and `return()` and `jump h()`, which need no operand. -/
def HoldPopGoal : Prop :=
  PopGoal (fun _ st => (∃ vs f k, st.ctl = .ret vs ∧ st.kont = f :: k ∧ holdingFrame f) ∨
      ∃ vs, st.ctl = .ret vs ∧ st.kont = []) ∧
    CaseGoal fun _ st => st.ctl = .eval (.ret []) ∨ ∃ h, st.ctl = .eval (.jump h [])

/-- P16: a value returns to a `case` frame. -/
def CasePopGoal : Prop :=
  PopGoal fun _ st => ∃ v arms k, st.ctl = .ret [v] ∧ st.kont = .case arms :: k

/-- P17: a value returns to a `join` frame: Core-K jumps to its merge block. -/
def JoinPopGoal : Prop :=
  CaseGoal fun _ st => ∃ vs defs k, st.ctl = .ret vs ∧ st.kont = .join defs :: k

/-- P18: one release of a cleanup. -/
def ReleaseGoal : Prop :=
  CaseGoal fun _ st => ∃ t todo next, st.ctl = .clean (t :: todo) next

/-- P19: a cleanup done before a jump, which enters the `join` definition, or
before an exit, the last step of a run alone. -/
def CleanDoneGoal : Prop :=
  CaseGoal fun _ st => (∃ h vs, st.ctl = .clean [] (.jump h vs)) ∨
    ∃ k vals given handed, st.ctl = .clean [] (.exit k vals given handed)

/-- P20: a request. -/
def AskGoal : Prop :=
  CaseGoal fun _ st => ∃ r args, st.ctl = .exec (.ask r) args

/-- P21: slot and value ops. -/
def SlotOpGoal : Prop :=
  CaseGoal fun _ st => ∃ o args, st.ctl = .exec o args ∧
    ((∃ s, o = .load s ∨ o = .swapIn s ∨ o = .swapOut s) ∨ ∃ ty, o = .full ty ∨ o = .empty ty ∨ o = .view ty)

/-- Every running Core-E state not at a call steps as the simulation asks. -/
def StepGoal : Prop :=
  CaseGoal fun _ st => ∀ f args, st.ctl ≠ .exec (.direct f) args

/-- P24: `StepGoal` from the case goals. -/
def SingleGoal : Prop :=
  MergeGoal → PrimPreGoal → PlanGoal → ParkGoal → PushGoal → SilentPopGoal → HoldPopGoal →
    CasePopGoal → JoinPopGoal → ReleaseGoal → CleanDoneGoal → AskGoal → SlotOpGoal → StepGoal

/-! ## Theorem 2: the stack -/

/-- What one related pair of runs must allow, as `SimStep` asks. -/
def SimOneP (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) (x : Run × List Event)
    (y : CoreK.State × List Event) : Prop :=
  (SimRelP p wit (tP p h x) y ∧ μP (tP p h x) < μP x) ∨
  ∃ k, SimRelP p wit (tP p h x) (iter (tK { p.sigma with entries := es } h) (k + 1) y) ∧
    ∀ i ≤ k, obsY (iter (tK { p.sigma with entries := es } h) i y) = obsY y ∨
      obsY (iter (tK { p.sigma with entries := es } h) i y) = ((tP p h x).1.top.status, (tP p h x).2)

/-- What a stack case assumes. -/
structure StackSetting (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) : Prop where
  wit : WitOk p es wit
  sigma : checkSigma p.sigma = .ok ()
  host : THost.ok p.sigma h

/-- P22: a call. -/
def CallGoal : Prop :=
  ∀ (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) (x : Run × List Event)
    (y : CoreK.State × List Event),
    StackSetting p es wit h → SimRelP p wit x y → x.1.top.status = .run →
    (∃ f args, x.1.top.ctl = .exec (.direct f) args) → SimOneP p es wit h x y

/-- P23: a callee's last step, which returns to its caller. -/
def ReturnGoal : Prop :=
  ∀ (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) (x : Run × List Event)
    (y : CoreK.State × List Event),
    StackSetting p es wit h → SimRelP p wit x y → x.1.top.status = .run → x.1.calls ≠ [] →
    (∃ k vals given handed, x.1.top.ctl = .clean [] (.exit k vals given handed)) → SimOneP p es wit h x y

/-- P25: theorem 2, from the single-frame step lifted over the callers, the
call, the return, the start and a witness for every checked program. -/
def RunGoal : Prop :=
  StepGoal → LiftGoal → CallGoal → ReturnGoal → StartGoal →
    (∀ p, checkE p = .ok () → ∃ es wit, lowerE p = { p.sigma with entries := es } ∧ WitOk p es wit) →
    LoweringPreserves

/-! ## Theorem 2, step 5: the lowering's witness

`CoreE/Proof/Gen.lean` defines what a `gen` call gives (`GenOk`) and the
order in which `gen` recurses (`GenLt`). P26 is the bookkeeping of a call;
P27–P36 prove `GenOk` by induction on `GenLt`, each for the configurations
of some branches of `gen`. -/

/-- P26 (B2): a `gen` call only adds to its state. It keeps the variables,
types, blocks and configurations it found and the tables in step; it changes
the merge record only of a block a frame of `c` leads to; every
configuration it records has `c`'s context variable; and the code it
returns and every block it adds bind only new variables and go only to new
blocks or to those `c` refers to. -/
def GenFreshGoal : Prop :=
  ∀ (cx : LCx) (c : Cfg) (s : GS) (ss : List Stmt) (ed : Edge) (s' : GS),
    s.Sized → gen cx c s = .ok ((ss, ed), s') →
    Reaches s s' ∧ s'.Sized ∧
    (∀ b, b < s.blocks.size → s'.outs[b]? ≠ s.outs[b]? → ∃ ob live0, SFrame.out ob live0 ∈ c.sk ∧ ob.toNat = b) ∧
    (∀ b co, s.blocks.size ≤ b → s'.cfgs[b]? = some (some co) → co.ctxVar = c.ctxVar) ∧
    CodeIn c s s' (codeBinds ss ed) ed ∧
    ∀ b blk, s.blocks.size ≤ b → s'.blocks[b]? = some blk →
      CodeIn c s s' (blk.params.toList.map (·.1) ++ codeBinds blk.stmts.toList blk.edge) blk.edge

/-- A step of the induction on `gen` (B3): `GenOk` of the configurations `P`
picks, given `GenOk` of every configuration `gen` recurses to from them
(`GenLt`) and the bookkeeping of P26. -/
def GenStep (P : Cfg → Prop) : Prop :=
  GenFreshGoal → ∀ (cx : LCx) (c : Cfg), checkSigma cx.sig = .ok () → P c →
    (∀ c', GenLt cx c' c → GenOk cx c') → GenOk cx c

/-- P27: the branches of `gen` that emit nothing and go on from one
configuration (`SStep`): every push, and the pops of a `values`, `let`,
`seq`, `scope`, `op`, `await` or `replace` frame, and of a `jump` or
`return` frame with operands still to evaluate. -/
def SilentCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .eval (.atom _), _ | .eval (.values _), _ | .eval (.let_ ..), _ | .eval (.seq ..), _
  | .eval (.scope ..), _ | .eval (.op ..), _ | .eval (.await ..), _ | .eval (.replace ..), _
  | .eval (.jump _ (_ :: _)), _ | .eval (.ret (_ :: _)), _ | .eval (.fail ..), _ => True
  | .ret _, .values .. :: _ | .ret _, .let_ .. :: _ | .ret _, .seq _ :: _ | .ret _, .scope :: _
  | .ret _, .op .. :: _ | .ret _, .await _ :: _ | .ret _, .replace .. :: _
  | .ret _, .jump _ _ (_ :: _) :: _ | .ret _, .ret _ (_ :: _) :: _ => True
  | _, _ => False

/-- P28: the branches that leave for a cleanup or the stop self-check: a
`jump` or `return` whose operands are evaluated, the body's value, and a
`fail` frame. -/
def LeaveCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .eval (.jump _ []), _ | .eval (.ret []), _ | .ret _, [] | .ret _, .jump _ _ [] :: _
  | .ret _, .ret _ [] :: _ | .ret _, .fail :: _ => True
  | _, _ => False

/-- P29: a cleanup: a release, or what follows the last one. -/
def CleanCfg (c : Cfg) : Prop :=
  match c.ctl with
  | .clean .. => True
  | _ => False

/-- P30: a `case` expression, which reserves its merge block and makes it
from the record its paths fix, and a value falling through to a merge. -/
def MergeCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .eval (.case ..), _ | .ret _, .out .. :: _ => True
  | _, _ => False

/-- P31: a value returning to a `case` frame: one block per arm. -/
def CasePopCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .ret _, .case _ :: _ => True
  | _, _ => False

/-- P32: a `join` expression: a block per definition, then the body, then
the merge block. -/
def JoinCfg (c : Cfg) : Prop :=
  match c.ctl with
  | .eval (.join ..) => True
  | _ => False

/-- P33: the check chain `wrapChecks` emits before an op, as `OpImpl.check`
describes it, given the blocks that raise each check's error and the code
of the op itself. It adds only blocks it records no configuration for, and
leaves the merge records alone. -/
def GenWrapGoal : Prop :=
  ∀ (cx : LCx) (c : Cfg) (o : Op) (l : String) (as : List Atom) (cs : List (Fact × String))
    (bads : List (Fact × BlockId)) (known : List Fact) (run : List Stmt × Edge) (s : GS) (ss : List Stmt)
    (ed : Edge) (s' : GS),
    c.ctl = .exec o l as → s.Ok → WF c s → wrapChecks cx c bads known run s = .ok ((ss, ed), s') →
    cs.map (·.1) = bads.map (·.1) →
    Reaches s s' ∧ s'.Ok ∧ (∀ b, b < s.blocks.size → s'.outs[b]? = s.outs[b]?) ∧
    (∀ b, s.blocks.size ≤ b → b < s'.blocks.size → s'.cfgs[b]? = some none) ∧
    ∀ sf, Keep s s' sf →
      (∀ fb ∈ cs.zip bads, ∃ r, cx.p.failOf fb.1.2 = some r ∧ cx.quiet r = true ∧
        Params (sf.entry cx) sf.T fb.2.2.toNat [] ∧
        sf.W fb.2.2.toNat = some { c with ctl := .exec (.ask r) l [.lit (.loc l)] }) →
      OpImpl cx (sf.entry cx) sf.T sf.W c [] run.1 run.2 →
      OpImpl cx (sf.entry cx) sf.T sf.W c cs ss ed

/-- P34: an op that goes on in the same block: a primitive, `Full`,
`Empty`, `view`, `swapIn`, `swapOut`. -/
def Op1Cfg (c : Cfg) : Prop :=
  match c.ctl with
  | .exec (.prim _) .. | .exec (.full _) .. | .exec (.empty _) .. | .exec (.view _) ..
  | .exec (.swapIn _) .. | .exec (.swapOut _) .. => True
  | _ => False

/-- P35: an op that ends its block with arms: a slot read, a request, a call. -/
def Op2Cfg (c : Cfg) : Prop :=
  match c.ctl with
  | .exec (.load _) .. | .exec (.ask _) .. | .exec (.direct _) .. => True
  | _ => False

/-- P36: a wait, and the stop self-check. -/
def WaitCfg (c : Cfg) : Prop :=
  match c.ctl with
  | .park .. | .plan .. => True
  | _ => False

def GenSilentGoal : Prop := GenStep SilentCfg
def GenLeaveGoal : Prop := GenStep LeaveCfg
def GenCleanGoal : Prop := GenStep CleanCfg
def GenMergeGoal : Prop := GenStep MergeCfg
def GenCaseGoal : Prop := GenStep CasePopCfg
def GenJoinGoal : Prop := GenStep JoinCfg
def GenOp1Goal : Prop := GenWrapGoal → GenStep Op1Cfg
def GenOp2Goal : Prop := GenWrapGoal → GenStep Op2Cfg
def GenWaitGoal : Prop := GenStep WaitCfg

end CoreE.Problems
