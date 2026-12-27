/-
How a Core-E state stands to a static configuration and a Core-K frame
(theorem 2, step 2).

Values agree only on the variables of the current lexical scope: `gen` never
drops a binding whose scope ended, so a block's configuration can map a name
that the Core-E run has since bound again elsewhere; `scopeOk` keeps the
block's code from reading it. The scope of the current expression and of
every continuation frame comes from `scopeOk`, which `lowerEntry` checked for
the whole body.

A static continuation ends in `.out b live` when the run is inside a `case`
or a `join`: `gen` moves the frames that follow into the merge block's
configuration. `KontRel` follows that configuration down, and records what a
jump to the merge block or to a definition of the `join` needs: the target's
configuration, and that its values agree with the current run on the target's
scope. Those agreements are kept for the current renaming `σ` and holdings,
step by step, because Core-E only binds names outside every pending scope and
Core-K only binds variables that are fresh for every pending target.
-/
module

public import CoreE.Proof.Output
public import CoreE.Proof.Cleanup

public section

namespace CoreE
open CoreK

/-- What both sides read values and holdings from at one moment: the
renaming from Core-E holding tags to Core-K variables, the holdings, and the
two environments. -/
structure Ctx where
  σ : Nat → VarId
  hE : List HoldE
  hS : List (Nat × VarId)
  envE : Array (Option EV)
  envK : Env

/-- A Core-E value and the atom the lowering keeps for it: the same value and
the same holding. -/
@[expose] def VAgree (x : Ctx) (ev : EV) (a : Atom) : Prop :=
  evalAtom x.envK a = some ev.v ∧ ValRel x.σ x.hE x.hS ev a

/-- The variables of scope `vs` that `gam` maps agree. -/
@[expose] def Agree (x : Ctx) (gam : Array (Option Atom)) (vs : List EVar) : Prop :=
  ∀ v ∈ vs, ∀ a, gam[v.toNat]? = some (some a) → ∃ ev, (x.envE[v.toNat]?).join = some ev ∧ VAgree x ev a

/-- A Core-E continuation frame and the static frame `gen` keeps for it. -/
@[expose] def FrameRel (x : Ctx) : Frame → SFrame → Prop
  | .values d r, .values d' r' => r = r' ∧ LRel (VAgree x) d d'
  | .let_ xs b, .let_ xs' b' => xs = xs' ∧ b = b'
  | .seq b, .seq b' => b = b'
  | .scope, .scope => True
  | .op o d r, .op o' _ d' r' => o = o' ∧ r = r' ∧ LRel (VAgree x) d d'
  | .await l, .await k => l = k
  | .case arms, .case arms' => arms = arms'
  | .jump h d r, .jump h' d' r' => h = h' ∧ r = r' ∧ LRel (VAgree x) d d'
  | .ret d r, .ret d' r' => r = r' ∧ LRel (VAgree x) d d'
  | .fail, .fail => True
  | .replace y, .replace y' yk => y = y' ∧ ∃ ev, (x.envE[y.toNat]?).join = some ev ∧ VAgree x ev (.var yk)
  | _, _ => False

/-- The expressions a frame still evaluates are well scoped in `vs`, with the
labels `ls` in scope. -/
@[expose] def FrameOk (e : EEntry) (vs : List EVar) (ls : List Label) : Frame → Prop
  | .values _ r | .op _ _ r | .ret _ r => scopeOks e vs ls r = .ok ()
  | .jump h _ r => h ∈ ls ∧ scopeOks e vs ls r = .ok ()
  | .let_ xs b => ∃ vs', bindNames e vs xs = .ok vs' ∧ scopeOk e vs' ls b = .ok ()
  | .seq b => scopeOk e vs ls b = .ok ()
  | .case arms => scopeArms e vs ls arms = .ok ()
  | .replace y => y ∈ vs
  | _ => True

/-- A Core-E continuation, the static one, the `join` definitions in scope and
the scope the top frame resumes in. -/
inductive KontRel (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (x : Ctx) :
    List Frame → List SFrame → List JInfo → List EVar → Prop
  | nil {vs : List EVar} : KontRel cx ke T W x [] [] [] vs
  | frame {f : Frame} {sf : SFrame} {kE : List Frame} {sk : List SFrame} {joins : List JInfo} {vf vk : List EVar} :
      FrameRel x f sf → FrameOk cx.e vf (joins.map (·.label)) f → (∀ v ∈ vk, v ∈ vf) →
      KontRel cx ke T W x kE sk joins vk → KontRel cx ke T W x (f :: kE) (sf :: sk) joins vf
  /-- Inside a `case`: what follows it is the merge block's, from `base`. -/
  | outCase {kE : List Frame} {b : BlockId} {live : List VarId} {base : Cfg} {vk : List EVar} :
      live = base.live → (∀ co, W b.toNat = some co → SameBase co base) →
      KontRel cx ke T W x kE base.sk base.joins vk → Agree x base.gam vk → depth kE = base.lvl →
      KontRel cx ke T W x kE [.out b (live.map .var)] base.joins vk
  /-- Inside a `join` entered from `c`: Core-E keeps the `join` frame; the
  definitions' blocks and the merge block share the scope `vj` of the `join`. -/
  | outJoin {defs : List (Label × List JParam × Expr)} {kE : List Frame} {b : BlockId} {live : List VarId}
      {c : Cfg} {atK : List (EVar × VarId)} {plans : List Plan} {vj vk : List EVar} :
      JoinOk cx ke T W c defs b live atK plans → KontRel cx ke T W x kE c.sk c.joins vk → (∀ v ∈ vk, v ∈ vj) →
      Agree x (forget c.gam (atK.map (·.2))) vj → depth kE = c.lvl →
      scopeDefs cx.e vj (c.joins.map (·.label) ++ defs.map (·.1)) defs = .ok () →
      (defs.map (·.1)).Nodup → (∀ h ∈ defs.map (·.1), h ∉ c.joins.map (·.label)) →
      KontRel cx ke T W x (.join defs :: kE) [.out b (live.map .var)] (c.joins ++ plans.map (·.info)) vj

/-- What follows a cleanup, on both sides. An exit's values are the atoms'
values; it gives what the `ok` exit's `give` positions carry and hands what
the `hand` variables hold. -/
@[expose] def NextRel (cx : LCx) (x : Ctx) : Next → SNext → Prop
  | .ret vs, .ret as => LRel (VAgree x) vs as
  | .jump h vs, .jump h' as => h = h' ∧ LRel (VAgree x) vs as
  | .exit k vals given handed, .exit k' as hand =>
      k = k' ∧ evalAtoms x.envK as = some vals ∧
      given = (if k = .ok then ((exitOf cx .ok).map fun _ => pickTokens vals (cx.sig.ownPos cx.c.outputs)).getD [] else []) ∧
      (evalAtoms x.envK (hand.map Atom.var)).map (·.flatMap Value.tokens) = some handed
  | _, _ => False

/-- What follows the stop self-check, on both sides. -/
@[expose] def PlanRel (x : Ctx) : PlanNext → SPlanNext → Prop
  | .ret vs, .ret as | .done vs, .done as => LRel (VAgree x) vs as
  | .park t l, .park a k => VAgree x t a ∧ l = k
  | _, _ => False

/-- The control of a Core-E state and of a static configuration. The stop
self-check of task `t` reads the context `cv` holds. -/
@[expose] def CtlRel (cx : LCx) (x : Ctx) : Ctl → SCtl → Prop
  | .eval e, .eval e' => e = e'
  | .ret vs, .ret as => LRel (VAgree x) vs as
  | .exec o vs, .exec o' _ as => o = o' ∧ LRel (VAgree x) vs as
  | .park t l, .park a k => VAgree x t a ∧ l = k
  | .clean todo n, .clean todo' n' => todo.map x.σ = todo' ∧ NextRel cx x n n'
  | .plan s t n, .plan cv s' n' => s = s' ∧ evalAtom x.envK (.var cv) = some (.ctx .run t) ∧ PlanRel x n n'
  | _, _ => False

/-- The continuation part of a match. While a jump's cleanup runs, Core-E's
continuation is already the target `join`'s frame and below, and the static
configuration has dropped its frames (`jumpCfg`); the target's record relates
them, the target is one of that frame's definitions, the merge after it is
that `join`'s (JoinOk, as `gen` entered it), and the `join` definitions in
scope there are a prefix of `c.joins`.
While an exit's cleanup runs, nothing follows. -/
@[expose] def KontOk (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (x : Ctx) (kE : List Frame)
    (c : Cfg) (vs : List EVar) : Prop :=
  match c.ctl with
  | .clean _ (.jump h _) => ∃ defs k b live joins rest vf, kE = .join defs :: k ∧ h ∈ defs.map Prod.fst ∧
      c.joins = joins ++ rest ∧
      (∀ v ∈ vf, v ∈ vs) ∧ KontRel cx ke T W x kE [.out b live] joins vf ∧
      ∃ c0 atK plans live0, JoinOk cx ke T W c0 defs b live0 atK plans ∧ live = live0.map .var ∧
        joins = c0.joins ++ plans.map (·.info)
  | .clean _ (.exit ..) => True
  | _ => ∃ vf, (∀ v ∈ vf, v ∈ vs) ∧ KontRel cx ke T W x kE c.sk c.joins vf

/-- A held `v` of kind `k` is released by its request on `w`: an `Empty+C` on the
object in it, any other value on itself. -/
@[expose] def ReleasedOn (k : Kind) (v w : Value) : Prop :=
  match k with
  | .opt _ => caseTag v = some ("Full", [w]) ∧ v.tokens = w.tokens
  | _ => v = w

/-- Core-K waits at the request Core-E is about to make, past what the code
from `c` runs first, with no statement left in its block: a request's `ask`
after its precondition checks, which hold of its operands on `store`; or a
release's `ask` after the `case` of an `Empty+C` and the `view` the request
may need, on the released value. Core-E stays while no reply comes, so Core-K
must be able to stand here. -/
@[expose] def WaitAt (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (store : Store) (c : Cfg)
    (fr : CoreK.Frame) : Prop :=
  ∃ blk, ke.blocks[fr.block]? = some blk ∧ fr.pc = blk.stmts.size ∧
    ((∃ (r : UInt32) (l : Loc) (as : List Atom) (rq : Request) (vals : List Value),
        c.ctl = .exec (.ask r) l as ∧ cx.sig.requests[r.toNat]? = some rq ∧
        OpImpl cx ke T W c [] [] blk.edge ∧ evalAtoms fr.env as = some vals ∧
        ∀ pr ∈ rq.pres, pr.holds cx.sig store vals = true) ∨
     (∃ (x : VarId) (todo : List VarId) (next : SNext) (rel : UInt32) (rq : Request) (y : Reply) (n : BlockId)
        (o : VarId) (w : Value), c.ctl = .clean (x :: todo) next ∧
        cx.p.releaseOf (T x) = some rel ∧ cx.sig.requests[rel.toNat]? = some rq ∧ rq.replies[0]? = some y ∧
        Params ke T n.toNat [] ∧
        W n.toNat = some { c.passed with ctl := .clean todo next, held := c.held.filter (·.2 != x), gam := forget c.passed.gam [x] } ∧
        blk.edge = .ask (opRef rq.name rel rq.targs) #[.var o] .none
          #[{ tag := y.tag, binds := #[], target := { block := n, args := #[] } }] ∧
        evalAtom fr.env (.var o) = some (releaseArg cx.p rel (T x) w) ∧
        ∃ v, evalAtom fr.env (.var x) = some v ∧ ReleasedOn (cx.sig.kindOf (T x)) v w))

/-- Where the Core-K frame stands: at the code `gen` emits from `c`, or waiting
at the request Core-E is about to make (`WaitAt`). -/
@[expose] def CodeAt (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (store : Store) (c : Cfg)
    (fr : CoreK.Frame) : Prop :=
  (∃ blk, ke.blocks[fr.block]? = some blk ∧ Impl cx ke T W c (blk.stmts.toList.drop fr.pc) blk.edge) ∨
  WaitAt cx ke T W store c fr

/-- The values a continuation frame holds. -/
@[expose] def Frame.evs : Frame → List EV
  | .values d _ | .op _ d _ | .jump _ d _ | .ret d _ => d
  | _ => []

/-- The values the control holds. -/
@[expose] def Ctl.evs : Ctl → List EV
  | .ret vs | .exec _ vs => vs
  | .park t _ => [t]
  | .clean _ (.ret vs) | .clean _ (.jump _ vs) => vs
  | .plan _ _ (.ret vs) | .plan _ _ (.done vs) => vs
  | .plan _ _ (.park t _) => [t]
  | _ => []

/-- Every holding tag that `ev` carries is below `n`. -/
@[expose] def EV.Below (n : Nat) (ev : EV) : Prop := ∀ t, ev.tag = some t → t < n

/-- The renaming and both sides at one moment. -/
@[expose] def Match.ctx (σ : Nat → VarId) (sE : State) (c : Cfg) (fr : CoreK.Frame) : Ctx :=
  ⟨σ, sE.held, c.held, sE.env, fr.env⟩

/-- What a Core-E state of entry `cx.e` with scope `vs`, a static
configuration `c` and a Core-K frame of the lowered entry `ke` (entry `eid`)
agree on, wherever the code stands: values, holdings, continuation and the
run's context. -/
structure Agrees (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (σ : Nat → VarId) (sE : State) (c : Cfg) (fr : CoreK.Frame) (vs : List EVar) : Prop where
  entry : fr.entry = eid
  agree : Agree (Match.ctx σ sE c fr) c.gam vs
  held : LRel (HoldRel σ) sE.held c.held
  distinct : Distinct σ sE.held
  /-- Each holding has its own tag: a new one always takes a fresh tag. -/
  unique : (sE.held.map (·.tag)).Nodup
  vals : ∀ h ∈ sE.held, evalAtom fr.env (.var (σ h.tag)) = some h.val ∧ T (σ h.tag) = h.ty
  ledger : fr.held.Perm (sE.held.flatMap (·.val.tokens))
  tags : ∀ h ∈ sE.held, h.tag < sE.tags
  envTags : ∀ (v : Nat) (ev : EV) (t : Nat), (sE.env[v]?).join = some ev → ev.tag = some t → t < sE.tags
  kontTags : ∀ f ∈ sE.kont, ∀ ev ∈ f.evs, ev.Below sE.tags
  /-- Both sides know the same of what is only lent to them. -/
  lent : sE.lent = fr.lent
  loans : sE.loans = fr.loans
  envSize : fr.env.size = ke.vars.size
  /-- Core-E's environment has a place for every variable of the entry. -/
  envESize : sE.env.size = cx.e.vars.size
  depth : depth sE.kont = c.lvl
  kont : KontOk cx ke T W (Match.ctx σ sE c fr) sE.kont c vs
  labels : (c.joins.map (·.label)).Nodup
  /-- The run's context: a context the entry runs in, on both sides, in
  Core-K a variable among the entry's inputs. -/
  runCtx : ∀ cv, c.ctxVar = some cv → (∃ blk0, ke.blocks[0]? = some blk0 ∧ cv ∈ blk0.params.toList.map (·.1)) ∧
    ∃ k n, sE.ctx = some (.ctx k n) ∧ evalAtom fr.env (.var cv) = some (.ctx k n) ∧ k ∈ cx.c.ctxs
  noCtx : c.ctxVar = none → sE.ctx = none
  /-- Every configuration of the entry has the start's context variable. -/
  ctxStart : ∀ c0, W 0 = some c0 → c.ctxVar = c0.ctxVar

/-- A running Core-E state, a static configuration and a Core-K frame that
agree, where the frame's remaining code is what `gen` emits from `c`. -/
structure Match (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (σ : Nat → VarId) (sE : State) (c : Cfg) (fr : CoreK.Frame) (vs : List EVar) : Prop
    extends Agrees cx ke T W eid σ sE c fr vs where
  code : CodeAt cx ke T W sE.store c fr
  ctl : CtlRel cx (Match.ctx σ sE c fr) sE.ctl c.ctl
  /-- What a cleanup still releases is held, each once; during an exit's
  cleanup the frame holds what the exit gives and hands and what is still
  to release. -/
  todo : ∀ todo n, sE.ctl = .clean todo n → todo.Nodup ∧ (∀ t ∈ todo, sE.held.any (·.tag == t) = true) ∧
    ∀ k vals «given» handed, n = .exit k vals «given» handed →
      fr.held.Perm («given» ++ handed ++ (sE.held.filter (todo.contains ·.tag)).flatMap (·.val.tokens))
  wellScoped : ∀ e', sE.ctl = .eval e' → scopeOk cx.e vs (c.joins.map (·.label)) e' = .ok ()
  ctlTags : ∀ ev ∈ sE.ctl.evs, ev.Below sE.tags

/-- The last step of a run: Core-E is about to finish with `vals`, giving
`given` and handing `handed`, and the Core-K frame is at the `end` that does
the same and holds exactly those. A final entry's exit has already cleared
Core-E's holdings, which is why this is not a `Match`. -/
structure MatchExit (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (sE : State) (c : Cfg) (fr : CoreK.Frame) : Prop where
  entry : fr.entry = eid
  code : ∃ blk, ke.blocks[fr.block]? = some blk ∧ Impl cx ke T W c (blk.stmts.toList.drop fr.pc) blk.edge
  next : ∃ k vals «given» handed as hand, sE.ctl = .clean [] (.exit k vals «given» handed) ∧
    c.ctl = .clean [] (.exit k as hand) ∧ evalAtoms fr.env as = some vals ∧
    «given» = (if k = .ok then ((exitOf cx .ok).map fun _ => pickTokens vals (cx.sig.ownPos cx.c.outputs)).getD [] else []) ∧
    (evalAtoms fr.env (hand.map Atom.var)).map (·.flatMap Value.tokens) = some handed ∧
    fr.held.Perm («given» ++ handed)

/-- The relation of theorem 2 between traced runs of entry `eid` alone: the
same trace, status and store, and while running, one Core-K frame that
matches the Core-E state. -/
@[expose] def SimRel (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  x.2 = y.2 ∧ x.1.status = y.1.status ∧ x.1.store = y.1.store ∧
  (x.1.status = .run → ∃ c fr, y.1.stack = [fr] ∧
    ((∃ σ vs, Match cx ke T W eid σ x.1 c fr vs) ∨ MatchExit cx ke T W eid x.1 c fr))

/-! ## The stack -/

/-- What the relation keeps for one entry: its lowering context, its Core-K
entry, the types of its variables and the configuration of each block. -/
structure Wit where
  cx : LCx
  ke : Entry
  T : VarId → TyId
  W : Nat → Option Cfg

/-- `wit` witnesses the lowering `es` of every entry of `p`. -/
@[expose] def WitOk (p : EProgram) (es : Array Entry) (wit : Nat → Wit) : Prop :=
  ∀ i (h : i < p.entries.size), (wit i).cx.p = p ∧ (wit i).cx.e = p.entries[i] ∧
    p.sigma.contractOf p.entries[i].name = some (wit i).cx.c ∧ es[i]? = some (wit i).ke ∧
    Lowered (wit i).cx (wit i).ke (wit i).T (wit i).W

/-- The configuration in which `c`, at `call` of an entry with contract `ce`
on `as`, awaits the callee's exit, `held1` being what it still holds: the
moved names retire (`replyCfg` continues from it). -/
@[expose] def callCfg (cx : LCx) (c : Cfg) (as : List Atom) (ce : Contract) (held1 : List (Nat × VarId)) : Cfg :=
  { c.passed with ctl := .ret [], held := held1,
                  gam := forget c.passed.gam (movedVars c.held (picks as.toArray (cx.sig.ownPos ce.inputs))) }

/-- What a caller that goes by contract `g` may rely on of the entry that it
entered, whose contract is `f`: results of the same types, and no exit that `g`
does not have. -/
structure Returns (g f : Contract) : Prop where
  outputs : f.outputs = g.outputs
  exits : ∀ x ∈ f.exits, ∃ y ∈ g.exits, y.kind = x.kind

/-- A caller of entry `eid` suspended at a call, with `callee` the entry above
it on the stack: the Core-E state as `callE` keeps it, the callee's holdings
taken, and the Core-K frame at the `call` edge `gen` emits for it, which agree
on the configuration that receives the callee's exit. The store is the
callee's. -/
structure CallerMatch (w : Wit) (eid callee : Nat) (sE : State) (fr : CoreK.Frame) : Prop where
  run : sE.status = .run
  call : ∃ (o : Op) (args : List EV) (c : Cfg) (l : Loc) (as : List Atom) (ce : Contract)
      (held1 : List (Nat × VarId)) (blk : Block) (σ : Nat → VarId) (vs : List EVar),
    sE.ctl = .exec o args ∧ o.calls = true ∧ c.ctl = .exec o l as ∧ w.cx.p.callOf o = some ce ∧
    Returns ce (contract w.cx.p (w.cx.p.entry callee)) ∧
    takeS c.held as (w.cx.sig.ownPos ce.inputs).toList = some held1 ∧
    w.ke.blocks[fr.block]? = some blk ∧ OpImpl w.cx w.ke w.T w.W c [] (blk.stmts.toList.drop fr.pc) blk.edge ∧
    Agrees w.cx w.ke w.T w.W eid σ sE (callCfg w.cx c as ce held1) fr vs

/-- The relation of theorem 2 between traced runs of program `p` and its
lowering: the top frames are related as `SimRel` relates an entry run alone,
and while the top runs, each suspended Core-E caller, a call of the entry
above it, matches the Core-K frame at the same depth. -/
@[expose] def SimRelP (p : EProgram) (wit : Nat → Wit) (x : Run × List Event) (y : CoreK.State × List Event) : Prop :=
  x.1.entry < p.entries.size ∧
  SimRel (wit x.1.entry).cx (wit x.1.entry).ke (wit x.1.entry).T (wit x.1.entry).W x.1.entry
    (x.1.top, x.2) ({ y.1 with stack := y.1.stack.take 1 }, y.2) ∧
  (x.1.top.status = .run → LRel (fun (cl : Caller × Nat) fr => cl.1.entry < p.entries.size ∧
    CallerMatch (wit cl.1.entry) cl.1.entry cl.2 cl.1.st fr)
    (x.1.calls.zip (x.1.entry :: x.1.calls.map (·.entry))) (y.1.stack.drop 1))

end CoreE
