/-
What the lowering emits, as a relation (theorem 2, step 1).

`gen` walks the Core-E machine on static configurations. `SStep c c'` is one
of its steps that emits nothing; `Impl c ss ed` says that the statements `ss`
followed by the edge `ed` are what `gen` emits from configuration `c`, each
constructor one branch of `gen` with the checks the run relies on. A witness
`W` gives, for each Core-K block, the configuration it implements, and `T` the
type of each Core-K variable; a block that `W` leaves out is never entered
(the merge block of a `case` or `join` no path falls through to). `Lowered`
says every witnessed block implements its configuration and block 0 is the
entry's start.

The simulation (steps 2 to 4) uses only `Lowered`. That `lowerE`'s output has
such a witness is step 5 (`witness` in `Witness.lean`).

A new Core-K variable (statement result, arm payload, block parameter) is not
among the variables its configuration can still read (`Cfg.live`), so binding
it disturbs nothing the run still needs. A release's are not among what the
code after each `join` in scope reads either (`Cfg.kept`), which `Cfg.live`
no longer lists while a jump's cleanup runs.
-/
module

public import CoreE.Lower
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-- A holding that goes over to one variable keeps its place. -/
theorem refineS_one (held : List (Nat × VarId)) (x z : VarId) :
    refineS held x [z] = held.map fun (l, y) => (l, if y == x then z else y) := by
  induction held with
  | nil => rfl
  | cons a held ih =>
    obtain ⟨l, y⟩ := a
    simp only [refineS, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [ih]
    by_cases h : y == x <;> simp [h]

/-- A holding that goes over to nothing is gone. -/
theorem refineS_nil (held : List (Nat × VarId)) (x : VarId) : refineS held x [] = held.filter (·.2 != x) := by
  induction held with
  | nil => rfl
  | cons a held ih =>
    obtain ⟨l, y⟩ := a
    simp only [refineS, List.flatMap_cons] at ih ⊢
    rw [ih]
    by_cases h : y == x <;> simp [h, bne]

/-- `a` reads as `a'` under `gam`, as `resolve` reads it. -/
@[expose] def Res (gam : Array (Option Atom)) : Atom → Atom → Prop
  | .var x, a' => gam[x.toNat]? = some (some a')
  | .lit l, a' => l.value.isSome = true ∧ a' = .lit l

/-- A merge block's configuration agrees with the one whose continuation it
takes over, except in control and holdings, and in the names of variables the
arriving paths no longer hold, which retire. -/
@[expose] def SameBase (co base : Cfg) : Prop :=
  (∃ ks, co.gam = forget base.gam ks) ∧ co.joins = base.joins ∧ co.lvl = base.lvl ∧ co.sk = base.sk

/-- Each variable among `as` has the type at its position in `ts`. -/
@[expose] def VarsTyped (T : VarId → TyId) (as : List Atom) (ts : List TyId) : Prop :=
  as.length = ts.length ∧ ∀ at_ ∈ as.zip ts, ∀ x, at_.1 = .var x → T x = at_.2

/-- `block` exists and takes `ps`, typed by `T`. -/
@[expose] def Params (ke : Entry) (T : VarId → TyId) (block : Nat) (ps : List VarId) : Prop :=
  ∃ blk, ke.blocks[block]? = some blk ∧ blk.params.toList = ps.map fun y => (y, T y)

/-- The checks of `checkJump` that the run relies on. -/
structure JumpOk (T : VarId → TyId) (c : Cfg) (h : Label) (as : List Atom) (j : JInfo) : Prop where
  find : c.joins.find? (·.label == h) = some j
  typed : VarsTyped T as j.params
  held : ∀ ma ∈ j.modes.zip as, heldVar c.held ma.2 = (ma.1 != .none)
  arrive : (leaveToS c.held j.lvl (heldArgs j as)).1.filter (·.1 ≤ j.lvl) = arrival j as

/-- The checks of `returnRest`: `rest` is what the `ok` exit leaves. -/
@[expose] def ReturnOk (cx : LCx) (c : Cfg) (as : List Atom) (rest : List (Nat × VarId)) : Prop :=
  (exitOf cx .ok).isSome ∧ takeS c.held as (cx.sig.ownPos cx.c.outputs).toList = some rest ∧
    as.length = cx.c.outputs.size

/-- The holdings after `replace(x, _)` returns `r`: `r`'s takes `xk`'s position
and level, and `xk`'s goes last, to be released. -/
@[expose] def replaceHeld (c : Cfg) (r xk : VarId) : List (Nat × VarId) :=
  let lvl := ((c.held.find? (·.2 == xk)).map (·.1)).getD c.lvl
  (c.held.filter (·.2 != r)).map (fun (l, v) => if v == xk then (lvl, r) else (l, v)) ++ [(lvl, xk)]

/-- The mode `gen` gives a `join` parameter; `atK` maps each `held at y` to
`y`'s Core-K variable. -/
@[expose] def modeOf (atK : List (EVar × VarId)) : Hold → KHold
  | .none => .none
  | .append => .append
  | .at y => .at ((atK.lookup y).getD 0)

/-- Holdings a definition's block is entered with: the `join`'s, each
`held at` position taken by its parameter, then the `held` parameters. -/
@[expose] def defHeld (c : Cfg) (ms : List (KHold × VarId)) : List (Nat × VarId) :=
  (c.held.map fun (l, v) => match ms.find? (fun (m, _) => m == .at v) with
    | some (_, y) => (l, y)
    | none => (l, v)) ++
  ms.filterMap fun (m, y) => if m == .append then some (c.lvl, y) else none

/-- One `join` definition as `gen` plans it: its block's parameters `ys` and
the information jumps to it use. -/
structure Plan where
  ys : List VarId
  info : JInfo

/-- The configuration a `join`'s merge block continues from, before its
holdings and results are fixed. -/
@[expose] def joinBase (c : Cfg) (atK : List (EVar × VarId)) : Cfg :=
  { c with ctl := .ret [], gam := forget c.gam (atK.map (·.2)) }

/-- The configuration of a `join` definition's block. -/
@[expose] def defCfg (c : Cfg) (atK : List (EVar × VarId)) (ps : List JParam) (body : Expr) (pl : Plan)
    (plans : List Plan) (b : BlockId) (live : List VarId) : Cfg :=
  { c with ctl := .eval body, gam := bindG (forget c.gam (atK.map (·.2))) (ps.map (·.1)) (pl.ys.map .var),
           held := defHeld c (pl.info.modes.zip pl.ys), joins := c.joins ++ plans.map (·.info),
           sk := [.out b (live.map .var)] }

/-- Where a `join`'s definitions start from: they are entered by a jump, before which
others may have run, so no loan from a slot is there. `l` are the loans that `gen`
goes on with into the `join`, whose merge block is `b`. -/
abbrev defBase (c : Cfg) (l : Loans) (b : BlockId) (live : List VarId) : Cfg :=
  ({ c with runCtx := none, loans := l, sk := [.out b (live.map .var)] } : Cfg).passed

/-- What `gen` fixes when it enters `join defs in x` from `c`: the variables
`held at` takes over, the merge block `b` carrying `live`, and one plan per
definition, whose block implements the definition's body. -/
structure JoinOk (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (c : Cfg)
    (defs : List (Label × List JParam × Expr)) (b : BlockId) (live : List VarId)
    (atK : List (EVar × VarId)) (plans : List Plan) : Prop where
  at_held : ∀ yk ∈ atK, c.gam[yk.1.toNat]? = some (some (.var yk.2)) ∧ heldVar c.held (.var yk.2) = true
  at_all : atK.map (·.1) = defs.flatMap fun (_, ps, _) => ps.filterMap fun (_, _, m) =>
    match m with
    | .at y => some y
    | _ => none
  live_eq : live = ({ joinBase c atK with held := c.held.filter fun (_, v) => !(atK.map (·.2)).contains v } : Cfg).live
  out : ∀ co, W b.toNat = some co → SameBase co (joinBase c atK)
  len : plans.length = defs.length
  plan : ∀ d ∈ defs.zip plans,
    d.2.info.label = d.1.1 ∧ d.2.info.lvl = c.lvl ∧ d.2.info.entry = c.held ∧
    d.2.info.modes = d.1.2.1.map (fun (_, _, m) => modeOf atK m) ∧
    d.2.info.params = d.1.2.1.map (·.2.1) ∧
    Params ke T d.2.info.block.toNat d.2.ys ∧ d.2.ys.length = d.1.2.1.length ∧
    (∀ yt ∈ d.2.ys.zip d.1.2.1, T yt.1 = yt.2.2.1) ∧
    (∀ y ∈ d.2.ys, y ∉ c.live) ∧ d.2.ys.Nodup ∧
    ∃ l, W d.2.info.block.toNat = some (defCfg (defBase c l b live) atK d.1.2.1 d.1.2.2 d.2 plans b live)
  apart : ∀ d ∈ plans, ∀ d' ∈ plans, d ≠ d' → ∀ y ∈ d.ys, y ∉ d'.ys
  /-- A definition takes over each held position at most once (`gen`
  compares the positions the `at` names resolve to). -/
  once : ∀ d ∈ defs.zip plans, ∀ z, d.2.info.modes.count (.at z) ≤ 1
  /-- What the code after the `join` reads, which a jump's cleanup keeps. -/
  after : ∀ d ∈ plans, d.info.after = live

/-- Leaving a `scope` with results `as` to the continuation `k`. -/
@[expose] def scopeCfg (c : Cfg) (as : List Atom) (k : List SFrame) : Cfg :=
  { c with ctl := .clean (leaveToS c.held (c.lvl - 1) (atomVars as)).2 (.ret as),
           held := (leaveToS c.held (c.lvl - 1) (atomVars as)).1, lvl := c.lvl - 1, sk := k }

/-- After `replace(x, _)` returns `r` to the continuation `k`. -/
@[expose] def replaceCfg (c : Cfg) (r xk : VarId) (k : List SFrame) : Cfg :=
  { c with ctl := .clean [xk] (.ret [.var r]), held := replaceHeld c r xk, gam := forget c.gam [xk], sk := k }

/-- The configuration that goes on to `next` after the stop self-check, where
the run may be run(t) (§8.2.3 point 5), or `go` where it never is. -/
@[expose] def checkedCfg (cx : LCx) (c : Cfg) (next : SPlanNext) (go : Cfg) : Cfg :=
  match planVar cx c with
  | some (cv, s) => { c with ctl := .plan cv s next }
  | none => go

/-- The steps of `gen` that emit nothing. -/
inductive SStep (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) : Cfg → Cfg → Prop
  | atom {c : Cfg} {a a' : Atom} : c.ctl = .eval (.atom a) → Res c.gam a a' →
      SStep cx ke T W c { c with ctl := .ret [a'] }
  | values0 {c : Cfg} : c.ctl = .eval (.values []) → SStep cx ke T W c { c with ctl := .ret [] }
  | values {c : Cfg} {x : Expr} {xs : List Expr} : c.ctl = .eval (.values (x :: xs)) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .values [] xs :: c.sk }
  | let_ {c : Cfg} {xs : List EVar} {x b : Expr} : c.ctl = .eval (.let_ xs x b) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .let_ xs b :: c.sk }
  | seq {c : Cfg} {a b : Expr} : c.ctl = .eval (.seq a b) →
      SStep cx ke T W c { c with ctl := .eval a, sk := .seq b :: c.sk }
  | scope {c : Cfg} {n : String} {x : Expr} : c.ctl = .eval (.scope n x) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .scope :: c.sk, lvl := c.lvl + 1 }
  | op0 {c : Cfg} {o : Op} {l : Loc} : c.ctl = .eval (.op o [] l) →
      SStep cx ke T W c { c with ctl := .exec o l [] }
  | op {c : Cfg} {o : Op} {x : Expr} {xs : List Expr} {l : Loc} : c.ctl = .eval (.op o (x :: xs) l) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .op o l [] xs :: c.sk }
  | await {c : Cfg} {x : Expr} {l : Loc} : c.ctl = .eval (.await x l) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .await (cx.p.waitSite x l) :: c.sk }
  | case {c : Cfg} {x : Expr} {arms : List (String × List EVar × Expr)} {b : BlockId} {live : List VarId} {l : Loans} :
      c.ctl = .eval (.case x arms) → live = (caseBase c x).live →
      (∀ co, W b.toNat = some co → SameBase co (caseBase c x)) →
      SStep cx ke T W c { c with ctl := .eval x, sk := [.case arms, .out b (live.map .var)], loans := l }
  | join {c : Cfg} {defs : List (Label × List JParam × Expr)} {x : Expr} {b : BlockId} {live : List VarId}
      {atK : List (EVar × VarId)} {plans : List Plan} {l : Loans} :
      c.ctl = .eval (.join defs x) → JoinOk cx ke T W c defs b live atK plans →
      SStep cx ke T W c { c with ctl := .eval x, joins := c.joins ++ plans.map (·.info), sk := [.out b (live.map .var)], loans := l }
  | replace {c : Cfg} {x : EVar} {y : Expr} {xk : VarId} : c.ctl = .eval (.replace x y) →
      c.gam[x.toNat]? = some (some (.var xk)) → heldVar c.held (.var xk) = true →
      SStep cx ke T W c { c with ctl := .eval y, sk := .replace x xk :: c.sk }
  | jump0 {c : Cfg} {h : Label} {j : JInfo} : c.ctl = .eval (.jump h []) → JumpOk T c h [] j →
      SStep cx ke T W c (jumpCfg c j h [])
  | jump {c : Cfg} {h : Label} {x : Expr} {xs : List Expr} : c.ctl = .eval (.jump h (x :: xs)) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .jump h [] xs :: c.sk }
  | ret0 {c : Cfg} {rest : List (Nat × VarId)} : c.ctl = .eval (.ret []) → ReturnOk cx c [] rest →
      SStep cx ke T W c (checkedCfg cx c (.done []) (exitBy cx c .ok [] rest))
  | ret {c : Cfg} {x : Expr} {xs : List Expr} : c.ctl = .eval (.ret (x :: xs)) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .ret [] xs :: c.sk }
  | fail {c : Cfg} {l : Loc} {x : Expr} : c.ctl = .eval (.fail l x) →
      SStep cx ke T W c { c with ctl := .eval x, sk := .fail :: c.sk }
  | top {c : Cfg} {as : List Atom} {rest : List (Nat × VarId)} : c.ctl = .ret as → c.sk = [] →
      ReturnOk cx c as rest → SStep cx ke T W c (checkedCfg cx c (.done as) (exitBy cx c .ok as rest))
  | valuesNext {c : Cfg} {a : Atom} {done : List Atom} {x : Expr} {xs : List Expr} {k : List SFrame} :
      c.ctl = .ret [a] → c.sk = .values done (x :: xs) :: k →
      SStep cx ke T W c { c with ctl := .eval x, sk := .values (done ++ [a]) xs :: k }
  | valuesDone {c : Cfg} {a : Atom} {done : List Atom} {k : List SFrame} :
      c.ctl = .ret [a] → c.sk = .values done [] :: k →
      SStep cx ke T W c { c with ctl := .ret (done ++ [a]), sk := k }
  | letRet {c : Cfg} {as : List Atom} {xs : List EVar} {b : Expr} {k : List SFrame} :
      c.ctl = .ret as → c.sk = .let_ xs b :: k → xs.length = as.length →
      SStep cx ke T W c { c with ctl := .eval b, gam := bindG (forget c.gam (movedVars c.held as)) xs as, sk := k }
  | seqRet {c : Cfg} {as : List Atom} {b : Expr} {k : List SFrame} : c.ctl = .ret as → c.sk = .seq b :: k →
      SStep cx ke T W c { c with ctl := .eval b, sk := k }
  | scopeRet {c : Cfg} {as : List Atom} {k : List SFrame} : c.ctl = .ret as → c.sk = .scope :: k →
      SStep cx ke T W c (scopeCfg c as k)
  | opNext {c : Cfg} {a : Atom} {o : Op} {l : Loc} {done : List Atom} {x : Expr} {xs : List Expr}
      {k : List SFrame} : c.ctl = .ret [a] → c.sk = .op o l done (x :: xs) :: k →
      SStep cx ke T W c { c with ctl := .eval x, sk := .op o l (done ++ [a]) xs :: k }
  | opDone {c : Cfg} {a : Atom} {o : Op} {l : Loc} {done : List Atom} {k : List SFrame} :
      c.ctl = .ret [a] → c.sk = .op o l done [] :: k →
      SStep cx ke T W c { c with ctl := .exec o l (done ++ [a]), sk := k }
  | awaitRet {c : Cfg} {t : Atom} {l : WaitSite} {k : List SFrame} : c.ctl = .ret [t] → c.sk = .await l :: k →
      SStep cx ke T W c (checkedCfg cx { c with sk := k } (.park t l) { c with ctl := .park t l, sk := k })
  | jumpNext {c : Cfg} {a : Atom} {h : Label} {done : List Atom} {x : Expr} {xs : List Expr} {k : List SFrame} :
      c.ctl = .ret [a] → c.sk = .jump h done (x :: xs) :: k →
      SStep cx ke T W c { c with ctl := .eval x, sk := .jump h (done ++ [a]) xs :: k }
  | jumpDone {c : Cfg} {a : Atom} {h : Label} {done : List Atom} {k : List SFrame} {j : JInfo} :
      c.ctl = .ret [a] → c.sk = .jump h done [] :: k → JumpOk T c h (done ++ [a]) j →
      SStep cx ke T W c (jumpCfg c j h (done ++ [a]))
  | retNext {c : Cfg} {a : Atom} {done : List Atom} {x : Expr} {xs : List Expr} {k : List SFrame} :
      c.ctl = .ret [a] → c.sk = .ret done (x :: xs) :: k →
      SStep cx ke T W c { c with ctl := .eval x, sk := .ret (done ++ [a]) xs :: k }
  | retDone {c : Cfg} {a : Atom} {done : List Atom} {k : List SFrame} {rest : List (Nat × VarId)} :
      c.ctl = .ret [a] → c.sk = .ret done [] :: k → ReturnOk cx c (done ++ [a]) rest →
      SStep cx ke T W c (checkedCfg cx { c with sk := k } (.done (done ++ [a])) (exitBy cx c .ok (done ++ [a]) rest))
  | replaceRet {c : Cfg} {r : VarId} {x : EVar} {xk : VarId} {k : List SFrame} :
      c.ctl = .ret [.var r] → c.sk = .replace x xk :: k →
      heldVar c.held (.var r) = true → r ≠ xk → heldVar c.held (.var xk) = true →
      SStep cx ke T W c (replaceCfg c r xk k)
  | failRet {c : Cfg} {a : Atom} {k : List SFrame} : c.ctl = .ret [a] → c.sk = .fail :: k →
      SStep cx ke T W c (exitBy cx c .fault [a] c.held)
  | cleanRet {c : Cfg} {as : List Atom} : c.ctl = .clean [] (.ret as) →
      SStep cx ke T W c { c with ctl := .ret as }

/-- A Core-K arm that takes payload names `zs`, each its own, and passes them
to the block `ob`, which takes them as its parameters `ps` and implements
`cb`. -/
@[expose] def ArmTo (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (live : List VarId) (arm : Arm)
    (tag : String) (tys : List TyId) (cb : List VarId → Cfg) : Prop :=
  ∃ zs ps, arm.tag = tag ∧ arm.binds.toList = zs ∧ arm.target.args.toList = zs.map .var ∧
    zs.length = tys.length ∧ ps.length = tys.length ∧ (∀ yt ∈ ps.zip tys, T yt.1 = yt.2) ∧
    (∀ z ∈ zs, z ∉ live) ∧ (∀ y ∈ ps, y ∉ live) ∧ zs.Nodup ∧ ps.Nodup ∧
    Params ke T arm.target.block.toNat ps ∧ W arm.target.block.toNat = some (cb ps)

/-- Where a load from `c` goes that finds its slot empty: to a block that asks for
the error Σ③ names for the family, at the op's site, or, where it names none,
to the block of a full one, with a zero. -/
@[expose] def EmptyTo (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (c : Cfg) (l : Loc) (sto : Storage)
    (arm : Arm) (t : Target) : Prop :=
  match sto.empty with
  | some k => ∃ r, cx.p.failOf k = some r ∧ t.args = #[] ∧ Params ke T t.block.toNat [] ∧
      W t.block.toNat = some { c with ctl := .exec (.ask r) l [.lit (.loc l)] }
  | none => ∃ zero, (cx.sig.kindOf sto.content).zero = some zero ∧ t = { block := arm.target.block, args := #[.lit zero] }

/-- The configuration of the block a reply `y` leads to, given its payload
parameters `ps`: a normal reply returns the payload with its `give` positions
held, after the stop self-check; an error or a stop exits with it. -/
@[expose] def replyCfg (cx : LCx) (c : Cfg) (held1 : List (Nat × VarId)) (y : Reply) (ps : List VarId) : Cfg :=
  match y.kind with
  | .normal =>
    let go : Cfg := { c with ctl := .ret (ps.map .var),
                             held := held1 ++ (cx.sig.ownPos y.payload).toList.map fun j => (c.lvl, ps.getD j.toNat 0) }
    checkedCfg cx go (.ret (ps.map .var)) go
  | .fault => exitBy cx { c with ctl := .ret [], held := held1 } .fault (ps.map .var) held1
  | .stop => exitBy cx { c with ctl := .ret [], held := held1 } .stop (ps.map .var) held1

/-- The exits of contract `ce` that a `call` by it has arms for: all but a stop
exit where the caller runs only in sync(i), which never stops. -/
@[expose] def callExits (cx : LCx) (ce : Contract) : List ExitSpec :=
  ce.exits.toList.filter fun x => x.kind != .stop || cx.c.ctxs.contains .run

/-- An exit of a called entry as the reply it is to the caller's `op`. -/
@[expose] def exitReply (cx : LCx) (ce : Contract) (x : ExitSpec) : Reply :=
  match x.kind with
  | .ok => { tag := "ok", payload := ce.outputs }
  | .fault => { tag := "fault", payload := #[faultTy cx], kind := .fault }
  | .stop => { tag := "stop", payload := #[reasonTy cx], kind := .stop }

/-- Held values that no name reaches after a merge carrying `live`, when the
results are `as`. -/
@[expose] def hiddenOf (held : List (Nat × VarId)) (live as : List Atom) : List VarId :=
  (held.map (·.2)).filter fun x => !live.contains (.var x) && !as.contains (.var x)

/-- The arguments of a jump to a merge block: the results, then the hidden
held values. -/
@[expose] def outArgs (held : List (Nat × VarId)) (live as : List Atom) : List Atom :=
  as ++ (hiddenOf held live as).map Atom.var

/-- Holdings after a jump with `args` to parameters `ps`: each moves from an
argument to its parameter. -/
@[expose] def outHeld (held : List (Nat × VarId)) (args : List Atom) (ps : List VarId) : List (Nat × VarId) :=
  held.map fun (l, x) => (l, ((args.zip ps).lookup (.var x)).getD x)

/-- The `deep` arm of a park at `c`, an `await` at site `l`: present exactly
where the call key has a precondition, and then a block that raises its error
at `l`. -/
@[expose] def DeepImpl (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (c : Cfg) (l : Loc) :
    Option Target → Prop
  | none => cx.sig.callPres = []
  | some t => ∃ pr r, cx.sig.callPres = [pr] ∧ cx.p.failOf pr.fault = some r ∧ cx.quiet r = true ∧
      t.args = #[] ∧ Params ke T t.block.toNat [] ∧
      W t.block.toNat = some { c with ctl := .exec (.ask r) l [.lit (.loc l)] }

/-- `co` is what the stop self-check at `c` goes on with where no stop is
planned. -/
@[expose] def PlanGo (cx : LCx) (c : Cfg) : SPlanNext → Cfg → Prop
  | .ret as, co => co = { c with ctl := .ret as }
  | .park t l, co => co = { c with ctl := .park t l }
  | .done as, co => ∃ rest, ReturnOk cx c as rest ∧ co = exitBy cx c .ok as rest

/-- What a release's new variables leave as they are: what `c` can read, and
what the code after each `join` in scope reads, which `c.live` no longer
lists while a jump's cleanup runs (`jumpCfg` drops the frames). -/
@[expose] def Cfg.kept (c : Cfg) : List VarId := c.live ++ c.joins.flatMap (·.after)

/-- Releasing `a`, of type `ty`, by request `rq` (`rel`, reply `y`), then
block `n`: the request takes its parameter's type, which a `view` gives `a`
first where `ty` differs. -/
@[expose] def RelCode (T : VarId → TyId) (live : List VarId) (rel : UInt32) (rq : Request) (y : Reply) (n : BlockId)
    (a : VarId) (ty : TyId) (ss : List Stmt) (ed : Edge) : Prop :=
  let pt := (rq.params[0]?).getD noRef
  let ask (b : VarId) : Edge :=
    .ask (opRef rq.name rel rq.targs) #[.var b] .none #[{ tag := y.tag, binds := #[], target := { block := n, args := #[] } }]
  if ty = pt then ss = [] ∧ ed = ask a
  else ∃ v, v ∉ live ∧ T v = pt ∧ ss = [.pure v pt (opRef "view" noRef) #[.var a]] ∧ ed = ask v

@[expose] def wakeCfg (cx : LCx) (c : Cfg) (ty : TyId) (y : VarId) : Cfg :=
  let held := if cx.sig.owns ty then c.held ++ [(c.lvl, y)] else c.held
  let co := { c with ctl := .ret [.var y], held }
  checkedCfg cx co (.ret [.var y]) co

mutual
/-- What `gen` emits from a configuration: `ss` then `ed`. -/
inductive Impl (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) : Cfg → List Stmt → Edge → Prop
  | silent {c c' : Cfg} {ss : List Stmt} {ed : Edge} : SStep cx ke T W c c' → Impl cx ke T W c' ss ed →
      Impl cx ke T W c ss ed
  /-- An op: the checks it needs first (`opChecks`), then the op itself. -/
  | op {c : Cfg} {o : Op} {l : Loc} {as : List Atom} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec o l as → OpImpl cx ke T W c (opChecks cx o as) ss ed → Impl cx ke T W c ss ed
  /-- `await`, which only a task body, run only in run(t), reaches: the
  resumed block returns the value; the stopped block exits by stop; the deep
  block, if any, raises the call key's error. -/
  | park {c : Cfg} {q : VarId} {l : WaitSite} {rt : TyId} {z w : VarId} {t1 t2 : Target} {t3 : Option Target} :
      c.ctl = .park (.var q) l → cx.sig.kindOf (T q) = .ticket rt →
      l.held = (if cx.sig.owns rt then some rt else none) →
      z ∉ c.live → w ∉ c.live → t1.args = #[.var z] → t2.args = #[.var w] →
      (∃ y, Params ke T t1.block.toNat [y] ∧ T y = rt ∧ y ∉ c.live ∧
        W t1.block.toNat = some (wakeCfg cx c.passed rt y)) →
      (∃ y, Params ke T t2.block.toNat [y] ∧ T y = reasonTy cx ∧ y ∉ c.live ∧
        W t2.block.toNat = some (exitBy cx c.passed .stop [.var y] c.held)) →
      DeepImpl cx ke T W c l.loc t3 → cx.c.ctxs = [.run] →
      Impl cx ke T W c [] (.park (.var q) z t1 w t2 t3)
  /-- The stop self-check (§8.2.3 point 5): a `case` on the run's context `cv`
  goes on in block `go` for sync(i); for run(t), block `chk` loads `t`'s
  planned stop, goes on in `go` where there is none, and exits by stop in
  block `halt` with the reason where there is. -/
  | plan {c : Cfg} {cv : VarId} {s : UInt32} {next : SPlanNext} {sto : Storage} {i t y pl r yh : VarId}
      {go chk halt : BlockId} {blk : Block} {co : Cfg} :
      c.ctl = .plan cv s next → planVar cx c = some (cv, s) → cx.sig.storages[s.toNat]? = some sto → sto.pres = [] →
      i ∉ c.live → t ∉ c.live → y ∉ c.live → pl ∉ c.live → r ∉ c.live → yh ∉ c.live →
      ke.blocks[chk.toNat]? = some blk → blk.params = #[(y, T y)] →
      blk.stmts = #[.load pl (slotTy cx.sig s) (opRef sto.name s sto.targs) #[.var y]] →
      blk.edge = .case (.var pl) #[{ tag := "Empty", binds := #[], target := { block := go, args := #[] } },
        { tag := "Full", binds := #[r], target := { block := halt, args := #[.var r] } }] →
      Params ke T go.toNat [] → W go.toNat = some co → PlanGo cx c next co →
      Params ke T halt.toNat [yh] →
      W halt.toNat = some (exitBy cx { c with runCtx := some cv } .stop [.var yh] c.held) →
      Impl cx ke T W c [] (.case (.var cv) #[{ tag := "sync", binds := #[i], target := { block := go, args := #[] } },
        { tag := "run", binds := #[t], target := { block := chk, args := #[.var t] } }])
  /-- `case` on `x`: one arm per tag, in the order of the Core-E arms; each arm's
  block evaluates the arm body, with `x`'s holding gone over to the parts or, where
  the value is only lent, the parts lent like it. -/
  | case {c : Cfg} {x : VarId} {t : TyId} {whole : Bool} {arms : List (String × List EVar × Expr)} {k : List SFrame}
      {tags : List (String × List TyId)} {armsK : List Arm} :
      c.ctl = .ret [.var x] → c.sk = .case arms :: k → caseArms cx.sig (T x) = some (t, whole, tags) →
      (cx.sig.kindOf (T x) = .ctx → heldVar c.held (.var x) = false) →
      (whole = true → cx.sig.owns (T x) = true → heldVar c.held (.var x) = true) →
      (∀ tt ∈ tags, (arms.filter (·.1 == tt.1)).length = 1) → (∀ arm ∈ arms, tags.any (·.1 == arm.1)) →
      armsK.length = arms.length →
      (∀ aa ∈ armsK.zip arms, ∃ parts tys, tags.lookup aa.2.1 = some parts ∧
        tys = (if whole then parts else parts.map cx.sig.lentTy) ∧ aa.2.2.1.length = tys.length ∧
        ArmTo ke T W c.live aa.1 aa.2.1 tys (armCfg cx c x t whole aa.2.1 tys aa.2.2.1 aa.2.2.2 k)) →
      Impl cx ke T W c [] (.case (.var x) armsK.toArray)
  /-- Falling through to a merge block: the results, then the held values no
  name reaches after the merge, become its parameters, of their types, and
  each holding moves with its value. -/
  | out {c : Cfg} {as : List Atom} {b : BlockId} {live0 live : List Atom} {k : List SFrame} {co : Cfg}
      {ps lost : List VarId} : c.ctl = .ret as → c.sk = .out b live0 :: k →
      live = outLive (fun y => cx.sig.owns (T y) || lost.contains y) c.held live0 →
      W b.toNat = some co → Params ke T b.toNat ps → ps.length = (outArgs c.held live as).length →
      holdPositions c.held live (outArgs c.held live as) ≠ none →
      co.ctl = .ret ((ps.take as.length).map .var) → co.held = outHeld c.held (outArgs c.held live as) ps →
      (∀ y ∈ ps, y ∉ atomVars live0) → ps.Nodup → VarsTyped T (outArgs c.held live as) (ps.map T) →
      Impl cx ke T W c [] (.jump { block := b, args := (outArgs c.held live as).toArray })
  /-- The jump to a `join` definition once the holdings it leaves are
  released: what `checkJump` found of the arguments still holds, and exactly
  the holdings the definition is entered with are left. -/
  | cleanJump {c : Cfg} {h : Label} {as : List Atom} {j : JInfo} : c.ctl = .clean [] (.jump h as) →
      c.joins.find? (·.label == h) = some j → VarsTyped T as j.params →
      (∀ ma ∈ j.modes.zip as, heldVar c.held ma.2 = (ma.1 != .none)) → c.held = arrival j as →
      Impl cx ke T W c [] (.jump { block := j.block, args := as.toArray })
  /-- An exit the contract declares (`returnRest`, `checkExit`, the reply
  and call arms, `park` and the stop self-check check it). -/
  | endOk {c : Cfg} {as : List Atom} {hand : List VarId} : c.ctl = .clean [] (.exit .ok as hand) →
      (exitOf cx .ok).isSome → as.length = cx.c.outputs.size → Impl cx ke T W c [] (.endOk as.toArray hand.toArray)
  | endFault {c : Cfg} {as : List Atom} {hand : List VarId} : c.ctl = .clean [] (.exit .fault as hand) →
      as.length = 1 → (exitOf cx .fault).isSome → Impl cx ke T W c [] (.endFault (as.headD (.lit .none)) hand.toArray)
  | endStop {c : Cfg} {as : List Atom} {hand : List VarId} : c.ctl = .clean [] (.exit .stop as hand) →
      as.length = 1 → (exitOf cx .stop).isSome → Impl cx ke T W c [] (.endStop (as.headD (.lit .none)) hand.toArray)
  /-- Releasing `x`: the release request, after a `case` when `x` is an
  `Empty+C`, whose `Empty` arm asks nothing; then block `n` goes on. -/
  | release {c : Cfg} {x : VarId} {todo : List VarId} {next : SNext} {rel : UInt32} {rq : Request} {y : Reply}
      {n : BlockId} {ss : List Stmt} {ed : Edge} : c.ctl = .clean (x :: todo) next →
      cx.p.releaseOf (T x) = some rel → cx.sig.requests[rel.toNat]? = some rq → rq.replies[0]? = some y →
      Params ke T n.toNat [] →
      W n.toNat = some { c.passed with ctl := .clean todo next, held := c.held.filter (·.2 != x), gam := forget c.passed.gam [x] } →
      (match cx.sig.kindOf (T x) with
        | .opt cls => ∃ br z o, z ∉ c.kept ∧ o ∉ c.kept ∧ ss = [] ∧
            ed = .case (.var x) #[{ tag := "Empty", binds := #[], target := { block := n, args := #[] } },
              { tag := "Full", binds := #[z], target := { block := br, args := #[.var z] } }] ∧
            ∃ blk, ke.blocks[br.toNat]? = some blk ∧ blk.params = #[(o, cls)] ∧
              RelCode T c.kept rel rq y n o cls blk.stmts.toList blk.edge
        | _ => RelCode T c.kept rel rq y n x (T x) ss ed) →
      Impl cx ke T W c ss ed


/-- What `gen` emits for the op of `c` with the checks `cs` still to make
(`wrapChecks`), then for the op itself. -/
inductive OpImpl (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) :
    Cfg → List (Fact × String) → List Stmt → Edge → Prop
  /-- A check: `check f`, then a `case` whose `false` arm goes to block `bad`,
  which asks for the check's error at the op's site, and whose `true` arm goes
  on in block `good`. -/
  | check {c : Cfg} {o : Op} {l : Loc} {as : List Atom} {f : Fact} {k : String} {cs : List (Fact × String)}
      {r : UInt32} {ok : VarId} {good bad : BlockId} {blk : Block} :
      c.ctl = .exec o l as → cx.p.failOf k = some r → cx.quiet r = true →
      cx.sig.findTy .bool ≠ noRef → ok ∉ c.live → T ok = cx.sig.findTy .bool →
      ke.blocks[good.toNat]? = some blk → blk.params = #[] → OpImpl cx ke T W c cs blk.stmts.toList blk.edge →
      Params ke T bad.toNat [] → W bad.toNat = some { c with ctl := .exec (.ask r) l [.lit (.loc l)] } →
      OpImpl cx ke T W c ((f, k) :: cs) [.check ok (cx.sig.findTy .bool) f]
        (.case (.var ok) #[{ tag := "false", binds := #[], target := { block := bad, args := #[] } },
          { tag := "true", binds := #[], target := { block := good, args := #[] } }])
  | prim {c : Cfg} {q : Prim} {l : Loc} {as : List Atom} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.prim q) l as → cx.sig.findTy q.sig.res ≠ noRef → x ∉ c.live →
      T x = cx.sig.findTy q.sig.res → Impl cx ke T W { c with ctl := .ret [.var x] } ss ed →
      OpImpl cx ke T W c [] (.pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray :: ss) ed
  /-- A primitive that the program lists. -/
  | row {c : Cfg} {q : UInt32} {r : PrimDecl} {l : Loc} {as : List Atom} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.row q) l as → cx.sig.prims[q.toNat]? = some r → cx.sig.rowAt (rowRef r q).ref = some r →
      x ∉ c.live → T x = r.result → Impl cx ke T W { c with ctl := .ret [.var x] } ss ed →
      OpImpl cx ke T W c [] (.pure x r.result (rowRef r q) as.toArray :: ss) ed
  /-- The description of a type. -/
  | rep {c : Cfg} {ty t : TyId} {l : Loc} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.rep t) l [] → cx.sig.described ty = some t → x ∉ c.live → T x = ty →
      Impl cx ke T W { c with ctl := .ret [.var x] } ss ed →
      OpImpl cx ke T W c [] (.pure x ty (opRef "type" noRef) #[] :: ss) ed
  | full {c : Cfg} {ty b : TyId} {l : Loc} {a : Atom} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.full ty) l [a] → cx.sig.kindOf ty = .opt b → x ∉ c.live → T x = ty →
      Impl cx ke T W { c with ctl := .ret [.var x], held := fullHeld c.held x a, gam := forget c.gam (movedVars c.held [a]) }
        ss ed →
      OpImpl cx ke T W c [] (.pure x ty (opRef "Full" noRef) #[a] :: ss) ed
  | empty {c : Cfg} {ty b : TyId} {l : Loc} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.empty ty) l [] → cx.sig.kindOf ty = .opt b → x ∉ c.live → T x = ty →
      Impl cx ke T W { c with ctl := .ret [.var x], held := if cx.sig.owns ty then c.held ++ [(c.lvl, x)] else c.held }
        ss ed →
      OpImpl cx ke T W c [] (.pure x ty (opRef "Empty" noRef) #[] :: ss) ed
  /-- A slot read: `load`, then a `case` whose `Full` arm goes on with the
  content in its block, and whose `Empty` arm goes where `EmptyTo` says. -/
  | load {c : Cfg} {s : UInt32} {sto : Storage} {l : Loc} {as : List Atom} {x : VarId}
      {none_ : Target} {arm : Arm} : c.ctl = .exec (.load s) l as → cx.sig.storages[s.toNat]? = some sto →
      x ∉ c.live → T x = loadTy cx.sig s →
      ArmTo ke T W c.live arm "Full" [cx.sig.lentTy sto.content] (loadCfg cx c sto.content) →
      EmptyTo cx ke T W c l sto arm none_ →
      as.length = sto.locators.size →
      OpImpl cx ke T W c [] [.load x (loadTy cx.sig s) (opRef sto.name s sto.targs) as.toArray]
        (.case (.var x) #[{ tag := "Empty", binds := #[], target := none_ }, arm])
  /-- `view T`: the same value, with the binding where `T`'s values carry one;
  where `T` carries a holding, the operand's moves to the result, which has one
  on nothing if the operand's type carries none. -/
  | view {c : Cfg} {ty : TyId} {l : Loc} {a : Atom} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.view ty) l [a] →
      x ∉ c.live → T x = ty →
      (heldVar c.held a = true ∨ ∃ z, a = .var z ∧ cx.sig.owns (T z) = false) →
      Impl cx ke T W (viewCfg cx c ty x a) ss ed →
      OpImpl cx ke T W c [] (.pure x ty (opRef "view" noRef) #[a] :: ss) ed
  /-- `make`: the holdings of the parts go over to the value. -/
  | make {c : Cfg} {ty : TyId} {tag : String} {tagK : Option String} {tys : List TyId} {l : Loc} {as : List Atom}
      {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.make ty tag) l as → cx.sig.making ty (makeName tag) as.length = some (tagK, tys) →
      as.length = tys.length → partsHeld cx c as tys = true → x ∉ c.live → T x = ty →
      Impl cx ke T W (makeCfg cx c ty x as) ss ed →
      OpImpl cx ke T W c [] (.pure x ty (opRef (makeName tag) noRef) as.toArray :: ss) ed
  /-- A field: a part of the value, lent where its type carries a holding. -/
  | field {c : Cfg} {t part : TyId} {f : String} {k : Nat} {l : Loc} {a : Atom} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec (.field t f) l [a] → cx.sig.fieldAt t (fieldOp f) = some (k, part) → x ∉ c.live →
      T x = cx.sig.lentTy part → Impl cx ke T W (lentCfg cx c (cx.sig.lentTy part) x a) ss ed →
      OpImpl cx ke T W c [] (.pure x (cx.sig.lentTy part) { name := fieldOp f, args := #[t], ref := noRef } #[a] :: ss) ed
  /-- `borrow`: the value itself, lent. -/
  | borrow {c : Cfg} {ty b : TyId} {l : Loc} {a : Atom} {x : VarId} {ss : List Stmt} {ed : Edge} :
      c.ctl = .exec .borrow l [a] → cx.sig.kindOf ty = .ref b → x ∉ c.live → T x = ty →
      Impl cx ke T W (lentCfg cx c ty x a) ss ed →
      OpImpl cx ke T W c [] (.pure x ty (opRef "borrow" noRef) #[a] :: ss) ed
  | swapIn {c : Cfg} {s : UInt32} {sto : Storage} {l : Loc} {as : List Atom} {new : Atom} {x : VarId}
      {ss : List Stmt} {ed : Edge} : c.ctl = .exec (.swapIn s) l as → cx.sig.storages[s.toNat]? = some sto →
      as.getLast? = some new → (cx.sig.owns sto.content = true → heldVar c.held new = true) →
      x ∉ c.live → T x = slotTy cx.sig s →
      Impl cx ke T W { c.passed with ctl := .ret [.var x], gam := forget c.passed.gam (movedVars c.held [new]), held := if cx.sig.owns sto.content then (c.held.filter (·.2 != match new with | .var y => y | _ => 0)) ++ [(c.lvl, x)] else c.held }
        ss ed → as.length = sto.locators.size + 1 →
      OpImpl cx ke T W c [] (.swap x (slotTy cx.sig s) (opRef sto.name s sto.targs) as.dropLast.toArray (some new) :: ss) ed
  | swapOut {c : Cfg} {s : UInt32} {sto : Storage} {l : Loc} {as : List Atom} {x : VarId}
      {ss : List Stmt} {ed : Edge} : c.ctl = .exec (.swapOut s) l as → cx.sig.storages[s.toNat]? = some sto →
      x ∉ c.live → T x = slotTy cx.sig s →
      Impl cx ke T W { c.passed with ctl := .ret [.var x], held := if cx.sig.owns sto.content then c.held ++ [(c.lvl, x)] else c.held }
        ss ed → as.length = sto.locators.size →
      OpImpl cx ke T W c [] (.swap x (slotTy cx.sig s) (opRef sto.name s sto.targs) as.toArray none :: ss) ed
  /-- A request: one arm per reply, in Σ's order. A normal reply's block
  returns the payload with the `give` positions held; an error or a stop
  exits with the payload. -/
  | ask {c : Cfg} {r : UInt32} {rq : Request} {l : Loc} {as : List Atom} {held1 : List (Nat × VarId)}
      {arms : List Arm} : c.ctl = .exec (.ask r) l as → cx.sig.requests[r.toNat]? = some rq →
      takeS c.held as rq.take.toList = some held1 → arms.length = rq.replies.size →
      (∀ ay ∈ arms.zip rq.replies.toList, ArmTo ke T W c.live ay.1 ay.2.tag ay.2.payload.toList
        (replyCfg cx { c.passed with gam := forget c.passed.gam (movedVars c.held (picks as.toArray rq.take)) } held1 ay.2)) →
      as.length = rq.params.size →
      OpImpl cx ke T W c [] [] (.ask (opRef rq.name r rq.targs) as.toArray l arms.toArray)
  /-- `direct f` or `dispatch k`, which relies on contract `ce`: a `call` with
  one arm per exit of `ce`, but none for stop where the caller runs only in
  sync(i); an arm's block is the one a reply of that kind leads to
  (`exitReply`), the stop arm's knowing that the run is run(t) (`callArm`). -/
  | call {c : Cfg} {o : Op} {ce : Contract} {l : Loc} {as : List Atom}
      {held1 : List (Nat × VarId)} {arms : List Arm} :
      c.ctl = .exec o l as → cx.p.callOf o = some ce →
      ce.typeParams.isEmpty = true → cx.c.ctxs.all (ce.ctxs.contains ·) = true →
      (∀ at_ ∈ as.zip ce.inputs.toList, cx.sig.kindOf at_.2 = .ctx → ∃ cv, c.ctxVar = some cv ∧ at_.1 = .var cv) →
      takeS c.held as (cx.sig.ownPos ce.inputs).toList = some held1 →
      arms.length = (callExits cx ce).length →
      (∀ ax ∈ arms.zip (callExits cx ce), ArmTo ke T W c.live ax.1 ax.2.kind.tag (exitReply cx ce ax.2).payload.toList
        (replyCfg cx (callArm cx { c.passed with gam := forget c.passed.gam (movedVars c.held (picks as.toArray (cx.sig.ownPos ce.inputs))) }
          as ce ax.2.kind) held1 (exitReply cx ce ax.2))) →
      as.length = ce.inputs.size →
      OpImpl cx ke T W c [] [] (.call (calleeOf o ce) as.toArray l arms.toArray)
end

/-- Every variable `blk` binds, as a parameter, a statement's result or an
arm's payload, is below `n`. -/
@[expose] def Block.BindsIn (n : Nat) (blk : Block) : Prop :=
  (∀ yt ∈ blk.params.toList, yt.1.toNat < n) ∧ (∀ s ∈ blk.stmts.toList, s.dst.toNat < n) ∧
  ∀ zs ∈ blk.edge.armBinds.toList, ∀ z ∈ zs.toList, z.toNat < n

/-- `ke` is the lowering of entry `cx.e` with witness `W` and types `T`:
block 0 starts the entry body, and every witnessed block implements its
configuration. -/
structure Lowered (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) : Prop where
  types : TypesOk ke T
  /-- The entry keeps its name, and so its contract. -/
  name : ke.name = cx.e.name
  /-- The entry's head is its contract's (`lowerEntry` checks it). -/
  head : cx.e.params.map (·.2) = cx.c.inputs.toList ∧ cx.e.outputs = cx.c.outputs.toList
  /-- The body is well scoped in the parameters (`lowerEntry` checks it). -/
  wellScoped : scopeOk cx.e (cx.e.params.map (·.1)) [] cx.e.body = .ok ()
  start : ∃ xs, Params ke T 0 xs ∧ xs.length = cx.e.params.length ∧ xs.Nodup ∧
    (∀ xt ∈ xs.zip cx.e.params, T xt.1 = xt.2.2) ∧
    W 0 = some { ctl := .eval cx.e.body, gam := bindG (Array.replicate cx.e.vars.size none) (cx.e.params.map (·.1)) (xs.map .var),
                 held := ((List.range cx.e.params.length).filter fun k =>
                   cx.sig.owns ((cx.e.params[k]?.map (·.2)).getD noRef)).map fun k => (0, xs.getD k 0),
                 joins := [], lvl := 0, sk := [],
                 ctxVar := ((xs.zip cx.e.params).find? fun (_, _, t) => cx.sig.kindOf t == .ctx).map (·.1) }
  blocks : ∀ b cb, W b = some cb → ∃ blk, ke.blocks[b]? = some blk ∧ Impl cx ke T W cb blk.stmts.toList blk.edge
  /-- Every block's configuration has the start's context variable. -/
  ctxVar : ∀ b co c0, W b = some co → W 0 = some c0 → co.ctxVar = c0.ctxVar
  /-- Every variable a block binds is one of the entry's. -/
  binds : ∀ (b : Nat) blk, ke.blocks[b]? = some blk → Block.BindsIn ke.vars.size blk
  /-- The inputs, block 0's parameters, keep their values: no edge goes back
  to block 0, and no other block's parameter, statement or arm binds one
  again. -/
  inputs : ∀ (b : Nat) blk blk0, ke.blocks[b]? = some blk → ke.blocks[0]? = some blk0 →
    (∀ t ∈ blk.edge.targets.toList, t.block ≠ 0) ∧ (b ≠ 0 → ∀ yt ∈ blk.params.toList, yt.1 ∉ blk0.params.toList.map (·.1)) ∧
    (∀ s ∈ blk.stmts.toList, s.dst ∉ blk0.params.toList.map (·.1)) ∧
    ∀ zs ∈ blk.edge.armBinds.toList, ∀ z ∈ zs.toList, z ∉ blk0.params.toList.map (·.1)

end CoreE
