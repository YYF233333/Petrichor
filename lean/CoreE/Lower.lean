/-
Lowering Core-E to Core-K, and the Core-E well-formedness check.

The lowering is the step "定结构 1" of the pipeline memo §6: nested
expressions become blocks with parameters, `join` definitions become blocks,
`case` becomes an edge with one arm per tag, and every exit of every `scope`
gets a cleanup that releases, in reverse establishment order, the holdings
established in that scope. It also expands the subset's operations into the
Core-K statements and edges that perform them.

It is one traversal of the machine of `Semantics.lean` on static values: a
configuration holds Core-K atoms where the machine holds values, the ordered
holdings as Core-K variables with their scope levels, and the continuation as
static frames. Steps that move values between frames emit nothing; each
operation, branch, wait, release and exit emits the statement or edge that
performs it. Where control can arrive from more than one place (the arms of a
`case`, the definitions and body of a `join`) the continuation becomes a
block of its own, entered by `jump`.

A new block carries over every variable its code can still use (Σ② `uses`)
and takes as parameters only what differs by incoming edge: arm and reply
payloads, `join` parameters, merged results, and held values that arrive at
a merge without a name the code after it can use. The same traversal checks
the Core-E rules it relies on and fails with a message otherwise; that check
is `checkE`.

Rules beyond the grammar, as this subset reads them:
- variables are not shadowed; a join label is visible in its own `join`;
- `case` takes a variable of type `bool` or `Empty+B` and has one arm per tag;
- a holding comes with a class value or an `Empty+` of a class, and Σ⑤ marks
  a request that releases that class;
- where control merges (after `case` or `join`), every arriving path has the
  same holdings; a result that carries a holding must be one acquired on that
  path, not a value the continuation can already see;
- a `jump` arrives with the holdings its `join` was entered with, each
  `held at x` position taken by its argument, then the arguments of `held`
  parameters; other arguments carry no holding;
- `replace(x, e)`: `x` is held and `e`'s value has a holding made inside `e`,
  and `x`'s type, or `A` where that is `Empty+A`; `x` and its `let` aliases are not used afterwards, nor `y` of
  `held at y` and its aliases in the definitions of its `join` or after it;
- `await` only in a task body: a `final` entry whose contract has `ctx run`;
- a primitive with a precondition runs in a block whose contract states it,
  entered from the `true` arm of a `case` on its check; the `false` arm asks
  the request Σ⑤ marks as raising the precondition's error, at the op's site;
- a slot read is a Core-K `load` and a `case` on it: `Full` goes on with the
  content, `Empty` asks the request that raises the error Σ③ names;
- `view T` is a Core-K `pure view` of a value whose class derives from `T`;
- `direct f` is a Core-K `call` of a non-final entry that accepts every
  context this one runs in, with one arm per exit of `f`: `ok` goes on with
  the results, an error or a stop exits. `dispatch k` is a `call dispatch` of
  slot `k`, to which the same goes by the slot's contract.
-/
module

public import CoreE.Semantics
public import Std.Data.ExtHashSet.Lemmas

public section

namespace CoreE
open CoreK

/-! ## Static configurations -/

inductive SFrame where
  | values (done : List Atom) (rest : List Expr)
  | let_ (xs : List EVar) (body : Expr)
  | seq (b : Expr)
  | scope
  | op (o : Op) (loc : Loc) (done : List Atom) (rest : List Expr)
  | await (site : WaitSite)
  | case (arms : List (String × List EVar × Expr))
  | jump (h : Label) (done : List Atom) (rest : List Expr)
  | ret (done : List Atom) (rest : List Expr)
  | fail
  /-- `replace(x, _)` of the Core-E variable `x`, held by `xk`. -/
  | replace (x : EVar) (xk : VarId)
  /-- The continuation is block `b`, which carries over `live`: jump there with the results. -/
  | out (b : BlockId) (live : List Atom)
  deriving Inhabited

inductive SNext where
  | ret (as : List Atom)
  | jump (h : Label) (as : List Atom)
  /-- `hand`: what a final entry hands to the finisher. -/
  | exit (k : ExitKind) (as : List Atom) (hand : List VarId)
  deriving Inhabited

/-- What follows the stop self-check (Core-E's `PlanNext`). -/
inductive SPlanNext where
  | ret (as : List Atom)
  | park (t : Atom) (site : WaitSite)
  /-- Returns from the entry with `as`. -/
  | done (as : List Atom)
  deriving Inhabited

inductive SCtl where
  | eval (e : Expr)
  | ret (as : List Atom)
  | exec (o : Op) (loc : Loc) (as : List Atom)
  | park (t : Atom) (site : WaitSite)
  /-- The stop self-check (§8.2.3 point 5) of a run that may be run(t), whose
  `Ctx` is `cv`, reading family `s`; then `next` (Core-E's `Ctl.plan`). -/
  | plan (cv : VarId) (s : UInt32) (next : SPlanNext)
  /-- Holdings still to release, in this order; they stay in `held` until then. -/
  | clean (todo : List VarId) (next : SNext)
  deriving Inhabited

/-- How a `join` block parameter takes its argument's holding. -/
inductive KHold where
  | none
  | append
  /-- At the position of the holding on this variable. -/
  | at (k : VarId)
  deriving DecidableEq, Inhabited

/-- A `join` definition in scope: its block, the scope level of the `join`,
the holdings it was entered with, how each parameter takes its argument's
holding, the variables the block carries over, and those the code after the
`join` reads (its merge block's), which a jump's cleanup must leave as they
are. -/
structure JInfo where
  label : Label
  block : BlockId
  lvl : Nat
  entry : List (Nat × VarId)
  modes : List KHold
  params : List TyId
  uses : List VarId
  after : List VarId
  deriving Inhabited

/-- What the variables that are only lent rest on (§8.2.3 point 3). -/
structure Loans where
  /-- Each of them with the held variable, while which is held it may be used, or the
  slot that it was read from. One that has ended is not here. -/
  on : List (VarId × Lender) := []
  /-- Those whose loan from a slot has ended, where a continuation still names them: an
  operand that was read before, or what an enclosing merge could carry. -/
  gone : List VarId := []
  /-- For each merge block ahead, the variables that slots lent and that do not reach
  it: `gone` before, or since a way there may end the loan (`Expr.passes`). -/
  lost : List (BlockId × List VarId) := []
  deriving Inhabited

structure Cfg where
  ctl : SCtl
  /-- Core-E variable to the atom holding its value. -/
  gam : Array (Option Atom)
  /-- Holdings in establishment order, with their scope levels. -/
  held : List (Nat × VarId)
  joins : List JInfo
  lvl : Nat
  sk : List SFrame
  /-- On a path to a stop, the `Ctx` variable that is known to be `run(t)`
  (§8.2.3 point 5): each block opened here carries the fact `isRun` of it. -/
  runCtx : Option VarId := none
  /-- The variable of the entry's first `Ctx` input, the run's context: a
  `call` passes it on, and the stop self-check reads it. -/
  ctxVar : Option VarId := none
  loans : Loans := {}
  deriving Inhabited

/-! ## Measure -/

mutual
def Expr.sz : Expr → Nat
  | .atom _ => 2
  | .values es => Expr.szs es + 2
  | .let_ _ x b => x.sz + b.sz + 2
  | .seq a b => a.sz + b.sz + 2
  | .scope _ x => x.sz + 3
  | .op _ es _ => Expr.szs es + 3
  | .await x _ => x.sz + 3
  | .case x arms => x.sz + Expr.armsSz arms + 2
  | .join defs x => Expr.defsSz defs + x.sz + 2
  | .jump _ es => Expr.szs es + 3
  | .ret es => Expr.szs es + 3
  | .fail _ x => x.sz + 3
  | .replace _ x => x.sz + 3
def Expr.szs : List Expr → Nat
  | [] => 0
  | e :: es => e.sz + Expr.szs es
def Expr.armsSz : List (String × List EVar × Expr) → Nat
  | [] => 0
  | (_, _, b) :: as => b.sz + Expr.armsSz as
def Expr.defsSz : List (Label × List JParam × Expr) → Nat
  | [] => 0
  | (_, _, b) :: ds => b.sz + Expr.defsSz ds
end

def SFrame.sz : SFrame → Nat
  | .values _ rest => Expr.szs rest + 1
  | .let_ _ b => b.sz + 1
  | .seq b => b.sz + 1
  | .scope => 2
  | .op _ _ _ rest => Expr.szs rest + 2
  | .await _ => 2
  | .case arms => Expr.armsSz arms + 1
  | .jump _ _ rest => Expr.szs rest + 2
  | .ret _ rest => Expr.szs rest + 2
  | .fail => 2
  | .replace .. => 2
  | .out _ _ => 0

def skSz : List SFrame → Nat
  | [] => 0
  | f :: k => f.sz + skSz k

def SNext.w : SNext → Nat
  | .ret _ => 2
  | _ => 0

/-- What follows the stop self-check, as `SCtl.sz` counts it. -/
def SPlanNext.w : SPlanNext → Nat
  | .ret _ => 1
  | .park .. => 2
  | .done _ => 0

def SCtl.sz : SCtl → Nat
  | .eval e => e.sz
  | .ret _ => 1
  | .exec .. => 2
  | .park .. => 2
  | .clean _ n => n.w
  | .plan _ _ n => n.w + 1

/-- Falls where `gen` enters the stop self-check and nothing else does. -/
def SCtl.flag : SCtl → Nat
  | .plan .. => 0
  | _ => 1

def SCtl.todo : SCtl → Nat
  | .clean todo _ => todo.length
  | _ => 0

/-- An op, and a wait too deep to resume, may go on to the request that
raises its error, which `quiet` says needs no check first. -/
def SCtl.rank (quiet : UInt32 → Bool) : SCtl → Nat
  | .exec (.ask r) .. => if quiet r then 0 else 1
  | .exec .. | .park .. => 1
  | _ => 0

def Cfg.msr (c : Cfg) : Nat := c.ctl.sz + skSz c.sk

theorem Expr.sz_pos (e : Expr) : 0 < e.sz := by
  cases e <;> simp [Expr.sz] <;> omega

theorem Expr.sz_le_arms {arm : String × List EVar × Expr} {arms : List (String × List EVar × Expr)}
    (h : arm ∈ arms) : arm.2.2.sz ≤ Expr.armsSz arms := by
  induction arms with
  | nil => cases h
  | cons a as ih =>
    obtain ⟨t, xs, b⟩ := a
    simp only [Expr.armsSz]
    cases h with
    | head => simp
    | tail _ h => have := ih h; omega

theorem Expr.sz_le_defs {d : Label × List JParam × Expr} {defs : List (Label × List JParam × Expr)}
    (h : d ∈ defs) : d.2.2.sz ≤ Expr.defsSz defs := by
  induction defs with
  | nil => cases h
  | cons a as ih =>
    obtain ⟨t, xs, b⟩ := a
    simp only [Expr.defsSz]
    cases h with
    | head => simp
    | tail _ h => have := ih h; omega

/-! ## Live variables -/

def atomVars (as : List Atom) : List VarId := as.filterMap fun
  | .var x => some x
  | .lit _ => none

def SFrame.vars : SFrame → List VarId
  | .values done _ | .op _ _ done _ | .jump _ done _ | .ret done _ => atomVars done
  | .out _ live => atomVars live
  | .replace _ xk => [xk]
  | _ => []

def SNext.vars : SNext → List VarId
  | .ret as | .jump _ as => atomVars as
  | .exit _ as hand => atomVars as ++ hand

def SPlanNext.vars : SPlanNext → List VarId
  | .ret as | .done as => atomVars as
  | .park t _ => atomVars [t]

def SCtl.vars : SCtl → List VarId
  | .eval _ => []
  | .ret as | .exec _ _ as => atomVars as
  | .park t _ => atomVars [t]
  | .clean todo next => todo ++ next.vars
  | .plan _ _ n => n.vars

/-- Keep the first occurrence of each variable, in encounter order. -/
abbrev dedupVarIds (xs : List VarId) := xs.eraseDups

/-- `seen` indexes the reverse output list used by `eraseDups`. -/
def dedupFast (xs : List VarId) : List VarId := go xs ∅ []
where
  go : List VarId → Std.HashSet VarId → List VarId → List VarId
    | [], _, out => out.reverse
    | x :: rest, seen, out =>
      if seen.contains x then go rest seen out else go rest (seen.insert x) (x :: out)

@[csimp] theorem dedupVarIds_eq_fast : dedupVarIds = dedupFast := by
  funext xs
  symm
  suffices ∀ (seen : Std.HashSet VarId) (out : List VarId), (∀ x, seen.contains x = out.contains x) →
      dedupFast.go xs seen out = List.eraseDupsBy.loop (· == ·) xs out from
    this ∅ [] (by simp)
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro seen out h
    simp only [dedupFast.go, List.eraseDupsBy.loop, List.any_beq, h]
    cases out.contains x
    · apply ih
      intro y
      rw [Std.HashSet.contains_insert, h, List.contains_cons, BEq.comm (a := x)]
    · exact ih seen out h

/-- Variables a configuration can still read, each once, in a fixed order. -/
def Cfg.live (c : Cfg) : List VarId :=
  dedupVarIds (atomVars (c.gam.toList.filterMap id) ++ c.held.map (·.2) ++ c.joins.flatMap (·.uses) ++
    c.sk.flatMap SFrame.vars ++ c.ctl.vars)

/-- What a merge block carries of the variables `live` the code after it can
read: each that carries no holding by type (`owned`), or still has it on
arrival. A path that moved or released a held variable (into both arms of a
`case`, say) arrives without it, and the merge does not carry it. -/
def outLive (owned : VarId → Bool) (held : List (Nat × VarId)) (live : List Atom) : List Atom :=
  live.filter fun
    | .var y => !owned y || held.any (·.2 == y)
    | .lit _ => true

/-- What a block opened at `c` carries over: the live variables, except one
whose type carries a holding (`owned`) once it is no longer held, that is,
moved or released, whatever an enclosing merge recorded. -/
def Cfg.carried (c : Cfg) (owned : VarId → Bool) : List VarId :=
  c.live.filter fun y => !owned y || c.held.any (·.2 == y)

/-! ## Generator state -/

/-- What the first path into a merge block fixed: the variables it carries,
result types, types of the held values no name reaches after the merge, and
the holdings as (level, position among the carried variables, results and
those held values). -/
structure OutRec where
  uses : List VarId
  tys : List TyId
  hide : List TyId
  holds : List (Nat × Nat)
  deriving BEq, Inhabited

structure GS where
  names : Array String := #[]
  tys : Array TyId := #[]
  blocks : Array Block := #[]
  outs : Array (Option OutRec) := #[]
  /-- For the proof only: the configuration each block's code is generated
  from, where the code is all `gen`'s from one configuration (theorem 2's
  witness `W`). Nothing reads it to generate code. -/
  cfgs : Array (Option Cfg) := #[]
  deriving Inhabited

abbrev GenM := StateT GS (Except String)

structure LCx where
  p : EProgram
  e : EEntry
  c : Contract

def LCx.sig (cx : LCx) : Program := cx.p.sigma

/-- Asking request `r` needs no check first. -/
def LCx.quiet (cx : LCx) (r : UInt32) : Bool := ((cx.sig.requests[r.toNat]?).map (·.pres.isEmpty)).getD true

/-- Number a new variable by the count so far. Core-K admission
(`Program.oversized`) requires fewer than `noRef` rows after the push. -/
def fresh (hint : String) (ty : TyId) : GenM VarId := do
  let s ← get
  if noRef.toNat ≤ s.names.size + 1 then throw "the entry has more variables than a 32-bit word numbers"
  let x := UInt32.ofNat s.names.size
  set { s with names := s.names.push s!"{hint}_{x}", tys := s.tys.push ty }
  return x

def varTyG (x : VarId) : GenM TyId := do return ((← get).tys[x.toNat]?).getD noRef

def kVarName (x : VarId) : GenM String := do return ((← get).names[x.toNat]?).getD "v"

/-- The part of a generated name before its `_<id>`. -/
def baseName (n : String) : String :=
  match n.splitOn "_" with
  | [] => n
  | parts => "_".intercalate parts.dropLast

/-- A new block, numbered as `fresh` numbers a variable. -/
def reserve (hint : String) : GenM BlockId := do
  let s ← get
  if noRef.toNat ≤ s.blocks.size + 1 then throw "the entry has more blocks than a 32-bit word numbers"
  let b := UInt32.ofNat s.blocks.size
  let blk : Block := { name := s!"{hint}{b}", params := #[], stmts := #[], edge := .jump { block := b, args := #[] } }
  set { s with blocks := s.blocks.push blk, outs := s.outs.push none, cfgs := s.cfgs.push none }
  return b

/-- Block `b` with `params`, carrying `uses`; `borrows` says which holdings its
lent parameters rest on. Its own holdings are not written: Core-K reads them off
the types of its parameters and carried variables. -/
def setBlock (b : BlockId) (params : List (VarId × TyId)) (uses : List VarId)
    (body : List Stmt × Edge) (facts : List Fact := []) (borrows : List Loan := []) : GenM Unit :=
  modify fun s =>
    let name := (s.blocks[b.toNat]?.map (·.name)).getD ""
    let blk : Block := { name, params := params.toArray, stmts := body.1.toArray, edge := body.2,
                         contract := { uses := uses.toArray, facts := facts.toArray,
                                       borrows := borrows.toArray } }
    { s with blocks := s.blocks.setIfInBounds b.toNat blk }

/-- Records that block `b`'s code is generated from `c`. -/
def record (b : BlockId) (c : Cfg) : GenM Unit :=
  modify fun s => { s with cfgs := s.cfgs.setIfInBounds b.toNat (some c) }

def typed (xs : List VarId) : GenM (List (VarId × TyId)) := xs.mapM fun x => do return (x, ← varTyG x)

/-! ## Static typing -/

def litTy (p : Program) (l : Lit) : TyId :=
  match l with
  | .int _ => p.findTy .int
  | .bool _ => p.findTy .bool
  | .loc _ => p.findTy .site
  | .float _ => p.findTy .float
  | _ => noRef

def atomTy (cx : LCx) : Atom → GenM TyId
  | .var x => varTyG x
  | .lit l => do
    let t := litTy cx.sig l
    if t == noRef then throw s!"literal {repr l} outside the subset" else return t

/-- `a` may stand where type `t` is expected (Core-K `atomOk`). -/
def fits (cx : LCx) (a : Atom) (t : TyId) : GenM Bool :=
  match a with
  | .var x => do return (← varTyG x) == t
  | .lit l => return l.fits (cx.sig.kindOf t)

def need (b : Bool) (msg : String) : GenM Unit := if b then pure () else throw msg

def needFits (cx : LCx) (as : List Atom) (ts : List TyId) (what : String) : GenM Unit := do
  need (as.length == ts.length) s!"{what}: {ts.length} values expected, {as.length} given"
  for (a, t) in as.zip ts do
    need (← fits cx a t) s!"{what}: a value has the wrong type"

/-- `a` where a `t` is only borrowed: a `t`, lent for the step, or a borrow
`&t`; as the locator of a slot also an `Unowned[t]` (§8.2.2). -/
def lends (cx : LCx) (a : Atom) (t : TyId) (slot : Bool := false) : GenM Bool := do
  if ← fits cx a t then return true
  match a with
  | .var x =>
    let k := cx.sig.kindOf (← varTyG x)
    return k == .ref t || slot && k == .unowned t
  | .lit _ => return false

/-- `needFits`, where the positions `lent` are only borrowed; `slot`: they are the locators of one. -/
def needArgs (cx : LCx) (as : List Atom) (ts : List TyId) (lent : List Nat) (what : String) (slot : Bool := false) :
    GenM Unit := do
  need (as.length == ts.length) s!"{what}: {ts.length} values expected, {as.length} given"
  for ((a, t), j) in (as.zip ts).zipIdx do
    need (← if lent.contains j then lends cx a t slot else fits cx a t) s!"{what}: a value has the wrong type"

def kindOfAtom (cx : LCx) (a : Atom) : GenM Kind := do
  match a with
  | .var x => return cx.sig.kindOf (← varTyG x)
  | .lit (.int _) => return .int
  | .lit (.bool _) => return .bool
  | .lit (.loc _) => return .site
  | .lit _ => return .other

/-- A holding may come with a value of this type. -/
def holdable (cx : LCx) (t : TyId) : Bool := cx.sig.owns t

def heldVar (held : List (Nat × VarId)) : Atom → Bool
  | .var x => held.any (·.2 == x)
  | .lit _ => false

/-- What `a` rests on (`Cfg.loans`) is there: among `held`, or a slot that nobody wrote since. -/
def backed (c : Cfg) (held : List (Nat × VarId)) : Atom → Bool
  | .var x => !c.loans.gone.contains x && match c.loans.on.lookup x with
    | some (.held z) => heldVar held (.var z)
    | _ => true
  | .lit _ => true

/-- No operand reads a variable whose type carries a holding after the holding
moved, nor one that rests on such a holding: an operand read before a later one
moved it is stale by the time the op runs (§8.2.1, a moved name is not used
again). -/
def unmoved (cx : LCx) (c : Cfg) (as : List Atom) : GenM Bool := do
  for a in as do
    if let .var y := a then
      if cx.sig.owns (← varTyG y) && !heldVar c.held a || !backed c c.held a then return false
  return true

/-- Where `as` get new names, none of them may rest on a holding, which the new
name would not show. -/
def loose (c : Cfg) (as : List Atom) : Bool :=
  as.all fun
    | .var x => (c.loans.on.lookup x).isNone
    | .lit _ => true

def opRef (name : String) (ref : UInt32) (args : Array TyId := #[]) : OpRef := { name, args, ref }

def primRef (q : Prim) : OpRef := opRef q.name (UInt32.ofNat q.idx)

/-- Row `q` of Σ④, whose primitive `r` is. -/
def rowRef (r : PrimDecl) (q : UInt32) : OpRef := opRef r.name (UInt32.ofNat (Prim.all.size + q.toNat)) r.targs

/-- Static mirror of `leaveTo`: holdings above level `d` whose variable is in
`keep` move to `d`; the others are due, last established first. -/
def leaveToS (held : List (Nat × VarId)) (d : Nat) (keep : List VarId) : List (Nat × VarId) × List VarId :=
  let held' := held.map fun (l, x) => if d < l && keep.contains x then (d, x) else (l, x)
  (held', ((held'.filter (d < ·.1)).map (·.2)).reverse)

/-- Removes the holdings of `as` at positions `pos`, in order. -/
def takeS (held : List (Nat × VarId)) (as : List Atom) (pos : List UInt32) : Option (List (Nat × VarId)) :=
  pos.foldlM (init := held) fun h k =>
    match (as[k.toNat]? : Option Atom) with
    | some (.var x) => if h.any (·.2 == x) then some (h.filter (·.2 != x)) else none
    | _ => none

def bindG (gam : Array (Option Atom)) : List EVar → List Atom → Array (Option Atom)
  | x :: xs, a :: as => bindG (gam.setIfInBounds x.toNat (some a)) xs as
  | _, _ => gam

/-- `gam` without the names whose value is one of the Core-K variables `ks`:
a variable and its `let` aliases. -/
def forget (gam : Array (Option Atom)) (ks : List VarId) : Array (Option Atom) :=
  gam.map fun
    | some (.var k) => if ks.contains k then none else some (.var k)
    | a => a

def forgetFast (gam : Array (Option Atom)) (ks : List VarId) : Array (Option Atom) :=
  if ks.isEmpty then gam else forget gam ks

@[csimp] theorem forget_eq_fast : forget = forgetFast := by
  funext gam ks
  cases ks with
  | nil =>
    change forget gam [] = gam
    unfold forget
    conv => rhs; rw [← Array.map_id gam]
    apply Array.map_congr_left
    rintro (_ | (_ | _)) _ <;> rfl
  | cons => rfl

/-- The held variables among `as`: handed to a new place, they move, and every
name for them retires (spec §8.2.1). -/
def movedVars (held : List (Nat × VarId)) (as : List Atom) : List VarId :=
  as.filterMap fun
    | .var y => if held.any (·.2 == y) then some y else none
    | .lit _ => none

/-- The configuration a `case` on `x` merges back to: a held scrutinee named by
`x` moves into the arms, so its names retire and the merge does not carry it. -/
def caseBase (c : Cfg) (x : Expr) : Cfg :=
  let moved := match x with
    | .atom (.var ex) => match c.gam[ex.toNat]? with
      | some (some (.var k)) => if c.held.any (·.2 == k) then [k] else []
      | _ => []
    | _ => []
  { c with ctl := .ret [], gam := forget c.gam moved, held := c.held.filter (!moved.contains ·.2) }

def resolve (cx : LCx) (c : Cfg) : Atom → GenM Atom
  | .var x =>
    match c.gam[x.toNat]? with
    | some (some a) => return a
    | _ => throw s!"{cx.e.vars[x.toNat]?.getD "?"} is not defined here"
  | .lit l => if l.value.isSome then return .lit l else throw s!"literal {repr l} outside the subset"

/-! ## Lexical scope -/

namespace Scope
-- The proof tracks names in binding order. Compiled code needs only membership
-- and extension, so it runs the same traversal with a set for each scope.
variable {α : Type} (has : α → UInt32 → Bool) (add : α → List UInt32 → α)

/-- Binds `xs` in scope `vs`, refusing to shadow. -/
def bindNames (e : EEntry) (vs : α) (xs : List EVar) : Except String α := do
  for x in xs do
    unless x.toNat < e.vars.size do throw "variable out of range"
    if has vs x then throw s!"{e.vars[x.toNat]?.getD "?"} shadows a variable in scope"
  unless (dedupVarIds xs).length == xs.length do throw "a name is bound twice"
  return add vs xs

mutual
/-- Every variable is used inside the scope of its binder and no binder
shadows a name in scope; the same for join labels and `jump`. -/
def scopeOk (e : EEntry) (vs ls : α) : Expr → Except String Unit
  | .atom (.var x) => unless has vs x do throw s!"{e.vars[x.toNat]?.getD "?"} is not in scope"
  | .atom (.lit _) => pure ()
  | .values es | .op _ es _ | .ret es => scopeOks e vs ls es
  | .jump h es => do
    unless has ls h do throw s!"jump to {e.labels[h.toNat]?.getD "?"}, not in scope"
    scopeOks e vs ls es
  | .let_ xs x b => do scopeOk e vs ls x; scopeOk e (← bindNames has add e vs xs) ls b
  | .seq a b => do scopeOk e vs ls a; scopeOk e vs ls b
  | .scope _ x | .await x _ | .fail _ x => scopeOk e vs ls x
  | .case x arms => do scopeOk e vs ls x; scopeArms e vs ls arms
  | .replace x y => do
    unless has vs x do throw s!"{e.vars[x.toNat]?.getD "?"} is not in scope"
    scopeOk e vs ls y
  | .join defs x => do
    let hs := defs.map (·.1)
    unless (dedupVarIds hs).length == hs.length && hs.all (!has ls ·) do throw "a join label is defined twice"
    for (_, ps, _) in defs do
      for (_, _, m) in ps do
        if let .at y := m then
          unless has vs y do throw s!"held at {e.vars[y.toNat]?.getD "?"}: not in scope"
    let ls' := add ls hs
    scopeDefs e vs ls' defs
    scopeOk e vs ls' x
def scopeOks (e : EEntry) (vs ls : α) : List Expr → Except String Unit
  | [] => pure ()
  | x :: xs => do scopeOk e vs ls x; scopeOks e vs ls xs
def scopeArms (e : EEntry) (vs ls : α) : List (String × List EVar × Expr) → Except String Unit
  | [] => pure ()
  | (_, xs, b) :: as => do scopeOk e (← bindNames has add e vs xs) ls b; scopeArms e vs ls as
def scopeDefs (e : EEntry) (vs ls : α) : List (Label × List JParam × Expr) → Except String Unit
  | [] => pure ()
  | (_, ps, b) :: ds => do scopeOk e (← bindNames has add e vs (ps.map (·.1))) ls b; scopeDefs e vs ls ds
end

end Scope

abbrev bindNames := Scope.bindNames (α := List UInt32) List.contains (· ++ ·)
abbrev scopeOk := Scope.scopeOk (α := List UInt32) List.contains (· ++ ·)
abbrev scopeOks := Scope.scopeOks (α := List UInt32) List.contains (· ++ ·)
abbrev scopeArms := Scope.scopeArms (α := List UInt32) List.contains (· ++ ·)
abbrev scopeDefs := Scope.scopeDefs (α := List UInt32) List.contains (· ++ ·)

namespace Scope.Indexed
abbrev Names := Std.ExtHashSet UInt32
abbrev bindNames := Scope.bindNames (α := Names) Std.ExtHashSet.contains (·.insertMany ·)
abbrev scopeOk := Scope.scopeOk (α := Names) Std.ExtHashSet.contains (·.insertMany ·)
abbrev scopeOks := Scope.scopeOks (α := Names) Std.ExtHashSet.contains (·.insertMany ·)
abbrev scopeArms := Scope.scopeArms (α := Names) Std.ExtHashSet.contains (·.insertMany ·)
abbrev scopeDefs := Scope.scopeDefs (α := Names) Std.ExtHashSet.contains (·.insertMany ·)

open Std.ExtHashSet

theorem add (vs xs : List UInt32) : (ofList vs).insertMany xs = ofList (vs ++ xs) := by
  apply ext_contains
  intro x
  simp only [contains_ofList, contains_insertMany_list, List.contains_append]

theorem bind_eq (e : EEntry) (vs xs : List EVar) (k : Names → Except String Unit)
    (k' : List EVar → Except String Unit) (h : ∀ ws, k (ofList ws) = k' ws) :
    (bindNames e (ofList vs) xs >>= k) = (CoreE.bindNames e vs xs >>= k') := by
  simp only [bindNames, CoreE.bindNames, Scope.bindNames, contains_ofList, add, bind_assoc]
  congr 1
  funext a
  split <;> simp [h]

mutual
theorem scope_eq (e : EEntry) (vs ls : List UInt32) (x : Expr) :
    scopeOk e (ofList vs) (ofList ls) x = CoreE.scopeOk e vs ls x := by
  cases x with
  | atom a => cases a <;> simp only [Scope.scopeOk, contains_ofList]
  | values es | op _ es _ | ret es => exact scopes_eq e vs ls es
  | jump h es => simp only [Scope.scopeOk, contains_ofList, scopes_eq e vs ls es]
  | let_ xs x b =>
    simp only [Scope.scopeOk, scope_eq e vs ls x]
    congr 1
    funext _
    exact bind_eq e vs xs _ _ fun ws => scope_eq e ws ls b
  | seq a b => simp only [Scope.scopeOk, scope_eq e vs ls a, scope_eq e vs ls b]
  | scope _ x | await x _ | fail _ x => exact scope_eq e vs ls x
  | case x arms => simp only [Scope.scopeOk, scope_eq e vs ls x, arms_eq e vs ls arms]
  | replace v y => simp only [Scope.scopeOk, contains_ofList, scope_eq e vs ls y]
  | join ds x =>
    simp only [Scope.scopeOk, contains_ofList, add,
      defs_eq e vs (ls ++ ds.map (·.1)) ds, scope_eq e vs (ls ++ ds.map (·.1)) x]
theorem scopes_eq (e : EEntry) (vs ls : List UInt32) (es : List Expr) :
    scopeOks e (ofList vs) (ofList ls) es = CoreE.scopeOks e vs ls es := by
  cases es with
  | nil => rfl
  | cons x xs => simp only [Scope.scopeOks, scope_eq e vs ls x, scopes_eq e vs ls xs]
theorem arms_eq (e : EEntry) (vs ls : List UInt32) (as : List (String × List EVar × Expr)) :
    scopeArms e (ofList vs) (ofList ls) as = CoreE.scopeArms e vs ls as := by
  rcases as with _ | ⟨⟨_, xs, b⟩, as⟩
  · rfl
  simp only [Scope.scopeArms, arms_eq e vs ls as]
  apply bind_eq
  intro ws
  simp only [scope_eq e ws ls b]
theorem defs_eq (e : EEntry) (vs ls : List UInt32) (ds : List (Label × List JParam × Expr)) :
    scopeDefs e (ofList vs) (ofList ls) ds = CoreE.scopeDefs e vs ls ds := by
  rcases ds with _ | ⟨⟨_, ps, b⟩, ds⟩
  · rfl
  simp only [Scope.scopeDefs, defs_eq e vs ls ds]
  apply bind_eq
  intro ws
  simp only [scope_eq e ws ls b]
end
end Scope.Indexed

def scopeOkFast (e : EEntry) (vs : List EVar) (ls : List Label) : Expr → Except String Unit :=
  Scope.Indexed.scopeOk e (.ofList vs) (.ofList ls)

@[csimp] theorem scopeOk_eq_fast : scopeOk = scopeOkFast := by
  funext e vs ls x
  exact (Scope.Indexed.scope_eq e vs ls x).symm

/-! ## Exits -/

def exitOf (cx : LCx) (k : ExitKind) : Option ExitSpec := cx.c.exits.find? (·.kind == k)


/-- The configuration that releases `todo`, then takes `next`. -/
def exitCfg (c : Cfg) (todo : List VarId) (next : SNext) : Cfg :=
  { c with ctl := .clean todo next, gam := #[], joins := [], sk := [] }

/-- The configuration that exits by `k` with `as`; `rest` is what else is
held. An entry entered by `call` releases it, last established first; a final
entry hands it to the finisher in establishment order. -/
def exitBy (cx : LCx) (c : Cfg) (k : ExitKind) (as : List Atom) (rest : List (Nat × VarId)) : Cfg :=
  if cx.c.final then exitCfg c [] (.exit k as (rest.map (·.2)))
  else exitCfg c (rest.map (·.2)).reverse (.exit k as [])

theorem exitBy_sz (cx : LCx) (c : Cfg) (k : ExitKind) (as : List Atom) (rest : List (Nat × VarId)) :
    (exitBy cx c k as rest).ctl.sz = 0 := by
  unfold exitBy; split <;> rfl

theorem exitBy_sk (cx : LCx) (c : Cfg) (k : ExitKind) (as : List Atom) (rest : List (Nat × VarId)) :
    (exitBy cx c k as rest).sk = [] := by
  unfold exitBy; split <;> rfl

/-- Checks of `return(as)`; the holdings left after the `ok` exit's gives. -/
def returnRest (cx : LCx) (c : Cfg) (as : List Atom) : GenM (List (Nat × VarId)) := do
  let some _ := exitOf cx .ok | throw "the contract has no ok exit"
  needFits cx as cx.c.outputs.toList "return"
  let some rest := takeS c.held as (cx.sig.ownPos cx.c.outputs).toList | throw "return gives a holding not held"
  return rest

def checkExit (cx : LCx) (k : ExitKind) (a : Atom) : GenM Unit := do
  need (exitOf cx k).isSome s!"the contract has no {k.tag} exit"
  need ((← kindOfAtom cx a) == (if k == .fault then .fault else .reason)) s!"{k.tag} gives the wrong type"

/-- Checks of `jump h(as)`. -/
def argVar : Atom → VarId
  | .var x => x
  | .lit _ => 0

/-- The arguments of `held` and `held at` parameters, whose holdings a jump keeps. -/
def heldArgs (j : JInfo) (as : List Atom) : List VarId :=
  (j.modes.zip as).filterMap fun (m, a) => if m == .none then none else some (argVar a)

/-- The holdings a jump to `j` with `as` must arrive with: those the `join` was
entered with, each `held at` position taken by its argument, then the
arguments of `held` parameters. -/
def arrival (j : JInfo) (as : List Atom) : List (Nat × VarId) :=
  let ms := j.modes.zip (as.map argVar)
  (j.entry.map fun (l, v) => match ms.find? (fun (m, _) => m == .at v) with
    | some (_, a) => (l, a)
    | none => (l, v)) ++
  ms.filterMap fun (m, a) => if m == .append then some (j.lvl, a) else none

def checkJump (cx : LCx) (c : Cfg) (h : Label) (as : List Atom) : GenM JInfo := do
  let some j := c.joins.find? (·.label == h) | throw s!"jump to {cx.e.labels[h.toNat]?.getD "?"}, not in scope"
  needFits cx as j.params "jump"
  need (loose c as) "a jump argument rests on a holding, which the parameter would not show"
  for (m, a) in j.modes.zip as do
    if m == .none then need (!heldVar c.held a) "a jump argument carries a holding"
    else need (heldVar c.held a) "a held join parameter takes an argument without a holding"
  let held := (leaveToS c.held j.lvl (heldArgs j as)).1
  need (held.filter (·.1 ≤ j.lvl) == arrival j as) "the jump arrives with other holdings than its join"
  return j

/-- The configuration that releases what a jump to `j` leaves, at `j`'s level. -/
def jumpCfg (c : Cfg) (j : JInfo) (h : Label) (as : List Atom) : Cfg :=
  { c with ctl := .clean (leaveToS c.held j.lvl (heldArgs j as)).2 (.jump h as),
           held := (leaveToS c.held j.lvl (heldArgs j as)).1, lvl := j.lvl, sk := [] }

/-- A new block for configuration `c` plus payload values of types `extra`:
it carries over the live variables and takes the payload as parameters. -/
structure Opened where
  block : BlockId
  uses : List VarId
  params : List (VarId × TyId)
  payload : List VarId
  facts : List Fact := []
  borrows : List Loan := []

def openBlock (cx : LCx) (hint : String) (c : Cfg) (extra : List TyId) : GenM Opened := do
  let b ← reserve hint
  let zs ← extra.mapM (fresh "z")
  let tys := (← get).tys
  let uses := c.carried fun y => cx.sig.owns ((tys[y.toNat]?).getD noRef) || c.loans.gone.contains y
  -- A block on a path to a stop carries the Ctx known to be run(t), and knows it.
  match c.runCtx with
  | some v =>
    let uses := if uses.contains v then uses else uses ++ [v]
    return { block := b, uses, params := ← typed zs, payload := zs, facts := [isRunOf v] }
  | none => return { block := b, uses, params := ← typed zs, payload := zs }

/-- Fills block `ob` with `body`, the code `gen` generates from `c`. -/
def fill (ob : Opened) (c : Cfg) (body : List Stmt × Edge) : GenM Unit := do
  setBlock ob.block ob.params ob.uses body ob.facts ob.borrows
  record ob.block c

/-- The operands of the stop self-check (§8.2.3 point 5) at `c`: the run's
context and Σ's `rt.task_plan`, where the entry may run in run(t). Core-E's
`planOf` reads the same context and family. -/
def planVar (cx : LCx) (c : Cfg) : Option (VarId × UInt32) :=
  if !cx.c.ctxs.contains .run then none else
  match cx.sig.storageId? "rt.task_plan" #[], c.ctxVar with
  | some s, some v => some (v, UInt32.ofNat s)
  | _, _ => none

/-- The stop self-check, then `goBody` (§8.2.3 point 5): `case cv { sync(i) ->
go(), run(t) -> chk(t) }`; `chk` loads `plan(t)` and goes to `go` where it is
`Empty`, to `halt(r)` where it is `Full(r)`. `c` is the configuration at the
check; `halt` stops from it. -/
def planned (cx : LCx) (c : Cfg) (cv : VarId) (s : UInt32) (goCfg : Cfg) (goBody : List Stmt × Edge)
    (halt : Opened) :
    GenM (List Stmt × Edge) := do
  let some sto := cx.sig.storages[s.toNat]? | throw "no storage rt.task_plan"
  need sto.pres.isEmpty "rt.task_plan has a read precondition"
  let task := cx.sig.tyIdOf (.named "Task" #[])
  let tref := cx.sig.tyIdOf (.borrow task)
  need (tref != noRef && cx.sig.subsetTy tref) "&Task is not declared or is not a class borrow"
  need (sto.access == .read && sto.locators == #[task] && cx.sig.kindOf sto.content == .reason)
    "rt.task_plan must be a read-only family from Task to Reason"
  let pty := slotTy cx.sig s
  need (pty != noRef) "Empty+ of rt.task_plan's content is not declared"
  let intTy := cx.sig.findTy .int
  need (intTy != noRef) "the sync context needs int"
  let go ← openBlock cx "go" c []
  fill go goCfg goBody
  let ck ← openBlock cx "chk" { c with runCtx := some cv } [tref]
  let pl ← fresh "plan" pty
  let r ← fresh "r" (sto.content)
  setBlock ck.block ck.params ck.uses ([.load pl pty (opRef sto.name s sto.targs) #[.var (ck.payload.headD 0)]],
    .case (.var pl) #[{ tag := "Empty", binds := #[], target := { block := go.block, args := #[] } },
      { tag := "Full", binds := #[r], target := { block := halt.block, args := #[.var r] } }]) ck.facts
  let i ← fresh "i" intTy
  let t ← fresh "t" tref
  return ([], .case (.var cv) #[{ tag := ExecCtx.sync.tag, binds := #[i], target := { block := go.block, args := #[] } },
    { tag := ExecCtx.run.tag, binds := #[t], target := { block := ck.block, args := #[.var t] } }])

/-- Where each holding lies among `live ++ results`; `none` if one is missing,
or if a result's holding is also visible through `live` or passed twice. -/
def holdPositions (held : List (Nat × VarId)) (live results : List Atom) : Option (List (Nat × Nat)) :=
  held.mapM fun (l, x) =>
    let inLive := live.contains (.var x)
    let inRes := (results.filter (· == .var x)).length
    if (inLive && inRes == 0) || (!inLive && inRes == 1) then ((live ++ results).idxOf? (.var x)).map (l, ·)
    else none

def arityErr {α : Type} : GenM α := throw "an operand gives other than one value"

/-- `held` where the holding of `x` has gone over to `zs`, the parts of its value
that carry one, at its place. -/
def refineS (held : List (Nat × VarId)) (x : VarId) (zs : List VarId) : List (Nat × VarId) :=
  held.flatMap fun (l, y) => if y == x then zs.map (l, ·) else [(l, y)]

/-- The operands of `q`'s check, for a precondition `pr` of `q` on operands `as`. -/
def checkArgs (pr : PrimPre) (as : List Atom) : List Atom := pr.args.map fun k => as.getD k (.lit .none)

/-- The checks op `o` on `as` needs first, in order: the fact each states, and
the error raised where it is false. A check on literals alone that holds is
left out: Core-K admission knows it. -/
def opChecks (cx : LCx) (o : Op) (as : List Atom) : List (Fact × String) :=
  let pres : List Pre := match o with
    | .load s => ((cx.sig.storages[s.toNat]?).map Storage.pres).getD []
    | .swapIn s | .swapOut s => ((cx.sig.storages[s.toNat]?).map Storage.writePres).getD []
    | .row q => ((cx.sig.prims[q.toNat]?).map PrimDecl.pres).getD []
    | .ask r => ((cx.sig.requests[r.toNat]?).map Request.pres).getD []
    | .direct _ | .via _ => ((cx.p.callOf o).map cx.sig.callPresOf).getD []
    | _ => []
  let prim := match o with
    | .prim q => q.pre.toList.map fun pr => (factOf pr.check (checkArgs pr as), pr.fault)
    | _ => []
  (prim ++ pres.map fun pr => (pr.inst as.toArray, pr.fault)).filter (!·.1.ground)

/-- The request that raises error `k`, which needs no check itself. -/
def raiser (cx : LCx) (k : String) : GenM { r : UInt32 // cx.quiet r = true } := do
  let some r := cx.p.failOf k | throw s!"no request raises {k}"
  if h : cx.quiet r = true then pure ⟨r, h⟩ else throw s!"the request that raises {k} needs a check first"

/-- Σ checks locator kinds. An instantiated read also needs the exact
borrow type, an `Unowned` of it, or a value of the locator class or one of its
subclasses. -/
def checkLocators (p : Program) (tys : Array TyId) (f : Fact) : Bool :=
  f.args.all fun
    | .read name ts args =>
      match p.storageNamed name ts with
      | none => false
      | some st =>
        st.access == .read && args.size == st.locators.size &&
          (args.zip st.locators).all fun (a, t) =>
            match a with
            | .lit l => l.fits (p.kindOf t)
            | .var x =>
              let u := tys[x.toNat]?.getD noRef
              u == t || p.kindOf u == .ref t || p.kindOf u == .unowned t || p.sub u t
    | _ => true

/-- Each check with the request that raises its error. -/
def raisers (cx : LCx) (cs : List (Fact × String)) : GenM (List { x : Fact × UInt32 // cx.quiet x.2 = true }) :=
  cs.mapM fun (f, k) => do
    need (checkLocators cx.sig (← get).tys f) "invalid locator in a precondition"
    let ⟨r, h⟩ ← raiser cx k
    pure ⟨(f, r), h⟩

/-- `run` behind the checks `cs`: each `check`'s `false` arm goes to its
block, which raises the error at the op's site; its `true` arm goes on in a
block that knows the facts checked so far. -/
def wrapChecks (cx : LCx) (c : Cfg) : List (Fact × BlockId) → List Fact → List Stmt × Edge →
    GenM (List Stmt × Edge)
  | [], _, run => return run
  | (f, bad) :: rest, known, run => do
    let bt := cx.sig.findTy .bool
    need (bt != noRef) "bool is not declared"
    let good ← openBlock cx "ok" c []
    setBlock good.block [] good.uses (← wrapChecks cx c rest (known ++ [f]) run) (good.facts ++ known ++ [f])
    let ok ← fresh "ok" bt
    return ([.check ok bt f],
      .case (.var ok) #[{ tag := "false", binds := #[], target := { block := bad, args := #[] } },
        { tag := "true", binds := #[], target := { block := good.block, args := #[] } }])

/-- Without checks the continuation can consume the configuration uniquely:
no error block needs its old variable bindings after the recursive call. -/
@[inline] def emitStmt (cx : LCx) (c : Cfg) (loc : Loc) (cs : List (Fact × String)) (stmt : Stmt)
    (next : GenM (List Stmt × Edge)) (onError : ∀ r, cx.quiet r = true → GenM (List Stmt × Edge)) :
    GenM (List Stmt × Edge) := do
  if cs.isEmpty then
    let (ss, ed) ← next
    return (stmt :: ss, ed)
  else
    let (ss, ed) ← next
    let bads ← (← raisers cx cs).mapM fun ⟨(f, r), hq⟩ => do
      let bad ← openBlock cx "bad" c []
      fill bad { c with ctl := .exec (.ask r) loc [.lit (.loc loc)] } (← onError r hq)
      pure (f, bad.block)
    wrapChecks cx c bads [] (stmt :: ss, ed)

/-- The holdings after `Full(a)` builds `x`: `a`'s holding, if any, moves to `x`. -/
def fullHeld (held : List (Nat × VarId)) (x : VarId) : Atom → List (Nat × VarId)
  | .var y => refineS held y [x]
  | .lit _ => held

/-- The holdings of a merge block whose carried variables, results and
unnamed held values are `vs`. -/
def mergeHeld (r : OutRec) (vs : List VarId) : List (Nat × VarId) :=
  r.holds.map fun (l, i) => (l, vs.getD i 0)

def reasonTy (cx : LCx) : TyId := cx.sig.findTy .reason

def faultTy (cx : LCx) : TyId := cx.sig.findTy .fault

/-- What the call `o`, which relies on contract `ce`, calls in Core-K. -/
def calleeOf (o : Op) (ce : Contract) : Callee :=
  match o with
  | .direct f => .op (opRef ce.name f)
  | .via k => .slot (opRef ce.name k)
  | _ => .op (opRef ce.name noRef)

/-- Why `o` is no call that the lowering takes (`EProgram.callOf`). -/
def EProgram.noCall (p : EProgram) : Op → String
  | .direct f => match p.entries[f.toNat]? with
    | none => "no entry"
    | some e => s!"no contract for {e.name}"
  | .via _ => "a call of another unit's entry has no lowering yet"
  | o => o.pending.getD "the operation has no lowering yet"

theorem rank_call {p : EProgram} {o : Op} {ce : Contract} (h : p.callOf o = some ce) (quiet : UInt32 → Bool)
    (l : Loc) (as : List Atom) : (SCtl.exec o l as).rank quiet = 1 := by
  cases o <;> first | rfl | simp [EProgram.callOf_ask] at h

/-- Where a call's arm for exit `k` of a callee with contract `ce`, called
on `as`, continues from `c`: a callee stops only in run(t), so the stop arm
knows that of a `Ctx` argument (§8.2.3 point 5). -/
def callArm (cx : LCx) (c : Cfg) (as : List Atom) (ce : Contract) (k : ExitKind) : Cfg :=
  if k = .stop then
    { c with runCtx := ((as.zip ce.inputs.toList).find? fun (a, t) => a matches .var _ && cx.sig.kindOf t == .ctx).bind
                          fun | (.var y, _) => some y | _ => none }
  else c

/-- `c` with the result of an operation in `x`, holdings `held`. -/
def retVar (c : Cfg) (x : VarId) (held : List (Nat × VarId)) : Cfg := { c with ctl := .ret [.var x], held }

/-- The variables that slots lend. -/
def Loans.slots (l : Loans) : List VarId := l.on.filterMap fun (x, b) => if b == .slot then some x else none

/-- `x` rests on `l`, if on anything. -/
def Loans.add (ls : Loans) (xs : List VarId) (l : Option Lender) : Loans :=
  match l with
  | some l => { ls with on := xs.map (·, l) ++ ls.on }
  | none => ls

/-- `c` after a step in which others may have run, or which wrote a slot: the loans
from slots have ended, and the names of what they lent retire. -/
abbrev Cfg.passed (c : Cfg) : Cfg :=
  { c with
    gam := forget c.gam c.loans.slots
    loans := { c.loans with
      on := c.loans.on.filter (·.2 != .slot)
      gone := if c.loans.slots.isEmpty then c.loans.gone else
        let still := c.sk.flatMap SFrame.vars
        c.loans.slots.filter still.contains ++ c.loans.gone } }

/-- What a part of `a`, or `a` lent on, rests on: `a` where it is held, else what
`a` does. -/
def lenderOf (c : Cfg) (a : Atom) : Option Lender :=
  if heldVar c.held a then some (.held (argVar a)) else c.loans.on.lookup (argVar a)

/-- `c` with `ps`, the content of a slot of type `t`: where that carries a holding,
the slot only lends it. -/
def loadCfg (cx : LCx) (c : Cfg) (t : TyId) (ps : List VarId) : Cfg :=
  { c with ctl := .ret (ps.map .var), loans := if cx.sig.owns t then c.loans.add ps (some .slot) else c.loans }

/-- After `view(ty)` of `a` into `x`. Where `ty` carries a holding, the
operand's moves to `x`, which has one on nothing if the operand's type carries
none. An `Unowned` has none and rests on what `a` does. -/
def viewCfg (cx : LCx) (c : Cfg) (ty : TyId) (x : VarId) (a : Atom) : Cfg :=
  let own := cx.sig.owns ty
  { c with
    ctl := .ret [.var x]
    gam := if own then forget c.gam (movedVars c.held [a]) else c.gam
    held := if own then (if heldVar c.held a then fullHeld c.held x a else c.held ++ [(c.lvl, x)]) else c.held
    loans := if own then c.loans else c.loans.add [x] (lenderOf c a) }

/-- Of the payload `ps` of an arm of a `case`, of types `tys`, what is only lent. It
rests on what the value of the `case` does. -/
def armLent (cx : LCx) (tys : List TyId) (ps : List VarId) : List VarId := ((ps.zip tys).filter (cx.sig.lent ·.2)).map (·.1)

/-- What the contract of the arm's block says of them. -/
def armBorrows (cx : LCx) (c : Cfg) (x : VarId) (tys : List TyId) (ps : List VarId) : List Loan :=
  match lenderOf c (.var x) with
  | some l => (armLent cx tys ps).map ({ var := ·, lender := l })
  | none => []

/-- The arms of a `case` on a value of type `xt`: `(t, whole, tags)`. A `Ctx`
value carries no holding (`whole = false`) and branches into `sync(int)` and
`run(&Task)`. -/
def caseArms (p : Program) (xt : TyId) : Option (TyId × Bool × List (String × List TyId)) :=
  if p.kindOf xt == .ctx then
    let intTy := p.findTy .int
    let taskRefTy := p.tyIdOf (.borrow (p.tyIdOf (.named "Task" #[])))
    if intTy != noRef && taskRefTy != noRef then
      some (xt, false, [(ExecCtx.sync.tag, [intTy]), (ExecCtx.run.tag, [taskRefTy])])
    else none
  else
    let (t, whole) := p.opened xt
    (p.armsOf t).map (t, whole, ·)

/-- In the `run` arm of a `case` on `Ctx`, the scrutinee `x` is known to be `run(t)`. -/
def armRunCtx (cx : LCx) (c : Cfg) (x : VarId) (t : TyId) (tag : String) : Option VarId :=
  if cx.sig.kindOf t == .ctx && tag == ExecCtx.run.tag then some x else c.runCtx

/-- What the block of an arm of a `case` on `x` carries besides its payload.
Where the payload takes over `x`'s holding, `x` is not among it. -/
def armOpen (cx : LCx) (c : Cfg) (x : VarId) (t : TyId) (whole : Bool) (tag : String) (k : List SFrame) : Cfg :=
  { c with ctl := .ret [], sk := k, gam := forget c.gam (movedVars c.held [.var x])
           held := if whole then c.held.filter (·.2 != x) else c.held
           runCtx := armRunCtx cx c x t tag }

/-- The block of an arm of a `case` on `x` with payload `ps` of types `tys`,
named `xs` in `body`. Where the payload takes the value apart (`whole`), its
parts that carry a holding take `x`'s place. -/
def armCfg (cx : LCx) (c : Cfg) (x : VarId) (t : TyId) (whole : Bool) (tag : String) (tys : List TyId)
    (xs : List EVar) (body : Expr) (k : List SFrame) (ps : List VarId) : Cfg :=
  { c with ctl := .eval body, sk := k, gam := bindG (forget c.gam (movedVars c.held [.var x])) xs (ps.map .var)
           held := if whole then refineS c.held x (cx.sig.ownArgs ps tys) else c.held
           runCtx := armRunCtx cx c x t tag
           loans := c.loans.add (armLent cx tys ps) (lenderOf c (.var x)) }

/-- `make` may take what `as`, of types `tys`, hold: each part whose type
carries a holding has one, and none is given twice. -/
def partsHeld (cx : LCx) (c : Cfg) (as : List Atom) (tys : List TyId) : Bool :=
  (cx.sig.ownArgs as tys).all (heldVar c.held) &&
    (dedupVarIds (movedVars c.held as)).length == (movedVars c.held as).length

/-- After `make` of `x`, of type `ty`, from `as`: the parts' holdings go, and
`x`'s takes the place of the last one. Where `ty` carries a holding and none of
the parts does, `x` comes with one on nothing. -/
def makeCfg (cx : LCx) (c : Cfg) (ty : TyId) (x : VarId) (as : List Atom) : Cfg :=
  let moved := movedVars c.held as
  { c with
    ctl := .ret [.var x]
    gam := forget c.gam moved
    held := match moved.getLast? with
      | some l => (c.held.filter fun h => h.2 == l || !moved.contains h.2).map fun (n, y) => (n, if y == l then x else y)
      | none => if cx.sig.owns ty then c.held ++ [(c.lvl, x)] else c.held }

/-- Whether `e` can come to an end with a value, and if so, whether all that slots lent
before it is still lent then: `none` where it only leaves, by a `jump`, a `return` or an
error. A step that lets others run or writes a slot ends the loans, and so does the
release at the end of a `scope`. `inner` says that a `scope` of `e`'s surrounds this
part, and `kept` that what the part gives is not released in `e`. So where a value with
a holding is made in a `scope` and not given out of it, the loans end. -/
def Expr.passes (cx : LCx) (inner kept : Bool) : Expr → Option Bool
  | .atom _ => some true
  | .values es => Expr.passAll cx inner kept es
  | .let_ _ a b | .seq a b => do return (← a.passes cx inner (!inner)) && (← b.passes cx inner kept)
  | .scope _ a => a.passes cx true kept
  | .op o es _ => do
    let made (ty : TyId) : Option Bool := do return (← Expr.passAll cx inner kept es) && (kept || !cx.sig.owns ty)
    match o with
    | .make ty _ | .full ty | .empty ty | .view ty => made ty
    | .prim _ | .row _ | .rep _ | .load _ | .field .. | .borrow => Expr.passAll cx inner (!inner) es
    | .ask r =>
      let _ ← Expr.passAll cx inner (!inner) es
      if (cx.sig.requests[r.toNat]?).any (·.replies.any (·.kind == .normal)) then some false else none
    | _ => (Expr.passAll cx inner (!inner) es).map fun _ => false
  | .await a _ | .replace _ a => (a.passes cx inner (!inner)).map fun _ => false
  | .case a arms => do
    let a ← a.passes cx inner (!inner)
    return a && (← Expr.passArms cx inner kept arms)
  -- A definition of a `join` is entered by a `jump`, before which others may have run.
  | .join defs a => match Expr.passDefs cx inner kept defs, a.passes cx inner kept with
    | none, b => b
    | some _, _ => some false
  | .jump .. | .ret _ | .fail .. => none
where
  Expr.passAll (cx : LCx) (inner kept : Bool) : List Expr → Option Bool
    | [] => some true
    | e :: es => do return (← e.passes cx inner kept) && (← Expr.passAll cx inner kept es)
  /-- Where ways meet, each that comes there has to keep the loans. -/
  Expr.passArms (cx : LCx) (inner kept : Bool) : List (String × List EVar × Expr) → Option Bool
    | [] => none
    | (_, _, e) :: as => match e.passes cx inner kept, Expr.passArms cx inner kept as with
      | none, b | b, none => b
      | some a, some b => some (a && b)
  Expr.passDefs (cx : LCx) (inner kept : Bool) : List (Label × List JParam × Expr) → Option Bool
    | [] => none
    | (_, _, e) :: ds => match e.passes cx inner kept, Expr.passDefs cx inner kept ds with
      | none, b | b, none => b
      | some a, some b => some (a && b)

/-- The loans of `c` where `e` begins, whose ways meet in block `b`. -/
@[irreducible] def Cfg.toMeet (cx : LCx) (c : Cfg) (e : Expr) (b : BlockId) : Loans :=
  let lost := if (e.passes cx false true).getD true then [] else c.loans.slots
  { c.loans with lost := (b, lost ++ c.loans.gone) :: c.loans.lost }

/-- The variables that do not reach the merge block `b`. -/
def Loans.lostAt (ls : Loans) (b : BlockId) : List VarId := (ls.lost.lookup b).getD []

/-- The loans `ls` behind the merge block `b`, on the ways to which they were `ways`. -/
@[irreducible] def Loans.met (ls ways : Loans) (b : BlockId) : Loans :=
  { ls with on := ls.on.filter (!(ways.lostAt b).contains ·.1), gone := ways.lostAt b }

/-- After a lent `x` was read from `a`: it rests on what `a` does. -/
def lentCfg (cx : LCx) (c : Cfg) (ty : TyId) (x : VarId) (a : Atom) : Cfg :=
  { c with
    ctl := .ret [.var x]
    loans := if cx.sig.lent ty then c.loans.add [x] (lenderOf c a) else c.loans }

def gen (cx : LCx) (c : Cfg) : GenM (List Stmt × Edge) :=
  match hc : c.ctl with
  | .eval e =>
    match e with
    | .atom a => do gen cx { c with ctl := .ret [← resolve cx c a] }
    | .values [] => gen cx { c with ctl := .ret [] }
    | .values (x :: xs) => gen cx { c with ctl := .eval x, sk := .values [] xs :: c.sk }
    | .let_ xs x b => gen cx { c with ctl := .eval x, sk := .let_ xs b :: c.sk }
    | .seq a b => gen cx { c with ctl := .eval a, sk := .seq b :: c.sk }
    | .scope _ x => gen cx { c with ctl := .eval x, sk := .scope :: c.sk, lvl := c.lvl + 1 }
    | .op o [] l => gen cx { c with ctl := .exec o l [] }
    | .op o (x :: xs) l => gen cx { c with ctl := .eval x, sk := .op o l [] xs :: c.sk }
    | .await x l => gen cx { c with ctl := .eval x, sk := .await (cx.p.waitSite x l) :: c.sk }
    | .case x arms => do
      let base := caseBase c x
      -- The merge's frame lists all the code after it can read; a path's jump
      -- carries those it still may (`outLive`).
      let ob ← reserve "out"
      let loans := c.toMeet cx (.case x arms) ob
      let body ← gen cx { c with ctl := .eval x, sk := [.case arms, .out ob (base.live.map Atom.var)], loans }
      match ((← get).outs[ob.toNat]?).join with
      | none => pure ()
      | some r =>
        let rs ← r.tys.mapM (fresh "r")
        let hs ← r.hide.mapM (fresh "h")
        -- Names of what the arriving paths no longer hold retire.
        let co : Cfg := { base with ctl := .ret (rs.map Atom.var), held := mergeHeld r (r.uses ++ rs ++ hs),
                                    gam := forget base.gam (base.live.filter (!r.uses.contains ·)), runCtx := none,
                                    loans := base.loans.met loans ob }
        setBlock ob (← typed (rs ++ hs)) r.uses (← gen cx co)
        record ob co
      return body
    | .join defs x => do
      need (defs.all fun (_, ps, _) => ps.all fun (_, t, _) => cx.sig.subsetTy t)
        "a join parameter has a type outside the subset"
      need (defs.all fun (_, ps, _) => ps.all fun (_, t, m) => cx.sig.owns t == (m != .none))
        "a join parameter's holding mode disagrees with its type"
      -- `held at y`: the holding of `y` is taken over; `y` is not used in the
      -- definitions or after the `join`.
      let atVars := defs.flatMap fun (_, ps, _) => ps.filterMap fun (_, _, m) =>
        match m with
        | .at y => some y
        | _ => none
      let atK ← atVars.mapM fun y => do
        let a ← resolve cx c (.var y)
        need (heldVar c.held a) s!"held at {cx.e.vars[y.toNat]?.getD "?"}: it carries no holding"
        return (y, argVar a)
      let gam0 := forget c.gam (atK.map (·.2))
      -- A holding has one place: two parameters of a definition cannot take over one position.
      need (defs.all fun (_, ps, _) =>
          let ks := ps.filterMap fun (_, _, m) => match m with | .at y => atK.lookup y | _ => none
          (dedupVarIds ks).length == ks.length) "two parameters take over the same holding"
      let baseOut : Cfg := { c with ctl := .ret [], gam := gam0,
                                    held := c.held.filter fun (_, v) => !(atK.map (·.2)).contains v }
      let ob ← reserve "out"
      let live := baseOut.live
      let outF : SFrame := .out ob (live.map Atom.var)
      let loans := c.toMeet cx (.join defs x) ob
      -- A definition is entered by a `jump`, before which others may have run.
      let cd := { c with runCtx := none, loans, sk := [outF] }.passed
      let plans ← defs.mapM fun (h, ps, _) => do
        let ys ← ps.mapM fun (y, t, _) => fresh (cx.e.vars[y.toNat]?.getD "p") t
        let modes : List KHold := ps.map fun (_, _, m) =>
          match m with
          | .none => .none
          | .append => .append
          | .at y => .at ((atK.lookup y).getD 0)
        let ms := modes.zip ys
        let held := (c.held.map fun (l, v) =>
            match ms.find? (fun (m, _) => m == .at v) with
            | some (_, y) => (l, y)
            | none => (l, v)) ++
          ms.filterMap fun (m, y) => if m == .append then some (c.lvl, y) else none
        let start : Cfg := { cd with ctl := .ret [], gam := forget cd.gam (atK.map (·.2)), held, sk := [outF] }
        let b ← reserve s!"{cx.e.labels[h.toNat]?.getD "j"}_"
        let tys : List TyId := ps.map fun (_, t, _) => t
        let gtys := (← get).tys
        let uses := (start.carried fun y => cx.sig.owns ((gtys[y.toNat]?).getD noRef) || cd.loans.gone.contains y).filter
          fun v => !ys.contains v
        let j : JInfo := { label := h, block := b, lvl := c.lvl, entry := c.held, modes := modes, params := tys, uses := uses,
                           after := live }
        return (h, ys, held, j)
      let joins := c.joins ++ plans.map (·.2.2.2)
      for ⟨((_, ps, body), (_, ys, held, j)), hmem⟩ in (defs.zip plans).attach do
        let ch : Cfg := { cd with ctl := .eval body, gam := bindG (forget cd.gam (atK.map (·.2))) (ps.map (·.1)) (ys.map Atom.var),
                                  held, joins, sk := [outF] }
        have : body.sz ≤ Expr.defsSz defs := Expr.sz_le_defs (List.of_mem_zip hmem).1
        setBlock j.block (← typed ys) j.uses (← gen cx ch)
        record j.block ch
      let body ← gen cx { c with ctl := .eval x, joins, sk := [outF], loans }
      match ((← get).outs[ob.toNat]?).join with
      | none => pure ()
      | some r =>
        let rs ← r.tys.mapM (fresh "r")
        let hs ← r.hide.mapM (fresh "h")
        let co : Cfg := { baseOut with ctl := .ret (rs.map Atom.var), held := mergeHeld r (r.uses ++ rs ++ hs),
                                       gam := forget baseOut.gam (live.filter (!r.uses.contains ·)), runCtx := none,
                                       loans := baseOut.loans.met loans ob }
        setBlock ob (← typed (rs ++ hs)) r.uses (← gen cx co)
        record ob co
      return body
    | .replace x y => do
      let a ← resolve cx c (.var x)
      need (heldVar c.held a) s!"replace: {cx.e.vars[x.toNat]?.getD "?"} carries no holding"
      let xk := argVar a
      gen cx { c with ctl := .eval y, sk := .replace x xk :: c.sk }
    | .jump h [] => do
      let j ← checkJump cx c h []
      gen cx (jumpCfg c j h [])
    | .jump h (x :: xs) => gen cx { c with ctl := .eval x, sk := .jump h [] xs :: c.sk }
    | .ret [] => do
      let rest ← returnRest cx c []
      match planVar cx c with
      | some (cv, s) => gen cx { c with ctl := .plan cv s (.done []) }
      | none => gen cx (exitBy cx c .ok [] rest)
    | .ret (x :: xs) => gen cx { c with ctl := .eval x, sk := .ret [] xs :: c.sk }
    | .fail _ x => gen cx { c with ctl := .eval x, sk := .fail :: c.sk }
  | .ret as =>
    match hk : c.sk with
    | [] => do
      let rest ← returnRest cx c as
      match planVar cx c with
      | some (cv, s) => gen cx { c with ctl := .plan cv s (.done as) }
      | none => gen cx (exitBy cx c .ok as rest)
    | .values done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .values (done ++ [a]) xs :: k }
      | [a], [] => do
        let vs := done ++ [a]
        -- A following seq discards the tuple without reading any of its operands.
        need (← unmoved cx c (if k matches .seq _ :: _ then [] else vs))
          "an operand is used after its holding moved or its loan ended"
        gen cx { c with ctl := .ret vs, sk := k }
      | _, _ => arityErr
    | .let_ xs b :: k => do
      need (xs.length == as.length) "let binds another number of values"
      gen cx { c with ctl := .eval b, gam := bindG (forget c.gam (movedVars c.held as)) xs as, sk := k }
    | .seq b :: k => gen cx { c with ctl := .eval b, sk := k }
    | .scope :: k =>
      let (held, todo) := leaveToS c.held (c.lvl - 1) (atomVars as)
      gen cx { c with ctl := .clean todo (.ret as), held, lvl := c.lvl - 1, sk := k }
    | .op o l done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .op o l (done ++ [a]) xs :: k }
      | [a], [] => do
        need (← unmoved cx c (done ++ [a])) "an operand is used after its holding moved or its loan ended"
        gen cx { c with ctl := .exec o l (done ++ [a]), sk := k }
      | _, _ => arityErr
    | .await l :: k =>
      match as with
      | [t] =>
        match planVar cx c with
        | some (cv, s) => gen cx { c with ctl := .plan cv s (.park t l), sk := k }
        | none => gen cx { c with ctl := .park t l, sk := k }
      | _ => arityErr
    | .case arms :: k =>
      match as with
      | [.var x] => do
        let xt ← varTyG x
        let some (t, whole, tags) := caseArms cx.sig xt | throw "case on a type without tags"
        need (cx.sig.kindOf xt != .ctx || !heldVar c.held (.var x)) "case on a held context"
        need (tags.all fun (t, _) => (arms.filter (·.1 == t)).length == 1) "case needs exactly one arm per tag"
        need (arms.all fun (t, _, _) => tags.any (·.1 == t)) "case has an arm for no tag"
        let armsK ← arms.attach.mapM fun ⟨(tag, xs, body), hmem⟩ => do
          let parts := (tags.lookup tag).getD []
          let tys := if whole then parts else parts.map cx.sig.lentTy
          need (!tys.contains noRef) "case: the borrow of a part is not declared"
          need (xs.length == tys.length) "case arm binds another number of values"
          let ob ← openBlock cx tag (armOpen cx c x t whole tag k) tys
          let ob := { ob with borrows := armBorrows cx c x tys ob.payload }
          let cb := armCfg cx c x t whole tag tys xs body k ob.payload
          have : body.sz ≤ Expr.armsSz arms := Expr.sz_le_arms hmem
          fill ob cb (← gen cx cb)
          let zs ← tys.mapM (fresh "c")
          return ({ tag, binds := zs.toArray, target := { block := ob.block, args := (zs.map Atom.var).toArray } } : Arm)
        return ([], .case (.var x) armsK.toArray)
      | [.lit _] => throw "case on a literal"
      | _ => arityErr
    | .jump h done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .jump h (done ++ [a]) xs :: k }
      | [a], [] => do
        let j ← checkJump cx c h (done ++ [a])
        gen cx (jumpCfg c j h (done ++ [a]))
      | _, _ => arityErr
    | .ret done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .ret (done ++ [a]) xs :: k }
      | [a], [] => do
        let rest ← returnRest cx c (done ++ [a])
        match planVar cx c with
        | some (cv, s) => gen cx { c with ctl := .plan cv s (.done (done ++ [a])), sk := k }
        | none => gen cx (exitBy cx c .ok (done ++ [a]) rest)
      | _, _ => arityErr
    | .replace x xk :: k =>
      match as with
      | [.var r] => do
        -- A value of x's type, or an `A` where x is an `Empty+A`, moves its holding to x's position (§8.2.1).
        let (tr, tx) := (← varTyG r, ← varTyG xk)
        need (tr == tx || cx.sig.kindOf tx == .opt tr) s!"replace: the new value has another type than {cx.e.vars[x.toNat]?.getD "?"}"
        need (heldVar c.held (.var r) && r != xk) "replace: the new value carries no holding"
        need (heldVar c.held (.var xk)) s!"replace: {cx.e.vars[x.toNat]?.getD "?"} lost its holding"
        let lvl := ((c.held.find? (·.2 == xk)).map (·.1)).getD c.lvl
        let held := (c.held.filter (·.2 != r)).map fun (l, v) => if v == xk then (lvl, r) else (l, v)
        let gam := forget c.gam [xk]
        gen cx { c with ctl := .clean [xk] (.ret [.var r]), held := held ++ [(lvl, xk)], gam, sk := k }
      | _ => throw "replace takes one value carrying a holding"
    | .fail :: _ =>
      match as with
      | [a] => do
        checkExit cx .fault a
        gen cx (exitBy cx c .fault [a] c.held)
      | _ => arityErr
    | .out b live0 :: _ => do
      need (loose c as) "a result rests on a holding, which it would not show where the paths merge"
      let tys := (← get).tys
      -- What does not reach the merge is never held, so it stays behind like what moved.
      let live := outLive (fun y => cx.sig.owns ((tys[y.toNat]?).getD noRef) || (c.loans.lostAt b).contains y) c.held live0
      -- Holdings on values no name reaches after the merge go along as extra arguments.
      let hidden := (c.held.map (·.2)).filter fun x => !live.contains (.var x) && !as.contains (.var x)
      let args := as ++ hidden.map Atom.var
      let some holds := holdPositions c.held live args | throw "paths merge with other holdings"
      let r : OutRec := { uses := atomVars live, tys := ← as.mapM (atomTy cx), hide := ← hidden.mapM varTyG, holds }
      let s ← get
      match (s.outs[b.toNat]?).join with
      | none => set { s with outs := s.outs.setIfInBounds b.toNat (some r) }
      | some r0 => need (r0 == r) "paths merge with other results or holdings"
      return ([], .jump { block := b, args := args.toArray })
  | .exec (.prim q) l as => do
    let sig := q.sig
    need (as.length == sig.args.length) s!"{q.name} takes {sig.args.length}"
    for (a, k) in as.zip sig.args do
      need ((← kindOfAtom cx a) == k) s!"operand of {q.name}"
    let rt := cx.sig.findTy sig.res
    need (rt != noRef) "result type not declared"
    let x ← fresh "t" rt
    emitStmt cx c l (opChecks cx (.prim q) as) (.pure x rt (primRef q) as.toArray)
      (gen cx (retVar c x c.held)) fun r _hq =>
      gen cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] }
  | .exec (.row q) l as => do
    let some r := cx.sig.prims[q.toNat]? | throw "no primitive"
    need (cx.sig.rowAt (rowRef r q).ref == some r) s!"{r.name}: Σ④ has too many rows"
    needArgs cx as r.params.toList (List.range r.params.size) r.name
    let x ← fresh "t" r.result
    emitStmt cx c l (opChecks cx (.row q) as) (.pure x r.result (rowRef r q) as.toArray)
      (gen cx (retVar c x c.held)) fun r _hq =>
      gen cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] }
  | .exec (.rep t) _ as => do
    let ty := cx.sig.tyIdOf (.named "Type" #[t])
    need (cx.sig.described ty == some t) "type: the type of its description is not declared"
    need as.isEmpty "type: a description made of others has no lowering yet"
    let x ← fresh "d" ty
    let (ss, ed) ← gen cx (retVar c x c.held)
    return (.pure x ty (opRef "type" noRef) #[] :: ss, ed)
  | .exec (.full ty) _ as => do
    let .opt b := cx.sig.kindOf ty | throw "Full builds an Empty+B"
    need (cx.sig.subsetTy ty && !cx.sig.borrowish ty) "Full: result type outside the subset"
    let [a] := as | throw "Full takes one value"
    need (← fits cx a b) "Full: wrong payload type"
    let x ← fresh "t" ty
    let (ss, ed) ← gen cx (retVar { c with gam := forget c.gam (movedVars c.held [a]) } x (fullHeld c.held x a))
    return (.pure x ty (opRef "Full" noRef) #[a] :: ss, ed)
  | .exec (.empty ty) _ as => do
    let .opt _ := cx.sig.kindOf ty | throw "Empty builds an Empty+B"
    need (cx.sig.subsetTy ty && !cx.sig.borrowish ty) "Empty: result type outside the subset"
    need as.isEmpty "Empty takes nothing"
    let x ← fresh "t" ty
    -- Where the type carries a holding, `Empty` comes with one that holds no object.
    let (ss, ed) ← gen cx (retVar c x (if cx.sig.owns ty then c.held ++ [(c.lvl, x)] else c.held))
    return (.pure x ty (opRef "Empty" noRef) #[] :: ss, ed)
  | .exec (.load s) l as => do
    let some sto := cx.sig.storages[s.toNat]? | throw "no storage"
    needArgs cx as sto.locators.toList (List.range sto.locators.size) s!"load {sto.name}" (slot := true)
    let rt := loadTy cx.sig s
    need (rt != noRef) "Empty+ of the slot content is not declared"
    let x ← fresh "t" rt
    -- `Full` goes on with the content. `Empty` is the family's error at the op's site, or
    -- goes on with a zero.
    let ct := cx.sig.lentTy sto.content
    let got ← openBlock cx "got" c [ct]
    let got := { got with borrows := if cx.sig.owns sto.content then got.payload.map ({ var := ·, lender := .slot }) else [] }
    fill got (loadCfg cx c sto.content got.payload) (← gen cx (loadCfg cx c sto.content got.payload))
    let empty ← (match sto.empty with
      | some k => do
        let ⟨r, _hq⟩ ← raiser cx k
        let bad ← openBlock cx "bad" c []
        fill bad { c with ctl := .exec (.ask r) l [.lit (.loc l)] } (← gen cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] })
        pure { block := bad.block, args := #[] }
      | none => do
        let some zero := (cx.sig.kindOf sto.content).zero | throw s!"load {sto.name}: Σ③ names no error for an Empty slot"
        pure { block := got.block, args := #[.lit zero] } : GenM Target)
    let z ← fresh "o" ct
    let bads ← (← raisers cx (opChecks cx (.load s) as)).mapM fun ⟨(f, r), _hq⟩ => do
      let bad ← openBlock cx "bad" c []
      fill bad { c with ctl := .exec (.ask r) l [.lit (.loc l)] } (← gen cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] })
      pure (f, bad.block)
    wrapChecks cx c bads [] ([.load x rt (opRef sto.name s sto.targs) as.toArray],
      .case (.var x) #[{ tag := "Empty", binds := #[], target := empty },
        { tag := "Full", binds := #[z], target := { block := got.block, args := #[.var z] } }])
  | .exec (.view ty) _ as => do
    let [a] := as | throw "view takes one value"
    let at_ ← atomTy cx a
    need (match cx.sig.kindOf ty with
      | .cls _ => cx.sig.sub at_ ty && (cx.sig.owns ty || !cx.sig.owns at_)
      | .unowned b => cx.sig.sub (cx.sig.deref at_) b
      | .ref b => cx.sig.isBorrow ty && (match cx.sig.kindOf at_ with
        | .ref u => cx.sig.sameLent u b
        | _ => cx.sig.sameLent at_ b)
      | _ => cx.sig.same at_ ty) "view: the value's type is not below it, or carries a holding that would be lost"
    need (!cx.sig.owns at_ || heldVar c.held a) "view: the value lost its holding"
    need (a matches .var _) "view takes a variable"
    let x ← fresh "t" ty
    let (ss, ed) ← gen cx (viewCfg cx c ty x a)
    return (.pure x ty (opRef "view" noRef) #[a] :: ss, ed)
  | .exec (.make ty tag) _ as => do
    let some (_, tys) := cx.sig.making ty (makeName tag) as.length | throw s!"make {tag}: the type has no such value"
    needFits cx as tys s!"make {tag}"
    need (partsHeld cx c as tys) s!"make {tag} takes a holding not held"
    let x ← fresh "t" ty
    let (ss, ed) ← gen cx (makeCfg cx c ty x as)
    return (.pure x ty (opRef (makeName tag) noRef) as.toArray :: ss, ed)
  | .exec (.field t f) _ as => do
    let [a] := as | throw "field takes one value"
    let at_ ← atomTy cx a
    let some (_, part) := cx.sig.fieldAt t (fieldOp f) | throw s!"field {f}: the type has no such field"
    need (at_ == t || cx.sig.kindOf at_ == .ref t) s!"field {f}: the value is of another type"
    let ty := cx.sig.lentTy part
    need (ty != noRef) s!"field {f}: the borrow of its type is not declared"
    let x ← fresh "f" ty
    let (ss, ed) ← gen cx (lentCfg cx c ty x a)
    return (.pure x ty { name := fieldOp f, args := #[t], ref := noRef } #[a] :: ss, ed)
  | .exec .borrow _ as => do
    let [a] := as | throw "borrow takes one value"
    let at_ ← atomTy cx a
    -- A borrow of a borrow is the borrow.
    let ty := if cx.sig.isBorrow at_ then at_ else cx.sig.tyIdOf (.borrow at_)
    need (ty != noRef && cx.sig.isBorrow ty) "borrow: the borrow of the type is not declared"
    let x ← fresh "b" ty
    let (ss, ed) ← gen cx (lentCfg cx c ty x a)
    return (.pure x ty (opRef "borrow" noRef) #[a] :: ss, ed)
  | .exec (.swapIn s) l as => do
    let some sto := cx.sig.storages[s.toNat]? | throw "no storage"
    need (sto.access == .readWrite) s!"{sto.name} is read-only"
    let some new := as.getLast? | throw "swapIn takes the new content last"
    needArgs cx as (sto.locators.toList ++ [sto.content]) (List.range sto.locators.size) s!"swapIn {sto.name}" (slot := true)
    let rt := slotTy cx.sig s
    need (rt != noRef) "Empty+ of the slot content is not declared"
    let own := cx.sig.owns sto.content
    need (!own || heldVar c.held new) "storing into an owning slot needs a held value"
    let x ← fresh "old" rt
    let held := if own then (c.held.filter (·.2 != match new with | .var y => y | _ => 0)) ++ [(c.lvl, x)] else c.held
    emitStmt cx c l (opChecks cx (.swapIn s) as) (.swap x rt (opRef sto.name s sto.targs) as.dropLast.toArray (some new))
      (gen cx (retVar { c.passed with gam := forget c.passed.gam (movedVars c.held [new]) } x held)) fun r _hq =>
      gen cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] }
  | .exec (.swapOut s) l as => do
    let some sto := cx.sig.storages[s.toNat]? | throw "no storage"
    need (sto.access == .readWrite) s!"{sto.name} is read-only"
    needArgs cx as sto.locators.toList (List.range sto.locators.size) s!"swapOut {sto.name}" (slot := true)
    let rt := slotTy cx.sig s
    need (rt != noRef) "Empty+ of the slot content is not declared"
    let x ← fresh "old" rt
    let held := if cx.sig.owns sto.content then c.held ++ [(c.lvl, x)] else c.held
    emitStmt cx c l (opChecks cx (.swapOut s) as) (.swap x rt (opRef sto.name s sto.targs) as.toArray none)
      (gen cx (retVar c.passed x held)) fun r _hq =>
      gen cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] }
  | .exec (.ask r) l as => do
    let some rq := cx.sig.requests[r.toNat]? | throw "no request"
    needArgs cx as rq.params.toList (rq.borrows.toList.map (·.toNat)) s!"ask {rq.name}"
    let some held := takeS c.held as rq.take.toList | throw s!"{rq.name} takes a holding not held"
    need (as.all (backed c held)) s!"{rq.name} takes the holding that another argument rests on"
    need (rq.borrows.all fun j =>
      let a := as.getD j.toNat (.lit .none)
      !heldVar c.held a || heldVar held a) s!"{rq.name} lends a value it also takes"
    need ((rq.replies.toList.filter (·.kind == .normal)).length ≤ 1) s!"{rq.name} has more than one normal reply"
    let c1 : Cfg := { c.passed with ctl := .ret [], held, gam := forget c.passed.gam (movedVars c.held (picks as.toArray rq.take)) }
    let arms ← rq.replies.toList.mapM fun y => do
      let tys := y.payload.toList
      let zs ← tys.mapM (fresh "y")
      let target ← match y.kind with
        | .normal => do
          let ob ← openBlock cx y.tag c1 tys
          let gives := (cx.sig.ownPos y.payload).toList.map fun j => (c.lvl, ob.payload.getD j.toNat 0)
          let cy : Cfg := { c1 with ctl := .ret (ob.payload.map Atom.var), held := c1.held ++ gives }
          match planVar cx cy with
          | some (cv, s) => fill ob { cy with ctl := .plan cv s (.ret (ob.payload.map Atom.var)) } (← gen cx { cy with ctl := .plan cv s (.ret (ob.payload.map Atom.var)) })
          | none => fill ob cy (← gen cx cy)
          pure ob.block
        | k => do
          let kind := if k == .fault then ExitKind.fault else .stop
          need ((exitOf cx kind).isSome) s!"the contract has no {kind.tag} exit"
          let eb := exitBy cx c1 kind [] c1.held
          let ob ← openBlock cx y.tag eb tys
          let ce := exitBy cx eb kind (ob.payload.map Atom.var) eb.held
          fill ob ce (← gen cx ce)
          pure ob.block
      return ({ tag := y.tag, binds := zs.toArray, target := { block := target, args := (zs.map Atom.var).toArray } } : Arm)
    let run : List Stmt × Edge := ([], .ask (opRef rq.name r rq.targs) as.toArray l arms.toArray)
    if _h0 : cx.quiet r = true then return run else
    let bads ← (← raisers cx (opChecks cx (.ask r) as)).mapM fun ⟨(f, r'), _hq⟩ => do
      let bad ← openBlock cx "bad" c []
      fill bad { c with ctl := .exec (.ask r') l [.lit (.loc l)] } (← gen cx { c with ctl := .exec (.ask r') l [.lit (.loc l)] })
      pure (f, bad.block)
    wrapChecks cx c bads [] run
  -- What is left is `direct` and `dispatch`, by the contract that they rely on.
  | .exec o l as =>
    match _hcall : cx.p.callOf o with
    | none => throw (cx.p.noCall o)
    | some ce => do
      let what := s!"{if o matches .via _ then "dispatch" else "direct"} {ce.name}"
      need ce.typeParams.isEmpty s!"{what}: it is called without type arguments"
      need (!ce.final) s!"{what}: a final entry is not entered by a call"
      need (cx.c.ctxs.all (ce.ctxs.contains ·)) s!"{what}: it does not accept every context this entry runs in"
      need (as.length == ce.inputs.size) s!"{what}: {ce.inputs.size} values expected, {as.length} given"
      -- A frame has one context, its own, which is the only one it passes on (§8.2.3 point 5).
      need ((as.zip ce.inputs.toList).all fun (a, t) => cx.sig.kindOf t != .ctx || c.ctxVar.any (a == .var ·))
        s!"{what}: a context other than the run's"
      -- An input typed `&u` is lent a `u` or a borrow; the others take their argument.
      for (a, t) in as.zip ce.inputs.toList do
        let ok ← match cx.sig.kindOf t with
          | .ref u => lends cx a u
          | _ => fits cx a t
        need ok s!"{what}: a value has the wrong type"
      let take := cx.sig.ownPos ce.inputs
      let some held := takeS c.held as take.toList | throw s!"{what} takes a holding not held"
      need (as.all (backed c held)) s!"{what} takes the holding that another argument rests on"
      for (a, t) in as.zip ce.inputs.toList do
        if cx.sig.isBorrow t && heldVar c.held a then
          need (heldVar held a) s!"{what} lends a value it also takes"
      let c1 : Cfg := { c.passed with ctl := .ret [], held, gam := forget c.passed.gam (movedVars c.held (picks as.toArray take)) }
      -- A sync context never stops: a caller that runs only in sync(i) takes no stop arm.
      let exits := ce.exits.toList.filter fun x => x.kind != .stop || cx.c.ctxs.contains .run
      let arms ← exits.mapM fun x => do
        let tys : List TyId := match x.kind with
          | .ok => ce.outputs.toList
          | .fault => [faultTy cx]
          | .stop => [reasonTy cx]
        need (!tys.contains noRef) s!"{what}: the {x.kind.tag} payload type is not declared"
        let zs ← tys.mapM (fresh "y")
        let target ← match x.kind with
          | .ok => do
            let ob ← openBlock cx "ok" c1 tys
            let gives := (cx.sig.ownPos ce.outputs).toList.map fun j => (c.lvl, ob.payload.getD j.toNat 0)
            let cy : Cfg := { c1 with ctl := .ret (ob.payload.map Atom.var), held := c1.held ++ gives }
            match planVar cx cy with
            | some (cv, s) => fill ob { cy with ctl := .plan cv s (.ret (ob.payload.map Atom.var)) } (← gen cx { cy with ctl := .plan cv s (.ret (ob.payload.map Atom.var)) })
            | none => fill ob cy (← gen cx cy)
            pure ob.block
          | k => do
            need ((exitOf cx k).isSome) s!"the contract has no {k.tag} exit"
            let eb := exitBy cx (callArm cx c1 as ce k) k [] c1.held
            let ob ← openBlock cx k.tag eb tys
            let ce' := exitBy cx eb k (ob.payload.map Atom.var) eb.held
            fill ob ce' (← gen cx ce')
            pure ob.block
        return ({ tag := x.kind.tag, binds := zs.toArray, target := { block := target, args := (zs.map Atom.var).toArray } } : Arm)
      let bads ← (← raisers cx (opChecks cx o as)).mapM fun ⟨(fc, r), _hq⟩ => do
        let bad ← openBlock cx "bad" c []
        fill bad { c with ctl := .exec (.ask r) l [.lit (.loc l)] } (← gen cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] })
        pure (fc, bad.block)
      wrapChecks cx c bads [] ([], .call (calleeOf o ce) as.toArray l arms.toArray)
  | .park t l => do
    need (cx.c.final && cx.c.ctxs == [.run]) "await outside a task body"
    need ((exitOf cx .stop).isSome) "the contract has no stop exit"
    need (reasonTy cx != noRef) "the stop exit needs Reason"
    let .var q := t | throw "await on a literal"
    let .ticket rt := cx.sig.kindOf (← varTyG q) | throw "await needs a Ticket[B]"
    need (l.held == if cx.sig.owns rt then some rt else none) "await needs the holding of its reply"
    let c1 : Cfg := { c.passed with ctl := .ret [] }
    let ok ← openBlock cx "woke" c1 [rt]
    let held := if cx.sig.owns rt then c1.held ++ ok.payload.map (c.lvl, ·) else c1.held
    let co : Cfg := { c1 with ctl := .ret (ok.payload.map Atom.var), held }
    -- A wait that resumes is checked for a planned stop, as is one about to
    -- begin (the `await` frame's return).
    match planVar cx co with
    | some (cv, s) => fill ok { co with ctl := .plan cv s (.ret (ok.payload.map Atom.var)) } (← gen cx { co with ctl := .plan cv s (.ret (ok.payload.map Atom.var)) })
    | none => fill ok co (← gen cx co)
    let eb := exitBy cx c.passed .stop [] c.held
    let st ← openBlock cx "stopped" eb [reasonTy cx]
    let ce := exitBy cx eb .stop (st.payload.map Atom.var) eb.held
    fill st ce (← gen cx ce)
    -- A wake too deep for the call key's precondition raises its error at the
    -- await's site instead of resuming (§8.2.3 point 5).
    let deep ← match cx.sig.callPres with
      | [] => pure none
      | [pr] => do
        let ⟨r, _hq⟩ ← raiser cx pr.fault
        let db ← openBlock cx "deep" c []
        fill db { c with ctl := .exec (.ask r) l.loc [.lit (.loc l.loc)] } (← gen cx { c with ctl := .exec (.ask r) l.loc [.lit (.loc l.loc)] })
        pure (some { block := db.block, args := #[] })
      | _ => throw "the call key has more than one precondition"
    let z ← fresh "v" rt
    let w ← fresh "why" (reasonTy cx)
    return ([], .park t z { block := ok.block, args := #[Atom.var z] } w { block := st.block, args := #[Atom.var w] } deep)
  | .plan cv s next => do
    need ((exitOf cx .stop).isSome) "the contract has no stop exit"
    need (reasonTy cx != noRef) "the stop exit needs Reason"
    let halt : GenM Opened := do
      let eb := exitBy cx { c with runCtx := some cv } .stop [] c.held
      let hb ← openBlock cx "halt" eb [reasonTy cx]
      fill hb (exitBy cx eb .stop (hb.payload.map Atom.var) eb.held) (← gen cx (exitBy cx eb .stop (hb.payload.map Atom.var) eb.held))
      pure hb
    match _hn : next with
    | .ret as => do
      let hb ← halt
      planned cx c cv s { c with ctl := .ret as } (← gen cx { c with ctl := .ret as }) hb
    | .done as => do
      let hb ← halt
      let rest ← returnRest cx c as
      planned cx c cv s (exitBy cx c .ok as rest) (← gen cx (exitBy cx c .ok as rest)) hb
    -- A park's own blocks come before the check's.
    | .park t l => do
      let body ← gen cx { c with ctl := .park t l }
      planned cx c cv s { c with ctl := .park t l } body (← halt)
  | .clean [] next =>
    match next with
    | .ret as => gen cx { c with ctl := .ret as }
    | .jump h as => do
      let some j := c.joins.find? (·.label == h) | throw "jump target lost"
      return ([], .jump { block := j.block, args := as.toArray })
    | .exit .ok as hand => return ([], .endOk as.toArray hand.toArray)
    | .exit .fault as hand => return ([], .endFault (as.headD (.lit .none)) hand.toArray)
    | .exit .stop as hand => do
      -- A sync context never stops (§8.2.3 point 5): Core-K admission needs to
      -- know that the run is run(t) here, from the entry or from the path.
      need (cx.c.ctxs == [.run] || c.runCtx.isSome) "a stop where the context may be sync(i)"
      return ([], .endStop (as.headD (.lit .none)) hand.toArray)
  | .clean (x :: todo) next => do
    let xt ← varTyG x
    let some rel := cx.p.releaseOf xt | throw "no release request for a holding"
    let some rq := cx.sig.requests[rel.toNat]? | throw "no release request"
    let some y := rq.replies[0]? | throw "the release request has no reply"
    -- A released value's names retire with its holding.
    let nb : Cfg := { c.passed with ctl := .clean todo next, held := c.held.filter (·.2 != x), gam := forget c.passed.gam [x] }
    let n ← openBlock cx "rel" nb []
    fill n nb (← gen cx nb)
    -- The request takes its class without type arguments, or a base class: a
    -- `view` gives it the held value as that type first.
    let pt := (rq.params[0]?).getD noRef
    let rel1 (a : VarId) (ty : TyId) : GenM (List Stmt × Edge) := do
      let edge (b : Atom) : Edge :=
        .ask (opRef rq.name rel rq.targs) #[b] .none #[{ tag := y.tag, binds := #[], target := { block := n.block, args := #[] } }]
      if ty == pt then return ([], edge (.var a)) else
      let v ← fresh "o" pt
      return ([.pure v pt (opRef "view" noRef) #[.var a]], edge (.var v))
    match cx.sig.kindOf xt with
    | .opt cls => do
      let br ← reserve "rel"
      let o ← fresh "o" cls
      setBlock br [(o, cls)] n.uses (← rel1 o cls) n.facts
      let z ← fresh "o" cls
      return ([], .case (.var x) #[{ tag := "Empty", binds := #[], target := { block := n.block, args := #[] } },
        { tag := "Full", binds := #[z], target := { block := br, args := #[.var z] } }])
    | _ => rel1 x xt
termination_by (c.msr, c.ctl.todo, c.ctl.rank cx.quiet, c.ctl.flag)
decreasing_by
  all_goals
    simp_wf
    try simp only [Cfg.msr, exitBy_sz, exitBy_sk] at *
    try simp only [hc, rank_call _hcall] at *
    simp only [Prod.lex_def, jumpCfg, retVar, loadCfg, viewCfg, makeCfg, lentCfg, armCfg, caseBase, SCtl.sz, SCtl.todo, SCtl.rank, SCtl.flag,
      skSz, SFrame.sz, Expr.sz, Expr.szs, hc, List.length_cons, wfParam] at *
    try simp only [_hq, ↓reduceIte] at *
    try simp only [_h0, Bool.false_eq_true, ↓reduceIte] at *
    try simp only [_hn] at *
    try simp only [SNext.w, SPlanNext.w] at *
    try simp only [hk, skSz, SFrame.sz, Expr.szs] at *
    try simp only [true_and] at *
    omega

/-! ## Entries and programs -/

/-- Each variable that a block's parameter or a statement of `ke` defines has the
type there that the generator gave it. -/
def typedAs (ke : Entry) (tys : Array TyId) : Bool :=
  let ds := defSites ke
  (List.range ds.size).all fun i =>
    let d := ds[i]?.getD .none
    match d with
    | .param .. | .stmt .. => varTyAt ke d == tys[i]?.getD noRef
    | _ => true

/-- Where a parameter or a statement of `ke` defines `x`, it does so at the type `T x`. -/
def TypesOk (ke : Entry) (T : VarId → TyId) : Prop :=
  ∀ x, match siteOf (defSites ke) x with
    | .param b k => varTyAt ke (.param b k) = T x
    | .stmt b i => varTyAt ke (.stmt b i) = T x
    | _ => True

def lowerEntry (p : EProgram) (e : EEntry) : Except String Entry := do
  let some c := p.sigma.contractOf e.name | throw s!"no contract for {e.name}"
  unless e.params.map (·.2) == c.inputs.toList && e.outputs == c.outputs.toList do
    throw s!"{e.name}: entry head differs from its contract"
  let pvars := e.params.map (·.1)
  unless pvars.all (·.toNat < e.vars.size) do
    throw s!"{e.name}: parameter variable out of range"
  unless (dedupVarIds pvars).length == pvars.length do
    throw s!"{e.name}: duplicate parameter variable"
  scopeOk e pvars [] e.body
  let cx : LCx := { p, e, c }
  let go : GenM Unit := do
    let b0 ← reserve "start"
    let xs ← e.params.mapM fun (x, t) => fresh (e.vars[x.toNat]?.getD "p") t
    let gam := bindG (Array.replicate e.vars.size none) (e.params.map (·.1)) (xs.map Atom.var)
    -- The inputs whose type carries a holding come with one, in parameter order (§4.3.1).
    let held := ((List.range e.params.length).filter fun k => cx.sig.owns ((e.params[k]?.map (·.2)).getD noRef)).map
      fun k => (0, xs.getD k 0)
    let ctxVar := ((xs.zip e.params).find? fun (_, _, t) => cx.sig.kindOf t == .ctx).map (·.1)
    let c0 : Cfg := { ctl := .eval e.body, gam, held, joins := [], lvl := 0, sk := [], ctxVar }
    -- The witness reconstructs block 0 from the inputs. Recording it here
    -- would keep the initial bindings alive throughout generation.
    setBlock b0 (← typed xs) [] (← gen cx c0)
  let ((), s) ← go.run {}
  let ke : Entry := { name := e.name, typeParams := #[], inputs := c.inputs, outputs := c.outputs, blocks := s.blocks, vars := s.names }
  unless typedAs ke s.tys do throw s!"{e.name}: a variable has another type where it is defined"
  return ke

/-- The Core-E program and its Core-K lowering, or the first rule it breaks. -/
def lowerChecked (p : EProgram) : Except String Program := do
  unless p.sigma.entries.isEmpty do throw "Σ carries entries"
  match checkSigma p.sigma with
  | .ok () => pure ()
  | .error v => throw v.show
  unless p.entries.size < noRef.toNat do throw "too many entries"
  if let some name := firstDup (p.entries.toList.map (·.name)) then throw s!"duplicate entry {name}"
  let entries ← p.entries.mapM (lowerEntry p)
  return { p.sigma with entries }

/-- Core-E well-formedness: the rules above hold, so the lowering is defined. -/
def checkE (p : EProgram) : Except String Unit := (lowerChecked p).map fun _ => ()

/-- The Core-K program of a well-formed Core-E program. -/
def lowerE (p : EProgram) : Program := (lowerChecked p).toOption.getD default

end CoreE
