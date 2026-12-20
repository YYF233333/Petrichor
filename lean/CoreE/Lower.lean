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

Every block takes all values its code can still use as parameters, so a block
never reads a variable defined in another block. The same traversal checks
the Core-E rules it relies on and fails with a message otherwise; that check
is `checkE`.

Rules beyond the grammar, as this subset reads them:
- variables are not shadowed; a join label is visible in its own `join`;
- `case` takes a variable of type `bool` or `Empty+B` and has one arm per tag;
- a holding comes with a class value or an `Empty+` of a class, and Σ names a
  release request for that class (`release C = r`, one parameter, `take [0]`,
  one reply without payload);
- where control merges (after `case` or `join`), every arriving path has the
  same holdings; a result that carries a holding must be one acquired on that
  path, not a value the continuation can already see;
- a `jump` carries no holding in its arguments, and arrives with exactly the
  holdings its `join` saw when it was entered;
- `await` only in an entry whose contract has `ctx run`.
-/
import CoreE.Semantics

namespace CoreE
open CoreK

/-! ## Static configurations -/

inductive SFrame where
  | values (done : List Atom) (rest : List Expr)
  | let_ (xs : List EVar) (body : Expr)
  | seq (b : Expr)
  | scope
  | op (o : Op) (loc : String) (done : List Atom) (rest : List Expr)
  | await
  | case (arms : List (String × List EVar × Expr))
  | jump (h : Label) (done : List Atom) (rest : List Expr)
  | ret (done : List Atom) (rest : List Expr)
  | fail
  /-- The continuation is block `b`: jump there with `live` and the results. -/
  | out (b : BlockId) (live : List Atom)
  deriving Inhabited

inductive SNext where
  | ret (as : List Atom)
  | jump (h : Label) (as : List Atom)
  | exit (k : ExitKind) (as : List Atom)
  deriving Inhabited

inductive SCtl where
  | eval (e : Expr)
  | ret (as : List Atom)
  | exec (o : Op) (loc : String) (as : List Atom)
  | park (t : Atom)
  /-- Holdings still to release, in this order; they stay in `held` until then. -/
  | clean (todo : List VarId) (next : SNext)
  deriving Inhabited

/-- A `join` definition in scope: its block, the scope level of the `join`,
the atoms the block's leading parameters take, and the holdings the block
expects as (level, position among those parameters). -/
structure JInfo where
  label : Label
  block : BlockId
  lvl : Nat
  live : List Atom
  holds : List (Nat × Nat)
  params : List TyId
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
def Expr.szs : List Expr → Nat
  | [] => 0
  | e :: es => e.sz + Expr.szs es
def Expr.armsSz : List (String × List EVar × Expr) → Nat
  | [] => 0
  | (_, _, b) :: as => b.sz + Expr.armsSz as
def Expr.defsSz : List (Label × List (EVar × TyId) × Expr) → Nat
  | [] => 0
  | (_, _, b) :: ds => b.sz + Expr.defsSz ds
end

def SFrame.sz : SFrame → Nat
  | .values _ rest => Expr.szs rest + 1
  | .let_ _ b => b.sz + 1
  | .seq b => b.sz + 1
  | .scope => 2
  | .op _ _ _ rest => Expr.szs rest + 2
  | .await => 2
  | .case arms => Expr.armsSz arms + 1
  | .jump _ _ rest => Expr.szs rest + 2
  | .ret _ rest => Expr.szs rest + 2
  | .fail => 2
  | .out _ _ => 0

def skSz : List SFrame → Nat
  | [] => 0
  | f :: k => f.sz + skSz k

def SNext.w : SNext → Nat
  | .ret _ => 2
  | _ => 0

def SCtl.sz : SCtl → Nat
  | .eval e => e.sz
  | .ret _ => 1
  | .exec .. => 2
  | .park _ => 2
  | .clean _ n => n.w

def SCtl.todo : SCtl → Nat
  | .clean todo _ => todo.length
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

theorem Expr.sz_le_defs {d : Label × List (EVar × TyId) × Expr} {defs : List (Label × List (EVar × TyId) × Expr)}
    (h : d ∈ defs) : d.2.2.sz ≤ Expr.defsSz defs := by
  induction defs with
  | nil => cases h
  | cons a as ih =>
    obtain ⟨t, xs, b⟩ := a
    simp only [Expr.defsSz]
    cases h with
    | head => simp
    | tail _ h => have := ih h; omega

/-! ## Renaming -/

def renV (m : List (VarId × VarId)) (x : VarId) : VarId :=
  match m.lookup x with
  | some y => y
  | none => x

def renA (m : List (VarId × VarId)) : Atom → Atom
  | .var x => .var (renV m x)
  | .lit l => .lit l

def SFrame.ren (m : List (VarId × VarId)) : SFrame → SFrame
  | .values done rest => .values (done.map (renA m)) rest
  | .op o l done rest => .op o l (done.map (renA m)) rest
  | .jump h done rest => .jump h (done.map (renA m)) rest
  | .ret done rest => .ret (done.map (renA m)) rest
  | .out b live => .out b (live.map (renA m))
  | f => f

def SNext.ren (m : List (VarId × VarId)) : SNext → SNext
  | .ret as => .ret (as.map (renA m))
  | .jump h as => .jump h (as.map (renA m))
  | .exit k as => .exit k (as.map (renA m))

def SCtl.ren (m : List (VarId × VarId)) : SCtl → SCtl
  | .eval e => .eval e
  | .ret as => .ret (as.map (renA m))
  | .exec o l as => .exec o l (as.map (renA m))
  | .park t => .park (renA m t)
  | .clean todo next => .clean (todo.map (renV m)) (next.ren m)

def Cfg.ren (m : List (VarId × VarId)) (c : Cfg) : Cfg :=
  { ctl := c.ctl.ren m
    gam := c.gam.map (·.map (renA m))
    held := c.held.map fun (l, x) => (l, renV m x)
    joins := c.joins.map fun j => { j with live := j.live.map (renA m) }
    lvl := c.lvl
    sk := c.sk.map (SFrame.ren m) }

theorem skSz_ren (m : List (VarId × VarId)) (k : List SFrame) : skSz (k.map (SFrame.ren m)) = skSz k := by
  induction k with
  | nil => rfl
  | cons f k ih => cases f <;> simp [skSz, SFrame.ren, SFrame.sz, ih]

@[simp] theorem SNext.w_ren (m : List (VarId × VarId)) (n : SNext) : (n.ren m).w = n.w := by
  cases n <;> rfl

theorem SCtl.sz_ren (m : List (VarId × VarId)) (c : SCtl) : (c.ren m).sz = c.sz := by
  cases c <;> simp [SCtl.ren, SCtl.sz]

theorem SCtl.todo_ren (m : List (VarId × VarId)) (c : SCtl) : (c.ren m).todo = c.todo := by
  cases c <;> simp [SCtl.ren, SCtl.todo]

theorem Cfg.msr_ren (m : List (VarId × VarId)) (c : Cfg) : (c.ren m).msr = c.msr := by
  simp [Cfg.msr, Cfg.ren, SCtl.sz_ren, skSz_ren]

/-! ## Live variables -/

def atomVars (as : List Atom) : List VarId := as.filterMap fun
  | .var x => some x
  | .lit _ => none

def SFrame.vars : SFrame → List VarId
  | .values done _ | .op _ _ done _ | .jump _ done _ | .ret done _ => atomVars done
  | .out _ live => atomVars live
  | _ => []

def SNext.vars : SNext → List VarId
  | .ret as | .jump _ as | .exit _ as => atomVars as

def SCtl.vars : SCtl → List VarId
  | .eval _ => []
  | .ret as | .exec _ _ as => atomVars as
  | .park t => atomVars [t]
  | .clean todo next => todo ++ next.vars

/-- Variables a configuration can still read, each once, in a fixed order. -/
def Cfg.live (c : Cfg) : List VarId :=
  (atomVars (c.gam.toList.filterMap id) ++ c.held.map (·.2) ++ c.joins.flatMap (fun j => atomVars j.live) ++
    c.sk.flatMap SFrame.vars ++ c.ctl.vars).eraseDups

/-! ## Generator state -/

/-- What the first path into a merge block fixed: result types, and the
holdings as (level, parameter position). -/
structure OutRec where
  tys : List TyId
  holds : List (Nat × Nat)
  deriving BEq, Inhabited

structure GS where
  names : Array String := #[]
  tys : Array TyId := #[]
  blocks : Array Block := #[]
  outs : Array (Option OutRec) := #[]
  deriving Inhabited

abbrev GenM := StateT GS (Except String)

structure LCx where
  p : EProgram
  e : EEntry
  c : Contract

def LCx.sig (cx : LCx) : Program := cx.p.sigma

def fresh (hint : String) (ty : TyId) : GenM VarId := do
  let s ← get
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

def reserve (hint : String) : GenM BlockId := do
  let s ← get
  let b := UInt32.ofNat s.blocks.size
  let blk : Block := { name := s!"{hint}{b}", params := #[], stmts := #[], edge := .jump { block := b, args := #[] } }
  set { s with blocks := s.blocks.push blk, outs := s.outs.push none }
  return b

def setBlock (b : BlockId) (params : List (VarId × TyId)) (held : List (Nat × VarId)) (body : List Stmt × Edge) :
    GenM Unit :=
  modify fun s =>
    let name := (s.blocks[b.toNat]?.map (·.name)).getD ""
    let blk : Block := { name, params := params.toArray, stmts := body.1.toArray, edge := body.2,
                         contract := { holds := (held.map (·.2)).toArray } }
    { s with blocks := s.blocks.set! b.toNat blk }

/-- Fresh copies of `live` for a new block, keeping names and types. -/
def copies (live : List VarId) : GenM (List (VarId × VarId)) :=
  live.mapM fun x => do return (x, ← fresh (baseName (← kVarName x)) (← varTyG x))

def typed (xs : List VarId) : GenM (List (VarId × TyId)) := xs.mapM fun x => do return (x, ← varTyG x)

/-! ## Static typing -/

def litTy (p : Program) (l : Lit) : TyId :=
  match l with
  | .int _ => p.findTy .int
  | .bool _ => p.findTy .bool
  | .loc _ => p.findTy .site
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

def kindOfAtom (cx : LCx) (a : Atom) : GenM Kind := do
  match a with
  | .var x => return cx.sig.kindOf (← varTyG x)
  | .lit (.int _) => return .int
  | .lit (.bool _) => return .bool
  | .lit (.loc _) => return .site
  | .lit _ => return .other

/-- A holding may come with a value of this type. -/
def holdable (cx : LCx) (t : TyId) : Bool :=
  (match cx.sig.kindOf (relClass cx.sig t) with
    | .cls => true
    | _ => false) && (cx.p.releaseOf t).isSome

def heldVar (held : List (Nat × VarId)) : Atom → Bool
  | .var x => held.any (·.2 == x)
  | .lit _ => false

def opRef (name : String) (ref : UInt32) : OpRef := { name, args := #[], ref }

def primRef (q : Prim) : OpRef := opRef q.name (UInt32.ofNat ((Prim.all.findIdx? (· == q)).getD 0))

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

def resolve (c : Cfg) : Atom → GenM Atom
  | .var x =>
    match c.gam[x.toNat]? with
    | some (some a) => return a
    | _ => throw s!"variable {x} is not defined here"
  | .lit l => if l.value.isSome then return .lit l else throw s!"literal {repr l} outside the subset"

/-! ## Lexical scope -/

/-- Binds `xs` in scope `vs`, refusing to shadow. -/
def bindNames (e : EEntry) (vs xs : List EVar) : Except String (List EVar) := do
  for x in xs do
    unless x.toNat < e.vars.size do throw "variable out of range"
    if vs.contains x then throw s!"{e.vars[x.toNat]?.getD "?"} shadows a variable in scope"
  unless xs.eraseDups.length == xs.length do throw "a name is bound twice"
  return vs ++ xs

mutual
/-- Every variable is used inside the scope of its binder and no binder
shadows a name in scope; the same for join labels and `jump`. -/
def scopeOk (e : EEntry) (vs : List EVar) (ls : List Label) : Expr → Except String Unit
  | .atom (.var x) => unless vs.contains x do throw s!"{e.vars[x.toNat]?.getD "?"} is not in scope"
  | .atom (.lit _) => pure ()
  | .values es | .op _ es _ | .ret es => scopeOks e vs ls es
  | .jump h es => do
    unless ls.contains h do throw s!"jump to {e.labels[h.toNat]?.getD "?"}, not in scope"
    scopeOks e vs ls es
  | .let_ xs x b => do scopeOk e vs ls x; scopeOk e (← bindNames e vs xs) ls b
  | .seq a b => do scopeOk e vs ls a; scopeOk e vs ls b
  | .scope _ x | .await x _ | .fail _ x => scopeOk e vs ls x
  | .case x arms => do scopeOk e vs ls x; scopeArms e vs ls arms
  | .join defs x => do
    let hs := defs.map (·.1)
    unless hs.eraseDups.length == hs.length && hs.all (!ls.contains ·) do throw "a join label is defined twice"
    scopeDefs e vs (ls ++ hs) defs
    scopeOk e vs (ls ++ hs) x
def scopeOks (e : EEntry) (vs : List EVar) (ls : List Label) : List Expr → Except String Unit
  | [] => pure ()
  | x :: xs => do scopeOk e vs ls x; scopeOks e vs ls xs
def scopeArms (e : EEntry) (vs : List EVar) (ls : List Label) : List (String × List EVar × Expr) → Except String Unit
  | [] => pure ()
  | (_, xs, b) :: as => do scopeOk e (← bindNames e vs xs) ls b; scopeArms e vs ls as
def scopeDefs (e : EEntry) (vs : List EVar) (ls : List Label) : List (Label × List (EVar × TyId) × Expr) → Except String Unit
  | [] => pure ()
  | (_, ps, b) :: ds => do scopeOk e (← bindNames e vs (ps.map (·.1))) ls b; scopeDefs e vs ls ds
end

/-! ## Exits -/

def exitOf (cx : LCx) (k : ExitKind) : Option ExitSpec := cx.c.exits.find? (·.kind == k)


/-- The configuration that releases everything still held, then exits. -/
def exitCfg (c : Cfg) (todo : List VarId) (next : SNext) : Cfg :=
  { c with ctl := .clean todo next, gam := #[], joins := [], sk := [] }

def allTodo (c : Cfg) : List VarId := (c.held.map (·.2)).reverse

/-- Checks of `return(as)`; the holdings left after the `ok` exit's gives. -/
def returnRest (cx : LCx) (c : Cfg) (as : List Atom) : GenM (List (Nat × VarId)) := do
  let some x := exitOf cx .ok | throw "the contract has no ok exit"
  needFits cx as cx.c.outputs.toList "return"
  let some rest := takeS c.held as x.give.toList | throw "return gives a holding not held"
  return rest

def checkExit (cx : LCx) (k : ExitKind) (a : Atom) : GenM Unit := do
  need (exitOf cx k).isSome s!"the contract has no {k.tag} exit"
  need ((← kindOfAtom cx a) == (if k == .fault then .fault else .reason)) s!"{k.tag} gives the wrong type"

/-- Checks of `jump h(as)`. -/
def checkJump (cx : LCx) (c : Cfg) (h : Label) (as : List Atom) : GenM JInfo := do
  let some j := c.joins.find? (·.label == h) | throw s!"jump to {cx.e.labels[h.toNat]?.getD "?"}, not in scope"
  needFits cx as j.params "jump"
  need (as.all (!heldVar c.held ·)) "a jump argument carries a holding"
  let held := (leaveToS c.held j.lvl []).1
  let stay := (held.filter (·.1 ≤ j.lvl)).map fun (l, x) => (l, Atom.var x)
  need (stay == j.holds.map fun (l, i) => (l, j.live.getD i (.lit .none))) "the jump arrives with other holdings than its join"
  return j

def jumpCfg (c : Cfg) (lvl : Nat) (h : Label) (as : List Atom) : Cfg :=
  { c with ctl := .clean (leaveToS c.held lvl []).2 (.jump h as), held := (leaveToS c.held lvl []).1, sk := [] }

/-- A new block for configuration `c` plus payload values of types `extra`:
its parameters copy the live variables, then take the payload. -/
structure Opened where
  block : BlockId
  args : List Atom
  params : List (VarId × TyId)
  ren : List (VarId × VarId)
  payload : List VarId

def openBlock (hint : String) (c : Cfg) (extra : List TyId) : GenM Opened := do
  let live := c.live
  let b ← reserve hint
  let m ← copies live
  let zs ← extra.mapM (fresh "z")
  let ps ← typed (m.map (·.2) ++ zs)
  return { block := b, args := live.map Atom.var, params := ps, ren := m, payload := zs }

/-- Where each holding lies among `live ++ results`; `none` if one is missing,
or if a result's holding is also visible through `live` or passed twice. -/
def holdPositions (held : List (Nat × VarId)) (live results : List Atom) : Option (List (Nat × Nat)) :=
  held.mapM fun (l, x) =>
    let inLive := live.contains (.var x)
    let inRes := (results.filter (· == .var x)).length
    if (inLive && inRes == 0) || (!inLive && inRes == 1) then ((live ++ results).idxOf? (.var x)).map (l, ·)
    else none

def arityErr {α : Type} : GenM α := throw "an operand gives other than one value"

/-- The holding of `c`'s scrutinee `x` on an arm with payload `zs`. -/
def refineS (held : List (Nat × VarId)) (x : VarId) (zs : List VarId) : List (Nat × VarId) :=
  match zs with
  | [z] => held.map fun (l, y) => (l, if y == x then z else y)
  | _ => held.filter (·.2 != x)

/-- Fills merge block `b`, if some path reached it, with the continuation `base`. -/
def mergeHeld (r : OutRec) (params : List (VarId × TyId)) : List (Nat × VarId) :=
  r.holds.map fun (l, i) => (l, (params.map (·.1)).getD i 0)

def reasonTy (cx : LCx) : TyId := cx.sig.findTy .reason

def faultTy (cx : LCx) : TyId := cx.sig.findTy .fault

def gen (cx : LCx) (c : Cfg) : GenM (List Stmt × Edge) :=
  match hc : c.ctl with
  | .eval e =>
    match e with
    | .atom a => do gen cx { c with ctl := .ret [← resolve c a] }
    | .values [] => gen cx { c with ctl := .ret [] }
    | .values (x :: xs) => gen cx { c with ctl := .eval x, sk := .values [] xs :: c.sk }
    | .let_ xs x b => gen cx { c with ctl := .eval x, sk := .let_ xs b :: c.sk }
    | .seq a b => gen cx { c with ctl := .eval a, sk := .seq b :: c.sk }
    | .scope _ x => gen cx { c with ctl := .eval x, sk := .scope :: c.sk, lvl := c.lvl + 1 }
    | .op o [] l => gen cx { c with ctl := .exec o l [] }
    | .op o (x :: xs) l => gen cx { c with ctl := .eval x, sk := .op o l [] xs :: c.sk }
    | .await x _ => gen cx { c with ctl := .eval x, sk := .await :: c.sk }
    | .case x arms => do
      let base : Cfg := { c with ctl := .ret [] }
      let ob ← openBlock "out" base []
      let body ← gen cx { c with ctl := .eval x, sk := [.case arms, .out ob.block ob.args] }
      match ((← get).outs[ob.block.toNat]?).join with
      | none => pure ()
      | some r =>
        let rs ← r.tys.mapM (fresh "r")
        let params := ob.params ++ (← typed rs)
        let co : Cfg := { base.ren ob.ren with ctl := .ret (rs.map Atom.var), held := mergeHeld r params }
        setBlock ob.block params co.held (← gen cx co)
      return body
    | .join defs x => do
      let base : Cfg := { c with ctl := .ret [] }
      let ob ← openBlock "out" base []
      let live := base.live
      let holds := c.held.map fun (l, v) => (l, (live.idxOf? v).getD 0)
      need (defs.all fun (_, ps, _) => ps.all fun (_, t) => cx.sig.subsetTy t) "a join parameter has a type outside the subset"
      let infos ← defs.mapM fun (h, ps, _) => do
        let b ← reserve s!"{cx.e.labels[h.toNat]?.getD "j"}_"
        return ({ label := h, block := b, lvl := c.lvl, live := live.map Atom.var, holds, params := ps.map (·.2) } : JInfo)
      let joins := c.joins ++ infos
      for ⟨(h, ps, body), hmem⟩ in defs.attach do
        let some j := infos.find? (·.label == h) | throw "join label lost"
        let m ← copies live
        let ys ← ps.mapM fun (y, t) => fresh (cx.e.vars[y.toNat]?.getD "p") t
        let db : Cfg := ({ c with ctl := .ret [], joins, sk := [.out ob.block (live.map Atom.var)] } : Cfg).ren m
        let ch : Cfg := { db with ctl := .eval body, gam := bindG db.gam (ps.map (·.1)) (ys.map Atom.var) }
        have : body.sz ≤ Expr.defsSz defs := Expr.sz_le_defs hmem
        setBlock j.block ((← typed (m.map (·.2))) ++ (← typed ys)) ch.held (← gen cx ch)
      let body ← gen cx { c with ctl := .eval x, joins, sk := [.out ob.block ob.args] }
      match ((← get).outs[ob.block.toNat]?).join with
      | none => pure ()
      | some r =>
        let rs ← r.tys.mapM (fresh "r")
        let params := ob.params ++ (← typed rs)
        let co : Cfg := { base.ren ob.ren with ctl := .ret (rs.map Atom.var), held := mergeHeld r params }
        setBlock ob.block params co.held (← gen cx co)
      return body
    | .jump h [] => do
      let j ← checkJump cx c h []
      gen cx (jumpCfg c j.lvl h [])
    | .jump h (x :: xs) => gen cx { c with ctl := .eval x, sk := .jump h [] xs :: c.sk }
    | .ret [] => do
      let rest ← returnRest cx c []
      gen cx (exitCfg c (rest.map (·.2)).reverse (.exit .ok []))
    | .ret (x :: xs) => gen cx { c with ctl := .eval x, sk := .ret [] xs :: c.sk }
    | .fail _ x => gen cx { c with ctl := .eval x, sk := .fail :: c.sk }
  | .ret as =>
    match hk : c.sk with
    | [] => do
      let rest ← returnRest cx c as
      gen cx (exitCfg c (rest.map (·.2)).reverse (.exit .ok as))
    | .values done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .values (done ++ [a]) xs :: k }
      | [a], [] => gen cx { c with ctl := .ret (done ++ [a]), sk := k }
      | _, _ => arityErr
    | .let_ xs b :: k => do
      need (xs.length == as.length) "let binds another number of values"
      gen cx { c with ctl := .eval b, gam := bindG c.gam xs as, sk := k }
    | .seq b :: k => gen cx { c with ctl := .eval b, sk := k }
    | .scope :: k =>
      let (held, todo) := leaveToS c.held (c.lvl - 1) (atomVars as)
      gen cx { c with ctl := .clean todo (.ret as), held, lvl := c.lvl - 1, sk := k }
    | .op o l done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .op o l (done ++ [a]) xs :: k }
      | [a], [] => gen cx { c with ctl := .exec o l (done ++ [a]), sk := k }
      | _, _ => arityErr
    | .await :: k =>
      match as with
      | [t] => gen cx { c with ctl := .park t, sk := k }
      | _ => arityErr
    | .case arms :: k =>
      match as with
      | [.var x] => do
        let tags ← match cx.sig.kindOf (← varTyG x) with
          | .bool => pure [("false", ([] : List TyId)), ("true", [])]
          | .opt b => pure [("Empty", []), ("Full", [b])]
          | _ => throw "case on a type other than bool or Empty+B"
        need (tags.all fun (t, _) => (arms.filter (·.1 == t)).length == 1) "case needs exactly one arm per tag"
        need (arms.all fun (t, _, _) => tags.any (·.1 == t)) "case has an arm for no tag"
        let base : Cfg := { c with ctl := .ret [], sk := k }
        let armsK ← arms.attach.mapM fun ⟨(tag, xs, body), hmem⟩ => do
          let tys := ((tags.find? (·.1 == tag)).map (·.2)).getD []
          need (xs.length == tys.length) "case arm binds another number of values"
          let ob ← openBlock tag base tys
          let b1 := base.ren ob.ren
          let cb : Cfg := { b1 with ctl := .eval body, held := refineS b1.held (renV ob.ren x) ob.payload
                                    gam := bindG b1.gam xs (ob.payload.map Atom.var) }
          have : body.sz ≤ Expr.armsSz arms := Expr.sz_le_arms hmem
          setBlock ob.block ob.params cb.held (← gen cx cb)
          let zs ← tys.mapM (fresh "c")
          return ({ tag, binds := zs.toArray, target := { block := ob.block, args := (ob.args ++ zs.map Atom.var).toArray } } : Arm)
        return ([], .case (.var x) armsK.toArray)
      | [.lit _] => throw "case on a literal"
      | _ => arityErr
    | .jump h done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .jump h (done ++ [a]) xs :: k }
      | [a], [] => do
        let j ← checkJump cx c h (done ++ [a])
        gen cx (jumpCfg c j.lvl h (done ++ [a]))
      | _, _ => arityErr
    | .ret done rest :: k =>
      match as, rest with
      | [a], x :: xs => gen cx { c with ctl := .eval x, sk := .ret (done ++ [a]) xs :: k }
      | [a], [] => do
        let rest ← returnRest cx c (done ++ [a])
        gen cx (exitCfg c (rest.map (·.2)).reverse (.exit .ok (done ++ [a])))
      | _, _ => arityErr
    | .fail :: _ =>
      match as with
      | [a] => do
        checkExit cx .fault a
        gen cx (exitCfg c (allTodo c) (.exit .fault [a]))
      | _ => arityErr
    | .out b live :: _ => do
      let some holds := holdPositions c.held live as | throw "paths merge with other holdings"
      let r : OutRec := { tys := ← as.mapM (atomTy cx), holds }
      let s ← get
      match (s.outs[b.toNat]?).join with
      | none => set { s with outs := s.outs.set! b.toNat (some r) }
      | some r0 => need (r0 == r) "paths merge with other results or holdings"
      return ([], .jump { block := b, args := (live ++ as).toArray })
  | .exec o l as =>
    let next (x : VarId) (held : List (Nat × VarId)) : Cfg := { c with ctl := .ret [.var x], held }
    match o with
    | .prim q => do
      let sig := q.sig
      need (as.length == sig.args.length) s!"{q.name} takes {sig.args.length}"
      for (a, k) in as.zip sig.args do
        need ((← kindOfAtom cx a) == k) s!"operand of {q.name}"
      let rt := cx.sig.findTy sig.res
      need (rt != noRef) "result type not declared"
      let x ← fresh "t" rt
      let (ss, ed) ← gen cx (next x c.held)
      return (.pure x rt (primRef q) as.toArray :: ss, ed)
    | .full ty => do
      let .opt b := cx.sig.kindOf ty | throw "Full builds an Empty+B"
      let [a] := as | throw "Full takes one value"
      need (← fits cx a b) "Full: wrong payload type"
      let x ← fresh "t" ty
      let (ss, ed) ← gen cx (next x c.held)
      return (.pure x ty (opRef "Full" noRef) #[a] :: ss, ed)
    | .empty ty => do
      let .opt _ := cx.sig.kindOf ty | throw "Empty builds an Empty+B"
      need as.isEmpty "Empty takes nothing"
      let x ← fresh "t" ty
      let (ss, ed) ← gen cx (next x c.held)
      return (.pure x ty (opRef "Empty" noRef) #[] :: ss, ed)
    | .load s => do
      let some sto := cx.sig.storages[s.toNat]? | throw "no storage"
      needFits cx as sto.locators.toList s!"load {sto.name}"
      let rt := slotTy cx.sig s
      need (rt != noRef) "Empty+ of the slot content is not declared"
      let x ← fresh "t" rt
      let (ss, ed) ← gen cx (next x c.held)
      return (.load x rt (opRef sto.name s) as.toArray :: ss, ed)
    | .swapIn s => do
      let some sto := cx.sig.storages[s.toNat]? | throw "no storage"
      need (sto.access == .readWrite) s!"{sto.name} is read-only"
      let some new := as.getLast? | throw "swapIn takes the new content last"
      needFits cx as (sto.locators.toList ++ [sto.content]) s!"swapIn {sto.name}"
      let rt := slotTy cx.sig s
      need (rt != noRef) "Empty+ of the slot content is not declared"
      need (!sto.own || (heldVar c.held new && holdable cx rt)) "storing into an owning slot needs a held value"
      let x ← fresh "old" rt
      let held := if sto.own then (c.held.filter (·.2 != match new with | .var y => y | _ => 0)) ++ [(c.lvl, x)] else c.held
      let (ss, ed) ← gen cx (next x held)
      return (.swap x rt (opRef sto.name s) as.dropLast.toArray (some new) :: ss, ed)
    | .swapOut s => do
      let some sto := cx.sig.storages[s.toNat]? | throw "no storage"
      need (sto.access == .readWrite) s!"{sto.name} is read-only"
      needFits cx as sto.locators.toList s!"swapOut {sto.name}"
      let rt := slotTy cx.sig s
      need (rt != noRef && (!sto.own || holdable cx rt)) "Empty+ of the slot content is not declared or not releasable"
      let x ← fresh "old" rt
      let held := if sto.own then c.held ++ [(c.lvl, x)] else c.held
      let (ss, ed) ← gen cx (next x held)
      return (.swap x rt (opRef sto.name s) as.toArray none :: ss, ed)
    | .ask r => do
      let some rq := cx.sig.requests[r.toNat]? | throw "no request"
      needFits cx as rq.params.toList s!"ask {rq.name}"
      let some held := takeS c.held as rq.take.toList | throw s!"{rq.name} takes a holding not held"
      need ((rq.replies.toList.filter (replyKind cx.sig · == .normal)).length ≤ 1) s!"{rq.name} has more than one normal reply"
      let c1 : Cfg := { c with ctl := .ret [], held }
      let arms ← rq.replies.toList.mapM fun y => do
        let tys := y.payload.toList
        let zs ← tys.mapM (fresh "y")
        let target ← match replyKind cx.sig y with
          | .normal => do
            need (y.give.all fun j => holdable cx (tys.getD j.toNat noRef)) s!"{rq.name} gives a holding outside the subset"
            need (y.give.toList.eraseDups.length == y.give.size) s!"{rq.name} gives one position twice"
            let ob ← openBlock y.tag c1 tys
            let b1 := c1.ren ob.ren
            let gives := y.give.toList.map fun j => (c.lvl, ob.payload.getD j.toNat 0)
            let cy : Cfg := { b1 with ctl := .ret (ob.payload.map Atom.var), held := b1.held ++ gives }
            setBlock ob.block ob.params cy.held (← gen cx cy)
            pure (ob.block, ob.args)
          | k => do
            let kind := if k == .fault then ExitKind.fault else .stop
            need y.give.isEmpty s!"{rq.name}: a {kind.tag} reply gives a holding"
            need ((exitOf cx kind).isSome) s!"the contract has no {kind.tag} exit"
            let eb := exitCfg c1 (allTodo c1) (.exit kind [])
            let ob ← openBlock y.tag eb tys
            let ce := exitCfg (eb.ren ob.ren) (allTodo (eb.ren ob.ren)) (.exit kind (ob.payload.map Atom.var))
            setBlock ob.block ob.params ce.held (← gen cx ce)
            pure (ob.block, ob.args)
        return ({ tag := y.tag, binds := zs.toArray, target := { block := target.1, args := (target.2 ++ zs.map Atom.var).toArray } } : Arm)
      return ([], .ask (opRef rq.name r) as.toArray l arms.toArray)
  | .park t => do
    need (cx.c.ctx == some .run) "await outside a task body"
    need ((exitOf cx .stop).isSome) "the contract has no stop exit"
    let .var q := t | throw "await on a literal"
    let .ticket rt := cx.sig.kindOf (← varTyG q) | throw "await needs a Ticket[B]"
    let c1 : Cfg := { c with ctl := .ret [] }
    let ok ← openBlock "woke" c1 [rt]
    let co : Cfg := { c1.ren ok.ren with ctl := .ret (ok.payload.map Atom.var) }
    setBlock ok.block ok.params co.held (← gen cx co)
    let eb := exitCfg c (allTodo c) (.exit .stop [])
    let st ← openBlock "stopped" eb [reasonTy cx]
    let ce := exitCfg (eb.ren st.ren) (allTodo (eb.ren st.ren)) (.exit .stop (st.payload.map Atom.var))
    setBlock st.block st.params ce.held (← gen cx ce)
    let z ← fresh "v" rt
    let w ← fresh "why" (reasonTy cx)
    return ([], .park t z { block := ok.block, args := (ok.args ++ [Atom.var z]).toArray }
      w { block := st.block, args := (st.args ++ [Atom.var w]).toArray })
  | .clean [] next =>
    match next with
    | .ret as => gen cx { c with ctl := .ret as }
    | .jump h as => do
      let some j := c.joins.find? (·.label == h) | throw "jump target lost"
      return ([], .jump { block := j.block, args := (j.live ++ as).toArray })
    | .exit .ok as => return ([], .endOk as.toArray)
    | .exit .fault as => return ([], .endFault (as.headD (.lit .none)))
    | .exit .stop as => return ([], .endStop (as.headD (.lit .none)))
  | .clean (x :: todo) next => do
    let xt ← varTyG x
    let some rel := cx.p.releaseOf xt | throw "no release request for a holding"
    let some rq := cx.sig.requests[rel.toNat]? | throw "no release request"
    let some y := rq.replies[0]? | throw "the release request has no reply"
    let nb : Cfg := { c with ctl := .clean todo next, held := c.held.filter (·.2 != x) }
    let n ← openBlock "rel" nb []
    setBlock n.block n.params (nb.ren n.ren).held (← gen cx (nb.ren n.ren))
    let ret (a : Atom) (b : BlockId) (args : List Atom) : Edge :=
      .ask (opRef rq.name rel) #[a] "ℓ" #[{ tag := y.tag, binds := #[], target := { block := b, args := args.toArray } }]
    match cx.sig.kindOf xt with
    | .opt cls => do
      let br ← reserve "rel"
      let m ← copies nb.live
      let o ← fresh "o" cls
      let heldR := c.held.map fun (l, v) => (l, if v == x then o else renV m v)
      setBlock br ((← typed (m.map (·.2))) ++ [(o, cls)]) heldR ([], ret (.var o) n.block (m.map (Atom.var ·.2)))
      let z ← fresh "o" cls
      return ([], .case (.var x) #[{ tag := "Empty", binds := #[], target := { block := n.block, args := n.args.toArray } },
        { tag := "Full", binds := #[z], target := { block := br, args := (n.args ++ [Atom.var z]).toArray } }])
    | _ => return ([], ret (.var x) n.block n.args)
termination_by (c.msr, c.ctl.todo)
decreasing_by
  all_goals
    simp_wf
    simp only [Prod.lex_def, Cfg.msr, Cfg.ren, exitCfg, jumpCfg, SCtl.sz, SCtl.todo, SCtl.ren, SNext.w_ren,
      skSz_ren, skSz, SFrame.sz, Expr.sz, Expr.szs, hc, List.length_map, List.length_cons, wfParam] at *
    try simp only [SNext.w] at *
    try simp only [hk, skSz, SFrame.sz, Expr.szs] at *
    try simp only [true_and] at *
    omega
set_option warningAsError false in

/-! ## Entries and programs -/

/-- Σ rows the subset reads, beyond what the Core-K checker checks of Σ. -/
def checkReleases (p : EProgram) : Except String Unit := do
  for (cls, r) in p.releases do
    unless p.sigma.kindOf cls == .cls do throw "release names a type that is not a class"
    let some rq := p.sigma.requests[r.toNat]? | throw "release names no request"
    unless rq.params == #[cls] && rq.take == #[0] && rq.replies.size == 1 &&
        rq.replies.all (fun y => y.payload.isEmpty && y.give.isEmpty) do
      throw s!"{rq.name} is not a release request: one parameter of the class, take [0], one reply without payload"

def lowerEntry (p : EProgram) (e : EEntry) : Except String Entry := do
  let some c := p.sigma.contractOf e.name | throw s!"no contract for {e.name}"
  unless e.params.map (·.2) == c.inputs.toList && e.outputs == c.outputs.toList do
    throw s!"{e.name}: entry head differs from its contract"
  unless (c.take.toList.eraseDups.length == c.take.size) do throw s!"{e.name}: take lists a position twice"
  scopeOk e (e.params.map (·.1)) [] e.body
  let cx : LCx := { p, e, c }
  let go : GenM Unit := do
    let b0 ← reserve "start"
    let xs ← e.params.mapM fun (x, t) => fresh (e.vars[x.toNat]?.getD "p") t
    for k in c.take do
      need (holdable cx ((e.params[k.toNat]?.map (·.2)).getD noRef)) s!"{e.name} takes a holding outside the subset"
    let gam := bindG (Array.replicate e.vars.size none) (e.params.map (·.1)) (xs.map Atom.var)
    let held := c.take.toList.map fun k => (0, xs.getD k.toNat 0)
    let c0 : Cfg := { ctl := .eval e.body, gam, held, joins := [], lvl := 0, sk := [] }
    setBlock b0 (← typed xs) held (← gen cx c0)
  let ((), s) ← go.run {}
  return { name := e.name, typeParams := #[], inputs := c.inputs, outputs := c.outputs, blocks := s.blocks, vars := s.names }

/-- The Core-E program and its Core-K lowering, or the first rule it breaks. -/
def lowerChecked (p : EProgram) : Except String Program := do
  unless p.sigma.entries.isEmpty do throw "Σ carries entries"
  match checkSigma p.sigma with
  | .ok () => pure ()
  | .error v => throw v.show
  checkReleases p
  let entries ← p.entries.mapM (lowerEntry p)
  return { p.sigma with entries }

/-- Core-E well-formedness: the rules above hold, so the lowering is defined. -/
def checkE (p : EProgram) : Except String Unit := (lowerChecked p).map fun _ => ()

/-- The Core-K program of a well-formed Core-E program. -/
def lowerE (p : EProgram) : Program := (lowerChecked p).toOption.getD default

end CoreE
