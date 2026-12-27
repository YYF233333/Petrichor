module

public import CoreE.Syntax
public import CoreK.Check
public import Std.Data.HashMap

public section

/-
Check bindings, types and ownership on the programs of `tests/core-e`.

`entry` walks an entry once and tracks the following.

- **names**: each is bound once in its scope, and has a type and at most one holding;
- **types**: an operand has the type that its place wants, compared as rows of Σ name
  it. Nothing is converted on the way;
- **holdings**, in the order in which they were made, each at the level of its `scope`.
  A name is dead once its holding has moved;
- **borrows**: one from a slot ends at the next step that may yield or write a slot, one
  from a held value with its holding.

Ways that meet have to arrive with the same: values of the same types, the holdings from
before unchanged, and the new ones at the same places.

`FitTest` compares the result with `checkE` on the forms that have a lowering
and lists the cases where they differ.
-/

namespace CoreE.Fit
open CoreK CoreE

/-! ## Types -/

/-- A type of Σ. `Empty+A` and `&A` arise where the table need not have them. -/
inductive T where
  | id (t : TyId)
  | empty (t : T)
  | ref (t : T)
  deriving DecidableEq, Repr, Inhabited

def T.isRef : T → Bool
  | .ref _ => true
  | _ => false

/-- The row of a value of the table's types, also of a lent one. -/
def T.row? : T → Option TyId
  | .id t | .ref (.id t) => some t
  | _ => none

variable (p : Program)

def norm : Nat → TyId → T
  | 0, t => .id t
  | k + 1, t =>
    match p.types[t.toNat]? with
    | some (.sum arms .storage) => .empty (norm k ((TyNode.sum arms .storage).stored?.getD noRef))
    | some (.borrow a) => .ref (norm k a)
    | _ => .id t

def ty (t : TyId) : T := norm p 4 t

def named (n : String) (args : Array TyId := #[]) : T := .id (p.tyIdOf (.named n args))

def isContext : T → Bool
  | .id t => p.kindOf t == .ctx
  | _ => false

def declOf (n : String) : Option TypeDecl := p.typeDecls.find? (·.name == n)

/-- `t` with the arguments put in for the parameters of a declaration. The table has every
type that a value has. -/
def inst (σ : List (String × TyId)) : Nat → TyId → TyId
  | 0, t => t
  | k + 1, t =>
    match p.types[t.toNat]? with
    | some (.named n as) =>
      match if as.isEmpty then σ.lookup n else none with
      | some a => a
      | none => if as.isEmpty then t else p.tyIdOf (.named n (as.map (inst σ k)))
    | some (.tuple as) => p.tyIdOf (.tuple (as.map (inst σ k)))
    | _ => t

/-- The parts of a value of the type under each tag: those of a `case` on it, and of
`make`. -/
def tags (t : TyId) : Option (List (String × List (String × TyId))) :=
  match p.types[t.toNat]? with
  | some (.named "bool" _) => some [("false", []), ("true", [])]
  | some (.named n as) =>
    match declOf p n with
    | some (.data _ ps body) =>
      let put (xs : Array (String × TyId)) := xs.toList.map fun (x, a) => (x, inst p (ps.toList.zip as.toList) 6 a)
      match p.types[body.toNat]? with
      | some (.sum arms .value) => some (arms.toList.map fun (tag, xs) => (tag, put xs))
      | some (.record xs) => some [("fields", put xs)]
      | some (.tuple xs) => some [("fields", put (xs.map (("", ·))))]
      | _ => none
    -- Cases with one number are one value, which goes by the name of the first (§8.2.1).
    | some (.enum _ false cases) =>
      some ((cases.toList.filter fun (tag, n) => (cases.find? (·.2 == n)).any (·.1 == tag)).map fun (tag, _) => (tag, []))
    | _ => none
  | some (.sum arms .value) => some (arms.toList.map fun (tag, xs) => (tag, xs.toList))
  | some (.record xs) => some [("fields", xs.toList)]
  | some (.tuple xs) => some [("fields", (xs.toList.zipIdx).map fun (a, i) => (s!"_{i}", a))]
  | _ => none

/-- A value of the type carries a holding (§8.2.1), said of the table alone. -/
def owns (tparams : List String) : Nat → TyId → Bool
  | 0, _ => false
  | k + 1, t =>
    match p.types[t.toNat]? with
    | some (.named n _) =>
      if ["String", "StringName", "NodePath", "Array", "Dictionary", "Callable", "Signal", "Variant", "Seg", "V",
          "Object", "Task"].contains n || (n.startsWith "Packed" && n.endsWith "Array") || tparams.contains n then true
      else match declOf p n with
        | some (.cls ..) => (p.chain n).any fun c => c == "RefCounted" || c == "Task"
        | some (.iface ..) => true
        | some (.data ..) => ((tags p t).getD []).any fun (_, xs) => xs.any fun (_, a) => owns tparams k a
        | _ => false
    | some (.func ..) => true
    | some (.exist _ a) => owns tparams k a
    | some (.tuple as) => as.any (owns tparams k)
    | some (.record xs) => xs.any fun (_, a) => owns tparams k a
    | some (.sum arms _) => arms.any fun (_, xs) => xs.any fun (_, a) => owns tparams k a
    | _ => false

def T.owns (own : TyId → Bool) : T → Bool
  | .id t => own t
  | .empty t => t.owns own
  | .ref _ => false

/-! ## What stands at a point -/

/-- A holding, by a number of its own. -/
abbrev Hold := Nat

/-- What a borrow rests on. -/
inductive Lender where
  /-- A slot, read when that many steps had yielded or written one. -/
  | slot (epoch : Nat)
  | held (h : Hold)
  /-- The image of the program, or the caller. -/
  | always
  deriving DecidableEq, Repr, Inhabited

structure V where
  ty     : T
  hold   : Option Hold := none
  lender : Lender := .always
  /-- It is the context of this run (§8.2.3 point 5), the first one that the entry got. -/
  run    : Bool := false
  /-- A literal other than zero: a division by it needs no check. -/
  whole  : Bool := false
  deriving Repr, Inhabited

def val (ty : T) (hold : Option Hold := none) (lender : Lender := .always) : V := { ty, hold, lender }

structure JoinAt where
  params : List (T × CoreE.Hold × Option Hold)
  /-- The holdings that the `join` was entered with. -/
  entry  : List (Nat × Hold)
  lvl    : Nat

structure Here where
  names : Std.HashMap EVar V := {}
  /-- With their levels, the oldest first. -/
  holds : List (Nat × Hold) := []
  epoch : Nat := 0
  lvl   : Nat := 0
  joins : List (Label × JoinAt) := []
  inRun : Bool := false

/-- Where control goes on, with what values, holdings and epoch. `none`: it does not. -/
abbrev Out := Option (List V × List (Nat × Hold) × Nat)

/-- The class or interface `C` of an `Unowned[C]`. -/
def unowned? (p : Program) (t : TyId) : Option TyId :=
  match p.types[t.toNat]? with
  | some (.named "Unowned" #[c]) => some c
  | _ => none

structure Cx where
  p        : Program
  own      : TyId → Bool
  contract : Contract
  /-- By an entry's place in the program, its contract. -/
  entries  : Array String

abbrev M := StateT Nat (Except String)

def fresh : M Nat := fun n => .ok (n, n + 1)
def need (b : Bool) (why : String) : M Unit := if b then pure () else throw why

/-- The value can still be used. -/
def alive (holds : List (Nat × Hold)) (epoch : Nat) (v : V) : Bool :=
  (match v.hold with | some h => holds.any (·.2 == h) | none => true) &&
  match v.lender with
  | .slot e => e == epoch
  | .held h => holds.any (·.2 == h)
  | .always => true

namespace Cx
variable (cx : Cx)

def t (i : TyId) : T := ty cx.p i
def owns (t : T) : Bool := t.owns cx.own

def lit : Lit → V
  | .int n => { val (named cx.p "int") with whole := n != 0 }
  | .float _ => val (named cx.p "float")
  | .bool _ => val (named cx.p "bool")
  -- It has no type of its own: `None` is made (`make`).
  | .none => val (named cx.p "")
  | .str _ => val (.ref (named cx.p "String"))
  | .name _ => val (.ref (named cx.p "StringName"))
  | .path _ => val (.ref (named cx.p "NodePath"))
  | .loc _ => val (named cx.p "Site")

/-- A new value of the type, with a holding of its own if the type carries one. -/
def make (h : Here) (t : T) : M (V × List (Nat × Hold)) := do
  if cx.owns t then
    let n ← fresh
    return (val t (some n), h.holds ++ [(h.lvl, n)])
  else return (val t, h.holds)

/-- The value rests on nothing that ends, or its type shows what it rests on. An `Unowned`
rests on a holding that its type does not name, so nobody may keep it: only the operation
that gets it knows that the holding is there until it is done. -/
def lasts (v : V) : Bool :=
  v.lender == .always || match v.ty with | .id t => (unowned? cx.p t).isNone | _ => true

/-! ## Operations -/

/-- How a place gets its operand. -/
inductive Way where
  /-- The place wants a `t`, and gets its holding if there is one. -/
  | take (t : T)
  /-- The operand is only lent: a `t`, or a borrow of one. -/
  | lend (t : T)
  /-- The place of a slot: a `t`, a borrow of one, or an `Unowned[t]` (§8.2.2). -/
  | locate (t : T)
  /-- Whatever it is, lent. -/
  | any
  deriving Repr, Inhabited

structure Sig where
  args   : List Way
  result : List T
  /-- Others may run before it answers, or a slot is written: borrows from slots end. -/
  ends   : Bool := false
  /-- Others may run while it still reads what it was lent. -/
  yields : Bool := false
  /-- The program errors that it can raise by a check, each by its own request. -/
  checks : List String := []
  faults : Bool := false
  stops  : Bool := false
  /-- For a call: the contexts that the entry accepts. A stop then comes from the
  context that it was given. -/
  enters : Option (List ExecCtx) := none
  /-- It answers with an error only. -/
  raises : Bool := false

/-- An input or a parameter: one of type `&A` is lent. -/
def way (i : TyId) : Way :=
  match cx.t i with
  | .ref t => .lend t
  | t => .take t

def ofContract (c : Contract) : Option Sig := do
  if c.final then none
  return { args := c.inputs.toList.map cx.way, result := c.outputs.toList.map cx.t, ends := true, yields := true
           checks := (cx.p.callPresOf c).map (·.fault), faults := c.exits.any (·.kind == .fault)
           stops := c.exits.any (·.kind == .stop), enters := some c.ctxs }

/-- What an operation wants and gives, for the ones whose result does not depend on more
than types. -/
def sig (o : Op) (n : Nat) : Option Sig :=
  match o with
  | .prim q => some { args := q.sig.args.map fun k => .take (.id (cx.p.findTy k)), result := [.id (cx.p.findTy q.sig.res)]
                      checks := q.pre.toList.map (·.fault) }
  | .row q => do
    let r ← cx.p.prims[q.toNat]?
    return { args := r.params.toList.map fun t => .lend (cx.t t), result := [cx.t r.result], checks := r.pres.map (·.fault) }
  | .full t => match cx.t t with
    | .empty a => some { args := [.take a], result := [.empty a] }
    | _ => none
  | .empty t => match cx.t t with
    | .empty a => some { args := [], result := [.empty a] }
    | _ => none
  | .load s => do
    let r ← cx.p.storages[s.toNat]?
    let c := cx.t r.content
    return { args := r.locators.toList.map fun t => .locate (cx.t t), result := [if cx.owns c then .ref c else c]
             checks := r.pres.map (·.fault) ++ r.empty.toList }
  | .swapIn s => do
    let r ← cx.p.storages[s.toNat]?
    if r.access != .readWrite then none
    return { args := (r.locators.toList.map fun t => .locate (cx.t t)) ++ [.take (cx.t r.content)]
             result := [.empty (cx.t r.content)], ends := true, checks := (r.pres ++ r.wpres).map (·.fault) }
  | .swapOut s => do
    let r ← cx.p.storages[s.toNat]?
    if r.access != .readWrite then none
    return { args := r.locators.toList.map fun t => .locate (cx.t t), result := [.empty (cx.t r.content)]
             ends := true, checks := (r.pres ++ r.wpres).map (·.fault) }
  | .ask r => do
    let r ← cx.p.requests[r.toNat]?
    let normal ← match r.replies.toList.filter (·.kind == .normal) with
      | [] => some [] | [y] => some y.payload.toList | _ => none
    return { args := r.params.toList.zipIdx.map fun (t, i) =>
               if r.borrows.contains (.ofNat i) then .lend (cx.t t) else cx.way t
             -- Others can run before any request answers (§8.2.2).
             result := normal.map cx.t, ends := true, yields := r.yields
             checks := r.pres.map (·.fault), faults := r.replies.any (·.kind == .fault)
             stops := r.replies.any (·.kind == .stop), raises := !r.replies.any (·.kind == .normal) }
  | .direct f => do cx.ofContract (← cx.p.contractOf (← cx.entries[f.toNat]?))
  | .via c => do cx.ofContract (← cx.p.contracts[c.toNat]?)
  | .inst i => do
    let i ← cx.p.insts[i.toNat]?
    let s ← cx.ofContract (← cx.p.contractOf i.name)
    return { s with args := i.inputs.toList.map cx.way, result := i.outputs.toList.map cx.t }
  | .rep t => some { args := List.replicate n .any, result := [.id (cx.p.tyIdOf (.named "Type" #[t]))] }
  | .make .. | .field .. | .borrow | .view _ | .value => none

/-- Whether the operand has the type of its place. -/
def fitsPlace (p : Program) : Way → V → Bool
  | .any, _ => true
  | .take t, v => v.ty == t
  | .lend t, v => v.ty == t || v.ty == .ref t
  | .locate t, v => v.ty == t || v.ty == .ref t ||
    match v.ty, t with
    | .id u, .id t => unowned? p u == some t
    | _, _ => false

/-- What the operation takes. -/
def Way.taken : Way → V → Option Hold
  | .take _, v => v.hold
  | _, _ => none

/-- The holdings that are left when the operands have gone to their places. All that the
operation takes goes first, wherever it stands: what it does not take has to be there
still, and what a borrow or an `Unowned[C]` rests on. -/
def operands (p : Program) (h : Here) (what : String) (vs : List (Way × V)) : M (List (Nat × Hold)) := do
  need (vs.all fun (w, v) => fitsPlace p w v) s!"{what}: an operand has another type"
  let taken := vs.filterMap fun (w, v) => w.taken v
  need (taken.eraseDups.length == taken.length && taken.all fun x => h.holds.any (·.2 == x)) s!"{what}: takes a value twice"
  let holds := h.holds.filter fun (_, x) => !taken.contains x
  need (vs.all fun (w, v) => (w.taken v).isSome || alive holds h.epoch v) s!"{what}: lends a value that it also takes"
  return holds

/-- The request that raises the error `k`, which needs no check itself. -/
def raiser (k : String) : Bool := cx.p.requests.any fun r => r.fails == some k && r.pres.isEmpty

/-- The entry has the exits that the operation may need, and the program the requests. -/
def exits (s : Sig) (what : String) (inRun : Bool := false) : M Unit := do
  let mayRun := cx.contract.ctxs.contains .run
  need (s.checks.all cx.raiser) s!"{what}: no request raises an error that it checks for"
  need ((s.checks.isEmpty && !s.faults) || cx.contract.exits.any (·.kind == .fault)) s!"{what}: the entry has no exit for an error"
  match s.enters with
  | none => need (!s.stops || ((cx.contract.ctxs == [.run] || inRun) && cx.contract.exits.any (·.kind == .stop))) s!"{what}: a stop where none can be"
  | some ctxs =>
    need (cx.contract.ctxs.all ctxs.contains) s!"{what}: a call in a context that the entry does not accept"
    let gets := s.args.any fun w => match w with | .take t | .lend t => isContext cx.p t | _ => false
    need (!s.stops || !mayRun || (cx.contract.exits.any (·.kind == .stop) && (gets || cx.contract.ctxs == [.run])))
      s!"{what}: a stop where none can be"

/-- What a borrow taken out of `v` rests on. -/
def lenderOf (v : V) : Lender := match v.hold with | some h => .held h | none => v.lender

def isContainer (p : Program) (t : TyId) : Bool :=
  match p.types[t.toNat]? with | some (.named n _) => n == "Array" || n == "Dictionary" | _ => false

/-- `Array` and `Array[Variant]`, or `Dictionary` and `Dictionary[Variant, Variant]`, in either
order: one container, with and without the types of its items. -/
def oneContainer (p : Program) (t u : TyId) : Bool :=
  let bare (t : TyId) : Option (String × Bool) := match p.types[t.toNat]? with
    | some (.named n args) =>
      if (n == "Array" || n == "Dictionary") && args.all fun a => (p.types[a.toNat]? matches some (.named "Variant" #[])) then
        some (n, args.isEmpty) else none
    | _ => none
  match bare t, bare u with
  | some (n, a), some (m, b) => n == m && a != b
  | _, _ => false

/-- Puts holdings for `vs` where `x` was, or at the end. -/
def inPlace (h : Here) (holds : List (Nat × Hold)) (x : Option Hold) (new : List Hold) : List (Nat × Hold) :=
  match x with
  | some x => holds.flatMap fun (l, y) => if y == x then new.map (l, ·) else [(l, y)]
  | none => holds ++ new.map (h.lvl, ·)

def exec (h : Here) (o : Op) (vs : List V) : M Out := do
  let what := s!"{repr o}"
  need (vs.all (alive h.holds h.epoch)) s!"{what}: an operand is used after its holding moved or its borrow ended"
  let one : M V := match vs with | [v] => pure v | _ => throw s!"{what}: takes one operand"
  match o with
  | .borrow =>
    let v ← one
    return some ([val (if v.ty.isRef then v.ty else .ref v.ty) none (lenderOf v)], h.holds, h.epoch)
  | .field t x =>
    let v ← one
    need (v.ty.row? == some t) s!"{what}: of another product than the operand"
    let some [(_, xs)] := tags cx.p t | throw s!"{what}: of no product"
    let some (_, a) := xs.find? (·.1 == x) | throw s!"{what}: no such field"
    let a := cx.t a
    return some ([if cx.owns a then (val (.ref a) none (lenderOf v)) else (val a)], h.holds, h.epoch)
  | .view t =>
    let v ← one
    -- Of two classes the table tells. For the rest it is `Sub` that has to hold.
    let cls (t : TyId) := (cx.p.className t).isSome
    let above (u t : TyId) : M Unit := need (!(cls u && cls t) || cx.p.sub u t) s!"{what}: the type is not above"
    let from_ := v.ty.row?.bind (unowned? cx.p)
    if let some b := unowned? cx.p t then
      -- The receiver of a method (§8.2.1). It has no holding, and rests on that of `v`, or on
      -- what `v` rests on itself: a `&C`, or an `Unowned[C]` of a class below.
      let some c := from_ <|> v.ty.row? | throw s!"{what}: no reference"
      above c b
      return some ([val (cx.t t) none (lenderOf v)], h.holds, h.epoch)
    if (cx.t t).isRef then
      -- Lent as the type itself, as a class above, or a bare container as one of Variants
      -- (`Front.Check.Entry`).
      need ((cx.t t).row?.any fun b => v.ty.row?.any fun u =>
          u == b || oneContainer cx.p b u || (!isContainer cx.p b && (!(cls u && cls b) || cx.p.sub u b)))
        s!"{what}: neither one container nor a class below"
      return some ([val (cx.t t) none (lenderOf v)], h.holds, h.epoch)
    need from_.isNone s!"{what}: an unowned reference as something that is kept"
    if let some u := v.ty.row? then above u t
    match v.ty with
    | .ref _ => return some ([{ v with ty := .ref (cx.t t) }], h.holds, h.epoch)
    | _ =>
      if cx.owns (cx.t t) then
        let n ← fresh
        return some ([val (cx.t t) (some n)], inPlace h h.holds v.hold [n], h.epoch)
      else
        need (!cx.owns v.ty) s!"{what}: a value with a holding as a type that carries none"
        return some ([val (cx.t t)], h.holds, h.epoch)
  | .make t tag =>
    -- A `Seg[W]` has as many parts as it is given.
    let seg := match cx.p.types[t.toNat]? with
      | some (.named "Seg" #[w]) => some (vs.map fun _ => ("", w))
      | _ => none
    let some xs := seg <|> (((tags cx.p t).getD []).lookup (if tag == "" then "fields" else tag))
      | throw s!"{what}: no such tag"
    need (xs.length == vs.length) s!"{what}: another number of parts"
    need (vs.all cx.lasts) s!"{what}: keeps an unowned reference"
    let holds ← operands cx.p h what ((xs.map fun (_, a) => Way.take (cx.t a)).zip vs)
    if cx.owns (cx.t t) then
      let n ← fresh
      -- The place of the last part with a holding.
      let last := (vs.filterMap (·.hold)).getLast?
      let moved := vs.filterMap (·.hold)
      let holds := match last with
        | none => holds ++ [(h.lvl, n)]
        | some x => h.holds.filterMap fun (l, y) => if y == x then some (l, n) else if moved.contains y then none else some (l, y)
      return some ([val (cx.t t) (some n)], holds, h.epoch)
    else return some ([val (cx.t t)], holds, h.epoch)
  | .value =>
    let c :: f :: args := vs | throw s!"{what}: a call without a function"
    need (c.run) s!"{what}: the context of the run comes first"
    let some t := f.ty.row? | throw s!"{what}: of no function"
    let some (.func ps opt rest res) := cx.p.types[t.toNat]? | throw s!"{what}: of no function"
    -- A call that may leave some out passes one value of `Args[G]` (§8.2.1 point 3): `Aj`
    -- has the first `j` arguments, and the last one the `Seg` of a variadic tail too.
    let n := ps.size
    let arms := (List.range (opt.toNat + 1)).map fun i =>
      let j := n - opt.toNat + i
      let tail := if j == n then rest.toList.map fun w => ("", cx.p.tyIdOf (.named "Seg" #[w])) else []
      (s!"A{j}", ((ps.toList.take j).map (("", ·)) ++ tail).toArray)
    let ways := if opt == 0 && rest.isNone then ps.toList.map fun t => Way.take (cx.t t)
      else [.take (.id (cx.p.tyIdOf (.sum arms.toArray .value)))]
    need (ways.length == args.length) s!"{what}: another number of arguments"
    need (vs.all fun v => !(v.lender matches .slot _)) s!"{what}: runs others while a slot only lends it an operand"
    let holds ← operands cx.p h what (ways.zip args)
    cx.exits { args := [.take c.ty], result := [], faults := true, stops := true, enters := some [.sync, .run] } what
    if cx.p.types[res.toNat]? == some (.tuple #[]) then return some ([], holds, ← fresh)
    let (v, holds) ← cx.make { h with holds } (cx.t res)
    return some ([v], holds, ← fresh)
  | .full _ | .swapIn _ | .swapOut _ | .empty _ | .load _ | .ask _ | .direct _ | .via _ | .inst _ | .prim _ | .row _ | .rep _ =>
    let some s := cx.sig o vs.length | throw s!"{what}: Σ has no such row, or not for this use"
    need (s.args.length == vs.length) s!"{what}: another number of operands"
    let holds ← operands cx.p h what (s.args.zip vs)
    let sure : Bool := match o with
      | .prim q => q.pre.any fun pr => pr.check == .divisorOk && pr.args.all fun i => (vs[i]?).any (·.whole)
      | _ => false
    cx.exits (if sure then { s with checks := [] } else s) what h.inRun
    need (!s.yields || vs.all fun v => !(v.lender matches .slot _)) s!"{what}: runs others while a slot only lends it an operand"
    need ((s.args.zip vs).all fun (_, v) => s.enters.isNone || !isContext cx.p v.ty || v.run)
      s!"{what}: a call with another context than the run's"
    match o with
    | .full _ | .swapIn _ => need (vs.all cx.lasts) s!"{what}: keeps an unowned reference"
    | _ => pure ()
    if s.raises then return none
    -- Before it runs, the epoch that its results belong to.
    let epoch ← if s.ends then fresh else pure h.epoch
    if let (.full _, some x) := (o, vs.head?.bind (·.hold)) then
      let n ← fresh
      return some (s.result.map (val · (some n)), inPlace h h.holds (some x) [n], epoch)
    let mut out := []
    let mut now := holds
    for t in s.result do
      let (v, holds) ← cx.make { h with holds := now } t
      out := out ++ [if t.isRef then { v with lender := .slot epoch } else v]
      now := holds
    return some (out, now, epoch)

/-! ## Ways that meet -/

/-- A holding on arrival: one from before, one of the results, or one without a name. -/
inductive Slot where
  | old (h : Hold)
  | result (i : Nat)
  | hidden
  deriving DecidableEq, Repr

/-- What an arriving way looks like from outside. -/
def seen (before : List (Nat × Hold)) (vs : List V) (holds : List (Nat × Hold)) : M (List (Nat × Slot)) :=
  holds.mapM fun (l, h) => do
    let i := vs.findIdx? (·.hold == some h)
    if before.any (·.2 == h) then
      need i.isNone "a result where ways meet is a value from before them"
      return (l, .old h)
    need ((vs.filter (·.hold == some h)).length ≤ 1) "one value stands twice where ways meet"
    return (l, match i with | some i => .result i | none => .hidden)

/-- The ways `outs` meet; `before` is what every one of them came from. -/
def meet (before : List (Nat × Hold)) (outs : List Out) : M Out := do
  match outs.filterMap id with
  | [] => return none
  | (vs, holds, e) :: rest =>
    let first ← seen before vs holds
    for (ws, k, _) in rest do
      need (ws.map (·.ty) == vs.map (·.ty)) "ways meet with values of other types"
      need ((← seen before ws k) == first) "ways meet with other holdings"
    -- The merged values are new ones.
    let vs ← vs.mapM fun v => do
      need (v.lender == .always || rest.isEmpty) "a borrow does not outlast the place where ways meet"
      match v.hold with
      | some _ => do return { v with hold := some (← fresh), whole := false }
      | none => return { v with whole := false }
    let holds ← first.mapM fun (l, s) => do
      match s with
      | .old h => return (l, h)
      | .result i => return (l, ((vs[i]?).bind (·.hold)).getD 0)
      | .hidden => return (l, ← fresh)
    let e ← if rest.all (·.2.2 == e) then pure e else fresh
    return some (vs, holds, e)

/-! ## Expressions -/

def bind (h : Here) (xs : List EVar) (vs : List V) : M Here := do
  need (xs.length == vs.length) "a binding of another number of values"
  need (xs.eraseDups.length == xs.length && xs.all fun x => !h.names.contains x) "a name is bound twice"
  -- A value that gets a name moves there: it loses the ones it had.
  let mut names := h.names
  let mut holds := h.holds
  for (x, v) in xs.zip vs do
    match v.hold with
    | none => names := names.insert x v
    | some k =>
      let n ← fresh
      need (holds.any (·.2 == k)) "one value gets two names"
      holds := holds.map fun (l, y) => (l, if y == k then n else y)
      names := names.insert x { v with hold := some n }
  return { h with names, holds }

mutual

/-- What comes out of `e` at `h`. -/
def expr (h : Here) : Expr → M Out
  | .atom (.lit l) => do
    need (l != .none) "a literal without a type"
    return some ([cx.lit l], h.holds, h.epoch)
  | .atom (.var x) => do
    let some v := h.names[x]? | throw s!"variable {x} has no value here"
    need (alive h.holds h.epoch v) s!"variable {x} is used after its holding moved or its borrow ended"
    return some ([v], h.holds, h.epoch)
  | .values es => do
    match ← exprs h es with
    | none => return none
    | some (vs, holds, e) =>
      need (vs.all (alive holds e)) "a value of a tuple is used after its holding moved"
      return some (vs, holds, e)
  | .let_ xs a b => do
    match ← expr h a with
    | none => return none
    | some (vs, holds, epoch) => expr (← Cx.bind { h with holds, epoch } xs vs) b
  | .seq a b => do
    match ← expr h a with
    | none => return none
    | some (_, holds, epoch) => expr { h with holds, epoch } b
  | .scope _ a => do
    match ← expr { h with lvl := h.lvl + 1 } a with
    | none => return none
    | some (vs, holds, epoch) =>
      let keep := vs.filterMap (·.hold)
      let left := holds.filterMap fun (l, x) => if l ≤ h.lvl then some (l, x) else if keep.contains x then some (h.lvl, x) else none
      need (vs.all (alive left epoch)) "a borrow leaves the scope of what it rests on"
      -- Releasing a value can run code of the program.
      let epoch ← if left.length == holds.length then pure epoch else fresh
      return some (vs, left, epoch)
  | .op o es _ => do
    match ← exprs h es with
    | none => return none
    | some (vs, holds, epoch) => cx.exec { h with holds, epoch } o vs
  | .await a _ => do
    need (cx.contract.final && cx.contract.ctxs == [.run]) "await outside a task"
    match ← expr h a with
    | none => return none
    | some ([v], holds, _) =>
      let .id t := v.ty | throw "await of no ticket"
      let some (.named "Ticket" #[a]) := cx.p.types[t.toNat]? | throw "await of no ticket"
      let (v, holds) ← cx.make { h with holds } (cx.t a)
      return some ([v], holds, ← fresh)
    | _ => throw "await of another number of values"
  | .case a as => do
    match ← expr h a with
    | none => return none
    | some ([v], holds, epoch) =>
      let (known, ref, ctxCase) ← match v.ty with
        | .id t =>
          if cx.p.kindOf t == .ctx then
            let intTy := cx.p.findTy .int
            let taskRefTy := cx.p.tyIdOf (.borrow (cx.p.tyIdOf (.named "Task" #[])))
            let ts := if intTy != noRef && taskRefTy != noRef then
              some [(ExecCtx.sync.tag, [cx.t intTy]), (ExecCtx.run.tag, [cx.t taskRefTy])]
              else none
            pure (ts, false, true)
          else pure ((tags cx.p t).map (·.map fun (n, xs) => (n, xs.map fun x => cx.t x.2)), false, false)
        | .empty t => pure (some [("Empty", []), ("Full", [t])], false, false)
        | .ref (.id t) => pure ((tags cx.p t).map (·.map fun (n, xs) => (n, xs.map fun x => cx.t x.2)), true, false)
        | .ref (.empty t) => pure (some [("Empty", []), ("Full", [t])], true, false)
        | .ref _ => throw "case on a borrow of a borrow"
      let some known := known | throw "case on a type without tags"
      need (known.all fun (n, _) => (as.filter (·.1 == n)).length == 1) "case without one arm for each tag"
      need (as.all fun (n, _) => known.any (·.1 == n)) "case with an arm for no tag"
      let h := { h with holds, epoch }
      -- A held value ends here: its parts have it now.
      let names := match v.hold with | some x => h.names.filter fun _ w => w.hold != some x | none => h.names
      let before := match v.hold with | some x => holds.filter (·.2 != x) | none => holds
      meet before (← arms { h with names } v ref ctxCase known as)
    | _ => throw "case on another number of values"
  | .join defs a => do
    let labels := defs.map (·.1)
    need (labels.eraseDups.length == labels.length && labels.all fun l => !h.joins.any (·.1 == l)) "a label is defined twice"
    let infos ← defs.mapM fun (l, ps, _) => do
      let params ← ps.mapM fun (_, t, m) => do
        -- Which parameters take a holding, their types say; the text writes only `at x`.
        need (cx.owns (cx.t t) || m == .none) "a parameter of a join takes a holding that its type has not"
        match if cx.owns (cx.t t) && m == .none then CoreE.Hold.append else m with
        | .at x =>
          let some (some k) := (h.names[x]?).map (·.hold) | throw "a parameter takes the place of nothing held"
          need (h.holds.any (·.2 == k)) "a parameter takes the place of nothing held"
          return (cx.t t, m, some k)
        | m => return (cx.t t, m, none)
      let places := params.filterMap (·.2.2)
      need (places.eraseDups.length == places.length) "two parameters take one place"
      return (l, ({ params, entry := h.holds, lvl := h.lvl } : JoinAt))
    let gone := infos.flatMap fun (_, j) => j.params.filterMap (·.2.2)
    let names := h.names.filter fun _ v => !(v.hold.any gone.contains)
    let joins := infos ++ h.joins
    let outs ← bodies { h with names, joins } infos defs
    let last ← expr { h with joins } a
    meet (h.holds.filter fun (_, x) => !gone.contains x) (outs ++ [last])
  | .jump l es => do
    let some (_, j) := h.joins.find? (·.1 == l) | throw "a jump to no label"
    match ← exprs h es with
    | none => return none
    | some (vs, holds, epoch) =>
      need (vs.map (·.ty) == j.params.map (·.1)) "a jump with values of other types"
      need (vs.all fun v => alive holds epoch v && !v.ty.isRef && cx.lasts v) "a jump passes a value that has moved, or a borrow"
      let args := (j.params.zip vs).map fun ((_, m, k), v) => (m, k, v.hold)
      let moved := vs.filterMap (·.hold)
      need (moved.eraseDups.length == moved.length) "a jump passes one value twice"
      -- What is older than the join stands where it did, but for the places taken over.
      let want := (j.entry.map fun (l, x) =>
          match args.find? (·.2.1 == some x) with
          | some (_, _, some v) => (l, v)
          | _ => (l, x)) ++
        args.filterMap fun (m, _, v) => if m == .append then v.map (j.lvl, ·) else none
      let have_ := holds.filterMap fun (l, x) => if l ≤ j.lvl then some (l, x) else if moved.contains x then some (j.lvl, x) else none
      need (have_ == want) "a jump arrives with other holdings than its join"
      return none
  | .ret es => do
    match ← exprs h es with
    | none => return none
    | some (vs, holds, epoch) =>
      need (vs.map (·.ty) == cx.contract.outputs.toList.map cx.t) "return gives values of other types"
      need (vs.all (alive holds epoch)) "return gives a value that has moved"
      let moved := vs.filterMap (·.hold)
      need (moved.eraseDups.length == moved.length) "return gives one value twice"
      return none
  | .fail _ a => do
    match ← expr h a with
    | none => return none
    | some ([v], _, _) =>
      need (v.ty == named cx.p "Fault") "fail with no error"
      cx.exits { args := [], result := [], faults := true } "fail"
      return none
    | _ => throw "fail with another number of values"
  | .replace x a => do
    let some { hold := some k, ty, .. } := h.names[x]? | throw "replace of a name without a holding"
    match ← expr h a with
    | none => return none
    | some ([v], holds, _) =>
      let some n := v.hold | throw "replace by a value without a holding"
      -- A variable that had no value yet may get its first one, and is an `A` from then on.
      need (v.ty == ty || .empty v.ty == ty) "replace by a value of another type"
      need (n != k && holds.any (·.2 == k) && holds.any (·.2 == n)) "replace by the value itself, or of one that has moved"
      let holds := (holds.filter (·.2 != n)).map fun (l, y) => if y == k then (l, n) else (l, y)
      -- The old value goes, which can run code of the program.
      return some ([v], holds, ← fresh)
    | _ => throw "replace by another number of values"

/-- Operands, one value each, from left to right. -/
def exprs (h : Here) : List Expr → M Out
  | [] => return some ([], h.holds, h.epoch)
  | a :: as => do
    match ← expr h a with
    | none => return none
    | some ([v], holds, epoch) =>
      match ← exprs { h with holds, epoch } as with
      | none => return none
      | some (vs, holds, epoch) => return some (v :: vs, holds, epoch)
    | _ => throw "an operand gives other than one value"

def arms (h : Here) (v : V) (ref ctxCase : Bool) (known : List (String × List T)) :
    List (String × List EVar × Expr) → M (List Out)
  | [] => return []
  | (n, xs, a) :: rest => do
    let ts := (known.lookup n).getD []
    let parts ← ts.mapM fun t => do
      if !cx.owns t then return val t
      else if ref then return val (.ref t) none v.lender
      else return (val t (some (← fresh)))
    -- The parts stand where the whole did.
    let holds := match v.hold with | some _ => inPlace h h.holds v.hold (parts.filterMap (·.hold)) | none => h.holds
    let inRun := h.inRun || (ctxCase && n == ExecCtx.run.tag)
    let out ← expr (← Cx.bind { h with holds, inRun } xs parts) a
    return out :: (← arms h v ref ctxCase known rest)

def bodies (h : Here) (infos : List (Label × JoinAt)) : List (Label × List JParam × Expr) → M (List Out)
  | [] => return []
  | (l, ps, a) :: rest => do
    let params := ((infos.lookup l).map (·.params)).getD []
    let vs ← params.mapM fun (t, m, _) => do
      if m == .none then return val t else return (val t (some (← fresh)))
    let taken := (params.zip vs).filterMap fun ((_, _, k), v) => k.bind fun k => v.hold.map (k, ·)
    let holds := (h.holds.map fun (l, x) => (l, (taken.lookup x).getD x)) ++
      (params.zip vs).filterMap fun ((_, m, _), v) => if m == .append then v.hold.map (h.lvl, ·) else none
    -- A definition can run after anything has yielded.
    let out ← expr (← Cx.bind { h with holds, epoch := ← fresh, inRun := false } (ps.map (·.1)) vs) a
    return out :: (← bodies h infos rest)

end

end Cx

/-- The entry keeps to the rules. `own`: which types carry a holding. -/
def entry (p : Program) (own : TyId → Bool) (entries : Array String) (e : EEntry) : Except String Unit := do
  let some c := p.contractOf e.name | throw "no contract"
  unless e.params.map (·.2) == c.inputs.toList && e.outputs == c.outputs.toList do throw "the head differs from the contract"
  let cx : Cx := { p, own, contract := c, entries }
  -- The caller could not know what it rests on.
  if e.outputs.any fun t => (unowned? p t).isSome then throw "it gives back an unowned reference"
  let go : M Unit := do
    let (ins, held) ← e.params.foldlM (init := (([] : List V), ([] : List (Nat × Hold)))) fun (vs, holds) (_, t) => do
      let (v, holds) ← cx.make { holds } (cx.t t)
      return (vs ++ [v], holds)
    let ctx := ins.findIdx? (isContext p ·.ty)
    let ins := ins.zipIdx.map fun (v, i) => { v with run := ctx == some i }
    -- It looks for a stop that was planned before it goes on (§8.2.3 point 5).
    need (ctx.isNone || !c.ctxs.contains .run || (p.storageId? "rt.task_plan" #[]).isNone || c.exits.any (·.kind == .stop))
      "the entry has no exit for a stop"
    let h ← Cx.bind { holds := held, epoch := ← fresh } (e.params.map (·.1)) ins
    match ← cx.expr h e.body with
    | none => pure ()
    | some (vs, holds, epoch) =>
      need (vs.map (·.ty) == c.outputs.toList.map cx.t) "the body gives values of other types"
      need (vs.all (alive holds epoch)) "the body gives a value that has moved"
  (·.1) <$> go 0

def program (e : EProgram) (own : EEntry → TyId → Bool) : Except String Unit := do
  for x in e.entries do
    match entry e.sigma (own x) (e.entries.map (·.name)) x with
    | .ok _ => pure ()
    | .error why => throw s!"{x.name}: {why}"

end CoreE.Fit
