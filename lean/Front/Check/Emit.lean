import Front.Code
import Types.Ty
import CoreK.Check
import Std.Data.HashMap

/-
The steps that write Core-E. The rest of the checker says which row an operation is, with
which operands, and where the code branches; names, copies, scopes and the tables of Σ are
made here. What the steps write keeps `Check.Fit`:

- the result of every operation gets a name in the scope of its statement, so operands are
  names and literals, and the order of evaluation is that of the frames;
- a value is `own` if an operation made it with a holding and nothing else has it. Only
  such a value moves, once, and only in the block that made it: an arm that moved one
  from before the branch would meet the others with another holding;
- it moves out of its block as the value of that block, or into a value that is made of
  it. **A call gets a copy, also of a temporary**, which lives to the end of the statement:
  `print(take(Item.new("a")))` prints before the item goes (§4.3.1);
- a step compares the operands with the row (`Writer.pass`), so code that does not fit is
  never written: there is a gap instead.

The code is a list of frames, the last one first, and is folded when a block ends. So its
size and the time are linear, however long a chain of `elif` is and however deep it nests.

A **hole** is a place in the code that gets its frames later. Two things need one:
- what is read from a slot is only lent, until something else can run (`Writer.epoch`), be it
  the step that uses it. If it is needed longer, a copy is made where it was read, so
  `take(h.item, h.clear())` takes the old item, and `h.name + "a"` copies nothing (`Loan`);
- a value whose type is only known once the rest of the expression is, such as `1.5` in
  `[1, 1.5]` or the arms of `a if c else b`, is finished where it stands.

A **way out** is a jump of which nobody knows yet where it leads and what it takes along: a
`break` is written before the loop has ended, and an arm of an `if` before the other one is
checked. Each has a label of its own (`Writer.leave`). Once the ways meet, `Writer.lead` says
which join they go to and with what, and `Writer.finish` puts that in, in one pass over the
code of the entry.
-/

namespace Check.Emit
open CoreK Out
open CoreE (EVar Label JParam Op)

/-! ## Σ -/

mutual

/-- For the table that remembers numbers. Types are small, so all of one is read. -/
def hashTy : Types.Ty → UInt64
  | .void => 1
  | .variant => 2
  | .builtin b => mixHash 3 (hash b)
  | .cls c ts => mixHash (mixHash 4 (hash c)) (hashTys ts)
  | .iface d ts => mixHash (mixHash 5 (hash d)) (hashTys ts)
  | .struct_ d ts => mixHash (mixHash 6 (hash d)) (hashTys ts)
  | .enum_ e ts => mixHash (mixHash 7 (hash e)) (hashTys ts)
  | .packedScene t => mixHash 8 (hashTy t)
  | .option t => mixHash 9 (hashTy t)
  | .result a b => mixHash (mixHash 10 (hashTy a)) (hashTy b)
  | .task t => mixHash 11 (hashTy t)
  | .settled t => mixHash 12 (hashTy t)
  | .array t => mixHash 13 (hashTy t)
  | .dict a b => mixHash (mixHash 14 (hashTy a)) (hashTy b)
  | .func _ ps qs _ t => mixHash (mixHash 15 (hashTys ps)) (mixHash (hashTys qs) (hashTy t))
  | .signal _ ts => mixHash 16 (hashTys ts)
  | .record ns ts => mixHash (mixHash 17 (hash ns)) (hashTys ts)
  | .param p => mixHash 18 (hash p)

def hashTys : List Types.Ty → UInt64
  | [] => 19
  | t :: ts => mixHash (hashTy t) (hashTys ts)

end

instance : Hashable Types.Ty := ⟨hashTy⟩

/-- What a row is found by. A `Lean.Name` has its hash ready, so nothing is put together
or read through to find a row that is there. Names of the compiler's own are strings,
`text.concat`; a declaration's rows go by its place, `member 2 7`. -/
structure RowKey where
  name  : Lean.Name
  types : Array TyId := #[]
  deriving BEq, Hashable

/-- The row that `what` has for the declaration `d`. -/
def RowKey.of (what : Lean.Name) (d : Types.DeclId) : RowKey := ⟨.num (.num what d.file.toNat) d.path.toNat, #[]⟩

/-- Rows of one kind, each once by its name and its types. -/
structure Rows (α : Type) where
  rows : Array α := #[]
  ids  : Std.HashMap RowKey UInt32 := {}
  deriving Inhabited

/-- The number of the row `key`. `make` is asked for it the first time. -/
@[inline] def Rows.get {α : Type} (r : Rows α) (key : RowKey) (make : Unit → α) : UInt32 × Rows α :=
  match r.ids[key]? with
  | some i => (i, r)
  | none =>
    let i := UInt32.ofNat r.rows.size
    (i, { rows := r.rows.push (make ()), ids := r.ids.insert key i })

/-- What a value of a type holds (§8.2.1), and what comes of it. -/
structure Weight where
  /-- It carries a holding. -/
  owns   : Bool := false
  /-- It is, or has as a part, a reference to an object. A copy can find that gone, and
  runs code of others (§4.2.2). -/
  object : Bool := false
  /-- A program can see when it goes: an object, or something that can have one in it. Such
  a value stays to the end of its statement (§4.3.1). -/
  seen   : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The numbers of `int` and `bool`. They are in every table, so a literal has its type without one. -/
def intId : TyId := 0
def boolId : TyId := 1

structure Tables where
  types     : Array TyNode := #[.named "int" #[], .named "bool" #[]]
  typeIds   : Std.HashMap TyNode TyId := {(.named "int" #[], intId), (.named "bool" #[], boolId)}
  /-- What the values of each type hold. -/
  held      : Array Weight := #[{}, {}]
  requests  : Rows Request := {}
  storages  : Rows Storage := {}
  prims     : Rows PrimDecl := {}
  contracts : Rows Contract := {}
  insts     : Rows Inst := {}
  /-- The entries that code makes function values of, beside those of declarations: its lambdas. -/
  entries   : Array DraftEntry := #[]
  deriving Inhabited

namespace Tables
variable (t : Tables)

@[inline] def weight (i : TyId) : Weight := t.held.getD i.toNat {}
@[inline] def owns (i : TyId) : Bool := (t.weight i).owns

/-- The number of a type. `held` is said by whoever knows its class. -/
def type (n : TyNode) (held : Weight) : TyId × Tables :=
  match t.typeIds[n]? with
  | some i => (i, t)
  | none =>
    let i := UInt32.ofNat t.types.size
    (i, { t with types := t.types.push n, typeIds := t.typeIds.insert n i, held := t.held.push held })

def named (n : String) (args : Array TyId := #[]) (held : Weight := {}) : TyId × Tables := t.type (.named n args) held

/-- `raise K`: every check that names `k` needs the request that raises it. -/
def raiser (k : String) : UInt32 × Tables :=
  let (site, t) := t.named "Site"
  let (fault, t) := t.named "Fault"
  let (i, requests) := t.requests.get ⟨.str `rt.fail k, #[]⟩ fun _ =>
    { name := s!"rt.fail.{k}", params := #[site], take := #[], borrows := #[], yields := false, fails := some k
      replies := #[{ tag := "failed", payload := #[fault], kind := .fault }] }
  (i, { t with requests })

/-- The same with a message of the program, which asks for it by name: `fails` names the request that the
lowering itself asks (08 §8.2.2). -/
def raiserWith (k : String) (string : TyId) : UInt32 × Tables :=
  let (site, t) := t.named "Site"
  let (fault, t) := t.named "Fault"
  let (i, requests) := t.requests.get ⟨.str `rt.fail_with k, #[]⟩ fun _ =>
    { name := s!"rt.fail_with.{k}", params := #[site, string], take := #[], borrows := #[1], yields := false, fails := none
      replies := #[{ tag := "failed", payload := #[fault], kind := .fault }] }
  (i, { t with requests })

/-- `value.copy[T]`. A copy of an object can find it gone (§4.2.2); one of a text or a
container cannot. It has a hold of its own before anybody else runs, so it does not yield. -/
def copy (a : TyId) : UInt32 × Tables :=
  let object := (t.weight a).object
  let (fault, t) := t.named "Fault"
  let (i, requests) := t.requests.get ⟨`value.copy, #[a]⟩ fun _ =>
    { name := "value.copy", targs := #[a], params := #[a], take := #[], borrows := #[0], yields := false
      replies := #[{ tag := "done", payload := #[a] }] ++
        if object then #[{ tag := "failed", payload := #[fault], kind := .fault }] else #[] }
  (i, { t with requests })

/-- What lets a holding of the type go. Every type that is held has it. -/
def drop (a : TyId) (yields : Bool) : UInt32 × Tables :=
  let (i, requests) := t.requests.get ⟨`value.drop, #[a]⟩ fun _ =>
    { name := "value.drop", targs := #[a], params := #[a], take := #[0], borrows := #[], yields, releases := true
      replies := #[{ tag := "done", payload := #[] }] }
  (i, { t with requests })

end Tables

/-! ## The writer -/

/-- A value as code has it: a name or a literal. -/
structure Val where
  atom : Atom
  type : TyId
  /-- An operation made it, with a holding, and nothing else has it. -/
  own  : Bool := false
  /-- A slot lends it: its place in `Writer.loans`. -/
  loan : Option Nat := none
  /-- It is a variable without a value yet: `Empty+A`, of which `type` is the `A`. -/
  vacant : Bool := false
  /-- No expression of the program gives it, so nobody sees when it goes. -/
  inner : Bool := false
  deriving Inhabited

inductive Frame where
  /-- `let xs = e in ...` -/
  | bind (xs : List EVar) (e : Code)
  /-- `seq(e, ...)` -/
  | run (e : Code)
  /-- `join { defs } in ...` -/
  | defs (ds : List (Label × List JParam × Code))
  /-- `join { l(ps) = ... } in e`: what follows stands where the ways out of `e` meet. -/
  | next (l : Label) (ps : List JParam) (e : Code)
  /-- `case e { tag(xs) -> ..., others }`, where every other arm leaves. -/
  | arm (e : Code) (tag : String) (xs : List EVar) (others : List (String × List EVar × Code))
  | hole (i : Nat)
  deriving Inhabited

/-- What a block ends with, once it has ended. -/
inductive Last where
  /-- `return`, `fail`, and what else leads nowhere from here. -/
  | code (e : Code)
  /-- A way out. -/
  | go (l : Label)
  /-- `case e { tag(xs) -> jump l, ... }`: a way out for each arm. -/
  | split (e : Code) (arms : List (String × List EVar × Label))
  deriving Inhabited

def Last.arm (a : String × List EVar × Label) : String × List EVar × Code := (a.1, a.2.1, .jump a.2.2 [])

def Last.whole : Last → Code
  | .code e => e
  | .go l => .jump l []
  | .split e arms => .case e (arms.map arm)

/-- A way out, as the code has it. -/
structure Jump where
  label : Label
  /-- The frames of the blocks around it, from the one that it stands in. -/
  from_ : List (List Frame)
  deriving Inhabited

/-- `rest` inside the frames, the last first. A hole can have others in it, which were made
later. `depth` is how deep, at most as many as there are. -/
def wrap (holes : Array (List Frame)) : (depth : Nat) → List Frame → (rest : Code) → Code
  | _, [], rest => rest
  | d, .bind xs e :: fs, rest => wrap holes d fs (.let_ xs e rest)
  | d, .run e :: fs, rest => wrap holes d fs (.seq e rest)
  | d, .defs ds :: fs, rest => wrap holes d fs (.join ds rest)
  | d, .next l ps e :: fs, rest => wrap holes d fs (.join [(l, ps, rest)] e)
  | d, .arm e tag xs others :: fs, rest => wrap holes d fs (.case e ((tag, xs, rest) :: others))
  | 0, .hole _ :: fs, rest => wrap holes 0 fs rest
  | d + 1, .hole i :: fs, rest => wrap holes (d + 1) fs (wrap holes d (holes.getD i []) rest)
termination_by d fs => (d, fs)

/-- What was read from a slot, which only lends it until something else can run. Then it has to
be a copy, made where it was read.

The name `var` stands for what was read, and once that is a copy, for the copy, while `raw`
stands for what was read. So whatever was written with `var` before stays right.

**The copy is a request, and others can run before any request answers** (08 §8.2.2). So it ends
the loans of what was read before it. That can be found out after they were used: in
`f(h.a, h.b)` the copy of `h.b` stands before the use of `h.a`. So a loan remembers its last use,
and `Writer.lock` secures those that such a copy would break. -/
structure Loan where
  var   : EVar
  raw   : EVar
  type  : TyId
  loc   : Loc
  /-- Where the read stands, with the copy behind it. -/
  hole  : Nat
  /-- The read; none for a part that a `case` takes out of a lent value, where the hole stands
  at the start of the arm. -/
  read  : Option Code
  epoch : Nat
  /-- The newest variable there was when it was used last. Variables get their numbers in the
  order of the code, but for those in holes, so they tell what stands before what. -/
  last  : EVar
  deriving Inhabited

@[inline] def Loan.copied (l : Loan) : Bool := l.raw != l.var

/-- Of the variables of an entry, by number: their types, and which stand for a borrow of one. -/
structure Shapes where
  types : Array TyId
  lent  : Array Bool

structure Writer where
  tables : Tables := {}
  /-- The numbers of the types met so far, so that the table is asked once for each: of the
  built-in ones by their place, of the others by the type. -/
  builtins : Array TyId := #[]
  numbers  : Std.HashMap Types.Ty TyId := {}
  /-- Names and types of the variables, by number. A name is what it is made of here, and
  whoever prints the code puts the number behind it. A variable of the type `&A` stands for a value
  that something else has. For a loan it is the type of the copy that it can become. -/
  vars   : Array String := #[]
  types  : Array TyId := #[]
  labels : Array String := #[]
  frames : List Frame := []
  /-- Those of the blocks around the one at hand, the nearest first. -/
  around : List (List Frame) := []
  /-- What the block at hand ends with, once it has. Nothing gets behind that, so what is
  written after it is dropped. -/
  last   : Option Last := none
  /-- Where each way out leads, and with what. -/
  leads  : Std.HashMap Label (Label × List Code) := {}
  /-- What stands in each hole. -/
  holes  : Array (List Frame) := #[]
  /-- Rises with each request and each step that writes a slot. Loans from slots end
  with it. `epochs` is the last number given: ways that meet had different ones. -/
  epoch  : Nat := 0
  epochs : Nat := 0
  loans  : Array Loan := #[]
  /-- The newest variable that a copy made later stands for. A loan from before it has ended
  since. -/
  past   : EVar := 0
  /-- The names whose values have moved. -/
  spent  : Std.HashSet EVar := {}
  /-- The first name of the block at hand. -/
  floor  : UInt32 := 0
  /-- The first name of the statement at hand, at whose end its temporaries go. -/
  begun  : UInt32 := 0
  /-- The first name since the code of the block parted last. What is older is there on the
  other ways too, so it does not move. -/
  parted : UInt32 := 0
  scopes : Nat := 0
  /-- Of the entry: its context, and the descriptions of its type parameters in order. -/
  ctx    : EVar := 0
  descriptions : List (Types.TypeParamId × EVar) := []
  deriving Inhabited

namespace Writer
variable (w : Writer)

def fresh (hint : String) (t : TyId) : EVar × Writer :=
  let x := UInt32.ofNat w.vars.size
  (x, { w with vars := w.vars.push hint, types := w.types.push t })

/-- A variable for a value of the type `t` that something else has: a borrow of it, if it has a holding. -/
def freshLent (hint : String) (t : TyId) : EVar × Writer :=
  if w.tables.owns t then
    let (b, tables) := w.tables.type (.borrow t) {}
    { w with tables }.fresh hint b
  else w.fresh hint t

@[inline] def push (f : Frame) : Writer := if w.last.isSome then w else { w with frames := f :: w.frames }

/-- The code of a block: its frames around what it ends with. -/
def fold (last : Code) : Code := wrap w.holes w.holes.size w.frames ((w.last.map Last.whole).getD last)

/-! ### Holes and loans -/

def hole : Nat × Writer := (w.holes.size, { w with holes := w.holes.push [] }.push (.hole w.holes.size))

/-- Goes on in the hole `i`. `fill` leaves it again. -/
def into : List Frame × Writer := (w.frames, { w with frames := [] })
def fill (i : Nat) (outer : List Frame) : Writer :=
  match w with
  | { frames, around, last, leads, holes, tables, builtins, numbers, vars, types, labels, epoch, epochs, loans, past, spent, floor, begun, parted,
      scopes, ctx, descriptions } =>
    { frames := outer, around, last, leads, holes := holes.setIfInBounds i frames, tables, builtins, numbers, vars, types, labels, epoch,
      epochs, loans, past, spent, floor, begun, parted, scopes, ctx, descriptions }

/-- What `e` reads from a slot. -/
def load (hint : String) (t : TyId) (e : Code) (loc : Loc) : Val × Writer :=
  let (x, w) := w.fresh hint t
  if w.tables.owns t then
    let i := w.loans.size
    ({ atom := .var x, type := t, loan := some i },
      { w.push (.hole w.holes.size) with
        holes := w.holes.push [.bind [x] e]
        loans := w.loans.push { var := x, raw := x, type := t, loc, hole := w.holes.size, read := some e, epoch := w.epoch, last := x } })
  else ({ atom := .var x, type := t }, w.push (.bind [x] e))

/-- The loan becomes a copy. -/
def copyLoan (i : Nat) (l : Loan) : Writer :=
  let (request, tables) := w.tables.copy l.type
  let (raw, w) := { w with tables }.fresh "r" l.type
  let copy : Frame := .bind [l.var] (.op (.ask request) [.atom (.var raw)] l.loc)
  { w with
    holes := w.holes.setIfInBounds l.hole (copy :: (l.read.map (.bind [raw] ·)).toList)
    loans := w.loans.setIfInBounds i { l with raw }
    -- The name stands for a loan, which nobody has to let go.
    spent := w.spent.insert raw }

/-- Of the first `n` loans, those that a copy at the place of `at_` breaks become copies: they
are from the same epoch, and were used after it. A loan of a later epoch is from an arm that
has ended, and of an earlier one there is nothing left to break. -/
def lockBefore : (n : Nat) → (at_ : EVar) → (epoch : Nat) → Writer → Writer
  | 0, _, _, w => w
  | n + 1, at_, epoch, w =>
    let l := w.loans.getD n default
    if l.epoch < epoch then w
    else if l.epoch = epoch && !l.copied && at_ ≤ l.last then lockBefore n l.var epoch (w.copyLoan n l)
    else lockBefore n at_ epoch w

/-- What the loan `i` lent is there to stay. -/
def lock (i : Nat) : Writer :=
  let l := w.loans.getD i default
  if l.copied then w else
  lockBefore i l.var l.epoch { w.copyLoan i l with past := max w.past l.var }

/-- Of the first `n` loans, those of the statement at hand whose end somebody could see become copies. -/
def keepRead : (n : Nat) → Writer → Writer
  | 0, w => w
  | n + 1, w =>
    let l := w.loans.getD n default
    if l.epoch < w.epoch || l.var < w.begun then w
    else keepRead n (if !l.copied && (w.tables.weight l.type).seen then w.lock n else w)

/-- Something else has run, or a slot was written. Whoever runs can let go of what a slot had (`frees`).
What the statement has read before keeps it then: that is a temporary, and goes at the end of the
statement (§4.3.1 point 1). For a text or a container of numbers nobody could tell, and nothing is
copied. A write gives the statement what stood in the slot, which keeps it just as well. -/
def ends (frees : Bool := true) : Writer :=
  let w := if frees then w.keepRead w.loans.size else w
  { w with epoch := w.epochs + 1, epochs := w.epochs + 1 }

/-- The loan has not ended yet, where the code is now. -/
def lends (l : Loan) : Bool := !l.copied && l.epoch = w.epoch && w.past ≤ l.var

/-- The value where it is used. With `runs`, others can run while the step still reads it. -/
def use (v : Val) (runs : Bool) : Atom × Writer :=
  match v.loan with
  | none => (v.atom, w)
  | some i =>
    let l := w.loans.getD i default
    if w.lends l && !runs then (v.atom, { w with loans := w.loans.setIfInBounds i { l with last := .ofNat w.vars.size - 1 } })
    else (v.atom, w.lock i)

/-- Runs `e`, which gives one `t`, and names the result. -/
def bind (hint : String) (t : TyId) (e : Code) : Val × Writer :=
  let (x, w) := w.fresh hint t
  ({ atom := .var x, type := t, own := w.tables.owns t }, w.push (.bind [x] e))

/-- What `e` gives is a borrow, if its type has a holding: a part of something, and a view only if it is
one of a borrow (08 §8.2.1). -/
def givesLent (e : Code) : Bool :=
  match e with
  | .op (.view t) _ _ => match w.tables.types[t.toNat]? with | some (.borrow _) => true | _ => false
  | _ => true

/-- `bind` for a part of something, which has it for as long as the name is used. -/
def bindPart (hint : String) (t : TyId) (e : Code) : Val × Writer :=
  let (x, w) := if w.givesLent e then w.freshLent hint t else w.fresh hint t
  ({ atom := .var x, type := t }, w.push (.bind [x] e))

/-- What the last pass over the code of an entry has to know of its variables. -/
def shapes : Shapes :=
  let first := w.types.map fun t => match w.tables.types[t.toNat]? with | some (.borrow _) => true | _ => false
  let lent := w.loans.foldl (init := first) fun lent l =>
    if l.read.any (!w.givesLent ·) then lent else lent.setIfInBounds (if l.copied then l.raw else l.var).toNat true
  { types := w.types, lent }

/-- The value can move: the block at hand made it, and it has not moved yet. -/
def movable (v : Val) : Bool :=
  (v.own || v.loan.any fun i => (w.loans.getD i default).copied) &&
    match v.atom with | .var x => w.floor ≤ x && w.parted ≤ x && !w.spent.contains x | .lit _ => false

def spend (v : Val) : Writer :=
  match v.atom with
  | .var x => { w with spent := w.spent.insert x }
  | .lit _ => w

/-- A place that keeps a value gets this one, if it can move and either the place is made of
it (`moves`) or nobody can see that it goes early (§4.3.1). Else it gets a copy. What a slot
lends is a temporary of its own where the step runs others (`runs`). -/
def keep (v : Val) (loc : Loc) (moves runs : Bool) : Val × Writer :=
  let h := w.tables.weight v.type
  -- A literal text belongs to the program and is lent like any other value.
  if !h.owns then (v, w)
  else
    let gives := moves || !h.seen || v.inner
    -- One that can move once it is a copy, needs no second one.
    let w := match v.loan, v.atom with
      | some i, .var x => if gives && w.floor ≤ x then w.lock i else w
      | _, _ => w
    let (a, w) := w.use v runs
    if gives && w.movable v then (v, w.spend v)
    else
      let (r, tables) := w.tables.copy v.type
      let (c, w) := { w with tables }.bind "c" v.type (.op (.ask r) [.atom a] loc)
      -- A copy lets nothing go.
      (c, (w.ends false).spend c)

/-! ### Blocks -/

/-- A block that is not at hand: one that stands around another while that is written, or one
that has been taken away. -/
structure Outer where
  frames : List Frame
  last   : Option Last
  floor  : UInt32
  parted : UInt32
  deriving Inhabited

/-- The block at hand. -/
@[inline] def hand : Outer := { frames := w.frames, last := w.last, floor := w.floor, parted := w.parted }

/-- Goes on in the block `b`, which stands in the one at hand. That is what comes back. -/
@[inline] def enter (b : Outer) : Outer × Writer :=
  (w.hand, { w with frames := b.frames, last := b.last, floor := b.floor, parted := b.parted, around := w.frames :: w.around })

@[inline] def start : Outer × Writer :=
  w.enter { frames := [], last := none, floor := UInt32.ofNat w.vars.size, parted := 0 }

/-- `start` for a statement: what is read from here on goes at its end. -/
@[inline] def starts : Outer × Writer :=
  { w with begun := UInt32.ofNat w.vars.size }.start

/-- Goes on around the block, whose code somebody has. -/
@[inline] def back (outer : Outer) : Writer :=
  { w with frames := outer.frames, last := outer.last, floor := outer.floor, parted := outer.parted, around := w.around.tail }

/-- A slot lends what the name stands for. -/
def isLent (x : EVar) : Bool := find 0 w.loans.size w.loans.size
where
  /-- The loans stand in the order of their names. -/
  find (lo hi : Nat) : (fuel : Nat) → Bool
    | 0 => false
    | fuel + 1 =>
      if hi ≤ lo then false else
      let i := (lo + hi) / 2
      let l := w.loans.getD i default
      if l.var = x then !l.copied else if l.var < x then find (i + 1) hi fuel else find lo i fuel

/-- Something with a name from `floor` on has a holding that goes when its block ends, which is a
request. -/
def lets (floor : UInt32) : Bool :=
  (List.range (w.types.size - floor.toNat)).any fun i =>
    let x := floor + .ofNat i
    w.tables.owns (w.types.getD x.toNat 0) && !w.spent.contains x && !w.isLent x

/-- Ends the block with `last`, which a scope of its own surrounds: its temporaries go
here, the last made first, and the value that it gives stays. -/
def close (outer : Outer) (last : Code) : Code × Writer :=
  let code := .scope s!"s_{w.scopes}" (w.fold last)
  let w := if w.lets w.floor then w.ends else w
  (code, { w.back outer with scopes := w.scopes + 1 })

/-- Ends a block that gives `v` to something outside it: a variable, `return`, the place
where the arms of a branch meet. -/
def give (outer : Outer) (v : Option Val) (loc : Loc) : Code × Writer :=
  match v with
  | none => w.close outer (.values [])
  | some v =>
    let (v, w) := w.keep v loc true false
    w.close outer (.atom v.atom)

/-- `case e { ... }` whose arms give one `t`. `e` is lent, or has no holding. -/
def branch (e : Code) (arms : List (String × List EVar × Code)) (t : Option TyId) (hint : String := "t") :
    Option Val × Writer :=
  match t with
  | none => (none, w.push (.run (.case e arms)))
  | some t =>
    let (v, w) := w.bind hint t (.case e arms)
    (some v, w)

/-- A variable of the program gets the value of `e`, and holds it until its block ends or
it is assigned: it is no longer a temporary, so it does not move. -/
def var_ (name : String) (t : TyId) (e : Code) : Val × Writer :=
  let (v, w) := w.bind name t e
  ({ v with own := false }, w)

/-- `x = e`: the new value takes the place of the old one, which goes at once (§4.3.1
point 2). The name for it from here on. -/
def assign (x : Val) (name : String) (e : Code) : Val × Writer :=
  match x.atom with
  | .var y =>
    if w.tables.owns x.type then
      let (v, w) := w.var_ name x.type (.replace y e)
      (v, (w.spend x).ends)
    else w.var_ name x.type e
  | .lit _ => w.var_ name x.type e

/-! ### Ways out -/

/-- The block ends here, if it has not ended before. -/
@[inline] def stop (last : Last) : Writer := { w with last := w.last <|> some last }

def label (hint : String) : Label × Writer := (UInt32.ofNat w.labels.size, { w with labels := w.labels.push s!"{hint}_{w.labels.size}" })

@[inline] def jump (l : Label) : Jump := { label := l, from_ := w.frames :: w.around }

/-- The block ends with a way out. There is none if it had ended before. -/
def leave : Option Jump × Writer :=
  if w.last.isSome then (none, w) else
  let (l, w) := w.label "way"
  (some (w.jump l), w.stop (.go l))

/-- The block ends with one way out for each arm of `case e`. -/
def split (e : Code) (arms : List (String × List EVar)) : Option (List Jump) × Writer :=
  if w.last.isSome then (none, w) else
  let (ls, w) := labels arms.length w
  (some (ls.map w.jump), w.stop (.split e ((arms.zip ls).map fun ((tag, xs), l) => (tag, xs, l))))
where
  labels : Nat → Writer → List Label × Writer
    | 0, w => ([], w)
    | n + 1, w =>
      let (l, w) := w.label "way"
      let (ls, w) := labels n w
      (l :: ls, w)

/-- What stands in holes, put in. -/
def flat (holes : Array (List Frame)) : (depth : Nat) → List Frame → List Frame
  | _, [] => []
  | 0, .hole _ :: fs => flat holes 0 fs
  | d + 1, .hole i :: fs => flat holes d (holes.getD i []) ++ flat holes (d + 1) fs
  | d, f :: fs => f :: flat holes d fs
termination_by d fs => (d, fs)

/-- What the frames have held and not given to another place, the newest first, also what has moved
since. And whether they held anything where ways met: some of the code before that can have left all of
these frames. -/
def holds (first : EVar) (frames : List Frame) : List EVar × Bool :=
  let (_, xs, met) := (flat w.holes w.holes.size frames).foldr (init := ([], [], false)) fun f (outside, xs, met) =>
    let (outside, ys) := after outside xs f
    (outside, ys, met || (f matches .next ..) && !xs.isEmpty)
  (xs, met)
where
  after (outside xs : List EVar) (f : Frame) : List EVar × List EVar :=
    let owned (x : EVar) := w.tables.owns (w.types.getD x.toNat 0) && !w.isLent x
    let place (outside xs : List EVar) (x at_ : EVar) :=
      if at_ < first || outside.contains at_ then (x :: outside, xs) else (outside, x :: xs.filter (· != at_))
    match f with
    | .bind [x] (.replace y _) => place outside xs x y
    | .bind ys _ => (outside, (ys.filter owned).reverse ++ xs)
    | .next _ ps _ => ps.foldl (init := (outside, xs)) fun (outside, xs) (x, _, h) =>
      match h with
      | .none => (outside, xs)
      | .append => (outside, x :: xs)
      | .at y => place outside xs x y
    -- What a `case` takes apart is lent, unless it is a value of its own, which has moved then.
    | .arm (.atom _) _ ys _ => (outside, (ys.filter owned).reverse ++ xs)
    | _ => (outside, xs)

/-- What the frames hold at their end, the oldest first, so that somebody has to let it go. All
of it has a name from `first` on. A variable of a block around them stands in its place there,
under whatever name. Where the code parts, nothing older moves any more (`parted`), so if they
hold nothing at their end, they hold nothing at any way out either. -/
def held (first : EVar) (frames : List Frame) : List EVar :=
  ((w.holds first frames).1.filter fun x => !w.spent.contains x).reverse

/-- A variable of a join, and what each way that leads there gives for it. -/
structure Param where
  var  : EVar
  type : TyId
  hold : CoreE.Hold
  args : List Code
  deriving Inhabited

/-- The code of the block `b`, which ends with `last` if it has not ended before. It gets a scope if
it holds something at its end, or did where some way can have left it. -/
def whole (b : Outer) (last : Code := .values []) : Code × Writer :=
  let code := wrap w.holes w.holes.size b.frames ((b.last.map Last.whole).getD last)
  let (xs, met) := w.holds b.floor b.frames
  if !met && xs.all w.spent.contains then (code, w) else
  let w := if w.lets b.floor then w.ends else w
  (.scope s!"s_{w.scopes}" code, { w with scopes := w.scopes + 1 })

/-- The head of a join to which the ways `js` lead. -/
def joins (js : List Jump) (ps : List Param) : (Label × List JParam) × Writer :=
  let (to, w) := w.label "next"
  let leads := js.zipIdx.foldl (init := w.leads) fun t (j, i) => t.insert j.label (to, ps.map fun p => p.args.getD i (.values []))
  ((to, ps.map fun p => (p.var, p.type, p.hold)), { w with leads })

/-- The code goes on where the ways `js` out of the block `b` meet. If there are none, it ends
with the block. -/
def meet (b : Outer) (js : List Jump) (ps : List Param) : Writer :=
  let (code, w) := w.whole b
  if js.isEmpty then w.stop (.code code) else
  let ((to, ps), w) := w.joins js ps
  w.push (.next to ps code)

/-- The frames of the block `b` and the arm in which it goes on, if it ends with the way `l`. -/
def _root_.Check.Emit.Writer.Outer.follow (b : Outer) (l : Label) : Option (List Frame) :=
  match b.last with
  | some (.go m) => if m = l then some b.frames else none
  | some (.split e arms) =>
    (arms.find? (·.2.2 = l)).map fun (tag, xs, _) => .arm e tag xs ((arms.filter (·.2.2 ≠ l)).map Last.arm) :: b.frames
  | _ => none

/-- The code goes on in the block at hand behind `frames`, where it has parted. -/
@[inline] def go (frames : List Frame) : Writer :=
  if w.last.isSome then w else { w with frames := frames ++ w.frames, parted := UInt32.ofNat w.vars.size }

/-- The block at hand has ended, and goes on where its way out `l` led, if that is where it
ends. -/
def resume (l : Label) : Option Writer :=
  (w.hand.follow l).map fun frames => { w with frames, last := none, parted := UInt32.ofNat w.vars.size }

/-- Ends the block as `give` does, but without a scope if it holds nothing beside `v`: its code
goes on in the block around it. -/
def out (outer : Outer) (v : Option Val) (loc : Loc) : Code × Writer :=
  let (v, w) := match v with
    | none => (none, w)
    | some v => let (v, w) := w.keep v loc true false; (some v, w)
  let last := match v with | some v => .atom v.atom | none => .values []
  let b := w.hand
  if !(w.held b.floor b.frames).isEmpty then
    let (code, w) := w.close outer last
    -- Nothing comes out of a block that leaves, and nothing gets behind it.
    if b.last.isSome then (last, w.stop (.code code)) else (code, w)
  else
  let w := w.back outer
  if w.last.isSome then (last, w) else
  (last, { w with frames := b.frames ++ w.frames, last := b.last, parted := if b.parted = 0 then w.parted else UInt32.ofNat w.vars.size })

/-- Ends a block of which nobody wants a value. -/
def done (outer : Outer) (loc : Loc) : Writer :=
  match w.out outer none loc with
  | (.values [], w) => w
  | (code, w) => w.push (.run code)

/-- `done` for a statement. -/
def doneStatement (outer : Outer) (loc : Loc) : Writer :=
  let w := w.done outer loc
  { w with begun := UInt32.ofNat w.vars.size }

/-- The type `Empty+A`. -/
def emptyPlus (i : TyId) : TyId × Writer :=
  let (e, tables) := w.tables.type (.emptyPlus i) (w.tables.weight i)
  (e, { w with tables })

end Writer

/-! ## The end of an entry -/

/-- `case e { ... }`, or its one arm that counts where `e` is written `true` or `false`, which does
nothing of its own. -/
def choose (e : Code) (arms : List (String × List EVar × Code)) : Code :=
  match e with
  | .atom (.lit (.bool b)) => ((arms.find? (·.1 == if b then "true" else "false")).map (·.2.2)).getD (.case e arms)
  | _ => .case e arms

mutual

/-- `code` with every way out leading somewhere, and without a borrow of what is one or a view
of something as what it is. Done once, when the entry is finished. -/
def finish (leads : Std.HashMap Label (Label × List Code)) (vars : Shapes) : Code → Code
  | .jump l es => match leads[l]? with | some (to, args) => .jump to args | none => .jump l (finishAll leads vars es)
  | .atom a => .atom a
  | .values es => .values (finishAll leads vars es)
  | .let_ xs e body => .let_ xs (finish leads vars e) (finish leads vars body)
  | .seq a b => .seq (finish leads vars a) (finish leads vars b)
  | .scope name e => .scope name (finish leads vars e)
  | .op .borrow [.atom (.var x)] loc => if vars.lent.getD x.toNat false then .atom (.var x) else .op .borrow [.atom (.var x)] loc
  | .op (.view t) [.atom (.var x)] loc =>
    if vars.types[x.toNat]? == some t && !vars.lent.getD x.toNat false then .atom (.var x) else .op (.view t) [.atom (.var x)] loc
  | .op o es loc => .op o (finishAll leads vars es) loc
  | .await e loc => .await (finish leads vars e) loc
  | .case e arms => choose (finish leads vars e) (finishArms leads vars arms)
  | .join defs e => .join (finishDefs leads vars defs) (finish leads vars e)
  | .ret es => .ret (finishAll leads vars es)
  | .fail loc e => .fail loc (finish leads vars e)
  | .replace x e => .replace x (finish leads vars e)
  | .gap why parts => .gap why (finishAll leads vars parts)

def finishAll (leads : Std.HashMap Label (Label × List Code)) (vars : Shapes) : List Code → List Code
  | [] => []
  | e :: es => finish leads vars e :: finishAll leads vars es

def finishArms (leads : Std.HashMap Label (Label × List Code)) (vars : Shapes) : List (String × List EVar × Code) → List (String × List EVar × Code)
  | [] => []
  | (tag, xs, e) :: rest => (tag, xs, finish leads vars e) :: finishArms leads vars rest

def finishDefs (leads : Std.HashMap Label (Label × List Code)) (vars : Shapes) :
    List (Label × List JParam × Code) → List (Label × List JParam × Code)
  | [] => []
  | (l, ps, e) :: rest => (l, ps, finish leads vars e) :: finishDefs leads vars rest

end

/-- The code of the entry, which ends with `last` where it has not ended before. -/
def Writer.finish (w : Writer) (last : Code) : Code := Emit.finish w.leads w.shapes (w.fold last)

end Check.Emit
