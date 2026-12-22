import Front.Code
import Types.Ty
import Front.Check.Fit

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

structure Tables where
  types     : Array TyNode := #[]
  typeIds   : Std.HashMap TyNode TyId := {}
  /-- For each type, whether its values carry a holding (§8.2.1). -/
  held      : Array Bool := #[]
  requests  : Rows Request := {}
  storages  : Rows Storage := {}
  prims     : Rows PrimDecl := {}
  contracts : Rows Contract := {}
  insts     : Rows Inst := {}
  deriving Inhabited

namespace Tables
variable (t : Tables)

@[inline] def owns (i : TyId) : Bool := t.held.getD i.toNat false

/-- The number of a type. `held` is said by whoever knows its class. -/
def type (n : TyNode) (held : Bool) : TyId × Tables :=
  match t.typeIds[n]? with
  | some i => (i, t)
  | none =>
    let i := UInt32.ofNat t.types.size
    (i, { t with types := t.types.push n, typeIds := t.typeIds.insert n i, held := t.held.push held })

def named (n : String) (args : Array TyId := #[]) (held : Bool := false) : TyId × Tables := t.type (.named n args) held

/-- `raise K`: every check that names `k` needs the request that raises it. -/
def raiser (k : String) : UInt32 × Tables :=
  let (site, t) := t.named "Site"
  let (fault, t) := t.named "Fault"
  let (i, requests) := t.requests.get ⟨.str `rt.fail k, #[]⟩ fun _ =>
    { name := s!"rt.fail.{k}", params := #[site], take := #[], borrows := #[], yields := false, fails := some k
      replies := #[{ tag := "failed", payload := #[fault], kind := .fault }] }
  (i, { t with requests })

/-- `value.copy[T]`. A copy of an object can find it gone (§4.2.2); one of a text or a
container cannot. -/
def copy (a : TyId) (object : Bool) : UInt32 × Tables :=
  let (fault, t) := t.named "Fault"
  let (i, requests) := t.requests.get ⟨`value.copy, #[a]⟩ fun _ =>
    { name := "value.copy", targs := #[a], params := #[a], take := #[], borrows := #[0], yields := object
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
  deriving Inhabited

inductive Frame where
  /-- `let xs = e in ...` -/
  | bind (xs : List EVar) (e : Code)
  /-- `seq(e, ...)` -/
  | run (e : Code)
  /-- `join { defs } in ...` -/
  | defs (ds : List (Label × List JParam × Code))
  /-- `case e { tag(xs) -> ..., others }`, where every other arm leaves. -/
  | arm (e : Code) (tag : String) (xs : List EVar) (others : List (String × List EVar × Code))
  deriving Inhabited

def Frame.wrap (rest : Code) : Frame → Code
  | .bind xs e => .let_ xs e rest
  | .run e => .seq e rest
  | .defs ds => .join ds rest
  | .arm e tag xs others => .case e ((tag, xs, rest) :: others)

/-- The code of a block: its frames, the last first, around what it ends with. -/
def fold (frames : List Frame) (last : Code) : Code := frames.foldl Frame.wrap last

structure Writer where
  tables : Tables := {}
  /-- The numbers of the types met so far, so that the table is asked once for each: of the
  built-in ones by their place, of the others by the type. -/
  builtins : Array TyId := #[]
  numbers  : Std.HashMap Types.Ty TyId := {}
  /-- Names and types of the variables, by number. A name is what it is made of here, and
  whoever prints the code puts the number behind it. -/
  vars   : Array String := #[]
  types  : Array TyId := #[]
  labels : Array String := #[]
  frames : List Frame := []
  /-- The names whose values have moved. -/
  spent  : Std.HashSet EVar := {}
  /-- The first name of the block at hand. -/
  floor  : UInt32 := 0
  scopes : Nat := 0
  deriving Inhabited

/-- How a place gets its operand (`Fit.Way`). -/
inductive Way where
  /-- The place keeps it. -/
  | take (t : TyId)
  | lend (t : TyId)
  deriving Repr, Inhabited

structure Row where
  op     : Op
  args   : List Way
  result : Option TyId
  /-- It leaves with an error in every case. -/
  raises : Bool := false

namespace Writer
variable (w : Writer)

def fresh (hint : String) (t : TyId) : EVar × Writer :=
  let x := UInt32.ofNat w.vars.size
  (x, { w with vars := w.vars.push hint, types := w.types.push t })

@[inline] def push (f : Frame) : Writer := { w with frames := f :: w.frames }

/-- Runs `e`, which gives one `t`, and names the result. -/
def bind (hint : String) (t : TyId) (e : Code) : Val × Writer :=
  let (x, w) := w.fresh hint t
  ({ atom := .var x, type := t, own := w.tables.owns t }, w.push (.bind [x] e))

/-- The value can move: the block at hand made it, and it has not moved yet. -/
def movable (v : Val) : Bool :=
  v.own && match v.atom with | .var x => w.floor ≤ x && !w.spent.contains x | .lit _ => false

def spend (v : Val) : Writer :=
  match v.atom with
  | .var x => { w with spent := w.spent.insert x }
  | .lit _ => w

/-- A place that keeps a value gets a copy, or with `moves` this one, if it can move. -/
def keep (v : Val) (loc : Loc) (moves : Bool) (object : Bool := false) : Val × Writer :=
  if moves && w.movable v then (v, w.spend v) else
    -- A literal text belongs to the program and is lent like any other value.
    if !w.tables.owns v.type then (v, w) else
    let (r, tables) := w.tables.copy v.type object
    let (c, w) := { w with tables }.bind "c" v.type (.op (.ask r) [.atom v.atom] loc)
    (c, w.spend c)

/-- The operand has the type of its place, and still its value. -/
def fits (way : Way) (v : Val) : Bool :=
  (match way with | .take t | .lend t => v.type == t) &&
  match v.atom with
  | .var x => !w.spent.contains x
  | .lit _ => true

/-- The operands as the row wants them, from left to right; `none` if one does not fit. -/
def pass (loc : Loc) : List Way → List Val → Writer → Option (List Code × Writer)
  | [], [], w => some ([], w)
  | way :: ways, v :: vs, w =>
    if !w.fits way v then none
    else
      let (v, w) := match way with
        | .take _ => w.keep v loc false
        | .lend _ => (v, w)
      match pass loc ways vs w with
      | some (es, w) => some (.atom v.atom :: es, w)
      | none => none
  | _, _, _ => none

/-- An operation. Its result has a name of its own from here on. -/
def op (r : Row) (vs : List Val) (loc : Loc) (hint : String := "t") : Option (Option Val × Writer) :=
  match pass loc r.args vs w with
  | none => none
  | some (es, w) =>
    let e := Code.op r.op es loc
    match r.result with
    | none => some (none, w.push (.run e))
    | some t =>
      let (v, w) := w.bind hint t e
      some (some v, w)

/-! ### Blocks -/

/-- What stands around a block while it is written. -/
structure Outer where
  frames : List Frame
  floor  : UInt32
  deriving Inhabited

@[inline] def start : Outer × Writer :=
  ({ frames := w.frames, floor := w.floor }, { w with frames := [], floor := UInt32.ofNat w.vars.size })

/-- Ends the block with `last`, which a scope of its own surrounds: its temporaries go
here, the last made first, and the value that it gives stays. -/
def close (outer : Outer) (last : Code) : Code × Writer :=
  (.scope s!"s_{w.scopes}" (fold w.frames last),
    { w with frames := outer.frames, floor := outer.floor, scopes := w.scopes + 1 })

/-- Ends a block that gives `v` to something outside it: a variable, `return`, the place
where the arms of a branch meet. -/
def give (outer : Outer) (v : Option Val) (loc : Loc) : Code × Writer :=
  match v with
  | none => w.close outer (.values [])
  | some v =>
    let (v, w) := w.keep v loc true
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
      (v, w.spend x)
    else w.var_ name x.type e
  | .lit _ => w.var_ name x.type e

end Writer

end Check.Emit
