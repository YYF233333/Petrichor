import Front.Check.Host

/-
The rows of Σ that the declarations of scripts have: the storage of their variables, their
entries and slots, their signals (docs/spec/08-core-contract.md §8.2.2).

A row is found by a word and the number of the declaration, and gets its name from
`Names.own` when it is new:

- `member` the storage of a variable, `static` of a static one or a constant;
- `func` the entry of a function, `new` that which creates an instance of a class;
- `call`, `get`, `set` the slot of a method or an accessor, which a call through a class or an
  interface goes to;
- `getter`, `setter` the entry of an accessor, which a static property goes to;
- `alive` whether the binding of an object still holds, `shares` whether it keeps what a property
  of an interface gives;
- `signal` the request that takes a signal from an object;
- `func.static` and `func.method` before one of `func`, `new` and `call` the request that makes a
  value of that function.

`self` is an `Unowned[C]` in a class whose values carry a holding, and so is every receiver
(§4.3.1 point 3). In Lean it has the type `unowned C`, so it cannot be kept by mistake.
-/

namespace Check.Rows
open Types CoreK Out

def key (what : Lean.Name) (d : DeclId) : Lean.Name := .num (.num what d.file.toNat) d.path.toNat

/-! ## Objects as what they are used for -/

/-- The type that a receiver has for a method of `C`. -/
def receiver (N : Names) (C : Ty) : Ty := if N.owns C then unowned C else C

/-- The object `x` as the receiver of a step for a `C`, which is its class or stands above it.
It is only lent. With `runs`, others can run while the step has it. -/
def asReceiver (N : Names) (C : Ty) (runs : Bool) (loc : Loc) (x : Any) : W (Val (receiver N C)) := do
  if h : x.1 = receiver N C then return h ▸ x.2
  let row : Row [x.1] (receiver N C) := { name := `view, op := fun _ r => pure (.view r), lent := [0], runs }
  row.run N (.cons x.2 .nil) loc "self"

/-- The same for the place of a slot, which can be a counted reference too. -/
def place (N : Names) (C : Ty) (runs : Bool) (loc : Loc) (x : Any) : W Any := do
  if x.1 = C && !(runs && N.owns C) then return x
  return ⟨_, ← asReceiver N C runs loc x⟩

/-- `self` as a value that is kept: a reference of its own (§4.3.1 point 3). -/
def hold (N : Names) (C : Ty) (loc : Loc) (x : Any) : W Any := do
  if x.1 ≠ unowned C then return x
  let row : Row [x.1] C := request N `object.hold [C] [0] { yields := true, fails := true }
  return ⟨C, ← row.run N (.cons x.2 .nil) loc "self"⟩

/-- A value of the type can have an `Array` or a `Dictionary` in it. `fuel` is for structs that hold
themselves in a `T?`. -/
def holdsContainer (N : Names) : (fuel : Nat) → Ty → Bool
  | 0, _ => true
  | _, .variant | _, .array _ | _, .dict .. | _, .builtin .bareArray | _, .builtin .bareDict => true
  | fuel + 1, .option t => holdsContainer N fuel t
  | fuel + 1, .result a e => holdsContainer N fuel a || holdsContainer N fuel e
  | fuel + 1, .record _ ts => ts.any (holdsContainer N fuel)
  | fuel + 1, t@(.struct_ ..) | fuel + 1, t@(.enum_ (.script _) _) =>
    (N.parts t.unnamed).any fun (_, ts) => ts.any fun t => holdsContainer N fuel t.ty
  | _, _ => false

/-- The value of a constant: nobody can change a container in it, however he comes by it (§3.6.3,
§4.4.1). -/
def frozen (N : Names) (loc : Loc) (x : Any) : W Any := do
  if !holdsContainer N 16 x.1 then return x
  return ⟨x.1, .ofVar' x.1 { (← (Library.value_freeze N x.1).run N (.cons x.2 .nil) loc).x with inner := true }⟩

/-! ## Storage -/

/-- `rt.binding_live.C`: the script instance that the reference was formed with is there
(§4.2.2). -/
def bindingLive (d : DeclId) (C : Ty) : Family := .mk (key `alive d) [] [C] (.builtin .bool) .read true [] [] (some "BindingTerminated")

def alive (d : DeclId) (C : Ty) : Need := .mk "" [.read (bindingLive d C) [.arg 0]] "BindingTerminated"

/-- The variable `x` of the class `c`, whose objects have the type `C`. -/
def member (x c : DeclId) (C t : Ty) : Family :=
  .mk (key `member x) [] [C] t .readWrite true [alive c C] [] (some "SlotEmpty")

def static (x : DeclId) (t : Ty) : Family := .mk (key `static x) [] [] t .readWrite true [] [] (some "SlotEmpty")

/-- `rt.shares`: the object keeps the container that it gives for the property `x` of the interface `C`.
Otherwise it gives a copy (§4.3.2 point 3). -/
def shares (N : Names) (x : DeclId) (C : Ty) {on : Ty} : Row [on] (.builtin .bool) :=
  reading N (key `shares x) fun _ => .mk (key `shares x) [] [C] (.builtin .bool) .read true [] [] (some "BindingTerminated")

def read (N : Names) (x c : DeclId) (C : Ty) (on : Any) (t : Ty) (loc : Loc) : W (Val t) := do
  let on ← place N C false loc on
  (reading (ps := [on.1]) N (key `member x) fun _ => member x c C t).run N (.cons on.2 .nil) loc

/-- What it held before goes with the statement. -/
def write (N : Names) (x c : DeclId) (C : Ty) (on : Any) {t : Ty} (v : Val t) (loc : Loc) : W Unit := do
  let on ← place N C false loc on
  let _ ← (writing (ps := [on.1]) N t fun _ => member x c C t).run N (.cons on.2 (.cons v .nil)) loc

/-- The class `C` is initialized, before its static variables or methods are used (§5.2.1). -/
def ensure (C : Ty) (N : Names) : Row [] .void :=
  request N `rt.ensure_class [C] [] { yields := true, fails := true, ctx := true, types := [C], tag := "ready" }

def readStatic (N : Names) (x : DeclId) (t : Ty) (loc : Loc) : W (Val t) :=
  (reading (ps := []) N (key `static x) fun _ => static x t).run N .nil loc

def writeStatic (N : Names) (x : DeclId) {t : Ty} (v : Val t) (loc : Loc) : W Unit := do
  let _ ← (writing (ps := []) N t fun _ => static x t).run N (.cons v .nil) loc

/-- The field `x` of a struct: a part of the value. -/
def field (S t : Ty) (x : NameId) (N : Names) : Row [S] t where
  op ps _ := do return .field ((← ps).headD 0) (N.field x)
  lent := [0]
  part := true

/-- A value of a struct, or of an enum: of the case with this name, from the parts that it is
made of. -/
def make (ps : List Ty) (t : Ty) (tag : String) : Row ps t :=
  { name := `make, op := fun _ r => pure (.make r tag), moves := true }

/-- The signal `s` of the class `C`. -/
def signal (s : DeclId) (C t : Ty) (N : Names) : Row [receiver N C] t :=
  request N (key `signal s) [] [0]

/-- An instance of the class `C`, whose variables are all still empty (§5.1.2). -/
def instance_ (C : Ty) (N : Names) : Row [] C :=
  request N `object.new [C] [] { yields := true, fails := true, types := [C], tag := "made" }

/-- The instance is complete: its fields are looked at, and it goes to the program (§5.1.2). -/
def deliver (C : Ty) (N : Names) : Row [C] C :=
  request N `object.deliver [C] [] { yields := true, fails := true } (moves := true)

/-! ## Calls -/

/-- What a function of a script takes and gives, where it is called. -/
structure Sig where
  req    : List Ty
  /-- These can be left out, the last first. -/
  opt    : List Ty := []
  rest   : Option Ty := none
  result : Ty
  deriving Inhabited

def Sig.packs (s : Sig) : Bool := !s.opt.isEmpty || s.rest.isSome

/-- How a call reaches the function. -/
inductive Way where
  /-- Its entry: of a static function, a method of a struct, a method after `super`. -/
  | entry
  /-- What the class of the receiver has in this slot of the class or interface `c`, whose
  objects have the type `C`. -/
  | slot (what : Lean.Name) (c : DeclId) (C : Ty)
  /-- What stands in the property itself as its `get` or `set`, where that is static. -/
  | accessor (what : Lean.Name)
  /-- The entry that creates an instance, which counts as no call of its own (§4.1.3). -/
  | create
  /-- The entry that gives a field its default, or a variable its first value. -/
  | default
  /-- An entry that only the program itself enters: to create an instance, to initialize a class, for
  the default of a parameter. It counts as no call either, and borrows all that it gets. -/
  | part (what : Lean.Name)
  /-- The way in for the host, which begins a run and ends it: to a method that the engine knows by its
  name, to make an object an instance of a class, and to the values that wait for the node to be ready
  (§6.3, §5.1). -/
  | host | attach | ready

def Way.key : Way → DeclId → Lean.Name
  | .entry, d => Rows.key `func d
  | .slot what .., d | .accessor what, d => Rows.key what d
  | .create, d => Rows.key `new d
  | .default, d => Rows.key `default d
  | .part what, d => Rows.key what d
  | .host, d => Rows.key `host d
  | .attach, d => Rows.key `attach d
  | .ready, d => Rows.key `ready d

/-- What enters it is no code. -/
def Way.isFinal : Way → Bool
  | .host | .attach | .ready => true
  | _ => false

/-- The contract of the function `d`, entered this way. `recv` is the type that the receiver has
there. -/
def contract (d : DeclId) (way : Way) (recv : Option Ty) (s : Sig) (N : Names) : W UInt32 := do
  let key : Emit.RowKey := ⟨way.key d, #[]⟩
  match (← get).tables.contracts.ids[key]? with
  | some i => return i
  | none =>
    let r ← N.id s.result
    let first ← frontTypes N true [] false
    let recv ← recv.toList.mapM fun t => if way.isFinal then N.id t else lentTo t
    let args ← if s.packs then (fun p => [p.sum]) <$> Packed.of N s.req s.opt s.rest
      else if way matches .part _ then s.req.mapM lentTo else N.ids s.req
    let pres ← match way with
      | .slot _ c C => Family.needs N [.mk "" [.read (.mk (Rows.key `alive c) [] [C] (.builtin .bool) .read true [] [] (some "BindingTerminated")) [.arg 1]] "BindingTerminated"]
      | _ => pure []
    modifyGet fun w =>
      let nothing := w.tables.types[r.toNat]? == some (.tuple #[])
      let (i, contracts) := w.tables.contracts.get key fun _ =>
        { name := N.row (way.key d), typeParams := #[], inputs := (first ++ recv ++ args).toArray, outputs := if nothing then #[] else #[r]
          ctxs := if way.isFinal then [.sync] else [.sync, .run], final := way.isFinal
          delta := if way.isFinal then none else some !(way matches .create | .part _), thread := none, version := none, slot := way matches .slot .., pres
          exits := if way.isFinal then #[⟨.ok⟩, ⟨.fault⟩] else #[⟨.ok⟩, ⟨.fault⟩, ⟨.stop⟩], effects := #[] }
      -- A call counts, and raises an error where there are too many (§4.1.3 point 1).
      (i, { w with tables := { w.tables with contracts }.raised "CallDepth" })
where
  /-- Of what an entry only borrows. -/
  lentTo (t : Ty) : W TyId := do
    let i ← N.id t
    if N.owns t then modifyGet fun w => let (b, tables) := w.tables.type (.borrow i) {}; (b, { w with tables }) else return i

/-- The call of the function `d`, with operands of the types `args` after the receiver, if
there is one. The entry gets its own copies of the arguments; the receiver is lent. -/
def call (d : DeclId) (way : Way) (recv : Option Ty) (s : Sig) (args : List Ty) (N : Names) : Row (recv.toList ++ args) s.result where
  lent := if way matches .part _ then List.range (recv.toList.length + args.length) else if recv.isSome then [0] else []
  ends := true
  runs := true
  before := front N true [] false
  pack := if !s.packs then none else some fun loc es => do
    let p ← Packed.of N s.req s.opt s.rest
    let n := if recv.isSome then 1 else 0
    return es.take n ++ [p.make loc (es.drop n)]
  op _ _ := .via <$> contract d way recv s N

/-! ## Functions as values (§3.3 point 3)

Taking one runs nothing. Who calls it later goes to the entry or the slot by its contract. -/

/-- The static function `d`, or `C.new`: one value, however often it is taken (§4.2.3 point 3). -/
def function (d : DeclId) (way : Way) (s : Sig) (F : Ty) (N : Names) : Row [] F :=
  request N (`func.static ++ way.key d) [] [] { tag := "made" } (text := fun _ => "func.static." ++ N.row (way.key d))
    (enters := some do let _ ← contract d way none s N; return N.row (way.key d))

/-- The method `d` of an object, which has it in the slot of the class or interface `c`, whose
objects have the type `C`: one value for each object and what stands in its slot. It does not
keep the object (§4.2.3 point 1). -/
def method (d c : DeclId) (C : Ty) (s : Sig) (F : Ty) (N : Names) : Row [receiver N C] F :=
  let way : Way := .slot `call c C
  request N (`func.method ++ way.key d) [] [0] { tag := "made" } (needs := fun _ => [alive c C]) (text := fun _ => "func.method." ++ N.row (way.key d))
    (enters := some do let _ ← contract d way (some (receiver N C)) s N; return N.row (way.key d))

/-- A function value of its own each time: of the entry `name`, whose first operands it keeps, values
of the types `ps`, and lends to each call (§4.2.3 point 4). -/
def closure (key : Lean.Name) (name : String) (ps : List Ty) (F : Ty) (N : Names) : Row ps F :=
  request N (`func.new ++ key) [] [] { tag := "made" } (text := fun _ => "func.new." ++ name) (enters := some (pure name))

end Check.Rows
