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
- `alive` whether the binding of an object still holds;
- `signal` the request that takes a signal from an object.

`self` is an `Unowned[C]` in a class whose values carry a holding, and so is every receiver
(§4.3.1 point 3). In Lean it has the type `unowned C`, so it cannot be kept by mistake.
-/

namespace Check.Rows
open Types CoreK Out

def key (what : Lean.Name) (d : DeclId) : Lean.Name := .num (.num what d.file.toNat) d.path.toNat

/-! ## Objects as what they are used for -/

/-- The type that a receiver has for a method of `C`. -/
def receiver (N : Names) (C : Ty) : Ty := if N.owns C then unowned C else C

/-- The object `x` as a `C`, which is its class or stands above it, for a step that has it as a
receiver or as the place of a slot. It is only lent. With `runs`, others can run while the
step has it. -/
def place (N : Names) (C : Ty) (runs : Bool) (loc : Loc) (x : Any) : W Any := do
  if x.1 = C && !(runs && N.owns C) then return x
  if x.1 = unowned C then return x
  let r := receiver N C
  let row : Row [x.1] r := { name := `view, op := fun _ r => pure (.view r), lent := [0], runs }
  return ⟨r, ← row.run N (.cons x.2 .nil) loc "self"⟩

/-- `self` as a value that is kept: a reference of its own (§4.3.1 point 3). -/
def hold (N : Names) (C : Ty) (loc : Loc) (x : Any) : W Any := do
  if x.1 ≠ unowned C then return x
  let row : Row [x.1] C := request N `object.hold [C] [0] { yields := true, fails := true }
  return ⟨C, ← row.run N (.cons x.2 .nil) loc "self"⟩

/-! ## Storage -/

/-- `rt.binding_live.C`: the script instance that the reference was formed with is there
(§4.2.2). -/
def alive (d : DeclId) (C : Ty) : Need :=
  .mk "" [.read (.mk (key `alive d) [] [C] (.builtin .bool) .read true [] [] (some "BindingTerminated")) [.arg 0]] "BindingTerminated"

/-- The variable `x` of the class `c`, whose objects have the type `C`. -/
def member (x c : DeclId) (C t : Ty) : Family :=
  .mk (key `member x) [] [C] t .readWrite true [alive c C] [] (some "SlotEmpty")

def static (x : DeclId) (t : Ty) : Family := .mk (key `static x) [] [] t .readWrite true [] [] (some "SlotEmpty")

/-- What is known before the program runs, and nothing writes. -/
def constant (x : DeclId) (t : Ty) : Family := .mk (key `static x) [] [] t .read true [] [] (some "SlotEmpty")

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

def readConstant (N : Names) (x : DeclId) (t : Ty) (loc : Loc) : W (Val t) :=
  (reading (ps := []) N (key `static x) fun _ => constant x t).run N .nil loc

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
  /-- The entry that creates an instance, which counts as no call of its own (§4.1.3). -/
  | create
  /-- The entry that gives a field its default. -/
  | default

def Way.key : Way → DeclId → Lean.Name
  | .entry, d => Rows.key `func d
  | .slot what .., d => Rows.key what d
  | .create, d => Rows.key `new d
  | .default, d => Rows.key `default d

/-- The call of the function `d`, with operands of the types `args` after the receiver, if
there is one. The entry gets its own copies of the arguments; the receiver is lent. -/
def call (d : DeclId) (way : Way) (recv : Option Ty) (s : Sig) (args : List Ty) (N : Names) : Row (recv.toList ++ args) s.result where
  lent := if recv.isSome then [0] else []
  ends := true
  runs := true
  before := front N true [] false
  pack := if !s.packs then none else some fun loc es => do
    let p ← Packed.of N s.req s.opt s.rest
    let n := if recv.isSome then 1 else 0
    return es.take n ++ [p.make loc (es.drop n)]
  op _ r := do
    let key : Emit.RowKey := ⟨way.key d, #[]⟩
    match (← get).tables.contracts.ids[key]? with
    | some i => return .via i
    | none =>
      let first ← frontTypes N true [] false
      let recv ← recv.toList.mapM fun t => do
        let i ← N.id t
        if N.owns t then modifyGet fun w => let (b, tables) := w.tables.type (.borrow i) {}; (b, { w with tables }) else pure i
      let args ← if s.packs then (fun p => [p.sum]) <$> Packed.of N s.req s.opt s.rest else N.ids s.req
      let pres ← match way with
        | .slot _ c C => Family.needs N [.mk "" [.read (.mk (Rows.key `alive c) [] [C] (.builtin .bool) .read true [] [] (some "BindingTerminated")) [.arg 1]] "BindingTerminated"]
        | _ => pure []
      modifyGet fun w =>
        let nothing := w.tables.types[r.toNat]? == some (.tuple #[])
        let (i, contracts) := w.tables.contracts.get key fun _ =>
          { name := N.row (way.key d), typeParams := #[], inputs := (first ++ recv ++ args).toArray, outputs := if nothing then #[] else #[r]
            delta := some !(way matches .create), thread := none, version := none, slot := way matches .slot .., pres
            exits := #[⟨.ok⟩, ⟨.fault⟩, ⟨.stop⟩], effects := #[] }
        -- A call counts, and raises an error where there are too many (§4.1.3 point 1).
        (.via i, { w with tables := { w.tables with contracts }.raised "CallDepth" })

end Check.Rows
