import Front.InputWire
import Front.TreeDecode

/-
From the bytes of Front.InputWire back to what a call gets. The words are read
first, then every tree to the end. A `Get` takes from both what its form put
there.
-/

namespace Front.InputWire
open Types Syntax
open CoreK (Role)

/-! ## Words and trees -/

/-- The trees from a place on, to the end. -/
def readTrees (bytes : ByteArray) : Nat → Nat → Except Nat (List Raw)
  | 0, place => if place = bytes.size then .ok [] else .error place
  | n + 1, place =>
    if place = bytes.size then .ok [] else
    match Raw.read bytes.size bytes place with
    | .refused place => .error place
    | .ok r next => return r :: (← readTrees bytes n next)

/-- The words, and the place after them. -/
def readWords (bytes : ByteArray) : Except Nat (Words × Nat) :=
  match Read.word bytes 0 with
  | .refused place => .error place
  | .ok size next =>
    let stop := next + size.toNat
    if size % 4 = 0 && stop ≤ bytes.size then .ok (Codec.ofLe (bytes.extract next stop).data.toList, stop)
    else .error 0

/-! ## Forms -/

/-- Takes a value from the front of the words and the trees. -/
def Get (α : Type) : Type := Words → List Raw → Option (α × Words × List Raw)

namespace Get
variable {α β : Type}

def nothing (a : α) : Get α := fun ws rs => some (a, ws, rs)

def plain (c : Codec α) : Get α := fun ws rs => (c.get ws).map fun (a, ws) => (a, ws, rs)

def tree (of? : Raw → Option α) : Get α
  | ws, r :: rs => (of? r).map (·, ws, rs)
  | _, [] => none

def map (a : Get α) (f : α → β) : Get β := fun ws rs => (a ws rs).map fun (a, r) => (f a, r)

def dependent {β : α → Type} (a : Get α) (b : (x : α) → Get (β x)) : Get ((x : α) × β x) := fun ws rs =>
  (a ws rs).bind fun (x, ws, rs) => (b x ws rs).map fun (y, r) => (⟨x, y⟩, r)

def pair (a : Get α) (b : Get β) : Get (α × β) := fun ws rs =>
  (a ws rs).bind fun (x, ws, rs) => (b ws rs).map fun (y, r) => ((x, y), r)

def option (a : Get α) : Get (Option α)
  | 0 :: ws, rs => some (none, ws, rs)
  | 1 :: ws, rs => (a ws rs).map fun (x, r) => (some x, r)
  | _, _ => none

def many (a : Get α) : Nat → Get (List α)
  | 0, ws, rs => some ([], ws, rs)
  | n + 1, ws, rs => (a ws rs).bind fun (x, ws, rs) => (many a n ws rs).map fun (xs, r) => (x :: xs, r)

def list (a : Get α) : Get (List α) := fun ws rs => (Codec.nat.get ws).bind fun (n, ws) => many a n ws rs

def typeParam : Get Syntax.TypeParam := tree Syntax.TypeParam.ofRaw?
def base : Get Extends := tree Extends.ofRaw?
def type : Get TypeExpr := tree TypeExpr.ofRaw?
def expr : Get Expr := tree Expr.ofRaw?
def block : Get Block := tree Stmt.partOfRaw?
def params : Get Params := tree Param.partOfRaw?
def annotation : Get Annotation := tree Annotation.ofRaw?

def typing : Get Typing
  | 0 :: ws, rs => type.map .written ws rs
  | 1 :: ws, rs => expr.map .inferred ws rs
  | 2 :: ws, rs => some (.omitted, ws, rs)
  | _, _ => none

def head : Get Head :=
  ((list typeParam).pair ((option base).pair ((list type).pair (list (option type))))).map
    fun (typeParams, extends_, interfaces, types) => { typeParams, extends_, interfaces, types }

def body : (r : Role) → Get r.Tree
  | .func | .getter => block
  | .setter => params.pair block
  | .init | .default _ => expr
  | .annotation _ => annotation

def source : (i : Item) → Get i.Source
  | .alias .. | .const _ => expr
  | .base _ => option base
  | .params _ => list typeParam
  | .cls _ | .iface _ => list type
  | .type .. => typing
  | .legal _ => head
  | .body b => body b.role
  | .required _ | .loaded _ => nothing ()

def item : Get ((i : Item) × i.Source) := (plain Wire.item).dependent source

def cycle : Get (List ((i : Item) × i.Source)) := list item

def directive : Get Directive :=
  ((plain (Wire.declId.pair Codec.nat)).pair annotation).map
    fun ((owner, before), annotation) => { owner, before, annotation }

def file : Get FileInput :=
  ((plain Codec.word).pair ((list ((plain Wire.declId).pair head)).pair
    ((list ((plain Wire.bodyId).dependent fun b => body b.role)).pair (list directive)))).map
    fun (file, heads, bodies, directives) => { file, heads, bodies, directives }

end Get

/-! ## Inputs -/

/-- Whether the file has errors, and the value; or the place where the bytes stop
to be such, their end where only the whole of them is not. -/
def read {α : Type} (get : Get α) (bytes : ByteArray) : Except Nat (Bool × α) := do
  let (ws, place) ← readWords bytes
  let trees ← readTrees bytes bytes.size place
  let some (errors, ws) := Codec.bool.get ws | throw place
  unless trees.all fun r => (r.check errors 0).isSome do throw bytes.size
  match get ws trees with
  | some (value, [], []) => return (errors, value)
  | _ => throw bytes.size

end Front.InputWire
