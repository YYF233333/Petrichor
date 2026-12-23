import Front.InputWire
import Front.TreeDecode

/-
From the bytes of Front.InputWire back to what a call gets. The trees behind the
words are read first, to the end. A `Get` takes from both what its form put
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

/-- Where the words begin, and the place after them. -/
def wordsAt (bytes : ByteArray) : Except Nat (Nat × Nat) :=
  match Read.word bytes 0 with
  | .refused place => .error place
  | .ok size next =>
    let stop := next + size.toNat
    if stop ≤ bytes.size then .ok (next, stop) else .error 0

/-! ## Forms -/

/-- Takes a value from the words at a place in the bytes, and from the front of
the trees. -/
def Get (α : Type) : Type := ByteArray → Nat → List Raw → Option (α × Nat × List Raw)

namespace Get
variable {α β : Type}

def nothing (a : α) : Get α := fun _ i rs => some (a, i, rs)

/-- Words alone. -/
def words (r : Read α) : Get α := fun b i rs =>
  match r b i with
  | .ok a next => some (a, next, rs)
  | .refused _ => none

def plain (c : Codec α) : Get α := words c.get

def tree (of? : Raw → Option α) : Get α
  | _, i, r :: rs => (of? r).map (·, i, rs)
  | _, _, [] => none

def map (a : Get α) (f : α → β) : Get β := fun b i rs => (a b i rs).map fun (a, r) => (f a, r)

def dependent {β : α → Type} (x : Get α) (y : (a : α) → Get (β a)) : Get ((a : α) × β a) := fun b i rs =>
  (x b i rs).bind fun (a, i, rs) => (y a b i rs).map fun (c, r) => (⟨a, c⟩, r)

def pair (x : Get α) (y : Get β) : Get (α × β) := fun b i rs =>
  (x b i rs).bind fun (a, i, rs) => (y b i rs).map fun (c, r) => ((a, c), r)

/-- What follows a word depends on it. -/
def tagged (of : UInt32 → Get α) : Get α := fun b i rs =>
  (words Read.word b i rs).bind fun (k, i, rs) => of k b i rs

def refuse : Get α := fun _ _ _ => none

def option (x : Get α) : Get (Option α) := tagged fun
  | 0 => nothing none
  | 1 => x.map some
  | _ => refuse

/-- `n` more, after those in `done`, the last one first. -/
def many (x : Get α) : Nat → List α → Get (List α)
  | 0, done => nothing done.reverse
  | n + 1, done => fun b i rs => (x b i rs).bind fun (a, i, rs) => many x n (a :: done) b i rs

def list (x : Get α) : Get (List α) := fun b i rs => (plain Codec.nat b i rs).bind fun (n, i, rs) => many x n [] b i rs

def typeParam : Get Syntax.TypeParam := tree Syntax.TypeParam.ofRaw?
def base : Get Extends := tree Extends.ofRaw?
def type : Get TypeExpr := tree TypeExpr.ofRaw?
def expr : Get Expr := tree Expr.ofRaw?
def block : Get Block := tree Stmt.partOfRaw?
def params : Get Params := tree Param.partOfRaw?
def annotation : Get Annotation := tree Annotation.ofRaw?

def typing : Get Typing := tagged fun
  | 0 => type.map .written
  | 1 => expr.map .inferred
  | 2 => (plain loc.option).map .omitted
  | _ => refuse

def param : Get Head.Param :=
  ((plain paramWords).pair (option type)).map
    fun ((loc, name, default, elided, rest), type) => { loc, name, type, default, elided, rest }

def field : Get Syntax.Field := tree Field.ofRaw?
def accessor : Get Syntax.Accessor := tree Accessor.ofRaw?

def head : Get Head :=
  ((list typeParam).pair ((option base).pair ((list type).pair ((option type).pair ((list param).pair
    ((list field).pair ((list accessor).pair (option expr)))))))).map
    fun (typeParams, extends_, interfaces, type, params, fields, accessors, init) =>
      { typeParams, extends_, interfaces, type, params, fields, accessors, init }

def body : (r : Role) → Get r.Tree
  | .func | .getter => block
  | .setter => params.pair block
  | .init | .default _ => expr
  | .annotation _ => annotation

def source : (i : Item) → Get i.Source
  | .alias .. => expr
  | .const _ => option expr
  | .base _ => option base
  | .params _ => list typeParam
  | .cls _ | .iface _ => list type
  | .type .. => typing
  | .legal _ => head
  | .body b => body b.role
  | .required _ | .loaded _ => nothing ()

def item : Get ((i : Item) × i.Source) := (plain Wire.item).dependent source

def cycle : Get (List ((i : Item) × i.Source)) := list item

def pieceSource : (p : Out.Piece) → Get p.Source
  | .decl _ => head
  | .body b => body b.role

def probe : Get ProbeInput :=
  (((plain Wire.piece).dependent pieceSource).pair (plain Codec.word)).map
    fun (⟨piece, source⟩, node) => { piece, source, node }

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
to be such, their end where only the whole of them is not. It gives back what
`encode` was given (`read_encode`), and the trees of the value are those in the
bytes, to the last one, and keep to the conditions (`read_only`, both in
Front.Proof.InputDecode). -/
def read {α : Type} (get : Get α) (bytes : ByteArray) : Except Nat (Bool × α) := do
  let (first, stop) ← wordsAt bytes
  let trees ← readTrees bytes bytes.size stop
  match Get.plain Codec.bool bytes first trees with
  | none => throw stop
  | some (errors, i, trees) =>
    unless trees.all fun r => (r.check errors 0).isSome do throw bytes.size
    match get bytes i trees with
    | some (value, next, []) => if next = stop then return (errors, value) else throw stop
    | _ => throw bytes.size

end Front.InputWire
