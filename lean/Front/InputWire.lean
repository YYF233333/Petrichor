import Front.Input
import Front.TreeWire
import Front.Wire

/-
The bytes in which a call gets what it works from: an item with the trees of its
source, the items of a cycle, or a file. `src/compiler/syntax/tree_wire.h` writes
them.

    a word    the size in bytes of the words after it
    words     all that is no tree, by the rules of Front.Wire
    trees     the parts in their order, each as `Syntax.Raw.bytes` says

The first word after the size tells whether the file has syntax errors. A part
stands only among the trees: the words say how many there are where that is not
fixed, and a tree's bytes show where it ends. Ids and tokens count from the node
of the declaration or the root of the body that the part belongs to
(`Front.PieceOk`).
-/

namespace Front.InputWire
open Types Syntax
open CoreK (Role)

/-- How a value is written: `words a` writes its words at the end of the bytes,
and `trees a` are its parts. -/
structure Form (α : Type) where
  words : α → ByteArray → ByteArray
  trees : α → List Raw

namespace Form
variable {α β : Type}

def nothing : Form α := ⟨fun _ b => b, fun _ => []⟩

def plain (c : Codec α) : Form α := ⟨c.put, fun _ => []⟩

def tree (raw : α → Raw) : Form α := ⟨fun _ b => b, fun a => [raw a]⟩

def pair (a : Form α) (b : Form β) : Form (α × β) :=
  ⟨fun p bytes => b.words p.2 (a.words p.1 bytes), fun p => a.trees p.1 ++ b.trees p.2⟩

/-- The form of `b` follows from the value of `a`. -/
def dependent {β : α → Type} (a : Form α) (b : (x : α) → Form (β x)) : Form ((x : α) × β x) :=
  ⟨fun p bytes => (b p.1).words p.2 (a.words p.1 bytes), fun p => a.trees p.1 ++ (b p.1).trees p.2⟩

def option (a : Form α) : Form (Option α) where
  words | none, b => Codec.putWord 0 b | some x, b => a.words x (Codec.putWord 1 b)
  trees | none => [] | some x => a.trees x

def list (a : Form α) : Form (List α) :=
  ⟨fun xs b => Codec.putMany a.words xs (Codec.putNat xs.length b), fun xs => xs.flatMap a.trees⟩

/-- A type whose values are written as others. -/
def as (a : Form β) (to : α → β) : Form α := ⟨fun x => a.words (to x), fun x => a.trees (to x)⟩

end Form

open Form

/-! ## The parts of a declaration -/

def typeParam : Form Syntax.TypeParam := tree Syntax.TypeParam.raw
def base : Form Extends := tree Extends.raw
def type : Form TypeExpr := tree TypeExpr.raw
def expr : Form Expr := tree Expr.raw
def block : Form Block := tree Stmt.rawPart
def params : Form Params := tree Param.rawPart
def annotation : Form Annotation := tree Annotation.raw

/-- A node, where it stands for its place alone. -/
def loc : Codec Loc :=
  (Codec.word.pair (Codec.word.pair (Codec.word.pair .bool))).iso
    (fun (id, first, stop, damaged) => ⟨id, first, stop, damaged⟩)
    (fun l => (l.id, l.first, l.stop, l.damaged)) (fun _ => rfl)

/-- How the type is given, then the tree if there is one. -/
def typing : Form Typing where
  words
    | .written _, b => Codec.putWord 0 b
    | .inferred _, b => Codec.putWord 1 b
    | .omitted param, b => loc.option.put param (Codec.putWord 2 b)
  trees | .written t => [t.raw] | .inferred e => [e.raw] | .omitted _ => []

/-- The words of a parameter: its node, its name with the token, and whether it
has a default, is written `= ...` and is the rest. -/
def paramWords : Codec (Loc × Option Ident × Bool × Bool × Bool) :=
  let ident := (Codec.word.pair .word).iso (fun (name, token) => Ident.mk name token)
    (fun i => (i.name, i.token)) (fun _ => rfl)
  loc.pair (ident.option.pair (Codec.bool.pair (Codec.bool.pair .bool)))

def param : Form Head.Param :=
  ((plain paramWords).pair (option type)).as
    fun p => ((p.loc, p.name, p.default, p.elided, p.rest), p.type)

def field : Form Syntax.Field := tree Field.raw
def accessor : Form Syntax.Accessor := tree Accessor.raw

/-- The ids and tokens in the initializer count from its own node. -/
def head : Form Head :=
  ((list typeParam).pair ((option base).pair ((list type).pair ((option type).pair ((list param).pair
    ((list field).pair ((list accessor).pair (option expr)))))))).as
    fun h => (h.typeParams, h.extends_, h.interfaces, h.type, h.params, h.fields, h.accessors, h.init)

def body : (r : Role) → Form r.Tree
  | .func | .getter => block
  | .setter => params.pair block
  | .init | .default _ => expr
  | .annotation _ => annotation

/-! ## The inputs -/

def source : (i : Item) → Form i.Source
  | .alias .. => expr
  | .const _ => option expr
  | .base _ => option base
  | .params _ => list typeParam
  | .cls _ | .iface _ => list type
  | .type .. => typing
  | .legal _ => head
  | .body b => body b.role
  | .required _ | .loaded _ => nothing

/-- For `PETRICHOR_FRONT_ITEM`. -/
def item : Form ((i : Item) × i.Source) := (plain Wire.item).dependent source

/-- For `PETRICHOR_FRONT_CYCLE`. -/
def cycle : Form (List ((i : Item) × i.Source)) := list item

def piece : Codec Out.Piece :=
  .sum [⟨Wire.declId, .decl⟩, ⟨Wire.bodyId, .body⟩] (fun | .decl d => ⟨0, d⟩ | .body b => ⟨1, b⟩)
    (by intro a; cases a <;> rfl) (by decide)

def pieceSource : (p : Out.Piece) → Form p.Source
  | .decl _ => head
  | .body b => body b.role

/-- For `PETRICHOR_FRONT_PROBE`. -/
def probe : Form ProbeInput :=
  (((plain piece).dependent pieceSource).pair (plain Codec.word)).as fun p => (⟨p.piece, p.source⟩, p.node)

def directive : Form Directive :=
  ((plain (Wire.declId.pair Codec.nat)).pair annotation).as fun d => ((d.owner, d.before), d.annotation)

/-- For `PETRICHOR_FRONT_FILE`. -/
def file : Form FileInput :=
  ((plain Codec.word).pair ((list ((plain Wire.declId).pair head)).pair
    ((list ((plain Wire.bodyId).dependent fun b => body b.role)).pair (list directive)))).as
    fun f => (f.file, f.heads, f.bodies, f.directives)

/-! ## The bytes -/

/-- What a call is given. -/
structure Given {α : Type} (form : Form α) where
  /-- The parser has reported an error in the file. -/
  errors : Bool
  value : α
  kept : ∀ r ∈ form.trees value, r.Kept errors

variable {α : Type} {form : Form α}

def Given.words (x : Given form) : ByteArray := form.words x.value (Codec.bool.put x.errors .empty)

/-- The words after their size, then the trees. -/
def bytes (ws : ByteArray) (trees : List Raw) : Bytes :=
  (Codec.putWord (.ofNat ws.size) .empty ++ ws).data.toList ++ trees.flatMap Raw.bytes

def encode (x : Given form) : ByteArray := ⟨(bytes x.words (form.trees x.value)).toArray⟩

/-! ## What a decoder owes

It gives what the bytes say, or the place of the byte at which it stopped. -/

/-- It reads back whatever has a size that one word can tell. -/
def ReadsBack (decode : ByteArray → Except Nat (Given form)) : Prop :=
  ∀ x : Given form, x.words.size < 2 ^ 32 → decode (encode x) = .ok x

/-- The trees in the bytes are those that it gives, to the last byte. -/
def RefusesTheRest (decode : ByteArray → Except Nat (Given form)) : Prop :=
  ∀ b x, decode b = .ok x → ∃ ws, b.data.toList = bytes ws (form.trees x.value)

end Front.InputWire
