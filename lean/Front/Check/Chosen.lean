module

public import Front.Decls
public import Front.Check.Entry
public import Front.Check.Shape
public import Types.Dec.Order

public section

/-
What the checker decides about an expression: how a value becomes one of another type, and which operation an operator,
a subscript or a call is on its operands.

A step leaves its decision at the node (`Got.made`, `Key.chosen`). Whoever goes through the tree again, for the value of a
constant or for the code, takes it from there and asks no judge a second time. The judges that decide are in
`Front.Check.Conv`, `Front.Check.Goal`, `Front.Check.Choice`, `Front.Check.Operator` and `Front.Check.Call`.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-! ## A value of another type -/

/-- `s ⊑ t`, in a view of the project. -/
@[expose] def Above (s t : Ty) : Prop := ∃ (v : DeclView) (Δ : Env), keeps v.hier Δ s t = true

inductive How : Ty → Ty → Type where
  | same {t : Ty} : How t t
  | up {s t : Ty} (h : Above s t) : How s t
  /-- By a row of the library. -/
  | row {s t : Ty} (r : Row [s] t) : How s t
  /-- By several rows. -/
  | rows {s t : Ty} (f : Form [s] t) : How s t
  | seq {s u t : Ty} (h : How s u) (k : How u t) : How s t
  /-- A new layer of `Option` goes around. -/
  | wrap {s t : Ty} (h : How s t) : How s (.option t)
  /-- The layer stays: `None` is `None`, and the value inside converts. -/
  | under {s t : Ty} (h : How s t) : How (.option s) (.option t)
  | result {a b e f : Ty} (h : How a b) (k : How e f) : How (.result a e) (.result b f)
  | settled {a b : Ty} (h : How a b) : How (.settled a) (.settled b)

/-! ## A value that waits for its type -/

/-- What an array literal becomes, and what that wants of its items. -/
inductive ArrayFor : Ty → Ty → Type where
  | array {t : Ty} : ArrayFor (.array t) t
  | packed {b c : Builtin} (h : b.elem? = some c) : ArrayFor (.builtin b) (.builtin c)
  | bare : ArrayFor (.builtin .bareArray) .variant

inductive DictFor : Ty → Ty → Ty → Type where
  | dict {k v : Ty} : DictFor (.dict k v) k v
  | bare : DictFor (.builtin .bareDict) .variant .variant

mutual

inductive Build : Shape → Ty → Type where
  | val {n : UInt32} {s : View} {o : Origin} {t : Ty} (h : How s.ty t) : Build (.val n s o) t
  | none {n : UInt32} {t : Ty} : Build (.none n) (.option t)
  | nil {n : UInt32} : Build (.none n) .variant
  | some {n : UInt32} {s : Shape} {t : Ty} (b : Build s t) : Build (.some n s) (.option t)
  | ok {n : UInt32} {s : Shape} {a e : Ty} (b : Build s a) : Build (.ok n s) (.result a e)
  | err {n : UInt32} {s : Shape} {a e : Ty} (b : Build s e) : Build (.err n s) (.result a e)
  | array {n : UInt32} {es : List Shape} {t e : Ty} (f : ArrayFor t e) (bs : BuildAll es e) : Build (.array n es) t
  | dict {n : UInt32} {ks vs : List Shape} {t k v : Ty} (f : DictFor t k v) (bs : BuildAll ks k) (cs : BuildAll vs v) :
      Build (.dict n ks vs) t
  /-- Its shape is inside the layers of `Option`, which go around it (§3.2.1). -/
  | wrap {s : Shape} {t : Ty} (b : Build s t) : Build s (.option t)
  /-- First what it is by itself, and that converted: a new array for a `Variant`. -/
  | then_ {s : Shape} {u t : Ty} (b : Build s u) (h : How u t) : Build s t
  /-- What is inside brings its `Some` with it: each arm of `Some(a if c else b)` is a `Some`. -/
  | lifted {n : UInt32} {s : Shape} {t : Ty} (b : Build s t) : Build (.some n s) t
  | cond {n : UInt32} {x y : Shape} {t : Ty} (a : Build x t) (b : Build y t) : Build (.cond n x y) t

inductive BuildAll : List Shape → Ty → Type where
  | nil {t : Ty} : BuildAll [] t
  | cons {s : Shape} {ss : List Shape} {t : Ty} (b : Build s t) (bs : BuildAll ss t) : BuildAll (s :: ss) t

end

/-- A value where it is wanted: what the expression gives by itself, the type that its place makes of it, and how. -/
structure Became where
  shape : Shape
  type  : View
  build : Build shape type.ty

/-! ## An operation -/

namespace Choice

/-- The conversion selected for an element, a key or a value of a batch input. -/
structure ItemConversion where
  {source target : Ty}
  form : Form [source] target

/-- An operation at types: what it wants of each operand. -/
structure Candidate where
  wants : List Ty
  gives : Ty
  form  : Form wants gives
  /-- `Entry.exact` -/
  exact : Bool := false
  /-- `Entry.own` -/
  own   : Bool := false
  /-- The types that the operands told, and what they have to be able to do. That is asked of the one
  that is chosen, so that the others report nothing. -/
  types : List Ty := []
  asks  : List Builtin.Ask := []
  items : List ItemConversion := []

/-- How each of the shapes becomes a value of its type. -/
inductive Builds : List Shape → List Ty → Type where
  | nil : Builds [] []
  | cons {s : Shape} {t : Ty} {ss : List Shape} {ts : List Ty} (b : Build s t) (bs : Builds ss ts) : Builds (s :: ss) (t :: ts)

end Choice

namespace Operator

/-- What an operation becomes on operands of these shapes. -/
structure Ready (ss : List Shape) (t : View) where
  op    : Choice.Candidate
  how   : Choice.Builds ss op.wants
  gives : op.gives = t.ty

/-- An operation on the operands as they are, or on the first one and the items of the second, with what stands
behind it. -/
inductive Use : List Shape → View → Type where
  | whole {ss : List Shape} {t : View} (r : Ready ss t) : Use ss t
  | items {x : Shape} {m : UInt32} {es more : List Shape} {t : View} (r : Ready (x :: es ++ more) t) : Use (x :: .array m es :: more) t

end Operator

/-- An operation that has been chosen, and the operands for which it was. -/
structure Chosen where
  operands : List Shape
  type     : View
  use      : Operator.Use operands type

/-- A comparison with a literal `None` or `null` tests just one operand, or none if both are absent. -/
inductive Absence where
  | known (result : Bool)
  | test (operand : UInt32) {t : Ty} (form : Form [t] (.builtin .bool))

/-- Writing a subscript either changes the container in place or produces a replacement value. -/
inductive Update (container key value : Ty) where
  | inside (put : Form [container, key, value] .void)
  | replace (put : Form [container, key, value] container)
  | readonly

/-- The two operations on the same item. Array and dictionary values can retain signal parameter names. -/
structure Element where
  {container : Ty}
  key : Ty
  {value : Ty}
  read : Form [container, key] value
  update : Update container key value
  view : Option View := none

def Element.type (e : Element) : View := e.view.getD e.value.unnamed

end Check
