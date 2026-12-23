import Front.Check.Form

/-
What computing with constants gives (docs/spec 03 §3.6.3), before it is known how a single row
is computed (`Front.Check.FoldRow`) and how rows are put together (`Front.Check.Fold`).

**How a value is written.** A `ConstVal` stands for a value of the type that the form says, and
there is one way to write each: an `int` is `.int`, a `float` `.float` with its bits, a plain
enum `.enum_`, an `Array[T]` or a bare `Array` `.array none` with its items, a dictionary
`.dict none` with its entries in their order, a math value `.parts` with its
`Front.storedMembers`, a packed array `.parts` with its items, and a `Variant` is the value in
it, where `NIL` is `.none` and a plain enum is its number. `.later` is a value that only
loading the script gives.
-/

namespace Check
open Types
open Front (ConstVal)

/-! ## How much is known -/

mutual

/-- `w` is `v`, where `later` in `v` can be anything. -/
inductive Early : ConstVal → ConstVal → Prop where
  | later {v : ConstVal} : Early .later v
  | same {v : ConstVal} : Early v v
  | some {v w : ConstVal} (h : Early v w) : Early (.some v) (.some w)
  | ok {v w : ConstVal} (h : Early v w) : Early (.ok v) (.ok w)
  | err {v w : ConstVal} (h : Early v w) : Early (.err v) (.err w)
  | fields {d : DeclId} {vs ws : List ConstVal} (h : EarlyAll vs ws) : Early (.fields d vs) (.fields d ws)
  | array {o : Option View} {vs ws : List ConstVal} (h : EarlyAll vs ws) : Early (.array o vs) (.array o ws)
  | dict {o : Option (View × View)} {vs ws : List (ConstVal × ConstVal)} (h : EarlyPairs vs ws) : Early (.dict o vs) (.dict o ws)
  | parts {t : Builtin} {vs ws : List ConstVal} (h : EarlyAll vs ws) : Early (.parts t vs) (.parts t ws)

inductive EarlyAll : List ConstVal → List ConstVal → Prop where
  | nil : EarlyAll [] []
  | cons {v w : ConstVal} {vs ws : List ConstVal} (h : Early v w) (hs : EarlyAll vs ws) : EarlyAll (v :: vs) (w :: ws)

inductive EarlyPairs : List (ConstVal × ConstVal) → List (ConstVal × ConstVal) → Prop where
  | nil : EarlyPairs [] []
  | cons {k l v w : ConstVal} {vs ws : List (ConstVal × ConstVal)} (h : Early k l) (g : Early v w) (hs : EarlyPairs vs ws) :
      EarlyPairs ((k, v) :: vs) ((l, w) :: ws)

end

/-! ## What a computation gives -/

/-- Why there is no value now. -/
inductive Stop where
  /-- It raises this program error, whatever is loaded: a kind of §4.1.3, as `raise` in a form
  and the checks of tests/core-e/pending/methods.txt name it. -/
  | fails (kind : String)
  /-- Only loading tells what it gives, and whether it fails. -/
  | later
  /-- It could be known now, but this row is not computed here. -/
  | missing (row : Lean.Name)
  deriving DecidableEq, Repr, Inhabited

/-- What is said before the script is loaded holds once it is: a value stays, and so does a
certain failure, with its error. -/
inductive Stop.Le {α : Type} (R : α → α → Prop) : Except Stop α → Except Stop α → Prop where
  | known {a b : α} (h : R a b) : Stop.Le R (.ok a) (.ok b)
  | fails {k : String} : Stop.Le R (.error (.fails k)) (.error (.fails k))
  | later {b : Except Stop α} : Stop.Le R (.error .later) b
  | missing {r : Lean.Name} {b : Except Stop α} : Stop.Le R (.error (.missing r)) b

theorem Stop.Le.bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop} {a b : Except Stop α} (h : Stop.Le R a b) {f g : α → Except Stop β}
    (k : ∀ x y, R x y → Stop.Le S (f x) (g y)) : Stop.Le S (a >>= f) (b >>= g) := by
  cases h with
  | known h => exact k _ _ h
  | fails => exact .fails
  | later => exact .later
  | missing => exact .missing

inductive Folded where
  | known (v : ConstVal)
  | not (why : Stop)
  /-- It runs code of the program or of the engine, so it is no constant. -/
  | never
  deriving Inhabited

/-- What is said of a constant before the script is loaded holds once it is. -/
inductive Folded.Le : Folded → Folded → Prop where
  | never : Folded.Le .never .never
  | known {v w : ConstVal} (h : Early v w) : Folded.Le (.known v) (.known w)
  | fails {k : String} : Folded.Le (.not (.fails k)) (.not (.fails k))
  | later {b : Folded} (h : b ≠ .never) : Folded.Le (.not .later) b
  | missing {r : Lean.Name} {b : Folded} (h : b ≠ .never) : Folded.Le (.not (.missing r)) b

end Check
