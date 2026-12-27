module

public import Front.Check.Form
public import Front.Values

public section

/-
What computing with constants gives (docs/spec 03 §3.6.3), before it is known how a single row
is computed (`Front.Check.FoldRow`) and how rows are put together (`Front.Check.Fold`).

**How a value is written.** A `ConstVal` stands for a value of the type that the form says, and
there is one way to write each: an `int` is `.int`, a `float` `.float` with its bits, a plain
enum `.enum_`, an array `.array` with its items, a dictionary `.dict` with its entries in order.
Containers also record their native tags when a bare view or a Variant no longer tells them.
A math value is `.parts` with its
`Front.storedMembers`, a packed array `.parts` with its items, and a `Variant` is the value in
it, where `NIL` is `.none` and a plain enum is its number. `.later` is a value that only
loading the script gives.
-/

namespace Check
open Types
open Front (ConstVal)

/-- Why there is no value now. -/
inductive Stop where
  /-- It raises this program error, whatever is loaded: a kind of §4.1.3, as `raise` in a form
  and the checks of src/ops/methods.txt name it. -/
  | fails (kind : String)
  /-- Only loading tells what it gives, and whether it fails. -/
  | later
  /-- It could be known now, but this row is not computed here. -/
  | missing (row : Lean.Name)
  /-- The solver must first settle the number of this enum case. -/
  | pending (branch : DeclId)
  deriving DecidableEq, Repr, Inhabited

inductive Folded where
  | known (v : ConstVal)
  | not (why : Stop)
  /-- It runs code of the program or of the engine, so it is no constant. -/
  | never
  deriving Inhabited

end Check
