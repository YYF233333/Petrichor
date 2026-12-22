import Types
import CoreK.Syntax

/-
What an operation of the language becomes: Core-E with places for the operands.

tests/core-e/pending/methods.txt says it for every operator, conversion, method and
function in this notation, and `Front.Check.Builtin` holds those lines as data. An
operation that a script or the engine declares has a form too, with one step in it.
Whatever is done with an operation goes over its form: `Front.Check.Emit` puts the
operands in, and `Front.Check.Const` computes it for constants. So a constant is
what the same code gives when it runs (§3.6.3 point 2).
-/

namespace Check
open Types

inductive Form where
  /-- `#i`: the operand, evaluated before anything else runs. -/
  | arg (i : Nat)
  /-- What the arms around have bound, the outermost first. -/
  | bound (i : Nat)
  | lit (l : CoreK.Lit)
  /-- A primitive of Σ④ by its name, `addInt`. -/
  | prim (name : String) (es : List Form)
  /-- A read or a write of a storage family at types, `array.at[T]`. -/
  | load (row : String) (types : List View) (es : List Form)
  | store (row : String) (types : List View) (es : List Form)
  /-- A request, `text.concat`. -/
  | ask (row : String) (types : List View) (es : List Form)
  /-- An entry of the library, `array.map`. The context and the descriptions of
  the types go before the operands. -/
  | direct (entry : String) (types : List View) (es : List Form)
  /-- Calls the function value `f`. -/
  | value (f : Form) (es : List Form)
  | case (e : Form) (arms : List (String × Nat × Form))
  /-- A value of a product, or with `tag` of a sum or an `Option`. -/
  | make (type : View) (tag : String) (es : List Form)
  | field (e : Form) (name : NameId)
  /-- The same value at a type above its own. -/
  | view (type : View) (e : Form)
  /-- A holding of its own. Nothing where the type carries none. -/
  | copy (e : Form)
  | seq (a b : Form)
  /-- The program error `kind`, with a message of the program's own if `text`. -/
  | raise (kind : String) (text : Option Form)
  deriving Inhabited

/-- `if e: a else: b`. -/
def Form.if_ (e a b : Form) : Form := .case e [("true", 0, a), ("false", 0, b)]

end Check
