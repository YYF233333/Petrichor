/-
Run-time values, and what Σ④'s primitives give on them.

The admission check reads the table too: a fact on literals alone is decided by
evaluating its primitive (`Fact.ground`).
-/
import CoreK.Syntax

namespace CoreK

/-- The three types of text. -/
inductive TextKind where
  | string | name | path
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A value is read by its type, which gives a sum's payload its arity. A closed
enum is a sum without payloads: its tag is the first name of its number, so
that two names of one number are one value. An open enum is its number, an
`int`. Values with an identity are that
identity alone: what an array, a dictionary, a
function value or a signal holds is in slots and with the host. -/
inductive Value where
  | int (v : Int64)
  | bool (b : Bool)
  | obj (id : UInt64)
  /-- A reference of a `bound` class: the object and the binding it was formed
  with (§8.2.2). -/
  | bound (id : UInt64) (b : Nat)
  | fault (n : Nat)
  | reason (n : Nat)
  | site
  | ticket (n : Nat)
  /-- An execution context: `sync(i)` or `run(t)` (§8.2.1 point 6). -/
  | ctx (c : ExecCtx) (n : Nat)
  /-- The value of the empty product type `()`, which a zero-argument
  signal's ticket resumes with. -/
  | unit
  | empty
  | full (v : Value)
  /-- By the bits of its IEEE 754 binary64 form. -/
  | float (bits : UInt64)
  | text (k : TextKind) (s : String)
  /-- An array, dictionary, packed array, function value, signal or task. -/
  | handle (id : Nat)
  /-- A value the engine lays out and gives no identity (`Vector2`, `RID`), by its words. -/
  | engine (type : String) (words : List UInt64)
  /-- A product is its items in turn, closed by `unit`: `(a, b)` is `pair a (pair b unit)`. -/
  | pair (head tail : Value)
  /-- A sum, `T?` included: the tag and the product of its payload. -/
  | arm (tag : String) (payload : Value)
  /-- A `Variant` that holds `v`; `NIL` holds `unit`. An enum number in it is an `int`. -/
  | variant (v : Value)
  /-- `Seg[W]`: a product of any number of `W`s. -/
  | seg (items : Value)
  /-- `Type[T]`, by `T`'s text without type parameters. -/
  | type (text : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The object of this id is `RefCounted`: the engine sets the top bit of its id
(core/object/object.h:884-888; 6b1d992). -/
def isCounted (id : UInt64) : Bool := 0x8000000000000000 ≤ id

/-- What the value has to release when it is held, each as itself: a `RefCounted`
object, a text, whatever has an identity and is no object, and a `Variant`
and a `Seg` whole, which one request releases. Any other object is released by nobody, so
a `Node` seen as an `Object` comes with nothing here, though its type carries a
holding. A value of parts has what its parts have. -/
def Value.tokens : Value → List Value
  | .obj o | .bound o _ => if isCounted o then [.obj o] else []
  | .text k s => [.text k s]
  | .handle n => [.handle n]
  | .variant v => [.variant v]
  | .seg v => [.seg v]
  | .full v | .arm _ v => v.tokens
  | .pair a b => a.tokens ++ b.tokens
  | _ => []

/-- The product of `vs`. -/
def Value.product : List Value → Value
  | [] => .unit
  | v :: vs => .pair v (product vs)

/-- The items of a product. -/
def Value.items : Value → List Value
  | .pair v w => v :: w.items
  | _ => []

/-- The object alone, without the binding a reference carries. -/
def Value.unbind : Value → Value
  | .bound o _ => .obj o
  | v => v

def Lit.value : Lit → Option Value
  | .int v => some (.int v)
  | .bool b => some (.bool b)
  | .loc _ => some .site
  | .float b => some (.float b)
  | .str s => some (.text .string s)
  | .name s => some (.text .name s)
  | .path s => some (.text .path s)
  | .none => Option.none

def Prim.eval : Prim → List Value → Option Value
  | .addInt, [.int a, .int b] => some (.int (a + b))
  | .subInt, [.int a, .int b] => some (.int (a - b))
  | .mulInt, [.int a, .int b] => some (.int (a * b))
  | .negInt, [.int a] => some (.int (-a))
  | .divInt, [.int a, .int b] => some (.int (a / b))
  | .modInt, [.int a, .int b] => some (.int (a % b))
  | .eqInt, [.int a, .int b] => some (.bool (a == b))
  | .ltInt, [.int a, .int b] => some (.bool (a < b))
  | .leInt, [.int a, .int b] => some (.bool (a ≤ b))
  | .notBool, [.bool a] => some (.bool !a)
  | .eqBool, [.bool a, .bool b] => some (.bool (a == b))
  | .divisorOk, [.int b] => some (.bool (b != 0))
  | .depthOk, [.int d] => some (.bool (d < 1024))
  | .isRun, [.ctx c _] => some (.bool (c == .run))
  | _, _ => none

/-- The precondition of `q` holds of its operands `vs`. Outside it `q` still
has a value (`divInt a 0 = 0`), which no run may use. -/
def Prim.holds (q : Prim) (vs : List Value) : Bool :=
  match q.pre with
  | none => true
  | some pr => pr.check.eval (pr.args.map fun k => vs.getD k default) == some (.bool true)

end CoreK
