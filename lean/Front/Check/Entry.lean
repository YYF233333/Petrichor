import Front.Check.Form

/-
What is known of an operation that the language or the engine has: which types it takes and
gives, and what it becomes. `Language.Table`, which src/compiler/language_gen.py makes of
tests/core-e/pending/methods.txt, has one entry for each form there that a script can read;
`Front.Check.Common` has the others, `Front.Check.Host` those of the engine's API, and
`Front.Check.Lookup` finds them.
-/

namespace Check.Builtin
open Types

/-! ## Bare containers

A row takes an `Array[T]`. A bare array is handed to it as an `Array[Variant]`, which is only
a borrow of it, and what such a row makes of a bare one becomes bare again with its holding.

docs/spec/08 does not name these two steps yet, `op[view &Array[Variant]]` of an `Array` and
`op[view Array]` of an `Array[Variant]`, and the same for dictionaries. `Check.Fit` takes them. -/

/-- A borrow of the value, seen as a `t`. -/
def borrowedAs {s t : Ty} : Row [s] t where
  name := `view
  lent := [0]
  loads := true
  op _ r := do
    let b ← modifyGet fun w => let (b, tables) := w.tables.type (.borrow r) {}; (b, { w with tables })
    return .view b

def sameAs {s t : Ty} : Row [s] t := { name := `view, op := fun _ r => pure (.view r), moves := true }

def asArray (_ : Names) : Row [.builtin .bareArray] (.array .variant) := borrowedAs
def asDictionary (_ : Names) : Row [.builtin .bareDict] (.dict .variant .variant) := borrowedAs
def bareArray (_ : Names) : Row [.array .variant] (.builtin .bareArray) := sameAs
def bareDictionary (_ : Names) : Row [.dict .variant .variant] (.builtin .bareDict) := sameAs

/-- What an entry asks of its type variables, beside the types of its operands. A variable is
said by its place. -/
inductive Ask where
  /-- `Array[T].sort` asks for `Ord` (§2.7.1). -/
  | has (var : Nat) (ability : Cap)
  /-- `Array[T].find(S)`: an `S` compares with a `T`, and of an array written there each item
  does (§3.2.4). -/
  | equals (a b : Nat)
  /-- `Array[T].append_array(Array[S])`: each item converts from `S` to `T`; of a bare array
  each is tested when it runs (§3.5.2 point 2). -/
  | into (a b : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The types of `given` arguments. With `rest`, the last parameter takes any number. -/
def spread (rest : Bool) (params : List Ty) (given : Nat) : List Ty :=
  params.take given ++ if rest then List.replicate (given - params.length) (params.getLast?.getD .void) else []

/-- An operand that no argument gives. It stands after the receiver, and calls fill it in. -/
inductive Extra where
  /-- The object whose code the call is in, which `t.detach()` cannot do without (§3.4.2). -/
  | self
  /-- The same, or None where there is none. -/
  | selfOrNone
  deriving DecidableEq, Repr, Inhabited

/-- What the types of the operands do not tell a lookup. -/
structure Around where
  /-- The class of `self`, if the code is that of an object. -/
  self   : Option Ty := none
  /-- The type of the only argument, where no type variable can stand for what it says: of
  the signal in `Task.of(s)`, and of the array in `f.callv(xs)`. -/
  argument : Option Ty := none
  /-- The names of the fields of the record that a signal of several values gives (§3.4.3). -/
  names : List NameId := []
  /-- What the project says of the result: the class at a path, what `@parent` promises, what a
  resource file holds, the class that `find_children` names (§6.6, §6.2). -/
  wanted : Option Ty := none

structure Entry where
  /-- How many type variables it has, those of the receiver first. -/
  vars : Nat := 0
  /-- The variables that the type of the receiver settles; `none` if it has no such method, as
  `flatten` of an `int?`. -/
  known : Ty → Option (List Ty) := fun _ => some []
  /-- The type of the receiver, if there is one, and of the operand that `extra` tells of. -/
  receiver : List Ty → List Ty := fun _ => []
  extra : Option Extra := none
  /-- Without the receiver. -/
  params : List Ty → List Ty
  /-- The last parameter takes any number of arguments. -/
  rest : Bool := false
  /-- How many arguments have to be given. -/
  least : Nat
  result : List Ty → Ty
  asks : List Ask := []
  /-- Its operands have these types as they are, and nothing is made one of them for it:
  `int(v)` is for a Variant, and no `Vector2` becomes one there. Only `null` does, which has no
  type of its own. -/
  exact : Bool := false
  /-- `T(x)` of a `T`. What becomes one by itself goes here and to no other: an enum becomes an
  `int` and a `float`, and `int(e)` is the first (§3.1.2). -/
  own : Bool := false
  /-- It changes its receiver: not one that comes from a `const`, and a packed array has to be
  written back (§3.5.5). -/
  changes : Bool := false
  /-- It takes an async function, which has to be the method of an object and known as such. For
  any other there is a signature beside it, whose type variable is what the function gives
  (§3.4.1). -/
  bound : Bool := false
  /-- What it becomes at these types, over the receiver and the arguments that are given.
  Defaults are inside. `none` for another number of types or arguments. -/
  form : (ts : List Ty) → (given : Nat) → Option (Form (receiver ts ++ spread rest (params ts) given) (result ts))

namespace Entry

/-- An entry without type variables and with a fixed number of arguments. -/
def plain (params : List Ty) (result : Ty) (form : Form params result) : Entry where
  params := fun _ => params
  least := params.length
  result := fun _ => result
  form := fun _ given =>
    if h : given = params.length then some (by subst h; simpa [spread] using form) else none

/-- The entry where its type variables are `ts`. -/
def at_ (e : Entry) (ts : List Ty) : Entry :=
  { e with vars := 0, known := fun t => (e.known t).map fun _ => [], receiver := fun _ => e.receiver ts, params := fun _ => e.params ts
           result := fun _ => e.result ts, form := fun _ given => e.form ts given }

/-- The code of an entry without type variables on two operands, if they are of these
types. -/
def onTwo (e : Entry) (a b : Ty) : Option (Form [a, b] (e.result [])) := do
  let f ← e.form [] 2
  if h : e.receiver [] ++ spread e.rest (e.params []) 2 = [a, b] then some (h ▸ f) else none

end Entry

end Check.Builtin
