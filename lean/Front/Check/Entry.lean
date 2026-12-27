module

public import Front.Check.Form

public section

/-
What is known of an operation that the language or the engine has: which types it takes and
gives, and what it becomes. `Language.Table`, which src/compiler/language_gen.py makes of
src/ops/methods.txt, has one entry for each form there that a script can read;
`Front.Check.Common` has the others, `Front.Check.Host` those of the engine's API, and
`Front.Check.Lookup` finds them.
-/

namespace Check.Builtin
open Types

/-- A change of view does not change the constant. -/
def sameAs {s t : Ty} : Row [s] t := ⟨`view⟩
def asArray : Row [.builtin .bareArray] (.array .variant) := sameAs
def asDictionary : Row [.builtin .bareDict] (.dict .variant .variant) := sameAs
def bareArray : Row [.array .variant] (.builtin .bareArray) := sameAs
def bareDictionary : Row [.dict .variant .variant] (.builtin .bareDict) := sameAs

/-- The operand at an index, with a view only for a bare container
used at the item types inferred for it (§3.5.2). -/
def seen (Γ : List Ty) (i : Nat) (t : Ty) : Option (Form Γ t) :=
  if h : Γ[i]? = some t then some (.arg i h)
  else if h : Γ[i]? = some (.builtin .bareArray) then
    if g : t = .array .variant then some (g ▸ .row asArray (.cons (.arg i h) .nil)) else none
  else if h : Γ[i]? = some (.builtin .bareDict) then
    if g : t = .dict .variant .variant then some (g ▸ .row asDictionary (.cons (.arg i h) .nil)) else none
  else none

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
@[expose] def spread (rest : Bool) (params : List Ty) («given» : Nat) : List Ty :=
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
  /-- It takes an async function, which has to be the method of an object and known as such. For
  any other there is a signature beside it, whose type variable is what the function gives
  (§3.4.1). -/
  bound : Bool := false
  /-- What it becomes at these types, over the receiver and the arguments that are given.
  Defaults are inside. `none` for another number of types or arguments. -/
  form : (ts : List Ty) → («given» : Nat) → Option (Form (receiver ts ++ spread rest (params ts) given) (result ts))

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
