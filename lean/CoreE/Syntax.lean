/-
Core-E abstract syntax (spec §8.2.1) on the subset this pilot lowers.

A Core-E program shares Σ with Core-K: the type table, named types, storage
families, host requests and entry contracts are `CoreK.Program` fields, and
`sigma.entries` is empty. Variables and join labels are numbered per entry;
names are kept only for printing.
-/
import CoreK.Syntax

namespace CoreE
open CoreK

abbrev EVar := UInt32
abbrev Label := UInt32

/-- The static selection inside `op[...]`. -/
inductive Op where
  /-- A builtin primitive of Σ④. -/
  | prim (p : Prim)
  /-- `Full[B]`: builds a value of `ty = Empty+B`. -/
  | full (ty : TyId)
  /-- `Empty[B]`. -/
  | empty (ty : TyId)
  /-- Reads a slot: locators in, the content out; an `Empty` slot is Σ③'s
  empty-slot error. -/
  | load (s : UInt32)
  /-- Stores a value: locators and the new content in, the old `Empty+content` out. -/
  | swapIn (s : UInt32)
  /-- Empties a slot: locators in, the old `Empty+content` out. -/
  | swapOut (s : UInt32)
  /-- A host request: its normal reply's payload is the result. -/
  | ask (r : UInt32)
  /-- `view T`: the same object as class `T`, a base of its class. -/
  | view (ty : TyId)
  /-- `direct f`: enters entry `f` (an index into the program's entries);
  its `ok` results are the result. -/
  | direct (f : UInt32)
  deriving Repr, DecidableEq, Inhabited

/-- How a `join` parameter takes its argument's holding (§8.2.1). Text writes
only `at x`; whether a parameter takes one follows from its type
(`holdsFromTypes`). -/
inductive Hold where
  /-- A type that carries no holding. -/
  | none
  /-- After the holdings the `join` was entered with. -/
  | append
  /-- `at x`: at the position of `x`'s holding as the `join` was entered. -/
  | at (x : EVar)
  deriving Repr, DecidableEq, Inhabited

abbrev JParam := EVar × TyId × Hold

inductive Expr where
  | atom (a : Atom)
  | values (es : List Expr)
  | let_ (xs : List EVar) (e body : Expr)
  | seq (a b : Expr)
  | scope (name : String) (e : Expr)
  | op (o : Op) (es : List Expr) (loc : String)
  | await (e : Expr) (loc : String)
  | case (e : Expr) (arms : List (String × List EVar × Expr))
  | join (defs : List (Label × List JParam × Expr)) (e : Expr)
  | jump (h : Label) (es : List Expr)
  | ret (es : List Expr)
  | fail (loc : String) (e : Expr)
  /-- `replace(x, e)`: reassigns the local whose current name is `x`. -/
  | replace (x : EVar) (e : Expr)
  deriving Repr, Inhabited

structure EEntry where
  name : String
  params : List (EVar × TyId)
  outputs : List TyId
  body : Expr
  /-- Variable names, indexed by `EVar`. -/
  vars : Array String
  /-- Join label names, indexed by `Label`. -/
  labels : Array String
  deriving Repr, Inhabited

structure EProgram where
  /-- Σ; its `entries` stay empty. -/
  sigma : CoreK.Program
  entries : Array EEntry
  deriving Repr, Inhabited

end CoreE
