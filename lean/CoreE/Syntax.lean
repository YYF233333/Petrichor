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
  /-- Reads a slot: locators in, `Empty+content` out. -/
  | load (s : UInt32)
  /-- Stores a value: locators and the new content in, the old `Empty+content` out. -/
  | swapIn (s : UInt32)
  /-- Empties a slot: locators in, the old `Empty+content` out. -/
  | swapOut (s : UInt32)
  /-- A host request: its normal reply's payload is the result. -/
  | ask (r : UInt32)
  deriving Repr, DecidableEq, Inhabited

inductive Expr where
  | atom (a : Atom)
  | values (es : List Expr)
  | let_ (xs : List EVar) (e body : Expr)
  | seq (a b : Expr)
  | scope (name : String) (e : Expr)
  | op (o : Op) (es : List Expr) (loc : String)
  | await (e : Expr) (loc : String)
  | case (e : Expr) (arms : List (String × List EVar × Expr))
  | join (defs : List (Label × List (EVar × TyId) × Expr)) (e : Expr)
  | jump (h : Label) (es : List Expr)
  | ret (es : List Expr)
  | fail (loc : String) (e : Expr)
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
  /-- `release C = r`: the request that releases a holding of class `C`. -/
  releases : Array (TyId × UInt32)
  entries : Array EEntry
  deriving Repr, Inhabited

end CoreE
