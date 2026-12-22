/-
Core-E abstract syntax (spec §8.2.1), for the whole language.

A Core-E program shares Σ with Core-K: the type table, named types, storage
families, host requests and entry contracts are `CoreK.Program` fields, and
`sigma.entries` is empty. Variables and join labels are numbered per entry;
names are kept only for printing.

`Expr` has a form for each production of the grammar, and a construct of the
language adds none: it is an operation (`Op`), a row of Σ, or an entry. The
operations from `row` on are written and read back, but `checkE` refuses
them, as it does Σ's rows and types that it does not know
(`Op.pending`, `CoreK.Program.pending`): the lowering and the semantics do
not take them yet.

What holds of every operation, new ones included:
- The operands are evaluated left to right, then the op runs (§8.2.1).
- Whether a value carries a holding follows from its type. `&A`, scalars, the
  engine's values without identity, `Type[T]`, `Unowned[C]` and references of
  classes below `Object` that are not RefCounted (`Node`) carry none. Texts,
  containers, function values, signals, `Variant`, tasks and RefCounted
  objects carry one. So do `Object`, an interface and a type parameter, which
  may stand for either kind: that holding lets nothing go where the object is
  not RefCounted, which its ObjectID tells. A product or a sum with a part
  that carries one has one for the whole value, which one release request of
  Σ⑤ for that type lets go.
- An operand of a type that carries a holding moves where a place takes it,
  and is only lent elsewhere. A copy is an operation of its own
  (`value.copy`), so each place that keeps a value it also leaves behind
  says so.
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
  /-- `view T`: the same value as type `T`, to which its own type goes up
  without a change (§2.6.2 point 3): a base class or an interface, and the
  same under `T?`, `Result`, `Task`, `Settled`, `PackedScene` and a function's
  signature. Nothing is converted or made, at any depth: `T` reads the slots
  that are there (`CoreK.TyNode`), and a task or function stays the same one. -/
  | view (ty : TyId)
  /-- `direct f`: enters entry `f` (an index into the program's entries);
  its `ok` results are the result. -/
  | direct (f : UInt32)
  /-- A primitive of Σ④ that the program lists (an index into `prims`). -/
  | row (q : UInt32)
  /-- `make T`, `make T Tag`: a value of the product `T`, or of the sum,
  option or enum `T` with that tag, from its parts. A part that carries a holding
  moves in. The result's holding takes the place of the last such part's; a
  value of a holding type without one (`None`) comes with a holding on
  nothing, as `Empty` does. -/
  | make (ty : TyId) (tag : String)
  /-- `field x`: field `x` of a product, `_0`, `_1`, ... of a tuple. (A `case`
  with the one arm `fields(x, y)` takes a product apart and moves each part.) The
  product is lent; a field whose type carries a holding comes as a borrow of
  it, which ends when the product's holding moves. -/
  | field (name : String)
  /-- `borrow`: a held value as `&A`, for as long as its holding stays. A
  `case` on it gives borrows of the payload and leaves the value held. -/
  | borrow
  /-- `type T`: the description `Type[T]`, from those of the type parameters
  that `T` names, in the order of the entry's. -/
  | rep (ty : TyId)
  /-- `direct f` of an entry of another unit, or `dispatch k`, which enters
  the entry that implements slot `k` for the class of the receiver's binding
  (an index into `contracts`). The receiver is the first operand after the
  context and the type descriptions. -/
  | via (c : UInt32)
  /-- `direct f[A*]` or `dispatch k[A*]`: the same at type arguments (an
  index into `insts`), whose descriptions are operands like any other. -/
  | inst (i : UInt32)
  /-- `value(ctx, f, args...)`: calls the function value `f`, which is lent.
  The arguments are those of `f`'s type: as many as it needs, or one `Args`
  value where some may be left out. A function value counts no layer of its
  own: the entry it wraps does (§4.1.3 point 2).

  The value keeps the signature `F` it was made with. Where `F` allows other
  numbers of arguments than the type at the call, the call enters a forwarding
  entry instead, which regroups them (`Args[G]` to `Args[F]`, §8.2.1) and
  calls `f` at `F`. The loader makes it from `F` and the numbers that the type
  at the call allows, since no unit need see both; `f` itself is unchanged, so
  its identity is too. -/
  | value
  deriving Repr, DecidableEq, Inhabited

/-- Why `checkE` refuses the operation, where it has no lowering yet. -/
def Op.pending : Op → Option String
  | .row _ => some "a primitive listed in Σ④ has no lowering yet"
  | .make .. => some "make has no lowering yet"
  | .field _ => some "field has no lowering yet"
  | .borrow => some "borrow has no lowering yet"
  | .rep _ => some "type has no lowering yet"
  | .via _ => some "a call through a slot or of another unit's entry has no lowering yet"
  | .inst _ => some "a call at type arguments has no lowering yet"
  | .value => some "a call of a function value has no lowering yet"
  | _ => none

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
