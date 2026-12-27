/-
Reading from a place in bytes. `Front.Codec` reads words so, and
`Front.TreeDecode` nodes.
-/

module

public section

namespace Syntax

inductive Read.Result (α : Type) where
  | ok (value : α) (next : Nat)
  | refused (place : Nat)

/-- Reads from a place in the bytes. -/
@[expose] def Read (α : Type) : Type := ByteArray → Nat → Read.Result α

namespace Read

@[inline] def refuse {α : Type} : Read α := fun _ i => .refused i

@[inline] protected def pure {α : Type} (value : α) : Read α := fun _ i => .ok value i

@[inline] protected def bind {α β : Type} (x : Read α) (f : α → Read β) : Read β := fun b i =>
  match x b i with
  | .ok value next => f value b next
  | .refused place => .refused place

instance : Monad Read where
  pure := Read.pure
  bind := Read.bind

@[inline] def check (holds : Bool) : Read Unit := fun _ i => if holds then .ok () i else .refused i

@[inline] def ofOption {α : Type} (value? : Option α) : Read α := fun _ i =>
  match value? with
  | some value => .ok value i
  | none => .refused i

@[inline] def byte : Read UInt8 := fun b i => if h : i < b.size then .ok b[i] (i + 1) else .refused i

@[inline] def join (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

@[inline] def word : Read UInt32 := fun b i =>
  if h : i + 4 ≤ b.size then .ok (join b[i] b[i + 1] b[i + 2] b[i + 3]) (i + 4) else .refused i

end Read

end Syntax
