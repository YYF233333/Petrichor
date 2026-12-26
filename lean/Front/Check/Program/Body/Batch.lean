import Front.Check.Program.Body.Sequence

/- Array operations that prepare a whole replacement. The destination
remains visible through all its aliases until the swap (§4.1.2, §4.5.1). -/

namespace Check.Builtin.Container
open Types

variable {Γ : List Ty} {u : Ty}

/-- Only positions change. Neither operation converts or compares items. -/
def reorder (u : Ty) (shuffle : Bool) : Form [.array u] .void :=
  let name := if shuffle then `Array.shuffle else `Array.reverse
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly"
    (of1 (⟨name⟩ : Row [.builtin .bareArray] .void) (raw (.arg 0)))

def fill (u : Ty) : Form [.array u, u] .void :=
  let i : Form [.array u, u, .array u, int] int := .arg 3
  let write := of3 (Library.array_at_write u) (.arg 2) i (.arg 1)
  let more := lt i (of1 (Library.array_size u) (.arg 2))
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" <| .scope <|
    .keep (of1 (Library.array_duplicate u) (.arg 0)) <|
    .seq (traverse (.int 0) more (add i (.int 1)) write) (commitArray (.arg 0) (.arg 2))

/-- A bare array can still have an engine item tag. Validate against the
destination even when the source also has the static item type Variant. -/
def admitted (a : Form Γ (.array u)) (x : Form Γ u) : Form Γ u :=
  if u == .variant then of2 (Library.array_admit u) a x else x

/-- Start with a copy of the left operand. Even for self-append the
loop reads the unchanged right operand. -/
def concatenate (u : Ty) (clear : Bool) : Form [.array u, .array u] (.array u) :=
  let i : Form [.array u, .array u, .array u, int] int := .arg 3
  let more := lt i (of1 (Library.array_size u) (.arg 1))
  let x := of2 (arrayRead u) (.arg 1) i
  let push := of2 (Library.array_push u) (.arg 2) (admitted (.arg 2) x)
  let loop : Form [.array u, .array u, .array u] .void := traverse (.int 0) more (add i (.int 1)) push
  let first : Form [.array u, .array u] (.array u) :=
    if clear then .on (.cons (.arg 0) .nil) (emptyLike u) else of1 (Library.array_duplicate u) (.arg 0)
  .keep first (.seq loop (.arg 2))

def transfer (u : Ty) (assign : Bool) : Form [.array u, .array u] .void :=
  let replacement : Form [.array u, .array u] (.array u) :=
    if assign && u != .variant then .arg 1 else concatenate u assign
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" (commitArray (.arg 0) replacement)

/-- Look through the native view, then admit each new item against the
destination tag before changing the array. -/
def transferToBare (s : Ty) (assign : Bool) : Form [.array .variant, .array s] .void :=
  .on (.cons (.arg 0) (.cons (of1 asArray (raw (.arg 1))) .nil)) (transfer .variant assign)

/-- The engine knows the tag behind a bare array. A typed array instead
gets its own fresh default for every new position. Shrinking never asks
for a default, even if the element type has none. -/
def resize (u : Ty) : Form [.array u, int] .void :=
  let size := Library.array_size u
  let i : Form [.array u, int, .array u, int] int := .arg 3
  let grow : Form [.array u, int, .array u] .void :=
    if Host.isObject u then require (negated (lt (of1 size (.arg 2)) (.arg 1))) "NoDefault" .unit
    else traverse (of1 size (.arg 2)) (lt i (.arg 1)) (add i (.int 1))
      (of2 (Library.array_push u) (.arg 2) (.row (Library.value_default u) .nil))
  let native := of2 (⟨`Array.resize⟩ : Row [.builtin .bareArray, int] int) (raw (u := u) (.arg 2)) (.arg 1)
  let shrink : Form [.array u, int, .array u] .void := .seq native .unit
  let change := if u == .variant then shrink else choose (lt (.arg 1) (of1 size (.arg 2))) shrink grow
  require (negated (lt (.arg 1) (.int 0))) "ResizeNegative" <|
    require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" <| .scope <|
      .keep (of1 (Library.array_duplicate u) (.arg 0)) <|
        .seq change (commitArray (.arg 0) (.arg 2))

end Check.Builtin.Container
