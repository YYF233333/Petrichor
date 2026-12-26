import Front.Check.Program.Body.Batch
import Front.Check.Program.Body.Table

/- Ordered operations share the language's comparison, which can report
a cycle. A failed comparison must not have changed the input (§4.5.1). -/

namespace Check.Builtin.Container
open Types

variable {Γ : List Ty} {u : Ty}

def less (a b : Form Γ u) : Form Γ bool := of2 (Library.value_less u) a b

/-- Search the boundary between the first `lo` items and the remaining
`n` candidates. Each round tests the last of the first ceil(n/2) items.
Both possible new ranges fit in floor(n/2) positions. -/
def boundary (u : Ty) : Form [.array u, u, bool] int :=
  let lo : Form [.array u, u, bool, int, int] int := .arg 3
  let n : Form [.array u, u, bool, int, int] int := .arg 4
  let half := of2 (core .divInt) n (.int 2)
  let cut := add lo (sub n half)
  let x := of2 (arrayRead u) (.arg 0) (sub cut (.int 1))
  let below := choose (.arg 2) (less x (.arg 1)) (negated (less (.arg 1) x))
  .loop (.cons (.int 0) (.cons (of1 (Library.array_size u) (.arg 0)) .nil)) (lt (.int 0) n)
    (.cons (choose below cut lo) (.cons half .nil)) lo

/-- Compare each later item against the first best item so far. -/
def extreme (u : Ty) : Form [.array u, bool] u :=
  let i : Form [.array u, bool, int, int, int] int := .arg 3
  let best : Form [.array u, bool, int, int, int] int := .arg 4
  let item (j : Form [.array u, bool, int, int, int] int) := of2 (arrayRead u) (.arg 0) j
  let wins := choose (.arg 1) (less (item best) (item i)) (less (item i) (item best))
  .keep (of1 (Library.array_size u) (.arg 0)) <|
    require (lt (.int 0) (.arg 2)) "EmptyContainer" <|
    .loop (.cons (.int 1) (.cons (.int 0) .nil)) (lt i (.arg 2))
      (.cons (add i (.int 1)) (.cons (choose wins i best) .nil)) (item best)

/-- Insert each item after its equals in a private array. -/
def sorted (u : Ty) : Form [.array u] (.array u) :=
  let i : Form [.array u, .array u, int] int := .arg 2
  let more := lt i (of1 (Library.array_size u) (.arg 0))
  let at_ : Form [.array u, .array u, int, u] int :=
    .on (.cons (.arg 1) (.cons (.arg 3) (.cons (.bool false) .nil))) (boundary u)
  let put := Form.keep (of2 (arrayRead u) (.arg 0) i) (of3 (Library.array_insert u) (.arg 1) at_ (.arg 3))
  .keep (emptyLike u) (.seq (traverse (.int 0) more (add i (.int 1)) put) (.arg 1))

def sortArray (u : Ty) : Form [.array u] .void :=
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" (commitArray (.arg 0) (sorted u))

def sortTable (k v : Ty) : Form [.dict k v] .void :=
  let d : Ty := .dict k v
  let keys : Form [d] (.array k) :=
    .on (.cons (of1 (Library.dict_keys k v) (.arg 0)) .nil) (sorted k)
  let i : Form [d, .array k, d, int] int := .arg 3
  let more := lt i (of1 (Library.array_size k) (.arg 1))
  let put : Form [d, .array k, d, int, k] .void :=
    dictPut (k := k) (v := v) (.arg 2) (.arg 4) (dictAt (k := k) (v := v) (.arg 0) (.arg 4))
  let entry := Form.keep (of2 (arrayRead k) (.arg 1) i) put
  require (of1 (Library.dict_writable k v) (.arg 0)) "ReadOnly" <| .scope <|
    .keep keys <| .keep (newDict k v []) <|
    .seq (traverse (.int 0) more (add i (.int 1)) entry) (commitTable (.arg 0) (.arg 2))

end Check.Builtin.Container
