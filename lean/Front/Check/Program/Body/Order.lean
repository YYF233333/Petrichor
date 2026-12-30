module

public import Front.Check.Program.Body.Batch
public import Front.Check.Program.Body.Table

public section

/- Ordered operations share the language's comparison, which can report
a cycle. A failed comparison must not have changed the input (§4.5.1). -/

namespace Check.Builtin.Container
open Types

variable {Γ : List Ty} {u : Ty}

def less (a b : Form Γ u) : Form Γ bool := of2 (Library.value_less u) a b

/-- Each child range has at most floor(n/2) candidates. A comparator
need not give a consistent answer for this to terminate (§4.5.1). -/
private def search (size : Form Γ int) (below : Form (Γ ++ [int, int]) int → Form (Γ ++ [int, int]) bool) :
    Form Γ int :=
  let lo : Form (Γ ++ [int, int]) int := .arg Γ.length (by simp)
  let n : Form (Γ ++ [int, int]) int := .arg (Γ.length + 1) (by simp)
  let half := of2 (core .divInt) n (.int 2)
  let cut := add lo (sub n half)
  .loop (.cons (.int 0) (.cons size .nil)) (lt (.int 0) n)
    (.cons (choose (below (sub cut (.int 1))) cut lo) (.cons half .nil)) lo

def boundary (u : Ty) : Form [.array u, u, bool] int :=
  search (of1 (Library.array_size u) (.arg 0)) fun i =>
    let x := of2 (arrayRead u) (.arg 0) i
    choose (.arg 2) (less x (.arg 1)) (negated (less (.arg 1) x))

def comparator (u : Ty) := Ty.mkFunc false [u, u] [] none bool

private def byFunction {v : Ty} (read : Form [v] u) : Form [.array v, v, comparator u, bool] int :=
  search (of1 (Library.array_size v) (.arg 0)) fun i =>
    let x := of2 (arrayRead v) (.arg 0) i
    let cmp (a b : Form [.array v, v, comparator u, bool, int, int] v) : Form _ bool :=
      .call (ps := [u, u]) (.arg 2) (.cons (.on (.cons a .nil) read) (.cons (.on (.cons b .nil) read) .nil))
    choose (.arg 3) (cmp x (.arg 1)) (negated (cmp (.arg 1) x))

def customSearch (u : Ty) : Form [.array u, u, comparator u, bool] int :=
  .on (.cons (of1 (Library.array_duplicate u) (.arg 0)) (.cons (.arg 1) (.cons (.arg 2) (.cons (.arg 3) .nil))))
    (byFunction (u := u) (v := u) (.arg 0))

def customFind (u : Ty) (back : Bool) : Form [.array u, predicate u, int] int :=
  let hit : Form [.array u, predicate u, int, int, int] bool :=
    .call (ps := [u]) (.arg 1) (.cons (of2 (arrayRead u) (.arg 0) (.arg 4)) .nil)
  .on (.cons (of1 (Library.array_duplicate u) (.arg 0)) (.cons (.arg 1) (.cons (.arg 2) .nil))) (seek (array u) back hit)

def extreme (u : Ty) : Form [.array u, bool] u :=
  let i : Form [.array u, bool, int, int, int] int := .arg 3
  let best : Form [.array u, bool, int, int, int] int := .arg 4
  let item (j : Form [.array u, bool, int, int, int] int) := of2 (arrayRead u) (.arg 0) j
  let wins := choose (.arg 1) (less (item best) (item i)) (less (item i) (item best))
  .keep (of1 (Library.array_size u) (.arg 0)) <|
    require (lt (.int 0) (.arg 2)) "EmptyContainer" <|
    .loop (.cons (.int 1) (.cons (.int 0) .nil)) (lt i (.arg 2))
      (.cons (add i (.int 1)) (.cons (choose wins i best) .nil)) (item best)

private def inserted (empty : Form Γ (.array u)) (from_ : Form (Γ ++ [.array u] ++ [int]) (.array u))
    (at_ : Form (Γ ++ [.array u] ++ [int] ++ [u]) int) : Form Γ (.array u) :=
  let i : Form (Γ ++ [.array u] ++ [int]) int := .arg (Γ ++ [TyN.array u]).length (by simp)
  let more := lt i (of1 (Library.array_size u) from_)
  have result : (Γ ++ [.array u])[Γ.length]? = some (.array u) := by simp
  let put := Form.keep (of2 (arrayRead u) from_ i) <|
    of3 (Library.array_insert u) (.arg _ (still (still result))) at_ (.arg (Γ ++ [TyN.array u] ++ [int]).length (by simp))
  .keep empty (.seq (traverse (.int 0) more (add i (.int 1)) put) (.arg _ result))

def sorted (u : Ty) : Form [.array u] (.array u) :=
  inserted (emptyLike u) (.arg 0)
    (.on (.cons (.arg 1) (.cons (.arg 3) (.cons (.bool false) .nil))) (boundary u))

def sortArray (u : Ty) : Form [.array u] .void :=
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" (commitArray (.arg 0) (sorted u))

private def ordered {v : Ty} (read : Form [v] u) : Form [.array u, comparator u, .array v] (.array v) :=
  let empty : Form [.array u, comparator u, .array v] (.array v) := .on (.cons (.arg 2) .nil) (emptyLike v)
  inserted empty (.arg 2)
    (.on (.cons (.arg 3) (.cons (.arg 5) (.cons (.arg 1) (.cons (.bool false) .nil)))) (byFunction read))

private def copied {v : Ty} (how : Form [u] v) (xs : Form Γ (.array u)) : Form Γ (.array v) :=
  .on (.cons (newArray v []) (.cons xs .nil)) (concatenate how false)

def customSort (u : Ty) : Form [.array u, comparator u] .void :=
  let source : Form [.array u, comparator u] (.array u) := of1 (Library.array_duplicate u) (.arg 0)
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" <|
    source.byBinding fun bound => if bound then
      -- A comparator can replace the script of any item. Keep the original
      -- bindings in private records until all comparisons have finished.
      let saved : Ty := .record [Front.Word.bind] [u]
      let save : Form [u] saved := of1 ⟨`make⟩ (.arg 0)
      let read : Form [saved] u := of1 ⟨`field.bind⟩ (.arg 0)
      .keep (copied save source) (commitArray (.arg 0) (copied read (ordered read)))
    else .keep source (commitArray (.arg 0) (ordered (v := u) (.arg 0)))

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
