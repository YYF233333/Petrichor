module

public import Front.Check.Program.Body.Container

public section

/- Loops over a progression of indices. A range used as a value and a
range used by a statement share the step and the stopping rule. -/

namespace Check.Builtin.Container
open Types

/-- Check even an empty range. -/
def checkedStep : Form [int] int :=
  require (negated (of2 (core .eqInt) (.arg 0) (.int 0))) "StepZero" (.arg 0)

/-- If addition wrapped, the result moved in the wrong direction. Stop at
the bound instead of passing that value to another round. -/
def nextIn : Form [int, int, int] int :=
  .keep (add (.arg 0) (.arg 2))
    (choose (of3 Library.rangeHas (.arg 0) (.arg 3) (.arg 2)) (.arg 3) (.arg 1))

variable {Γ : List Ty} {u : Ty}

def raw (a : Form Γ (.array u)) : Form Γ (.builtin .bareArray) :=
  of1 (Library.container_bare (.array u) (.builtin .bareArray)) a

/-- An equality search observes object identities. It never hands out a
script reference to an item (§4.1.2 point 3, §4.4.2). -/
def comparedItems {t : Ty} (xs : Form Γ (.array u)) (use : (v : Ty) → Form Γ (.array v) → Form Γ t) : Form Γ t :=
  xs.byBinding fun bound => if bound then use .variant (of1 asArray (raw xs)) else use u xs

def arrayFind (u s : Ty) (back : Bool) : Form [.array u, s, int] int :=
  comparedItems (u := u) (.arg 0) fun v xs =>
    .on (.cons xs (.cons (.arg 1) (.cons (.arg 2) .nil))) (find (array v) s back)

def arraySearch {t : Ty} (u s : Ty) (f : (v : Ty) → Form [.array v, s] t) : Form [.array u, s] t :=
  comparedItems (u := u) (.arg 0) fun v xs => .on (.cons xs (.cons (.arg 1) .nil)) (f v)

def commitArray (a b : Form Γ (.array u)) : Form Γ .void :=
  .scope (.seq (of2 (Library.array_swap_all u) a b) .unit)

/-- The static type of the items in a bare array does not tell us
which engine tag a slice or replacement must keep. -/
def emptyLike (u : Ty) : Form [.array u] (.array u) :=
  if u == .variant then
    .keep (of1 (Library.array_duplicate u) (.arg 0))
      (.seq (commitArray (.arg 1) (newArray u [])) (.arg 1))
  else newArray u []

def deepCopy : (u : Ty) → Form [.array u] (.array u)
  | .variant => of1 asArray (of1 (Library.value_deep_copy (.builtin .bareArray)) (raw (.arg 0)))
  | t => of1 (Library.value_deep_copy (.array t)) (.arg 0)

def traverse (start : Form Γ int) (more : Form (Γ ++ [int]) bool)
    (step : Form (Γ ++ [int]) int) (body : Form (Γ ++ [int]) .void) : Form Γ .void :=
  .loop (.cons start .nil) more (.cons (.seq body step) .nil) .unit

def advance (i stop stride : Form Γ int) : Form Γ int :=
  .on (.cons i (.cons stop (.cons stride .nil))) nextIn

def materializedRange : Form [int, int, int] (.array int) :=
  let i : Form [int, int, int, int, .array int, int] int := .arg 5
  let push := of2 (Library.array_push int) (.arg 4) i
  .keep (.on (.cons (.arg 2) .nil) checkedStep) <|
    .keep (newArray int []) <|
      .seq (traverse (.arg 0) (of3 Library.rangeHas i (.arg 1) (.arg 3))
        (advance i (.arg 1) (.arg 3)) push) (.arg 4)

/-- Read the live length each round. Keep the item across the call, which
can change or remove it before the predicate decides (§4.5.1). -/
private def collect (u r v : Ty) (empty : Form [.array u] (.array v)) (save : Form [.array v, u, r] .void) :
    Form [.array u, Ty.mkFunc false [u] [] none r] (.array v) :=
  let i : Form [.array u, Ty.mkFunc false [u] [] none r, .array v, int] int := .arg 3
  let more := lt i (of1 (Library.array_size u) (.arg 0))
  let item := of2 (arrayRead u) (.arg 0) i
  let step := Form.keep item <| .on
    (.cons (.arg 2) (.cons (.arg 4) (.cons (.call (ps := [u]) (.arg 1) (.cons (.arg 4) .nil)) .nil))) save
  .keep (.on (.cons (.arg 0) .nil) empty) <|
    .seq (traverse (.int 0) more (add i (.int 1)) step) (.arg 2)

def mapArray (u v : Ty) := collect u v v (newArray v []) (of2 (Library.array_push v) (.arg 0) (.arg 2))

def filterArray (u : Ty) := collect u bool u (emptyLike u)
  (choose (.arg 2) (of2 (Library.array_push u) (.arg 0) (.arg 1)) .unit)

abbrev predicate (u : Ty) := Ty.mkFunc false [u] [] none bool

/-- `any` stops at the first `true`, `all` at the first `false`. The length
is not read again behind the answer that decides (§4.5.1). -/
def untilAnswer (u : Ty) (stop : Bool) : Form [.array u, predicate u] bool :=
  let i : Form [.array u, predicate u, int, bool] int := .arg 2
  let last : Form [.array u, predicate u, int, bool] bool := .arg 3
  let more := choose (if stop then negated last else last) (lt i (of1 (Library.array_size u) (.arg 0))) (.bool false)
  let answer := Form.keep (of2 (arrayRead u) (.arg 0) i) (.call (ps := [u]) (.arg 1) (.cons (.arg 4) .nil))
  .loop (.cons (.int 0) (.cons (.bool !stop) .nil)) more (.cons (add i (.int 1)) (.cons answer .nil)) last

def reduceArray (u v : Ty) : Form [.array u, Ty.mkFunc false [v, u] [] none v, v] v :=
  let f := Ty.mkFunc false [v, u] [] none v
  let i : Form [.array u, f, v, int, v] int := .arg 3
  let acc : Form [.array u, f, v, int, v] v := .arg 4
  let more := lt i (of1 (Library.array_size u) (.arg 0))
  let next := .call (ps := [v, u]) (.arg 1) (.cons acc (.cons (of2 (arrayRead u) (.arg 0) i) .nil))
  .loop (.cons (.int 0) (.cons (.arg 2) .nil)) more (.cons (add i (.int 1)) (.cons next .nil)) acc

def reduceFirst (u : Ty) : Form [.array u, Ty.mkFunc false [u, u] [] none u] u :=
  let f := Ty.mkFunc false [u, u] [] none u
  let i : Form [.array u, f, int, u] int := .arg 2
  let acc : Form [.array u, f, int, u] u := .arg 3
  let more := lt i (of1 (Library.array_size u) (.arg 0))
  let next := .call (ps := [u, u]) (.arg 1) (.cons acc (.cons (of2 (arrayRead u) (.arg 0) i) .nil))
  require (lt (.int 0) (of1 (Library.array_size u) (.arg 0))) "EmptyContainer" <|
    .loop (.cons (.int 1) (.cons (of2 (arrayRead u) (.arg 0) (.int 0)) .nil)) more
      (.cons (add i (.int 1)) (.cons next .nil)) acc

/-- Normalize the endpoint once, then clamp to [0,n] or [-1,n-1]
according to the direction (§4.5.1). -/
def endpoint (x n stride : Form Γ int) : Form Γ int :=
  let low := choose (lt stride (.int 0)) (.int (-1)) (.int 0)
  let high := add n low
  let j := place x n
  choose (lt j low) low (choose (lt high j) high j)

/-- Collect the whole selection before deep copying it. The copy must
preserve sharing between different elements. -/
def slice (u : Ty) : Form [.array u, int, int, int, bool] (.array u) :=
  let size := Library.array_size u
  let i : Form [.array u, int, int, int, bool, int, int, int, int, .array u, int] int := .arg 10
  let more := of3 Library.rangeHas i (.arg 8) (.arg 6)
  let step := advance i (.arg 8) (.arg 6)
  let push := of2 (Library.array_push u) (.arg 9) (of2 (arrayRead u) (.arg 0) i)
  .scope <| .keep (of1 size (.arg 0)) <|
    .keep (.on (.cons (.arg 3) .nil) checkedStep) <|
    .keep (endpoint (.arg 1) (.arg 5) (.arg 6)) <|
    .keep (endpoint (.arg 2) (.arg 5) (.arg 6)) <|
    .keep (.on (.cons (.arg 0) .nil) (emptyLike u)) <|
    .seq (traverse (.arg 7) more step push)
      (choose (.arg 4) (.on (.cons (.arg 9) .nil) (deepCopy u)) (.arg 9))

end Check.Builtin.Container
