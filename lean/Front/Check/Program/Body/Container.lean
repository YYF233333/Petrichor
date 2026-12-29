module

public import Front.Check.Common
public import Front.Check.Operator

public section

/- Implementations of container operations for a running program (§4.5.1).
The signature, including any conversions and default arguments, is the one
selected at the call. A nested use (such as "in") gets the same operation. -/

namespace Check.Builtin.Container
open Types

variable {Γ : List Ty} {t : Ty}

def lt (x y : Form Γ int) := of2 (core .ltInt) x y
def add (x y : Form Γ int) := of2 (core .addInt) x y
def sub (x y : Form Γ int) := of2 (core .subInt) x y

def choose (test : Form Γ bool) (yes no : Form Γ t) : Form Γ t :=
  .if_ test (by simpa only [List.append_nil] using yes) (by simpa only [List.append_nil] using no)

def require (test : Form Γ bool) (fault : String) (body : Form Γ t) : Form Γ t :=
  .case test .bool (.raise fault (.cons (by simpa only [List.append_nil] using body) .nil))

/-- The read of one element preserves its type for mixed comparisons. In
particular the engine kind of a number in a Variant matters (§3.2.4). -/
structure Sequence (box : Ty) where
  elem : Ty
  size : Row [box] int
  read : Row [box, int] elem

@[expose] def array (u : Ty) : Sequence (.array u) := ⟨u, Library.array_size u, arrayRead u⟩

def packed (u : Ty) : Option (Sequence u) := do
  let .builtin b := u | none
  let e : Ty := .builtin (← b.elem?)
  return ⟨e, Library.packed_size u, Library.packed_at u e⟩

variable {box : Ty}

/-- A function crosses as a Callable. A numeric item compares exactly even
against a Variant of the other numeric kind (§3.2.4). -/
def matchesItem (item s : Ty) : Form [item, s] bool :=
  let a := item.peel.2
  let b := s.peel.2
  let box (t : Ty) := match t with
    | .func .. | .param _ => true
    | .variant | .builtin .int | .builtin .float | .enum_ .. => item != .variant
    | _ => false
  if (item matches .param _) && b == .variant then of2 ⟨`native.item⟩ (.arg 0) (.arg 1)
  else if (a == .variant && box b) || (b == .variant && box a) then
    Operator.withVariant item s (item != .variant)
  else of2 (Library.value_eq_to item s) (.arg 0) (.arg 1)

def Sequence.hit (xs : Sequence box) {s : Ty} (a : Form Γ box) (i : Form Γ int) (x : Form Γ s) : Form Γ bool :=
  .on (.cons (of2 xs.read a i) (.cons x .nil)) (matchesItem xs.elem s)

/-- Packed arrays count a negative start from the end in both directions.
An ordinary array only does so backwards. A backward search defaults
to the last index if the start is still out of bounds (§4.5.1). `hit` looks
at the item whose index is operand 4. -/
def seek (xs : Sequence box) {s : Ty} (back : Bool) (hit : Form [box, s, int, int, int] bool) : Form [box, s, int] int :=
  let n : Form [box, s, int, int] int := .arg 3
  let start : Form [box, s, int, int] int :=
    let j := if back || isPacked box then place (.arg 2) n else .arg 2
    if back then
      let last := sub n (.int 1)
      choose (lt j (.int 0)) last (choose (lt j n) j last)
    else choose (lt j (.int 0)) n j
  let i : Form [box, s, int, int, int] int := .arg 4
  let valid := if back then negated (lt i (.int 0)) else lt i (.arg 3)
  let more := choose valid (negated hit) (.bool false)
  let step := if back then sub i (.int 1) else add i (.int 1)
  .keep (of1 xs.size (.arg 0)) <|
    .loop (.cons start .nil) more (.cons step .nil) (choose valid i (.int (-1)))

def find (xs : Sequence box) (s : Ty) (back : Bool) : Form [box, s, int] int :=
  seek xs back (xs.hit (s := s) (.arg 0) (.arg 4) (.arg 1))

def count (xs : Sequence box) (s : Ty) : Form [box, s] int :=
  let i : Form [box, s, int, int, int] int := .arg 3
  let total : Form [box, s, int, int, int] int := .arg 4
  let hits := choose (xs.hit (s := s) (.arg 0) i (.arg 1)) (add total (.int 1)) total
  .keep (of1 xs.size (.arg 0)) <|
    .loop (.cons (.int 0) (.cons (.int 0) .nil)) (lt i (.arg 2))
      (.cons (add i (.int 1)) (.cons hits .nil)) total

def erase (u s : Ty) : Form [.array u, s] .void :=
  let index : Form [.array u, s] int :=
    .on (.cons (.arg 0) (.cons (.arg 1) (.cons (.int 0) .nil))) (find (array u) s false)
  let remove : Form [.array u, s, int] u := of2 (Library.array_remove u) (.arg 0) (.arg 2)
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" <|
    .keep index (choose (lt (.arg 2) (.int 0)) .unit (.scope (.seq remove .unit)))

/-- Both ends use the same checked removal. A nonempty array whose next
value is itself absent still gives Some(None). -/
def pop (u : Ty) : Form [.array u, int] (.option u) :=
  require (of1 (Library.array_writable u) (.arg 0)) "ReadOnly" <|
    .keep (of1 (Library.array_size u) (.arg 0)) <|
      choose (lt (.int 0) (.arg 2))
        (of1 makeSome (of2 (Library.array_remove u) (.arg 0) (place (.arg 1) (.arg 2))))
        (.row makeNone .nil)

end Check.Builtin.Container
