import Front.Check.Program.Body.Parts

/-
Changes of a container in place, where a property gives the container (§4.3.2 point 3).

A variable of a script gives the very container that it has, and a change is there at once. The engine gives a copy of its
packed arrays. So the way to the property and all operands are evaluated first, and only then the property is read, once.
The copy is changed and written back, once, whether anybody wants the result of the change or not. Where the change fails,
nothing is written.

`provides` is the one place that says which of the two it is, for a method as well as for `x.points[i] = v`.
-/

namespace Front.Check.Program.Selected
open Types Out _root_.Check

/-- Whose container it is that an expression gives. -/
inductive Provides where
  /-- One that others have too, or that nobody else will see. To change it is all that there is to do. -/
  | itself
  /-- A copy of what the property `p` of `on` has, which is read at `at_`. -/
  | copy (at_ : Out.Place) (on : Recv) (p : HostProp)
  /-- Nothing here can tell, so a change could be lost. -/
  | unknown (what : String)

def provides : Exp → Provides
  | .read at_ (.of on (.prop p)) t =>
    if Builtin.isPacked t then .copy at_ on p
    -- Some of the engine's getters give the array itself, and others one that they have made for the answer.
    else if t matches .array _ | .dict .. | .builtin .bareArray | .builtin .bareDict then
      .unknown "a change of an array or a dictionary that a property of the engine gives, which can be a copy"
    else .itself
  -- The class of the object decides, which only the running program knows.
  | .read _ (.of _ (.asked ..)) t =>
    if Builtin.isPacked t then .unknown "a change of an array that a property of an interface gives, which can be a copy" else .itself
  | _ => .itself

/-! ## The operation -/

/-- The operand `i`, if it is a `t`. -/
def operand? (Γ : List Ty) (i : Nat) (t : Ty) : Option (Form Γ t) := if h : Γ[i]? = some t then some (.arg i h) else none

/-- Those from `i` on. -/
def operands? (Γ : List Ty) : (i : Nat) → (ts : List Ty) → Option (Forms Γ ts)
  | _, [] => some .nil
  | i, t :: ts => return .cons (← operand? Γ i t) (← operands? Γ (i + 1) ts)

/-- The operation `o` on what the property `p` gives of an object, which stands in the place of the first operand. Behind it
the property gets the changed value, and what comes out is what `o` gives. None if the property cannot be read and written so. -/
def throughCopy (p : HostProp) (o : Op) : Option Op := do
  let { wants := t :: ts, gives, form := change } := o | none
  let (get, set) := (← p.get, ← p.set)
  if p.read ≠ t || p.write ≠ some t then none
  let owner : Ty := .cls (.engine p.owner) []
  -- The engine reaches some properties by a number.
  let read {Γ : List Ty} (on : Form Γ owner) : Form Γ t := match p.index with
    | none => Builtin.of1 (Builtin.Host.row (Builtin.Host.call p.owner get)) on
    | some i => Builtin.of2 (Builtin.Host.row (Builtin.Host.call p.owner get)) on (.int i.toInt64)
  let write {Γ : List Ty} (on : Form Γ owner) (v : Form Γ t) : Form Γ .void := match p.index with
    | none => Builtin.of2 (Builtin.Host.row (Builtin.Host.call p.owner set)) on v
    | some i => Builtin.of3 (Builtin.Host.row (Builtin.Host.call p.owner set)) on (.int i.toInt64) v
  -- Behind the operands stands the copy, and then what the change gives.
  let Γ := owner :: ts
  let at_ := Γ.length
  let changed : Form (Γ ++ [t]) gives := .on (.cons (← operand? _ at_ t) (← operands? _ 1 ts)) change
  let copy := read (← operand? Γ 0 owner)
  if gives = .void then return { form := .keep copy (.seq changed (write (← operand? _ 0 owner) (← operand? _ at_ t))) }
  return { form := .keep copy (.keep changed (.seq (write (← operand? _ 0 owner) (← operand? _ at_ t)) (← operand? _ (at_ + 1) gives))) }

/-- The object `on` as one of the engine's class that has the property `p`, at the place where that is read. `self` is an `own`. -/
def ownerOf (own : Ty) (at_ : Out.Place) (on : Recv) (p : HostProp) : Exp :=
  let owner : Ty := .cls (.engine p.owner) []
  let e : Exp := match on with | .self => .self at_ own | .on e => e
  let x : Form [e.type] e.type := .arg 0
  if e.type = owner then e else .op at_ { form := Builtin.asType owner x } [e]

end Front.Check.Program.Selected
