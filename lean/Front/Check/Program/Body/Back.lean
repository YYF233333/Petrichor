module

public import Front.Check.Program.Contract
public import Front.Check.Common

public section

/-
Changes of a container in place (§4.3.2, §4.4.4).

A variable of a script gives the very container that it has, and a change is there at once. The engine gives a copy of its
packed arrays. So the way to the property and all operands are evaluated first, and only then the property is read, once.
The copy is changed and written back, once, whether anybody wants the result of the change or not. Where the change fails,
nothing is written.

`provides` chooses the same write-back for an assignment and a method.
-/

namespace Front.Check.Program.Selected
open Types Out _root_.Check

/-- A subscript followed by zero or more field reads. Keep the packed array
together with the write permission at the time of the read (§4.3.2, §4.4.4).
Ok holds the shared array, Err the private copy of a read-only item. -/
def packedItem? (e : Exp) : Option (Out.Place × Exp) :=
  if Builtin.isPacked e.type then go e.type (.arg 0) e else none
where
  permission {key p t : Ty} : {box : Ty} → Form [box, key] t → Option (Form [box, key, p] Builtin.bool)
    | .array a, .row r _ => do
      guard (r.name == `array.at || r.name == `packed.item)
      return Builtin.of1 (Library.array_writable a) (.arg 0)
    | .dict k v, .case (.row r _) _ _ => do
      guard (r.name == `dict.value)
      return Builtin.of1 (Library.dict_writable k v) (.arg 0)
    | _, _ => none
  go (p : Ty) {t : Ty} (part : Form [t] p) : Exp → Option (Out.Place × Exp)
    | .op _ { wants := [s], gives := u, form := f@(.row r _), .. } [parent] => do
      let .str `field _ := r.name | none
      if h : u = t then go p (.on (.cons (h ▸ f) .nil) part) parent else none
    | .op at_ { wants := [box, key], gives := u, form := read, method := false, .. } args => do
      let writable ← permission (p := p) read
      if h : u = t then
        let item : Form [box, key] p := .on (.cons (h ▸ read) .nil) part
        let save : Form [box, key] (.result p p) := .keep item
          (.if_ writable (Builtin.of1 makeOk (.arg 2)) (Builtin.of1 makeErr (.arg 2)))
        return (at_, .op at_ { form := save } args)
      else none
    | _ => none

def packedValue {Γ : List Ty} {t : Ty} (x : Form Γ (.result t t)) : Form Γ t :=
  let it : Form (Γ ++ [t]) t := .arg Γ.length (by simp)
  .case x .result (.cons it (.cons it .nil))

def checkPackedWrite {Γ : List Ty} {t : Ty} (x : Form Γ (.result t t)) : Form Γ .void :=
  .case x .result (.cons .unit (.raise "ReadOnly" .nil))

/-- Whose container it is that an expression gives. -/
inductive Provides where
  /-- One that others have too, or that nobody else will see. To change it is all that there is to do. -/
  | itself
  | item (at_ : Out.Place) (saved : Exp)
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
  | e => match packedItem? e with
    | some (at_, saved) => .item at_ saved
    | none => .itself

/-! ## The operation -/

/-- The operand `i`, if it is a `t`. -/
def operand? (Γ : List Ty) (i : Nat) (t : Ty) : Option (Form Γ t) := if h : Γ[i]? = some t then some (.arg i h) else none

/-- Those from `i` on. -/
def operands? (Γ : List Ty) : (i : Nat) → (ts : List Ty) → Option (Forms Γ ts)
  | _, [] => some .nil
  | i, t :: ts => return .cons (← operand? Γ i t) (← operands? Γ (i + 1) ts)

/-- A method must still evaluate its arguments and check its position before write-back. -/
def throughItem (o : Op) : Option Op := do
  let { wants := t :: ts, gives, form := change, method, .. } := o | none
  let Γ := TyN.result t t :: ts
  let item : Form Γ (.result t t) := .arg 0
  let run : Form Γ gives := .on (.cons (packedValue item) (← operands? Γ 1 ts)) change
  if gives == .void then
    return { method, form := .seq run (checkPackedWrite item) }
  let check := checkPackedWrite (← operand? (Γ ++ [gives]) 0 (.result t t))
  return { method, form := .keep run (.seq check (← operand? _ Γ.length gives)) }

/-- The operation `o` on what the property `p` gives of an object, which stands in the place of the first operand. Behind it
the property gets the changed value, and what comes out is what `o` gives. None if the property cannot be read and written so. -/
def throughCopy (p : HostProp) (o : Op) : Option Op := do
  let { wants := t :: ts, gives, form := change, method, .. } := o | none
  if h : p.read = t then
    let owner : Ty := .cls (.engine p.owner) []
    -- Behind the operands stands the copy, and then what the change gives.
    let Γ := owner :: ts
    let at_ := Γ.length
    let copy : Form Γ t := h ▸ (← p.getter (Γ := Γ) (.arg 0))
    let changed : Form (Γ ++ [t]) gives := .on (.cons (← operand? _ at_ t) (← operands? _ 1 ts)) change
    let put ← p.setter (Γ := Γ ++ [t] ++ [gives]) (← operand? _ 0 owner) (← operand? _ at_ t)
    return { method, form := .keep copy (.keep changed (.seq put (← operand? _ (at_ + 1) gives))) }
  else none

/-- The object `on` as one of the engine's class that has the property `p`, at the place where that is read. `self` is an `own`. -/
def ownerOf (own : Ty) (at_ : Out.Place) (on : Recv) (p : HostProp) : Exp :=
  let owner : Ty := .cls (.engine p.owner) []
  let e : Exp := match on with | .self => .self at_ own | .on e => e
  let x : Form [e.type] e.type := .arg 0
  if e.type = owner then e else .op at_ { form := Builtin.asType owner x } [e]

end Front.Check.Program.Selected
