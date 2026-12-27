module

public import Front.Check.State
public import Front.Reads
public import Library

public section

/-
How a value of one type becomes one of another (§3.1.1).

`convert` selects the conversion. `How.form` gives both the code generator and
constant evaluation the same operation on an operand.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-- The conversion on an operand of a larger operation. -/
def How.form : {Γ : List Ty} → {s t : Ty} → How s t → Form Γ s → Form Γ t
  | _, _, _, .same, x => x
  | _, _, _, .up _, x => .row Builtin.sameAs (.cons x .nil)
  | _, _, _, .row r, x => .row r (.cons x .nil)
  | _, _, _, .seq h k, x => k.form (h.form x)
  | _, _, _, .wrap h, x => .row makeSome (.cons (h.form x) .nil)
  | Γ, _, _, .under h, x => .case x .option
      (.cons (.row makeNone .nil) (.cons (.row makeSome (.cons (h.form (.arg Γ.length (by simp))) .nil)) .nil))
  | Γ, _, .settled b, .settled (a := a) h, x =>
    let yes : Row [b] (.settled b) := ⟨.str `make "Finished"⟩
    let no : Row [.enum_ (.script Front.cancelReason) []] (.settled b) := ⟨.str `make "Cancelled"⟩
    .case x .settled
      (.cons (.row yes (.cons (h.form (.arg Γ.length (by simp))) .nil))
        (.cons (.row no (.cons (.arg Γ.length (by simp)) .nil)) .nil))
  | Γ, _, _, .result h k, x => .case x .result
      (.cons (.row makeOk (.cons (h.form (.arg Γ.length (by simp))) .nil))
        (.cons (.row makeErr (.cons (k.form (.arg Γ.length (by simp))) .nil)) .nil))

def How.unary {s t : Ty} (how : How s t) : Form [s] t := how.form (.arg 0)

/-- Without fields, so that it is a number. -/
def widen.plain (e : EnumRef) : Judge St Bool :=
  .walk (fun v => .ok (v.hier.isPlainEnum e))

/-- Numbers, vectors, enums and texts (§3.1.1 point 2). -/
def widen : (s t : Ty) → Judge St (Option (How s t))
  | .builtin .int, .builtin .float => return some (.row Library.floatOfInt)
  | .builtin .vector2i, .builtin .vector2 => return some (.row ⟨`Vector2.new.Vector2i⟩)
  | .builtin .vector3i, .builtin .vector3 => return some (.row ⟨`Vector3.new.Vector3i⟩)
  | .builtin .vector4i, .builtin .vector4 => return some (.row ⟨`Vector4.new.Vector4i⟩)
  | .builtin .rect2i, .builtin .rect2 => return some (.row ⟨`Rect2.new.Rect2i⟩)
  | .builtin .string, .builtin .stringName => return some (.row Library.text_name)
  | .builtin .string, .builtin .nodePath => return some (.row Library.text_path)
  | .builtin .stringName, .builtin .string => return some (.row Library.text_of_name)
  | .builtin .nodePath, .builtin .string => return some (.row Library.text_of_path)
  | .enum_ e as, .builtin .int => do
    if ← widen.plain e then return some (.row (Library.enum_int (.enum_ e as))) else return none
  | .enum_ e as, .builtin .float => do
    if ← widen.plain e then return some (.seq (.row (Library.enum_int (.enum_ e as))) (.row Library.floatOfInt)) else return none
  | _, _ => return none

/-- What is known of the source, and the place where an error stands. -/
structure From where
  origin : Origin := {}
  at_    : Place
  Δ      : Env := []
  /-- The types as they are written, which the error names. -/
  is     : Ty
  wants  : Ty
  /-- A new layer of `Option` has gone around. -/
  spare  : Bool := false
  /-- A layer stays around, and none is new. A value that may be `NIL` cannot become a
  `Variant` in it: nothing would tell it from `None` (§3.1.1 point 3). -/
  tight  : Bool := false

/-- `s ⊑ t` (§2.6.2), which rests on the headers of the classes from `s` upwards. -/
def isAbove (Δ : Env) (s t : Ty) : Judge St (Option (PLift (Above s t))) :=
  .rests (Front.orderReads Δ s t) (fun v => if h : keeps v.hier Δ s t = true then some ⟨v, Δ, h⟩ else none)

/-- `t` has a representation for the engine. -/
def crosses (f : From) : List Ty → Judge St Unit
  | [] => pure ()
  | t :: ts => do
    -- What a type parameter stands for may have no form for the engine, and a constraint would say so.
    if t matches .param _ then .demand (Front.mayHave f.Δ .native t) (.lacks t .native) f.at_
    else .demand (Front.mayHave f.Δ .native t) (.mismatch f.is f.wants) f.at_
    crosses f ts

/-- The signal is known to be open to the host (§6.1.1). -/
def isOpen (f : From) : Judge St Unit :=
  if f.origin.signal = .host then pure () else .refuse (.mismatch f.is f.wants) f.at_

/-! Rows whose type argument is the product of the parameters. -/

def toRaw (ps : List Ty) : Row [.signal () ps] (.builtin .bareSignal) :=
  ⟨`signal.to_raw⟩

/-- Whether a `Signal` stands for the other one (§4.4.2). Nothing is handed over for it. -/
def sameRaw (ps : List Ty) : Row [.signal () ps, .builtin .bareSignal] (.builtin .bool) :=
  ⟨`signal.same_raw⟩

/-- A container or a function as what the engine has for it, if it can hold it, which nobody asks here. -/
def toBare : (s t : Ty) → Option (How s t)
  | .array _, .builtin .bareArray | .dict .., .builtin .bareDict => some (.row (Library.container_bare _ _))
  | s, .builtin .bareCallable => if s matches .func .. then some (.row (Library.func_to_callable s)) else none
  | _, _ => none

/-- The host receives a synchronous function as a Callable of its declared signature (§6.3.3). -/
def asCallable : (s : Ty) → Option ((t : Ty) × How s t)
  | .option f => return ⟨.option (.builtin .bareCallable), .under (← toBare f (.builtin .bareCallable))⟩
  | f => return ⟨.builtin .bareCallable, ← toBare f (.builtin .bareCallable)⟩

def boxed (s : Ty) : How s .variant :=
  match asCallable s with
  | some ⟨t, h⟩ => .seq h (.row (Library.variant_of t))
  | none => .row (Library.variant_of s)

/-- To a type that only the engine reads (§3.1.1 point 5). -/
def deliver (f : From) : (s t : Ty) → Option (Judge St (How s t))
  | .variant, _ => none
  | .signal () ps, .variant => some do
    isOpen f
    crosses f ps
    return .seq (.row (toRaw ps)) (.row (Library.variant_of _))
  | .option (.signal () ps), .variant => some do
    isOpen f
    crosses f ps
    return .seq (.under (.row (toRaw ps))) (.row (Library.variant_of _))
  | s, .variant => some do
    crosses f [s]
    if f.tight then .demand (Front.mayHave f.Δ .notNil s) (.mismatch f.is f.wants) f.at_
    return boxed s
  | .signal _ ps, .builtin .bareSignal => some do
    isOpen f
    crosses f ps
    return .row (toRaw ps)
  | s, t => (toBare s t).map fun h => do
    crosses f [s]
    return h

/-- A type parameter that can stand for a `T?` (§3.1.1 point 3). -/
def mayBeNullable (Δ : Env) : Ty → Bool
  | .param p => !((Δ.bound? p).any fun b => !b.uppers.isEmpty)
  | _ => false

mutual

/-- The conversion from `s` to `t`, if the forms of the two allow one. `s` has `n` layers of
`Option` and `t` has `m`: where `m` is greater, a new one goes around, and else the
outermost of both stays (§3.1.1 point 3). So `None` of an `int?` is `Some(None)` as an
`int??`.

A type parameter `X` can stand for a type that is nullable itself, unless a class or an
interface bounds it. So the library decides what `None` becomes where an `X` goes to a
`Variant?`, and an `X?` cannot go to a nullable `Variant` at all: where the new layer goes
would depend on `X`. -/
def convert (f : From) (s t : Ty) : Judge St (Option (How s t)) := do
  if e : s = t then return some (e ▸ .same)
  if let some ⟨h⟩ ← isAbove f.Δ s t then return some (.up h)
  forms f s t
termination_by (sizeOf t, 1)

def forms (f : From) (s t : Ty) : Judge St (Option (How s t)) :=
  match t with
  | .option t =>
    if t.peel.2 = .variant && s.peel.1 > 0 && mayBeNullable f.Δ s.peel.2 then return none
    else if h : t = .variant ∧ s.peel.1 = 0 ∧ mayBeNullable f.Δ s = true then do
      crosses f [s]
      return some (h.1 ▸ .row (Library.value_native_option s))
    else if s.peel.1 < t.peel.1 + 1 then do return (← convert { f with spare := true, tight := false } s t).map .wrap
    else match s with
      | .option s => do return (← convert { f with tight := !f.spare } s t).map .under
      | _ => return none
  | .settled b => match s with
    | .settled a => do
      let some h ← convert { at_ := f.at_, Δ := f.Δ, is := f.is, wants := f.wants } a b | return none
      return some (.settled h)
    | _ => return none
  | .result b g => match s with
    | .result a e => do
      let some h ← convert { at_ := f.at_, Δ := f.Δ, is := f.is, wants := f.wants } a b | return none
      let some k ← convert { at_ := f.at_, Δ := f.Δ, is := f.is, wants := f.wants } e g | return none
      return some (.result h k)
    | _ => return none
  | t => match deliver f s t with
    | some j => do return some (← j)
    | none => widen s t
termination_by (sizeOf t, 0)

end

end Check
