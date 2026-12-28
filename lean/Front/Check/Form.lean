module

public import Front.Check.Row
public import Library

public section

/-
The operands, result type and evaluation order of an operation (§3.6.3).
`Front.Check.Fold` evaluates a form on known arguments. Every arm has the
parameters of its tag.
-/

namespace Check
open Types

/-- The kinds of a text that a source writes: `"..."`, `&"..."` and `^"..."`. -/
inductive TextKind where
  | string | name | path

@[expose] def TextKind.ty : TextKind → Ty
  | .string => .builtin .string
  | .name => .builtin .stringName
  | .path => .builtin .nodePath

/-- What stands under the tags of a type. -/
inductive Splits : Ty → List (String × List Ty) → Prop where
  | bool : Splits (.builtin .bool) [("false", []), ("true", [])]
  | option {t : Ty} : Splits (.option t) [("None", []), ("Some", [t])]
  | result {a e : Ty} : Splits (.result a e) [("Ok", [a]), ("Err", [e])]
  | settled {a : Ty} : Splits (.settled a) [("Finished", [a]), ("Cancelled", [.enum_ (.script Front.cancelReason) []])]

mutual

/-- An operation on values of the types `Γ`, which gives a `t`. First stand its operands,
all evaluated before anything else runs, and then what the arms around have taken out. -/
inductive Form : (Γ : List Ty) → (t : Ty) → Type where
  /-- `#i` of methods.txt. -/
  | arg {Γ : List Ty} {t : Ty} (i : Nat) (h : Γ[i]? = some t := by rfl) : Form Γ t
  | int {Γ : List Ty} (n : Int64) : Form Γ (.builtin .int)
  | bool {Γ : List Ty} (b : Bool) : Form Γ (.builtin .bool)
  | float {Γ : List Ty} (bits : UInt64) : Form Γ (.builtin .float)
  | text {Γ : List Ty} (s : String) (k : TextKind := .string) : Form Γ k.ty
  /-- A primitive, a read or write of storage, a request or an entry, by its row. -/
  | row {Γ ps : List Ty} {t : Ty} (r : Row ps t) (es : Forms Γ ps) : Form Γ t
  /-- A field default, in its own synchronous entry (§4.1.3). -/
  | initial {Γ : List Ty} {t : Ty} (field : DeclId) (ownerArgs : List Ty) : Form Γ t
  /-- `value(f, ...)`. -/
  | call {Γ ps : List Ty} {t : Ty} (f : Form Γ (Ty.mkFunc false ps [] none t)) (es : Forms Γ ps) : Form Γ t
  /-- `case e { ... }`. What the arms take out of `e` is only lent to them. -/
  | case {Γ : List Ty} {s t : Ty} {tags : List (String × List Ty)} (e : Form Γ s) (h : Splits s tags) (arms : FormArms Γ tags t) :
      Form Γ t
  /-- `a`, then `b`. -/
  | seq {Γ : List Ty} {s t : Ty} (a : Form Γ s) (b : Form Γ t) : Form Γ t
  /-- Only the result leaves this operation. A removed entry is released
  before the caller can use the result, even within the same statement. -/
  | scope {Γ : List Ty} {t : Ty} (body : Form Γ t) : Form Γ t
  /-- A loop local to one operation. The operands stay put. The values in
  `state` follow them and are replaced together on each trip around. -/
  | loop {Γ state : List Ty} {t : Ty} (start : Forms Γ state) (more : Form (Γ ++ state) (.builtin .bool))
      (next : Forms (Γ ++ state) state) (result : Form (Γ ++ state) t) : Form Γ t
  /-- `b` with the value of `a` beside its operands, which stands after them. So a value that
  is used twice is worked out once: `min(a, b, c)` compares the smaller of two with the next. -/
  | keep {Γ : List Ty} {s t : Ty} (a : Form Γ s) (b : Form (Γ ++ [s]) t) : Form Γ t
  /-- `f` on operands that `es` make: an operator on a case of an enum is the one on its
  number. -/
  | on {Γ Δ : List Ty} {t : Ty} (es : Forms Γ Δ) (f : Form Δ t) : Form Γ t
  /-- A known value of a closed enum (§2.1.4). Its aliases share one tag. -/
  | closedEnum {Γ : List Ty} (d : DeclId) (n : Int64) : Form Γ (.enum_ (.script d) [])
  /-- The number of a value of an engine's enum, and back. In Core-E it is that number, so
  neither writes code.

  The spec lets it hold numbers that no case has (§2.1.4), passes it as a number (§6.1.1) and
  prints it as one (§6.4.2), so nothing in a running program can tell it from an `int`. This
  has to change once something can, as a text or a test that names the enum would. -/
  | number {Γ : List Ty} {o : Option NameId} {n : NameId} (e : Form Γ (.enum_ (.engine o n) [])) : Form Γ (.builtin .int)
  | openEnum {Γ : List Ty} {o : Option NameId} {n : NameId} (e : Form Γ (.builtin .int)) : Form Γ (.enum_ (.engine o n) [])
  /-- Nothing, as after an operation whose result nobody gets: `xs.clear()` takes the old
  items out, and they go with the statement. -/
  | unit {Γ : List Ty} : Form Γ .void

inductive Forms : (Γ : List Ty) → (ts : List Ty) → Type where
  | nil {Γ : List Ty} : Forms Γ []
  | cons {Γ : List Ty} {t : Ty} {ts : List Ty} (e : Form Γ t) (es : Forms Γ ts) : Forms Γ (t :: ts)

/-- One arm for each tag, in the order of the type. -/
inductive FormArms : (Γ : List Ty) → (tags : List (String × List Ty)) → (t : Ty) → Type where
  | nil {Γ : List Ty} {t : Ty} : FormArms Γ [] t
  | cons {Γ : List Ty} {tag : String} {ps : List Ty} {rest : List (String × List Ty)} {t : Ty} (e : Form (Γ ++ ps) t)
      (more : FormArms Γ rest t) : FormArms Γ ((tag, ps) :: rest) t
  /-- The arm raises the program error `kind`. -/
  | raise {Γ : List Ty} {tag : String} {ps : List Ty} {rest : List (String × List Ty)} {t : Ty} (kind : String)
      (more : FormArms Γ rest t) : FormArms Γ ((tag, ps) :: rest) t
  /-- With a message of the program's. -/
  | raiseWith {Γ : List Ty} {tag : String} {ps : List Ty} {rest : List (String × List Ty)} {t : Ty} (kind : String)
      (text : Form (Γ ++ ps) (.builtin .string)) (more : FormArms Γ rest t) : FormArms Γ ((tag, ps) :: rest) t

end

/-- `if e: a else: b`. -/
def Form.if_ {Γ : List Ty} {t : Ty} (e : Form Γ (.builtin .bool)) (a b : Form (Γ ++ []) t) : Form Γ t :=
  .case e .bool (.cons b (.cons a .nil))

/-- The layer of `x` stays: `None` is `None`, and `e` is made of the value inside. -/
def Form.under {Γ : List Ty} {s t : Ty} (x : Form Γ (.option s)) (e : Form (Γ ++ [s]) t) : Form Γ (.option t) :=
  .case x .option (.cons (.row makeNone .nil) (.cons (.row makeSome (.cons e .nil)) .nil))

/-- The host receives a function as a Callable of its declared signature (§6.3.3). -/
def callable (s : Ty) : Option (Row [s] (.builtin .bareCallable)) := if s matches .func .. then some ⟨`func.to_callable⟩ else none

/-! ## An open type as a `Variant` (§3.1.1 points 3 and 5)

The check chooses the operation by the constraints of the type parameter. Which steps it takes hangs on the type put in: a function
is a Callable first, a `Variant` stays what it is, and a type that is nullable brings a layer of `Option`. `Row.settled` writes
them out once that type is known. -/

/-- An `X` or `X?` in a nullable `Variant` that has room for one layer more. If the type put in for `X` is nullable, all its layers
stay, and else a new one goes around. No program has this row. -/
def nativeOption (s t : Ty) (_ : t.peel.2 = .variant) (_ : s.peel.1 = t.peel.1) : Row [s] (.option t) := ⟨`native.option⟩

/-- `x` as a `Variant`. -/
def Form.boxed {Γ : List Ty} : {s : Ty} → Form Γ s → Form Γ .variant
  | .variant, x => x
  | .option s, x => match callable s with
    | some r => box (x.under (.row r (.cons (.arg Γ.length (by simp)) .nil)))
    | none => box x
  | s, x => match callable s with
    | some r => box (.row r (.cons x .nil))
    | none => box x
where
  box {s : Ty} (x : Form Γ s) : Form Γ .variant := .row ⟨`variant.of⟩ (.cons x .nil)

/-- `x` as a `t`: all its layers stay, and those that `t` has beyond them go around. None while the type inside is open. -/
def Form.layered : {Γ : List Ty} → {s : Ty} → Form Γ s → (t : Ty) → Option (Form Γ t)
  | _, .param _, _, .variant | _, .option _, _, .variant => none
  | _, _, x, .variant => some x.boxed
  | Γ, s, x, .option t =>
    if s.peel.1 ≤ t.peel.1 then (x.layered t).map fun e => .row makeSome (.cons e .nil)
    else match s, x with
      | .option s, x => ((Form.arg Γ.length (by simp) : Form (Γ ++ [s]) s).layered t).map x.under
      | _, _ => none
  | _, _, _, _ => none

/-! ## The value of a type without one that is written (§2.2.3) -/

/-- What an open type has. Only the type put in tells whether it has one, and no program has this row. -/
def openDefault (p : TypeParamId) : Row [] (.option (.param p)) := ⟨`open.default⟩

namespace Builtin

/-- `null` as a `Variant`: the `None` of any `X?`, for which the conversion is there. -/
def null {Γ : List Ty} : Form Γ .variant :=
  .row (Library.variant_of (.option (.builtin .bool))) (.cons (.row makeNone .nil) .nil)

def emptyValue {Γ : List Ty} : (b : Builtin) → Form Γ (.builtin b)
  | .bool => .bool false
  | .int => .int 0
  | .float => .float 0
  | .string => .text ""
  | .stringName => .text "" .name
  | .nodePath => .text "" .path
  | .bareArray =>
    .row (Library.container_bare (.array .variant) (.builtin .bareArray)) (.cons (.row (Library.array_new .variant) .nil) .nil)
  | .bareDict => .row (Library.value_default (.builtin .bareDict)) .nil
  | b => .row (if b.elem?.isSome then Library.packed_new (.builtin b) else ⟨Host.named b "new"⟩) .nil

/-- Defaults other than a struct's field initializers (§2.2.3). -/
def fresh : (t : Ty) → Option (Form [] t)
  | .builtin b => some (emptyValue b)
  | .enum_ (.engine ..) [] => some (.openEnum (.int 0))
  | .enum_ (.script d) [] => some (.closedEnum d 0)
  | .option _ => some (.row makeNone .nil)
  | .array t => some (.row (Library.array_new t) .nil)
  | .dict k v => some (.row (Library.dict_new k v) .nil)
  | .variant => some null
  | .param p => some (.case (.row (openDefault p) .nil) .option (.raise "NoDefault" (.cons (.arg 0) .nil)))
  | _ => none

end Builtin

/-- The row `r` on `es`, where types have been put in for type parameters. `default?`: the default of a known type, or that it
has none. -/
def Row.settled (default? : (t : Ty) → Option (Form [] (.option t))) {Γ ps : List Ty} {t : Ty} (r : Row ps t) (es : Forms Γ ps) :
    Form Γ t :=
  let known : Option (Form Γ t) := match ps, t, r, es with
    | [_], .variant, r, .cons x .nil => if r.name == `variant.of then some x.boxed else none
    | [_], .option t, r, .cons x .nil => if r.name == `native.option then x.layered (.option t) else none
    | [], .option t, r, .nil => if r.name == `open.default then (default? t).map (.on .nil) else none
    | _, _, _, _ => none
  known.getD (.row r es)

/-! ## Containers that are written out -/

/-- How a container of the type `t` is written out from any number of parts, each of values of the types `part`. -/
structure Filling (part : List Ty) (t : Ty) where
  {box last : Ty}
  new  : Form [] box
  /-- Takes over the next part. -/
  put  : Form (box :: part) last
  /-- What it is once it has them all. -/
  done : Form [box] t

/-- The types of the values of `n` parts. -/
abbrev Filling.wants {part : List Ty} {t : Ty} (_ : Filling part t) (n : Nat) : List Ty := (List.replicate n part).flatten

end Check
