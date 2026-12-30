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

/-- `n` layers around a type. -/
@[expose] def layers : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => .option (layers n t)

def nativeOption (s t : Ty) : Row [s] (.option t) := ⟨`native.option⟩

/-- `x` as a `Variant`. -/
def Form.boxed {Γ : List Ty} (inspect : Bool) : {s : Ty} → Form Γ s → Form Γ .variant
  | .variant, x => x
  | .option s, x => match callable s with
    | some r => box (x.under (.row r (.cons (.arg Γ.length (by simp)) .nil)))
    | none => box x
  | s, x => match callable s with
    | some r => box (.row r (.cons x .nil))
    | none => box x
where
  box {s : Ty} (x : Form Γ s) : Form Γ .variant :=
    .row (if inspect then Library.variant_inspect s else Library.variant_of s) (.cons x .nil)

/-- A native payload under its existing layers, as a Variant with `n` outer options.
Only the innermost optional tag goes into the host value. -/
def Form.layered (inspect : Bool) : {Γ : List Ty} → {s : Ty} → Form Γ s → (n : Nat) → Form Γ (layers n .variant)
  | _, _, x, 0 => x.boxed inspect
  | Γ, .option s, x, n + 1 =>
    if s.peel.2 matches .param _ then .row ⟨if inspect then `native.inspect else `native.option⟩ (.cons x .nil)
    else if s.layerCount ≤ n then .row makeSome (.cons (x.layered inspect n) .nil)
    else x.under ((Form.arg Γ.length (by simp) : Form (Γ ++ [s]) s).layered inspect n)
  | _, _, x, n + 1 => .row makeSome (.cons (x.layered inspect n) .nil)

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

namespace Builtin

abbrev int : Ty := .builtin .int
abbrev float : Ty := .builtin .float
abbrev bool : Ty := .builtin .bool

def of1 {Γ : List Ty} {a t : Ty} (r : Row [a] t) (x : Form Γ a) : Form Γ t := .row r (.cons x .nil)
def of2 {Γ : List Ty} {a b t : Ty} (r : Row [a, b] t) (x : Form Γ a) (y : Form Γ b) : Form Γ t :=
  .row r (.cons x (.cons y .nil))

/-- What is there, or the program error `kind`. -/
def promised {Γ : List Ty} {t : Ty} (kind : String) (x : Form Γ (.option t)) : Form Γ t :=
  .case x .option (.raise kind (.cons (.arg Γ.length (by simp)) .nil))

end Builtin

section
open _root_.Check.Builtin (int float bool of1 of2)

/-! ## Between the engine's value types (§3.1.1 point 2) -/

/-- In the plane of its first two axes. -/
def standing : Form [.builtin .transform2D] (.builtin .transform3D) :=
  let axis (name : String) : Form [.builtin .transform2D] (.builtin .vector2) := .row ⟨.str `Transform2D name⟩ (.cons (.arg 0) .nil)
  let part (v : Form [.builtin .transform2D] (.builtin .vector2)) (name : String) : Form [.builtin .transform2D] (.builtin .float) :=
    .row ⟨.str `Vector2 name⟩ (.cons v .nil)
  let point (x y z : Form [.builtin .transform2D] (.builtin .float)) : Form [.builtin .transform2D] (.builtin .vector3) :=
    .row ⟨`Vector3.new.float.float.float⟩ (.cons x (.cons y (.cons z .nil)))
  let flat (name : String) := point (part (axis name) "x") (part (axis name) "y") (.float 0)
  .row ⟨`Transform3D.new.Vector3.Vector3.Vector3.Vector3⟩
    (.cons (flat "x") (.cons (flat "y") (.cons (point (.float 0) (.float 0) (.float (1.0 : Float).toBits)) (.cons (flat "origin") .nil))))

/-- Around the zero point. -/
def aboutOrigin : Form [.builtin .basis] (.builtin .transform3D) :=
  let zero : Form [.builtin .basis] (.builtin .vector3) := .row (ps := []) ⟨`Vector3.new⟩ .nil
  .row (ps := [.builtin .basis, .builtin .vector3]) ⟨`Transform3D.new.Basis.Vector3⟩ (.cons (.arg 0) (.cons zero .nil))

/-- By a row of the library, or by several. -/
def widening : (s t : Builtin) → Option (Row [.builtin s] (.builtin t) ⊕ Form [.builtin s] (.builtin t))
  | .int, .float => some (.inl Library.floatOfInt)
  | .vector2i, .vector2 => some (.inl ⟨`Vector2.new.Vector2i⟩)
  | .vector3i, .vector3 => some (.inl ⟨`Vector3.new.Vector3i⟩)
  | .vector4i, .vector4 => some (.inl ⟨`Vector4.new.Vector4i⟩)
  | .rect2i, .rect2 => some (.inl ⟨`Rect2.new.Rect2i⟩)
  | .basis, .transform3D => some (.inr aboutOrigin)
  | .transform2D, .transform3D => some (.inr standing)
  | .transform3D, .projection => some (.inl ⟨`Projection.new.Transform3D⟩)
  | .string, .stringName => some (.inl Library.text_name)
  | .string, .nodePath => some (.inl Library.text_path)
  | .stringName, .string => some (.inl Library.text_of_name)
  | .nodePath, .string => some (.inl Library.text_of_path)
  | _, _ => none

/-! ## From a `Variant` (§6.1.2 point 1)

Both annotated iteration and bulk input from a bare container use these conversions. They rest on the type alone. Where that is a
type parameter, `Row.settled` writes them out. -/

/-- §6.1.2 permits integral floats in the signed 64-bit range only. Check
the range before truncating, and compare to the original without rounding. -/
private def receivedInt (fault : String) : Form [float] int :=
  let lo : Form [float] bool := of2 Library.leIntFloat (.int (-9223372036854775808)) (.arg 0)
  let hi : Form [float] bool := of2 Library.leFloatInt (.arg 0) (.int 9223372036854775807)
  let exact : Form [float, int] int :=
    .case (of2 Library.eqIntFloat (.arg 1) (.arg 0)) .bool (.raise fault (.cons (.arg 1) .nil))
  .case (.if_ lo hi (.bool false)) .bool
    (.raise fault (.cons (.keep (of1 Library.intOfFloat (.arg 0)) exact) .nil))

/-- Test the native kind before applying its selected conversion. -/
def fromKind {s t : Ty} (how : Form [s] t) (other : Form [.variant] t) : Form [.variant] t :=
  .case (of1 (Library.variant_as s) (.arg 0)) .option
    (.cons other (.cons (.on (.cons (.arg 1) .nil) how) .nil))

private def receiveInt (fault : String) : Form [.variant] int :=
  fromKind (receivedInt fault) (Builtin.promised fault (of1 (Library.variant_as int) (.arg 0)))

def receivesItem (t : Ty) : Bool := t matches .packedScene _ | .array _ | .dict ..

/-- As a `t`, which has a form for the engine (§6.1.1), or the program error `fault`. -/
def receive (fault : String) : (t : Ty) → Form [.variant] t
  | .variant => .arg 0
  | .param _ | .option (.param _) => .row ⟨.str `variant.receive fault⟩ (.cons (.arg 0) .nil)
  | .builtin .int => receiveInt fault
  | .enum_ (.engine ..) [] => .openEnum (receiveInt fault)
  | .enum_ (.script d) [] =>
    let t : Ty := .enum_ (.script d) []
    let value := of1 (Library.variant_of int) (receiveInt fault)
    Builtin.promised fault (of1 (Library.variant_as t) value)
  | .option t =>
    -- An object that may be missing is one item, and `null` where any other value may is `None` as well.
    if Builtin.Host.isObject t then Builtin.promised fault (of1 (Library.variant_as (.option t)) (.arg 0)) else
    let some_ : Form [.variant] (.option t) := of1 makeSome (receive fault t)
    .case (of1 Library.variant_isNil (.arg 0)) .bool (.cons some_ (.cons (.row makeNone .nil) .nil))
  | .builtin b =>
    let own : Form [.variant] (.builtin b) := Builtin.promised fault (of1 (Library.variant_as (.builtin b)) (.arg 0))
    Front.builtinNames.foldl (init := own) fun other (_, s) => match widening s b with
      | some (.inl r) => fromKind (of1 r (.arg 0)) other
      | some (.inr f) => fromKind f other
      | none => other
  | t => Builtin.promised fault (of1 (if receivesItem t then Library.variant_item t else Library.variant_as t) (.arg 0))

end

namespace Builtin

/-- `==` on two values of one type that has parts, or is a type parameter; functions, signals
and tasks are the same or not. -/
def sameType (t : Ty) : Form [t, t] bool :=
  of2 (if t matches .func .. | .signal .. | .task _ then (Library.handle_same t) else (Library.value_eq t))
    (.arg 0) (.arg 1)

/-- Top-level equality allows exactly one extra pair of numeric kinds (§4.4.2). -/
def variantNumbers : Form [.variant, .variant] bool :=
  let intFloat : Form [.variant, .variant] bool :=
    .case (of1 (Library.variant_as int) (.arg 0)) .option
      (.cons (.bool false) (.cons
        (.case (of1 (Library.variant_as float) (.arg 1)) .option
          (.cons (.bool false) (.cons (of2 Library.eqIntFloat (.arg 2) (.arg 3)) .nil))) .nil))
  .if_ (sameType .variant) (.bool true)
    (.if_ intFloat (.bool true) (.on (.cons (.arg 1) (.cons (.arg 0) .nil)) intFloat))

end Builtin

namespace Operator
abbrev bool : Ty := .builtin .bool

/-- `==` under `n` layers of `Option` on both sides: the same layer is empty in both, or none is
and what is inside is equal. -/
def under {u v : Ty} (f : Form [u, v] bool) : (n : Nat) → Form [layers n u, layers n v] bool
  | 0 => f
  | n + 1 => .case (.arg 0) .option
      (.cons (.case (.arg 1) .option (.cons (.bool true) (.cons (.bool false) .nil)))
        (.cons (.case (.arg 1) .option (.cons (.bool false)
          (.cons (.on (.cons (.arg 2) (.cons (.arg 3) .nil)) (under f n)) .nil))) .nil))

/-- Both operands have room for every layer that an open type can bring. -/
def withVariant (l r : Ty) (numbers : Bool) : Form [l, r] bool :=
  let outer (t : Ty) := if t.peel.2 matches .param _ then t.peel.1 else t.layerCount - 1
  let n := max (outer l) (outer r)
  let f := if numbers then Builtin.variantNumbers else Builtin.sameType .variant
  .on (.cons ((Form.arg 0 : Form [l, r] l).layered true n) (.cons ((Form.arg 1 : Form [l, r] r).layered true n) .nil)) (under f n)

end Operator

/-- The checker supplies both forms for an open element type. Only the
selected one is emitted, once its binding representation is known. -/
def Form.byBinding {Γ : List Ty} {u t : Ty} (xs : Form Γ (.array u)) (body : Bool → Form Γ t) : Form Γ t :=
  if u.peel.2 matches .param _ then
    .row ⟨`array.by_binding⟩ (.cons xs (.cons (body true) (.cons (body false) .nil)))
  else body (Builtin.Host.boundItem u)

/-- The row `r` on `es`, where types have been put in for type parameters. `default?`: the default of a known type, or that it
has none. -/
def Row.settled (default? : (t : Ty) → Option (Form [] (.option t))) {Γ ps : List Ty} {t : Ty} (r : Row ps t) (es : Forms Γ ps) :
    Form Γ t :=
  let known : Option (Form Γ t) := match r.name, ps, t, es with
    | `variant.of, [_], .variant, .cons x .nil | `variant.inspect, [_], .variant, .cons x .nil =>
      some (x.boxed (r.name == `variant.inspect))
    | `native.option, [_], .option t, .cons x .nil | `native.inspect, [_], .option t, .cons x .nil =>
      if h : layers t.peel.1 .variant = t then some (h ▸ x.layered (r.name == `native.inspect) (t.peel.1 + 1)) else none
    | `array.by_binding, [.array _, a, b], t, .cons xs (.cons yes (.cons no .nil)) =>
      if h : a = t ∧ b = t then some (xs.byBinding fun bound => if bound then h.1 ▸ yes else h.2 ▸ no) else none
    | `native.item, [item, s], .builtin .bool, es => some (.on es (Operator.withVariant item s (item != .variant)))
    | `open.default, [], .option t, .nil => (default? t).map (.on .nil)
    | .str `variant.receive fault, [.variant], t, es => some (.on es (receive fault t))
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
