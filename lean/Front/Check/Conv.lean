import Front.Check.State
import Front.Reads
import Library
import Front.Proof.Reads

/-
How a value of one type becomes one of another (§3.1.1).

`How s t` describes a conversion for constant evaluation. `convert`
finds it. It branches on nothing but the forms of the two types and on `⊑`, whose answer no
repair changes. That a type has a representation for the engine is demanded, since a yes
there may be no more than doubt (`Judge.demand`).
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-- `s ⊑ t`, in some view of the project. No repair takes it back. -/
def Above (s t : Ty) : Prop := ∃ (v : DeclView) (Δ : Env), keeps v.hier Δ s t = true

/-! ## Conversions -/

inductive How : Ty → Ty → Type where
  | same {t : Ty} : How t t
  | up {s t : Ty} (h : Above s t) : How s t
  /-- By a row of the library. -/
  | row {s t : Ty} (r : Row [s] t) : How s t
  | seq {s u t : Ty} (h : How s u) (k : How u t) : How s t
  /-- A new layer of `Option` goes around. -/
  | wrap {s t : Ty} (h : How s t) : How s (.option t)
  /-- The layer stays: `None` is `None`, and the value inside converts. -/
  | under {s t : Ty} (h : How s t) : How (.option s) (.option t)
  | result {a b e f : Ty} (h : How a b) (k : How e f) : How (.result a e) (.result b f)

/-- The same on an operand of a larger operation. -/
def How.form : {Γ : List Ty} → {s t : Ty} → How s t → Form Γ s → Form Γ t
  | _, _, _, .same, x => x
  | _, _, _, .up _, x => .row Builtin.sameAs (.cons x .nil)
  | _, _, _, .row r, x => .row r (.cons x .nil)
  | _, _, _, .seq h k, x => k.form (h.form x)
  | _, _, _, .wrap h, x => .row makeSome (.cons (h.form x) .nil)
  | Γ, _, _, .under h, x => .case x .option
      (.cons (.row makeNone .nil) (.cons (.row makeSome (.cons (h.form (.arg Γ.length (by simp))) .nil)) .nil))
  | Γ, _, _, .result h k, x => .case x .result
      (.cons (.row makeOk (.cons (h.form (.arg Γ.length (by simp))) .nil))
        (.cons (.row makeErr (.cons (k.form (.arg Γ.length (by simp))) .nil)) .nil))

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
    if ← plain e then return some (.row (Library.enum_int (.enum_ e as))) else return none
  | .enum_ e as, .builtin .float => do
    if ← plain e then return some (.seq (.row (Library.enum_int (.enum_ e as))) (.row Library.floatOfInt)) else return none
  | _, _ => return none
where
  /-- Without fields, so that it is a number. -/
  plain (e : EnumRef) : Judge St Bool :=
    .walk (fun v => .ok (v.hier.isPlainEnum e)) fun m h => by
      rw [Front.plainEnum_same m e]; exact h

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
  .rests (Front.orderReads Δ s t) (fun v => if h : keeps v.hier Δ s t = true then some ⟨v, Δ, h⟩ else none) <| by
    have r := Front.keeps_reads Δ s t
    refine ⟨r.firm, fun m o => ?_⟩
    obtain ⟨a, b⟩ := r.same m o
    refine ⟨a, ?_⟩
    split <;> split <;> simp_all

/-- `t` has a representation for the engine. -/
def crosses (f : From) : List Ty → Judge St Unit
  | [] => pure ()
  | t :: ts => do
    -- What a type parameter stands for may have no form for the engine, and a constraint would say so.
    if t matches .param _ then .demand (Front.mayHave f.Δ .native t) (Front.mayHave_no · ·) (.lacks t .native) f.at_
    else .demand (Front.mayHave f.Δ .native t) (Front.mayHave_no · ·) (.mismatch f.is f.wants) f.at_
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

/-- To a type that only the engine reads (§3.1.1 point 5). -/
def deliver (f : From) : (s t : Ty) → Option (Judge St (How s t))
  | .variant, _ => none
  | .signal _ ps, .variant | .option (.signal _ ps), .variant => some do
    isOpen f
    crosses f ps
    return .row (Library.variant_of _)
  | s, .variant => some do
    crosses f [s]
    if f.tight then .demand (Front.mayHave f.Δ .notNil s) (Front.mayHave_no · ·) (.mismatch f.is f.wants) f.at_
    return .row (Library.variant_of _)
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
