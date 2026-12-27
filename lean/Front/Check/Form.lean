module

public import Front.Check.Row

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

end Check
