import Front.Check.Row

/-
What an operation of the language becomes: Core-E with places for the operands, whose types
Lean knows.

tests/core-e/pending/methods.txt says it for every operator, conversion, method and function
that the spec defines itself, and `Language.Table` and `Front.Check.Common` hold those lines as forms. A form is
read in two ways and in no third: `Form.run` writes the code of it, and `Form.fold`
(Check/Const.lean) computes it for constants. So a constant is what the same code gives when
it runs (§3.6.3 point 2).
-/

namespace Check
open Types CoreK Out

/-- The kinds of a text that a source writes: `"..."`, `&"..."` and `^"..."`. -/
inductive TextKind where
  | string | name | path

def TextKind.ty : TextKind → Ty
  | .string => .builtin .string
  | .name => .builtin .stringName
  | .path => .builtin .nodePath

def TextKind.lit : TextKind → String → CoreK.Lit
  | .string, s => .str s
  | .name, s => .name s
  | .path, s => .path s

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
  | row {Γ ps : List Ty} {t : Ty} (r : Names → Row ps t) (es : Forms Γ ps) : Form Γ t
  /-- `value(f, ...)`. -/
  | call {Γ ps : List Ty} {t : Ty} (f : Form Γ (Ty.mkFunc false ps [] none t)) (es : Forms Γ ps) : Form Γ t
  /-- `case e { ... }`. What the arms take out of `e` is only lent to them. -/
  | case {Γ : List Ty} {s t : Ty} {tags : List (String × List Ty)} (e : Form Γ s) (h : ∀ N, Splits N s tags) (arms : FormArms Γ tags t) :
      Form Γ t
  /-- `a`, then `b`. -/
  | seq {Γ : List Ty} {s t : Ty} (a : Form Γ s) (b : Form Γ t) : Form Γ t
  /-- `b` with the value of `a` beside its operands, which stands after them. So a value that
  is used twice is worked out once: `min(a, b, c)` compares the smaller of two with the next. -/
  | keep {Γ : List Ty} {s t : Ty} (a : Form Γ s) (b : Form (Γ ++ [s]) t) : Form Γ t
  /-- `f` on operands that `es` make: an operator on a case of an enum is the one on its
  number. -/
  | on {Γ Δ : List Ty} {t : Ty} (es : Forms Γ Δ) (f : Form Δ t) : Form Γ t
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
  .case e (fun _ => .bool) (.cons b (.cons a .nil))

def Vals.get : {Γ : List Ty} → {t : Ty} → (i : Nat) → Γ[i]? = some t → Vals Γ → Val t
  | _ :: _, _, 0, h, .cons v _ => (Option.some.inj (by simpa using h)) ▸ v
  | _ :: _, _, i + 1, h, .cons _ vs => vs.get i (by simpa using h)

def Vals.append : {Γ ps : List Ty} → Vals Γ → Vals ps → Vals (Γ ++ ps)
  | _, _, .nil, ws => ws
  | _, _, .cons v vs, ws => .cons v (vs.append ws)

/-- `fail(ask rt.fail.K(site))`, with a message `rt.fail_with.K`. -/
def raise (t : Ty) (kind : String) (text : Option (Val (.builtin .string))) (N : Names) (loc : Loc) : W (Block t) := do
  let site : Code := .atom (.lit (.loc loc))
  match text with
  | none =>
    let r ← modifyGet fun w => let (r, tables) := w.tables.raiser kind; (r, { w with tables })
    leaves t (pure (.fail loc (.op (.ask r) [site] loc)))
  | some m =>
    let string ← N.id (.builtin .string)
    let r ← modifyGet fun w => let (r, tables) := w.tables.raiserWith kind string; (r, { w with tables })
    let a ← modifyGet (·.use m.x false)
    leaves t (pure (.fail loc (.op (.ask r) [site, .atom a] loc)))

mutual

/-- Writes the code of the operation on operands that have run. -/
def Form.run (N : Names) (loc : Loc) {Γ : List Ty} {t : Ty} : Form Γ t → Vals Γ → W (Val t)
  | .arg i h, vs => pure (vs.get i h)
  | .int n, _ => return .int n
  | .bool b, _ => return .bool b
  | .float x, _ => do return .lit _ (.float x) (← N.id (.builtin .float))
  | .text s k, _ => do return .lit _ (k.lit s) (← N.id k.ty)
  | .row r es, vs => do (r N).run N (← es.run N loc vs) loc
  | .call f es, vs => do
    let f ← f.run N loc vs
    (calling N).run N (.cons f (← es.run N loc vs)) loc
  | .case e h arms, vs => do
    let v ← e.run N loc vs
    v.cases N (h N) (arms.run N loc vs) loc
  | .seq a b, vs => do
    let _ ← a.run N loc vs
    b.run N loc vs
  | .keep a b, vs => do
    let v ← a.run N loc vs
    b.run N loc (vs.append (.cons v .nil))
  | .on es f, vs => do f.run N loc (← es.run N loc vs)
  | .number e, vs => do return .ofVar' _ (← e.run N loc vs).x
  | .openEnum e, vs => do return .ofVar' _ (← e.run N loc vs).x
  | .unit, _ => return nothing .void

def Forms.run (N : Names) (loc : Loc) {Γ ts : List Ty} : Forms Γ ts → Vals Γ → W (Vals ts)
  | .nil, _ => pure .nil
  | .cons e es, vs => do
    let v ← e.run N loc vs
    return .cons v (← es.run N loc vs)

def FormArms.run (N : Names) (loc : Loc) {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : FormArms Γ tags t → Vals Γ → Arms t tags
  | .nil, _ => .nil
  | .cons e more, vs => .cons (fun ps => block (e.run N loc (vs.append ps)) loc) (more.run N loc vs)
  | .raise kind more, vs => .cons (fun _ => raise t kind none N loc) (more.run N loc vs)
  | .raiseWith kind text more, vs =>
    .cons (fun ps => do raise t kind (some (← text.run N loc (vs.append ps))) N loc) (more.run N loc vs)

end

end Check
