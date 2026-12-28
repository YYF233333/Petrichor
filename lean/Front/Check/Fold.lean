module

public import Front.Check.FoldRow

public section

/-
Computing with constants (docs/spec 03 §3.6.3): what a `Form` gives on operands that are known.
-/

namespace Check
open Types
open Front (ConstVal)

/-! ## What is no constant -/

mutual

/-- No row of the form runs code of a program or of the engine, whichever way it goes (§3.6.3
point 1). -/
def Form.isPure {Γ : List Ty} {t : Ty} : Form Γ t → Bool
  | .arg .. | .closedEnum .. | .int _ | .bool _ | .float _ | .text .. | .unit => true
  | .row r es => r.isPure && es.isPure
  | .initial .. | .call .. => false
  | .case e _ arms => e.isPure && arms.isPure
  | .seq a b | .keep a b => a.isPure && b.isPure
  | .scope a => a.isPure
  | .loop start more next result => start.isPure && more.isPure && next.isPure && result.isPure
  | .on es f => es.isPure && f.isPure
  | .number e | .openEnum e => e.isPure

def Forms.isPure {Γ ts : List Ty} : Forms Γ ts → Bool
  | .nil => true
  | .cons e es => e.isPure && es.isPure

def FormArms.isPure {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : FormArms Γ tags t → Bool
  | .nil => true
  | .cons e more => e.isPure && more.isPure
  | .raise _ more => more.isPure
  | .raiseWith _ text more => text.isPure && more.isPure

end

/-! ## Operands -/

/-- Whose a container is that stands at a place. -/
inductive Whose where
  /-- The form made it with `keep`, and may change it. -/
  | form
  /-- A constant is read-only (§3.6.3 point 1). -/
  | constant
  /-- It stands at another place too. -/
  | shared
  deriving DecidableEq, Repr

structure Operand where
  value : ConstVal
  whose : Whose := .constant

mutual

/-- The place whose value the form is, seen as something else perhaps. -/
def Form.place? {Γ : List Ty} {t : Ty} : Form Γ t → Option Nat
  | .arg i _ => some i
  | .row r es => if r.name == `view then es.place? else none
  | _ => none

/-- That of the first of them. -/
def Forms.place? {Γ ts : List Ty} : Forms Γ ts → Option Nat
  | .nil => none
  | .cons e _ => e.place?

end

/-- Which arm a value takes, and what the arm gets of it. -/
def armOf : ConstVal → Except Stop (Nat × List Operand)
  | .bool b => .ok (if b then 1 else 0, [])
  | .none => .ok (0, [])
  | .some v => .ok (1, [{ value := v }])
  | .ok v => .ok (0, [{ value := v }])
  | .err v => .ok (1, [{ value := v }])
  | .later => .error .later
  -- The case of an enum: no operation of the language asks for it.
  | _ => .error (.missing `case)

/-! ## Going through -/

/-- A value, and what the places hold then. -/
abbrev Folds (α : Type) := List Operand → Except Stop (α × List Operand)

/-- A row has given `x.1`, and changed what stands at the place `i` to `x.2`. What stands at none
can be a part of something that does. -/
def stored (name : Lean.Name) (i : Option Nat) (x : ConstVal × ConstVal) : Folds ConstVal := fun env =>
  match i with
  | none => .error (.missing name)
  | some i => match env[i]? with
    | some { whose := .form, .. } => .ok (x.1, env.set i ⟨x.2, .form⟩)
    | some { whose := .constant, .. } => .error (.fails "ReadOnly")
    | _ => .error (.missing name)

mutual

def Form.eval (domain : Folding.Domain) {Γ : List Ty} {t : Ty} : Form Γ t → Folds ConstVal
  | .arg i _, env => match env[i]? with
    -- Of a value that only loading gives, nobody knows whether making it fails.
    | some { value := .later, .. } => .error .later
    | some x => .ok (x.value, env)
    | none => .error (.missing `arg)
  | .closedEnum d n, env => .ok (.enum_ (.script d) n, env)
  | .int n, env => .ok (.int n, env)
  | .bool b, env => .ok (.bool b, env)
  | .float x, env => .ok (.float x, env)
  | .text s k, env => .ok (match k with | .string => .string s | .name => .stringName s | .path => .nodePath s, env)
  | .row (ps := ps) r es, env => do
    let (vs, env) ← es.eval domain env
    let name := r.name
    let x ← Row.fold domain name ps t vs
    if Row.changes name then stored name (es.place?) x env else .ok (x.1, env)
  | .initial .., _ | .call .., _ => .error (.missing `call)
  | .case e _ arms, env => do
    let (v, env) ← e.eval domain env
    let (k, vs) ← armOf v
    arms.eval domain k vs env
  | .seq a b, env => do
    let (_, env) ← a.eval domain env
    b.eval domain env
  | .scope a, env => a.eval domain env
  -- Only the program expands a library row into a loop. A constant is
  -- computed from the row itself, including the limit on constant data.
  | .loop .., _ => .error (.missing `loop)
  | .keep a b, env => do
    let (v, env) ← a.eval domain env
    let (w, inner) ← b.eval domain (env ++ [⟨v, .form⟩])
    .ok (w, inner.take env.length)
  | .on es f, env => do
    let (vs, env) ← es.eval domain env
    let (v, _) ← f.eval domain (vs.map (⟨·, .shared⟩))
    .ok (v, env)
  | .number e, env => do
    let (v, env) ← e.eval domain env
    match v with
    | .enum_ _ n => .ok (.int n, env)
    | .later => .error .later
    | _ => .error (.missing `number)
  | .openEnum (o := o) (n := x) e, env => do
    let (v, env) ← e.eval domain env
    match v with
    | .int n => .ok (.enum_ (.engine o x) n, env)
    | .later => .error .later
    | _ => .error (.missing `openEnum)
  | .unit, env => .ok (.none, env)

def Forms.eval (domain : Folding.Domain) {Γ ts : List Ty} : Forms Γ ts → Folds (List ConstVal)
  | .nil, env => .ok ([], env)
  | .cons e es, env => do
    let (v, env) ← e.eval domain env
    let (vs, env) ← es.eval domain env
    .ok (v :: vs, env)

/-- The `k`-th arm, which gets `vs`. -/
def FormArms.eval (domain : Folding.Domain) {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : FormArms Γ tags t → Nat → List Operand → Folds ConstVal
  | .nil, _, _, _ => .error (.missing `case)
  | .cons e _, 0, vs, env => do
    let (v, inner) ← e.eval domain (env ++ vs)
    .ok (v, inner.take env.length)
  | .cons _ more, k + 1, vs, env => more.eval domain k vs env
  | .raise kind _, 0, _, _ => .error (.fails kind)
  | .raise _ more, k + 1, vs, env => more.eval domain k vs env
  | .raiseWith kind text _, 0, vs, env => do
    let _ ← text.eval domain (env ++ vs)
    .error (.fails kind)
  | .raiseWith _ _ more, k + 1, vs, env => more.eval domain k vs env

end

/-- An item of a constant can be one that only loading gives. That is said in one way. -/
def Folded.of : ConstVal → Folded
  | .later => .not .later
  | v => .known v

/-- What the form gives on these operands, one for each of `Γ`. -/
def Form.fold {Γ : List Ty} {t : Ty} (f : Form Γ t) (domain : Folding.Domain) (vs : List ConstVal) : Folded :=
  if !f.isPure then .never
  else match f.eval domain (vs.map (⟨·, .constant⟩)) with
    | .ok (v, _) => .of v
    | .error e => .not e

theorem Folded.of_ne (v : ConstVal) : Folded.of v ≠ .never := by cases v <;> simp [Folded.of]

/-- Which expression is a constant hangs on what it does, and never on its operands. -/
theorem Form.fold_never {Γ : List Ty} {t : Ty} (f : Form Γ t) (domain : Folding.Domain) (vs : List ConstVal) :
    f.fold domain vs = .never ↔ f.isPure = false := by
  unfold Form.fold
  cases f.isPure with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_false]
    generalize f.eval domain (vs.map (⟨·, .constant⟩)) = x
    cases x <;> simp [Folded.of_ne]

end Check
