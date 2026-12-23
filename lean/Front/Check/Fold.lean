import Front.Check.FoldRow

/-
Computing with constants (docs/spec 03 §3.6.3): what a `Form` gives on operands that are known.
It goes through a form as `Form.run` does when it writes the code: in the same order, with the
same operands behind the same places. So the two agree as soon as each row does.
-/

namespace Check
open Types
open Front (ConstVal)

/-! ## What is no constant -/

mutual

/-- No row of the form runs code of a program or of the engine, whichever way it goes (§3.6.3
point 1). -/
def Form.isPure (N : Names) {Γ : List Ty} {t : Ty} : Form Γ t → Bool
  | .arg .. | .int _ | .bool _ | .float _ | .text .. | .unit => true
  | .row r es => Row.isPure (r N).name && es.isPure N
  | .call .. => false
  | .case e _ arms => e.isPure N && arms.isPure N
  | .seq a b | .keep a b => a.isPure N && b.isPure N
  | .on es f => es.isPure N && f.isPure N
  | .number e | .openEnum e => e.isPure N

def Forms.isPure (N : Names) {Γ ts : List Ty} : Forms Γ ts → Bool
  | .nil => true
  | .cons e es => e.isPure N && es.isPure N

def FormArms.isPure (N : Names) {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : FormArms Γ tags t → Bool
  | .nil => true
  | .cons e more => e.isPure N && more.isPure N
  | .raise _ more => more.isPure N
  | .raiseWith _ text more => text.isPure N && more.isPure N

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
def Form.place? (N : Names) {Γ : List Ty} {t : Ty} : Form Γ t → Option Nat
  | .arg i _ => some i
  | .row r es => if (r N).name == `view then es.place? N else none
  | _ => none

/-- That of the first of them. -/
def Forms.place? (N : Names) {Γ ts : List Ty} : Forms Γ ts → Option Nat
  | .nil => none
  | .cons e _ => e.place? N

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

def Form.eval (N : Names) {Γ : List Ty} {t : Ty} : Form Γ t → Folds ConstVal
  | .arg i _, env => match env[i]? with
    -- Of a value that only loading gives, nobody knows whether making it fails.
    | some { value := .later, .. } => .error .later
    | some x => .ok (x.value, env)
    | none => .error (.missing `arg)
  | .int n, env => .ok (.int n, env)
  | .bool b, env => .ok (.bool b, env)
  | .float x, env => .ok (.float x, env)
  | .text s k, env => .ok (match k with | .string => .string s | .name => .stringName s | .path => .nodePath s, env)
  | .row (ps := ps) r es, env => do
    let (vs, env) ← es.eval N env
    let name := (r N).name
    let x ← Row.fold name ps t vs
    if Row.changes name then stored name (es.place? N) x env else .ok (x.1, env)
  | .call .., _ => .error (.missing `call)
  | .case e _ arms, env => do
    let (v, env) ← e.eval N env
    let (k, vs) ← armOf v
    arms.eval N k vs env
  | .seq a b, env => do
    let (_, env) ← a.eval N env
    b.eval N env
  | .keep a b, env => do
    let (v, env) ← a.eval N env
    let (w, inner) ← b.eval N (env ++ [⟨v, .form⟩])
    .ok (w, inner.take env.length)
  | .on es f, env => do
    let (vs, env) ← es.eval N env
    let (v, _) ← f.eval N (vs.map (⟨·, .shared⟩))
    .ok (v, env)
  | .number e, env => do
    let (v, env) ← e.eval N env
    match v with
    | .enum_ _ n => .ok (.int n, env)
    | .later => .error .later
    | _ => .error (.missing `number)
  | .openEnum (o := o) (n := x) e, env => do
    let (v, env) ← e.eval N env
    match v with
    | .int n => .ok (.enum_ (.engine o x) n, env)
    | .later => .error .later
    | _ => .error (.missing `openEnum)
  | .unit, env => .ok (.none, env)

def Forms.eval (N : Names) {Γ ts : List Ty} : Forms Γ ts → Folds (List ConstVal)
  | .nil, env => .ok ([], env)
  | .cons e es, env => do
    let (v, env) ← e.eval N env
    let (vs, env) ← es.eval N env
    .ok (v :: vs, env)

/-- The `k`-th arm, which gets `vs`. -/
def FormArms.eval (N : Names) {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : FormArms Γ tags t → Nat → List Operand → Folds ConstVal
  | .nil, _, _, _ => .error (.missing `case)
  | .cons e _, 0, vs, env => do
    let (v, inner) ← e.eval N (env ++ vs)
    .ok (v, inner.take env.length)
  | .cons _ more, k + 1, vs, env => more.eval N k vs env
  | .raise kind _, 0, _, _ => .error (.fails kind)
  | .raise _ more, k + 1, vs, env => more.eval N k vs env
  | .raiseWith kind text _, 0, vs, env => do
    let _ ← text.eval N (env ++ vs)
    .error (.fails kind)
  | .raiseWith _ _ more, k + 1, vs, env => more.eval N k vs env

end

/-- An item of a constant can be one that only loading gives. That is said in one way. -/
def Folded.of : ConstVal → Folded
  | .later => .not .later
  | v => .known v

/-- What the form gives on these operands, one for each of `Γ`. -/
def Form.fold (N : Names) {Γ : List Ty} {t : Ty} (f : Form Γ t) (vs : List ConstVal) : Folded :=
  if !f.isPure N then .never
  else match f.eval N (vs.map (⟨·, .constant⟩)) with
    | .ok (v, _) => .of v
    | .error e => .not e

/-! ## What is known early stays true -/

/-- More is known of the operands. -/
inductive EnvLe : List Operand → List Operand → Prop where
  | nil : EnvLe [] []
  | cons {x y : ConstVal} {o : Whose} {a b : List Operand} (h : Early x y) (hs : EnvLe a b) : EnvLe (⟨x, o⟩ :: a) (⟨y, o⟩ :: b)

/-- `v` with the places as they are then. -/
def EvalLe {α : Type} (R : α → α → Prop) : α × List Operand → α × List Operand → Prop := fun a b => R a.1 b.1 ∧ EnvLe a.2 b.2

/-- What has to hold of each row: what it gives on operands that are known in part stays true. -/
def RowsLe : Prop := ∀ name ps r vs ws, EarlyAll vs ws →
  Stop.Le (fun a b => Early a.1 b.1 ∧ Early a.2 b.2) (Row.fold name ps r vs) (Row.fold name ps r ws)

theorem EnvLe.append {a b c d : List Operand} (h : EnvLe a b) (g : EnvLe c d) : EnvLe (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem EnvLe.length {a b : List Operand} (h : EnvLe a b) : a.length = b.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem EnvLe.take {a b : List Operand} (h : EnvLe a b) (n : Nat) : EnvLe (a.take n) (b.take n) := by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons h _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons h (ih n)

theorem EnvLe.at_ {a b : List Operand} (h : EnvLe a b) (i : Nat) :
    (a[i]? = none ∧ b[i]? = none) ∨ ∃ x y o, a[i]? = some ⟨x, o⟩ ∧ b[i]? = some ⟨y, o⟩ ∧ Early x y := by
  induction h generalizing i with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons x y o _ _ h _ ih => cases i with
    | zero => exact .inr ⟨x, y, o, rfl, rfl, h⟩
    | succ i => simpa using ih i

theorem EnvLe.set {a b : List Operand} (h : EnvLe a b) (i : Nat) {x y : ConstVal} {o : Whose} (k : Early x y) :
    EnvLe (a.set i ⟨x, o⟩) (b.set i ⟨y, o⟩) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h hs ih => cases i with
    | zero => exact .cons k hs
    | succ i => exact .cons h (ih i)

theorem EnvLe.of {vs ws : List ConstVal} {o : Whose} (h : EarlyAll vs ws) : EnvLe (vs.map (⟨·, o⟩)) (ws.map (⟨·, o⟩)) := by
  induction vs generalizing ws with
  | nil => cases h; exact .nil
  | cons v vs ih => cases h with | cons h hs => exact .cons h (ih hs)

theorem armOf_le {v w : ConstVal} (h : Early v w) :
    Stop.Le (fun a b => a.1 = b.1 ∧ EnvLe a.2 b.2) (armOf v) (armOf w) := by
  cases h with
  | later => exact .later
  | same =>
    cases v <;> first
      | exact .later
      | exact .missing
      | exact .known ⟨rfl, .nil⟩
      | exact .known ⟨rfl, .cons .same .nil⟩
  | some h | ok h | err h => exact .known ⟨rfl, .cons h .nil⟩
  | fields | array | dict | parts => exact .missing

theorem stored_le {name : Lean.Name} {i : Option Nat} {x y : ConstVal × ConstVal} (h : Early x.1 y.1 ∧ Early x.2 y.2) {a b : List Operand}
    (l : EnvLe a b) : Stop.Le (EvalLe Early) (stored name i x a) (stored name i y b) := by
  cases i with
  | none => exact .missing
  | some i =>
    rcases l.at_ i with ⟨ha, hb⟩ | ⟨x', y', o, ha, hb, _⟩
    · simp only [stored, ha]; exact .missing
    · cases o with
      | form => simp only [stored, ha, hb]; exact .known ⟨h.1, l.set i h.2⟩
      | constant => simp only [stored, ha, hb]; exact .fails
      | shared => simp only [stored, ha]; exact .missing

section
variable (N : Names)

mutual

theorem Form.eval_le (rows : RowsLe) {Γ : List Ty} {t : Ty} : (f : Form Γ t) → {a b : List Operand} → EnvLe a b →
    Stop.Le (EvalLe Early) (f.eval N a) (f.eval N b)
  | .arg i _, a, b, l => by
    rcases l.at_ i with ⟨ha, _⟩ | ⟨x, y, o, ha, hb, k⟩
    · simp only [Form.eval, ha]; exact .missing
    · by_cases e : x = .later
      · subst e; simp only [Form.eval, ha]; exact .later
      · have e' : y ≠ .later := by
          rintro rfl
          cases k with
          | later => exact e rfl
          | same => exact e rfl
        simp only [Form.eval, ha, hb]
        split <;> rename_i h <;> simp only [Option.some.injEq, Operand.mk.injEq, reduceCtorEq] at h
        · exact absurd h.1 e
        · split <;> rename_i h' <;> simp only [Option.some.injEq, Operand.mk.injEq, reduceCtorEq] at h'
          · exact absurd h'.1 e'
          · subst h; subst h'; exact .known ⟨k, l⟩
  | .int _, _, _, l | .bool _, _, _, l | .float _, _, _, l | .text .., _, _, l | .unit, _, _, l => .known ⟨.same, l⟩
  | .row (ps := ps) r es, a, b, l => by
    simp only [Form.eval]
    refine (Forms.eval_le rows es l).bind fun x y h => ?_
    refine (rows _ ps t _ _ h.1).bind fun u v g => ?_
    split
    · exact stored_le g h.2
    · exact .known ⟨g.1, h.2⟩
  | .call .., _, _, _ => .missing
  | .case e _ arms, a, b, l => by
    simp only [Form.eval]
    refine (Form.eval_le rows e l).bind fun x y h => ?_
    refine (armOf_le h.1).bind fun u v g => ?_
    obtain ⟨g, g'⟩ := g
    rw [g]
    exact FormArms.eval_le rows arms _ g' h.2
  | .seq p q, a, b, l => by
    simp only [Form.eval]
    exact (Form.eval_le rows p l).bind fun x y h => Form.eval_le rows q h.2
  | .keep p q, a, b, l => by
    simp only [Form.eval]
    refine (Form.eval_le rows p l).bind fun x y h => ?_
    refine (Form.eval_le rows q (h.2.append (.cons h.1 .nil))).bind fun u v g => ?_
    exact .known ⟨g.1, by rw [h.2.length]; exact g.2.take _⟩
  | .on es f, a, b, l => by
    simp only [Form.eval]
    refine (Forms.eval_le rows es l).bind fun x y h => ?_
    exact (Form.eval_le rows f (EnvLe.of h.1)).bind fun u v g => .known ⟨g.1, h.2⟩
  | .number e, a, b, l => by
    simp only [Form.eval]
    refine (Form.eval_le rows e l).bind fun x y h => ?_
    obtain ⟨x, a⟩ := x
    obtain ⟨y, b⟩ := y
    obtain ⟨h, h'⟩ := h
    dsimp only at h h' ⊢
    cases h with
    | same => split
              · exact .known ⟨.same, h'⟩
              · exact .later
              · exact .missing
    | later => exact .later
    | _ => exact .missing
  | .openEnum e, a, b, l => by
    simp only [Form.eval]
    refine (Form.eval_le rows e l).bind fun x y h => ?_
    obtain ⟨x, a⟩ := x
    obtain ⟨y, b⟩ := y
    obtain ⟨h, h'⟩ := h
    dsimp only at h h' ⊢
    cases h with
    | same => split
              · exact .known ⟨.same, h'⟩
              · exact .later
              · exact .missing
    | later => exact .later
    | _ => exact .missing

theorem Forms.eval_le (rows : RowsLe) {Γ ts : List Ty} : (es : Forms Γ ts) → {a b : List Operand} → EnvLe a b →
    Stop.Le (EvalLe EarlyAll) (es.eval N a) (es.eval N b)
  | .nil, _, _, l => .known ⟨.nil, l⟩
  | .cons e es, _, _, l => by
    simp only [Forms.eval]
    refine (Form.eval_le rows e l).bind fun x y h => ?_
    exact (Forms.eval_le rows es h.2).bind fun u v g => .known ⟨.cons h.1 g.1, g.2⟩

theorem FormArms.eval_le (rows : RowsLe) {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : (as : FormArms Γ tags t) → (k : Nat) →
    {vs ws a b : List Operand} → EnvLe vs ws → EnvLe a b → Stop.Le (EvalLe Early) (as.eval N k vs a) (as.eval N k ws b)
  | .nil, _, _, _, _, _, _, _ => .missing
  | .cons e _, 0, _, _, _, _, h, l => by
    simp only [FormArms.eval]
    refine (Form.eval_le rows e (l.append h)).bind fun x y g => ?_
    exact .known ⟨g.1, by rw [l.length]; exact g.2.take _⟩
  | .cons _ more, k + 1, _, _, _, _, h, l => by simpa only [FormArms.eval] using FormArms.eval_le rows more k h l
  | .raise _ _, 0, _, _, _, _, _, _ => by simp only [FormArms.eval]; exact .fails
  | .raise _ more, k + 1, _, _, _, _, h, l => by simpa only [FormArms.eval] using FormArms.eval_le rows more k h l
  | .raiseWith _ text _, 0, _, _, _, _, h, l => by
    simp only [FormArms.eval]
    exact (Form.eval_le rows text (l.append h)).bind fun _ _ _ => .fails
  | .raiseWith _ _ more, k + 1, _, _, _, _, h, l => by simpa only [FormArms.eval] using FormArms.eval_le rows more k h l

end

end

theorem Folded.of_ne (v : ConstVal) : Folded.of v ≠ .never := by cases v <;> simp [Folded.of]

theorem Folded.of_le {a b : ConstVal} (h : Early a b) : Folded.Le (.of a) (.of b) := by
  cases h with
  | later => exact .later (Folded.of_ne _)
  | same => cases a <;> first | exact .later (Folded.of_ne _) | exact .known .same
  | some h => exact .known (.some h)
  | ok h => exact .known (.ok h)
  | err h => exact .known (.err h)
  | fields h => exact .known (.fields h)
  | array h => exact .known (.array h)
  | dict h => exact .known (.dict h)
  | parts h => exact .known (.parts h)

/-- What the form gives on operands that are known in part stays true once more is known. -/
theorem Form.fold_le (rows : RowsLe) (N : Names) {Γ : List Ty} {t : Ty} (f : Form Γ t) {vs ws : List ConstVal} (h : EarlyAll vs ws) :
    Folded.Le (f.fold N vs) (f.fold N ws) := by
  have k := Form.eval_le N rows f (EnvLe.of (o := .constant) h)
  unfold Form.fold
  split
  · exact .never
  · generalize f.eval N (vs.map (⟨·, .constant⟩)) = x at k
    generalize f.eval N (ws.map (⟨·, .constant⟩)) = y at k
    cases k with
    | known k => exact Folded.of_le k.1
    | fails => exact .fails
    | later => exact .later (by cases y <;> simp [Folded.of_ne])
    | missing => exact .missing (by cases y <;> simp [Folded.of_ne])

/-- Which expression is a constant hangs on what it does, and never on its operands. -/
theorem Form.fold_never (N : Names) {Γ : List Ty} {t : Ty} (f : Form Γ t) (vs : List ConstVal) :
    f.fold N vs = .never ↔ f.isPure N = false := by
  unfold Form.fold
  cases f.isPure N with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_false]
    generalize f.eval N (vs.map (⟨·, .constant⟩)) = x
    cases x <;> simp [Folded.of_ne]

end Check
