import Front.Check.Emit
import Types.Dec.Order

/-
The steps of `Front.Check.Emit` for operands whose types are known to Lean.

`Val t` is a value of the type `t` in the code, and only the steps here make one. So an
operand of another type than the row wants is no program that Lean takes, and nothing has
to be compared while the compiler runs. Where the type of a value is only found by looking
it up, `Val.checked` compares; a mismatch there is a mistake of the checker, and its
caller reports it as `internal`.
-/

namespace Check
open Types CoreK Out
open CoreE (EVar Op)

/-- `a` with `x` at `n`. -/
def _root_.Array.put {α : Type} (a : Array α) (n : Nat) (x d : α) : Array α :=
  if n < a.size then a.setIfInBounds n x else (a ++ Array.replicate (n - a.size) d).push x

theorem _root_.Array.getD_put {α : Type} (a : Array α) (n m : Nat) (x d : α) :
    (a.put n x d).getD m d = if m = n then x else a.getD m d := by
  unfold Array.put
  split
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases e : n = m <;> simp_all [eq_comm]
  · rename_i h
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_append, Array.size_replicate]
    have e : a.size + (n - a.size) = n := by omega
    rw [e]
    by_cases c : m = n
    · simp [c]
    · simp only [c, ite_false, Array.getElem?_append, Array.getElem?_replicate]
      split
      · rfl
      · have : a[m]? = none := by simp; omega
        rw [this]
        split <;> rfl

/-- What Core-E calls the types, and which carry a holding (§8.2.1). -/
structure Names where
  host    : ClassRef → String
  decl    : DeclId → String
  enum    : EnumRef → String
  param   : TypeParamId → String
  builtin : Builtin → String
  field   : NameId → String
  held    : Ty → Bool
  /-- The parts of a struct, and of an enum with fields under the name of each case. Their
  rows in Σ are made of the same. -/
  parts   : View → List (String × List View)

abbrev W := StateM Emit.Writer

/-! ## Types in Σ -/

/-- A row of the table of types, and whether its values carry a holding. -/
abbrev TyRow := TyNode × Bool

/-- The rows of `t`, whose parts have the numbers `is` in the order of `TyN.children`:
one, and then those that need the number of the one before. The last is that of `t`. -/
def Names.rows (N : Names) (t : Ty) (is : List TyId) : TyRow × List (TyId → TyRow) :=
  let held := N.held t
  let app (n : String) := ((.named n is.toArray, held), [])
  match t with
  | .void => ((.tuple #[], false), [])
  | .variant => app "Variant"
  | .builtin b => app (N.builtin b)
  | .cls c _ => app (N.host c)
  | .iface d _ | .struct_ d _ => app (N.decl d)
  | .enum_ e _ => app (N.enum e)
  | .packedScene _ => app "PackedScene"
  | .option _ => ((.option (is.headD 0), held), [])
  | .result .. => app "Result"
  | .task _ => app "Task"
  | .settled _ => app "Settled"
  | .array _ => app "Array"
  | .dict .. => app "Dictionary"
  | .signal _ ps => ((.tuple is.toArray, ps.any N.held), [fun i => (.named "Signal" #[i], held)])
  | .record ns _ => ((.record ((ns.map N.field).zip is).toArray, held), [])
  | .param p => app (N.param p)
  | .func async req opt rest _ =>
    let ps := (is.drop 1).take (req.length + opt.length)
    let func (r : TyId) : TyRow :=
      (.func ps.toArray (.ofNat opt.length) (if rest.isSome then is.getLast? else none) r, held)
    if async then ((.named "Task" #[is.headD 0], true), [func]) else (func (is.headD 0), [])

def _root_.Check.Emit.Tables.addAll (T : Emit.Tables) (i : TyId) : List (TyId → TyRow) → TyId × Emit.Tables
  | [] => (i, T)
  | r :: rs => let (j, T) := T.type (r i).1 (r i).2; T.addAll j rs

/-- The number of `t`, once its parts have theirs. -/
def Names.close (N : Names) (t : Ty) (parts : List TyId × Emit.Tables) : TyId × Emit.Tables :=
  let rows := N.rows t parts.1
  let first := parts.2.type rows.1.1 rows.1.2
  first.2.addAll first.1 rows.2

mutual

/-- The number of a type in the table, which gets the rows that it lacks. -/
def Names.number (N : Names) (t : Ty) (T : Emit.Tables) : TyId × Emit.Tables :=
  N.close t <| match t with
    | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => Names.numbers N ts T
    | .packedScene a | .option a | .task a | .settled a | .array a => let (i, T) := Names.number N a T; ([i], T)
    | .result a b | .dict a b =>
      let (i, T) := Names.number N a T
      let (j, T) := Names.number N b T
      ([i, j], T)
    | .func _ ps qs r a =>
      let (i, T) := Names.number N a T
      let (is, T) := Names.numbers N ps T
      let (js, T) := Names.numbers N qs T
      match r with
      | none => (i :: (is ++ js), T)
      | some r => let (k, T) := Names.number N r T; (i :: (is ++ js ++ [k]), T)
    | .void | .variant | .builtin _ | .param _ => ([], T)

def Names.numbers (N : Names) : List Ty → Emit.Tables → List TyId × Emit.Tables
  | [], T => ([], T)
  | t :: ts, T =>
    let (i, T) := Names.number N t T
    let (is, T) := Names.numbers N ts T
    (i :: is, T)

end

/-- No number: that place of `Emit.Writer.builtins` is still empty. -/
def unknown : TyId := 0xFFFFFFFF

/-- The number of `t`, which the writer remembers. -/
def Names.id (N : Names) (t : Ty) : W TyId := fun w =>
  match t with
  | .builtin b =>
    let i := w.builtins.getD b.ctorIdx unknown
    if i != unknown then (i, w)
    else
      let (i, tables) := N.number t w.tables
      (i, { w with tables, builtins := w.builtins.put b.ctorIdx i unknown })
  | t =>
    match w.numbers[t]? with
    | some i => (i, w)
    | none =>
      let (i, tables) := N.number t w.tables
      (i, { w with tables, numbers := w.numbers.insert t i })

def Names.ids (N : Names) : List Ty → W (List TyId)
  | [] => pure []
  | t :: ts => do return (← N.id t) :: (← N.ids ts)

/-! ## Values -/

/-- A value of the type `t`. -/
structure Val (t : Ty) where
  private mk ::
  x : Emit.Val

/-- A value with its type. -/
abbrev Any := (t : Ty) × Val t

/-- One value for each type. -/
inductive Vals : List Ty → Type where
  | nil : Vals []
  | cons {t : Ty} {ts : List Ty} (v : Val t) (vs : Vals ts) : Vals (t :: ts)

def Vals.list : {ts : List Ty} → Vals ts → List Emit.Val
  | _, .nil => []
  | _, .cons v vs => v.x :: vs.list

namespace Val

/-- For a value whose type was looked up apart from it. `none` is a mistake of the
checker. -/
def checked {s : Ty} (t : Ty) (v : Val s) : Option (Val t) := if s = t then some ⟨v.x⟩ else none

/-- The variable `x`, which was made for a `t` with the number `i`. -/
def ofVar (t : Ty) (x : EVar) (i : TyId) : Val t := ⟨{ atom := .var x, type := i }⟩

/-- For the steps that write a read or a literal themselves. -/
def ofVar' (t : Ty) (x : Emit.Val) : Val t := ⟨x⟩

def lit (t : Ty) (l : CoreK.Lit) (i : TyId) : Val t := ⟨{ atom := .lit l, type := i }⟩

def int (n : Int64) : Val (.builtin .int) := ⟨{ atom := .lit (.int n), type := 0 }⟩
def bool (b : Bool) : Val (.builtin .bool) := ⟨{ atom := .lit (.bool b), type := 0 }⟩

end Val

/-! ## Operations -/

/-- A row of Σ at types, from operands of the types `ps` to an `r`. -/
structure Row (ps : List Ty) (r : Ty) where
  /-- The operation, given the number of the result. Those of the operands are only worked
  out where the row is not there yet. -/
  op   : W (List TyId) → TyId → W Op
  /-- The operands that are only lent. -/
  lent : List Nat := []
  /-- The result is made of the operands: a `Some`, a struct, a `Variant`. Those that this
  statement made go into it. Everything else, a call above all, gets copies of what it
  keeps, and the statement has the temporaries to its end (§4.3.1). -/
  moves : Bool := false

/-- The operands as the places want them, from left to right. -/
def hand (loc : Loc) (lent : List Nat) (moves : Bool) : Nat → {ts : List Ty} → Vals ts → W (List Code)
  | _, _, .nil => pure []
  | i, _, .cons v vs => do
    let v ← if lent.contains i then pure v.x else modifyGet (·.keep v.x loc moves)
    return .atom v.atom :: (← hand loc lent moves (i + 1) vs)

def Row.run {ps : List Ty} {r : Ty} (N : Names) (row : Row ps r) (vs : Vals ps) (loc : Loc) (hint : String := "t") : W (Val r) := do
  let i ← N.id r
  let op ← row.op (N.ids ps) i
  let es ← hand loc row.lent row.moves 0 vs
  let e := Code.op op es loc
  if r = .void then
    modify (·.push (.run e))
    return ⟨{ atom := .lit .none, type := 0 }⟩
  else return ⟨← modifyGet (·.bind hint i e)⟩

/-! ## Blocks -/

/-- Code that gives a `t` to whatever stands around it, and leaves nothing behind. -/
structure Block (t : Ty) where
  private mk ::
  code : Code

/-- Ends the block that `outer` surrounds, whose value is `v`. -/
def Val.give {t : Ty} (v : Val t) (outer : Emit.Writer.Outer) (loc : Loc) : W (Block t) :=
  return ⟨← (fun w => w.give outer (if t = .void then none else some v.x) loc : W Code)⟩

/-- `m` in a block of its own, whose value stays when its temporaries go. -/
def block {t : Ty} (m : W (Val t)) (loc : Loc) : W (Block t) := do
  let outer ← modifyGet (·.start)
  let v ← m
  return ⟨← (fun w => w.give outer (if t = .void then none else some v.x) loc : W Code)⟩

/-- A block that does not end, and so gives whatever is wanted. -/
def leaves (t : Ty) (m : W Code) : W (Block t) := do
  let outer ← modifyGet (·.start)
  let last ← m
  return ⟨← (fun w => w.close outer last : W Code)⟩

/-- A variable of the program that has the value of the block, and keeps it. -/
def Block.var {t : Ty} (b : Block t) (N : Names) (name : String) : W (Val t) := do
  let i ← N.id t
  return ⟨← modifyGet (·.var_ name i b.code)⟩

/-- `var x: T` without a value: it takes its place among what the block holds (§4.3.1). -/
def noValue (N : Names) (name : String) (t : Ty) : W (Val t) := do
  let i ← N.id t
  let e ← modifyGet fun w => let (e, tables) := w.tables.type (.emptyPlus i) (N.held t); (e, { w with tables })
  let v ← modifyGet (·.var_ name e (.op (.empty e) [] .none))
  return ⟨{ v with type := i }⟩

/-- `x = ...`: what the variable is called from here on. -/
def Val.assign {t : Ty} (x : Val t) (name : String) (b : Block t) : W (Val t) :=
  return ⟨← modifyGet (·.assign x.x name b.code)⟩

/-- The arms of a `case`, one for each tag, with the types of its parts. -/
inductive Arms (t : Ty) : List (String × List Ty) → Type where
  | nil : Arms t []
  | cons {tag : String} {ps : List Ty} {rest : List (String × List Ty)} (arm : Vals ps → W (Block t)) (more : Arms t rest) :
      Arms t ((tag, ps) :: rest)

/-- Names for the parts of a value of which `case` takes a borrow: they are lent. -/
def parts (N : Names) : (ps : List Ty) → W (List EVar × Vals ps)
  | [] => pure ([], .nil)
  | p :: ps => do
    let i ← N.id p
    let x ← modifyGet (·.fresh "p" i)
    let (xs, vs) ← parts N ps
    return (x :: xs, .cons ⟨{ atom := .var x, type := i }⟩ vs)

def Arms.run {t : Ty} (N : Names) : {tags : List (String × List Ty)} → Arms t tags → W (List (String × List EVar × Code))
  | _, .nil => pure []
  | (tag, ps) :: _, .cons arm more => do
    let (xs, vs) ← parts N ps
    let b ← arm vs
    return (tag, xs, b.code) :: (← more.run N)

/-- What stands under the tags of a type. -/
inductive Splits (N : Names) : Ty → List (String × List Ty) → Prop where
  | bool : Splits N (.builtin .bool) [("false", []), ("true", [])]
  | option {t : Ty} : Splits N (.option t) [("None", []), ("Some", [t])]
  | result {a e : Ty} : Splits N (.result a e) [("Ok", [a]), ("Err", [e])]
  | decl (s : View) : Splits N s.ty ((N.parts s).map fun (n, ps) => (n, ps.map TyN.ty))

/-- The value for a `case`, which leaves it where it is. -/
def Val.subject {s : Ty} (N : Names) (v : Val s) (loc : Loc) : Code :=
  if N.held s then .op .borrow [.atom v.x.atom] loc else .atom v.x.atom

def Val.cases {s t : Ty} (N : Names) {tags : List (String × List Ty)} (_ : Splits N s tags) (v : Val s) (arms : Arms t tags)
    (loc : Loc) : W (Val t) := do
  let as ← arms.run N
  let i ← N.id t
  let r ← (fun w => w.branch (v.subject N loc) as (if t = .void then none else some i) : W (Option Emit.Val))
  return ⟨r.getD { atom := .lit .none, type := 0 }⟩

/-! ## Ways out -/

/-- A label of a `join` without parameters. -/
structure Next where
  private mk ::
  label : CoreE.Label

def next : W Next := modifyGet fun w =>
  (⟨.ofNat w.labels.size⟩, { w with labels := w.labels.push s!"next_{w.labels.size}" })

/-- `a`, or `b` where `a` goes to `l`. -/
def orElse {t : Ty} (l : Next) (a b : Block t) : Block t := ⟨.join [(l.label, [], b.code)] a.code⟩

/-- The tag with the parts `ps` among `tags`. -/
inductive Tag : List (String × List Ty) → List Ty → Type where
  | here {n : String} {ps : List Ty} {rest : List (String × List Ty)} : Tag ((n, ps) :: rest) ps
  | there {t : String × List Ty} {ps : List Ty} {rest : List (String × List Ty)} (h : Tag rest ps) : Tag (t :: rest) ps

/-- Goes on where `v` has the tag, with its parts, and to `l` where it has another. -/
def Val.expect {s : Ty} (N : Names) {tags : List (String × List Ty)} (_ : Splits N s tags) {ps : List Ty} (h : Tag tags ps)
    (v : Val s) (l : Next) (loc : Loc) : W (Vals ps) := do
  let rec go : {tags : List (String × List Ty)} → Tag tags ps → String × List (String × List Ty)
    | (n, _) :: rest, .here => (n, rest)
    | t :: _, .there h => let (n, others) := go h; (n, t :: others)
  let (n, others) := go h
  let (xs, vs) ← parts N ps
  let others ← others.mapM fun (n, qs) => do return (n, (← parts N qs).1, Code.jump l.label [])
  modify (·.push (.arm (v.subject N loc) n xs others))
  return vs

end Check
