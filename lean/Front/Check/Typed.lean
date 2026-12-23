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

/-- What Core-E calls the types, and what their values hold (§8.2.1). -/
structure Names where
  host    : ClassRef → String
  decl    : DeclId → String
  /-- An enum of a script. One of the engine takes any number (§2.1.4) and crosses to it as
  one (§6.1.1), so in Core-E it is an `int`, as its cases are. -/
  enum    : DeclId → String
  param   : TypeParamId → String
  builtin : Builtin → String
  field   : NameId → String
  /-- The name of the row `what` that the declaration has: its storage, its entry, its slot
  (`Front.Check.Rows`). Rows are found by numbers, and this is asked when one is new. -/
  own     : (what : Lean.Name) → DeclId → String
  weight  : Ty → Emit.Weight
  /-- The parts of a struct, and of an enum with fields under the name of each case. Their
  rows in Σ are made of the same. -/
  parts   : View → List (String × List View)

/-- A reference to an object that does not keep it: `Unowned[C]` (§8.2.2). So a method gets
`self` in a class whose values carry a holding (§4.3.1 point 3). No program can name the type.
It stands here as a record with a field name that no declaration has. -/
def unowned (C : Ty) : Ty := .record [0xFFFFFFFF] [C]

/-- What a value of the type holds. -/
def Names.weigh (N : Names) : Ty → Emit.Weight
  | .record [0xFFFFFFFF] _ => {}
  | t => N.weight t

def Names.owns (N : Names) (t : Ty) : Bool := (N.weigh t).owns

/-- What a value made of the two holds. -/
def _root_.Check.Emit.Weight.with (a b : Emit.Weight) : Emit.Weight :=
  { owns := a.owns || b.owns, object := a.object || b.object, seen := a.seen || b.seen }

/-- A handle on something that others can have too: it is copied without a question, and may
be the last to keep an object. -/
def _root_.Check.Emit.Weight.handle : Emit.Weight := { owns := true, seen := true }

/-- The name of a row in Σ. -/
def Names.row (N : Names) : Lean.Name → String
  | .num (.num what file) path => N.own what ⟨.ofNat file, .ofNat path⟩
  | n => n.toString

abbrev W := StateM Emit.Writer

/-! ## Types in Σ -/

/-- The file whose type parameters are those of the library: `X` is the 88th. -/
def library : UInt32 := 0xFFFFFFFF

/-- A row of the table of types, and what its values hold. -/
abbrev TyRow := TyNode × Emit.Weight

/-! ### Types that no program can name

Core-E has two that rows of the library speak of and no type of the language is. They stand
here as values of `Ty`, so that their rows are typed like all others. Only forms use them: the
type layer never gives or gets one. -/

/-- A task of any result: `Task`. -/
def anyTask : Ty := .task (.record [] [])

/-- What a signal with these parameters delivers: nothing, one value, or a tuple of several,
whose names are no part of its type (§3.4.3). In Core-E it is what the record is that a program
gets of it. -/
def payload : List Ty → Ty
  | [] => .void
  | [t] => t
  | ts => .record [] ts

/-- The rows of `t`, whose parts have the numbers `is` in the order of `TyN.children`:
one, and then those that need the number of the one before. The last is that of `t`. -/
def Names.rows (N : Names) (t : Ty) (is : List TyId) : TyRow × List (TyId → TyRow) :=
  let held := N.weigh t
  let app (n : String) := ((.named n is.toArray, held), [])
  match t with
  | .void => ((.tuple #[], {}), [])
  | .variant => app "Variant"
  | .builtin b => app (N.builtin b)
  | .cls c _ => app (N.host c)
  | .iface d _ | .struct_ d _ => app (N.decl d)
  | .enum_ (.script d) _ => app (N.enum d)
  | .enum_ (.engine ..) _ => app (N.builtin .int)
  | .packedScene _ => app "PackedScene"
  | .option _ => ((.option (is.headD 0), held), [])
  | .result .. => app "Result"
  | .task (.record [] []) => ((.named "Task" #[], held), [])
  | .task _ => app "Task"
  | .settled _ => app "Settled"
  | .array _ => app "Array"
  | .dict .. => app "Dictionary"
  -- One parameter stands alone. The names of several are no part of the type (§3.4.3).
  | .signal _ [_] => app "Signal"
  | .signal _ ps => ((.tuple is.toArray, ps.foldl (fun w p => w.with (N.weight p)) {}), [fun i => (.named "Signal" #[i], held)])
  | .record [0xFFFFFFFF] _ => app "Unowned"
  -- Its fields go by their places. The names belong to a declaration, so one type of a signal
  -- can come with several (§3.4.3), and a type that held them would be two for one value.
  | .record .. => ((.tuple is.toArray, held), [])
  | .param p => app (if p.owner.file = library then String.singleton (.ofNat p.idx) else N.param p)
  | .func async req opt rest _ =>
    let ps := (is.drop 1).take (req.length + opt.length)
    let func (r : TyId) : TyRow :=
      (.func ps.toArray (.ofNat opt.length) (if rest.isSome then is.getLast? else none) r, held)
    if async then ((.named "Task" #[is.headD 0], .handle), [func]) else (func (is.headD 0), [])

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

def int (n : Int64) : Val (.builtin .int) := ⟨{ atom := .lit (.int n), type := Emit.intId }⟩
def bool (b : Bool) : Val (.builtin .bool) := ⟨{ atom := .lit (.bool b), type := Emit.boolId }⟩

end Val

/-! ## Operations -/

/-- A row of Σ at types, from operands of the types `ps` to an `r`. -/
structure Row (ps : List Ty) (r : Ty) where
  /-- Its name in Σ, by which constants are computed. -/
  name   : Lean.Name := .anonymous
  /-- The operation, given the number of the result. Those of the operands are only worked
  out where the row is not there yet. -/
  op     : W (List TyId) → TyId → W Op
  /-- What stands before the operands: the context, the site, the descriptions of types. -/
  before : Loc → W (List Code) := fun _ => pure []
  /-- How the operands go in, if not one by one. -/
  pack   : Option (Loc → List Code → W (List Code)) := none
  /-- The operands that are only lent. -/
  lent   : List Nat := []
  /-- The result is made of the operands: a `Some`, a struct, a `Variant`. Those that this
  statement made go into it. Everything else, a call above all, gets copies of what it
  keeps and somebody could see go, and the statement has the temporaries to its end
  (§4.3.1). -/
  moves  : Bool := false
  /-- It is a request or a call, or it writes a slot: loans end. -/
  ends   : Bool := false
  /-- Others can run while it still reads its operands. What a slot lends does not last so
  long. -/
  runs   : Bool := false
  /-- The result is what stands in a slot, which only lends it. -/
  loads  : Bool := false
  /-- The result is a part of the first operand, and lent as long as that is. -/
  part   : Bool := false
  /-- It gives back what stood there before, of this type. Nobody asks for it, and it goes
  with the statement. -/
  old    : Option (W TyId) := none

/-- First what the places keep, from left to right: a copy can run code of others, and end a
loan of an operand that is only lent. -/
def keepAll (loc : Loc) (lent : List Nat) (moves runs : Bool) : Nat → {ts : List Ty} → Vals ts → W (List Emit.Val)
  | _, _, .nil => pure []
  | i, _, .cons v vs => do
    let v ← if lent.contains i then pure v.x else modifyGet (·.keep v.x loc moves runs)
    return v :: (← keepAll loc lent moves runs (i + 1) vs)

def uses (runs : Bool) : List Emit.Val → W (List Code)
  | [] => pure []
  | v :: vs => do
    let a ← modifyGet (·.use v runs)
    return .atom a :: (← uses runs vs)

/-- A slot lends it still. -/
def lentNow (v : Emit.Val) : W Bool := do
  let w ← get
  return v.loan.any fun i => w.lends (w.loans.getD i default)

/-- What a `void` operation gives, which nobody uses. -/
def nothing (t : Ty) : Val t := ⟨{ atom := .lit .none, type := 0 }⟩

/-- The operation is written, and its result has a name. -/
def Row.done {ps : List Ty} {r : Ty} (row : Row ps r) (op : Op) (i : TyId) (es : List Code) (loc : Loc) (hint : String)
    (lent : Bool := false) : W (Val r) := do
  let es ← match row.pack with
    | none => pure es
    | some f => f loc es
  let e := Code.op op ((← row.before loc) ++ es) loc
  if row.loads || lent then return ⟨← modifyGet (·.load hint i e loc)⟩
  if row.part then return ⟨← modifyGet (·.bindPart hint i e)⟩
  if row.ends then modify (·.ends row.runs)
  if let some old := row.old then
    let _ ← modifyGet (·.bind "old" (← old) e)
    return nothing r
  if r = .void then
    modify (·.push (.run e))
    return nothing r
  return ⟨← modifyGet (·.bind hint i e)⟩

def Row.run {ps : List Ty} {r : Ty} (N : Names) (row : Row ps r) (vs : Vals ps) (loc : Loc) (hint : String := "t") : W (Val r) := do
  let i ← N.id r
  let op ← row.op (N.ids ps) i
  let vs ← keepAll loc row.lent row.moves row.runs 0 vs
  let es ← uses row.runs vs
  row.done op i es loc hint (← if row.part then vs.head?.elim (pure false) lentNow else pure false)

/-- `Row.run` for two operands, without lists. -/
@[inline] def Row.run2 {a b r : Ty} (N : Names) (row : Row [a, b] r) (x : Val a) (y : Val b) (loc : Loc) : W (Val r) := do
  let i ← N.id r
  let op ← row.op (N.ids [a, b]) i
  let x ← if row.lent.contains 0 then pure x.x else modifyGet (·.keep x.x loc row.moves row.runs)
  let y ← if row.lent.contains 1 then pure y.x else modifyGet (·.keep y.x loc row.moves row.runs)
  let lent ← if row.part then lentNow x else pure false
  let x ← modifyGet (·.use x row.runs)
  let y ← modifyGet (·.use y row.runs)
  row.done op i [.atom x, .atom y] loc "t" lent

/-- `v` as `t`, which is the same value: a class as a class or interface above it, or as a
receiver. If `v` is lent, so is the view. -/
def asReceiver (C : Ty) (_ : Names) : Row [C] (unowned C) :=
  -- Whoever gets the receiver runs, and the object has to be there until that is over.
  { name := `view, op := fun _ r => pure (.view r), lent := [0], runs := true }

/-! ## Blocks -/

/-- Code that gives a `t` to whatever stands around it, and leaves nothing behind. -/
structure Block (t : Ty) where
  private mk ::
  code : Code

/-- Ends the block that `outer` surrounds, whose value is `v`. -/
def Val.give {t : Ty} (v : Val t) (outer : Emit.Writer.Outer) (loc : Loc) : W (Block t) :=
  return ⟨← (fun w => w.give outer (if t = .void then none else some v.x) loc : W Code)⟩

/-- What stands here has code that nobody can make, as a write of a value that has none. So it is a gap, and
does not go without a word. -/
def lost {α : Type} (n : UInt32) (a : α) : W α := do
  modify (·.push (.run (.gap (.syntax n) [])))
  return a

/-- `m` in a block of its own, whose value stays when its temporaries go. -/
def block {t : Ty} (m : W (Val t)) (loc : Loc) : W (Block t) := do
  let outer ← modifyGet (·.start)
  let v ← m
  return ⟨← (fun w => w.give outer (if t = .void then none else some v.x) loc : W Code)⟩

/-- The same, but a block that holds nothing beside the value goes on in the one around it. -/
def Val.out {t : Ty} (v : Val t) (outer : Emit.Writer.Outer) (loc : Loc) : W (Block t) :=
  return ⟨← (fun w => w.out outer (if t = .void then none else some v.x) loc : W Code)⟩

/-- `v` for a place that keeps it, in the block at hand. -/
def Val.kept {t : Ty} (v : Val t) (loc : Loc) : W (Block t) :=
  return ⟨.atom (← modifyGet (·.keep v.x loc true false)).atom⟩

/-- A block that does not end, and so gives whatever is wanted. -/
def leaves (t : Ty) (m : W Code) : W (Block t) := do
  let outer ← modifyGet (·.start)
  let last ← m
  return ⟨← (fun w => w.close outer last : W Code)⟩

/-- A variable of the program that has the value of the block, and keeps it. -/
def Block.var {t : Ty} (b : Block t) (N : Names) (name : String) : W (Val t) := do
  let i ← N.id t
  match b.code with
  -- Nobody holds it, so it needs no other name.
  | .atom a => if !N.owns t then return ⟨{ atom := a, type := i }⟩
  | _ => pure ()
  return ⟨← modifyGet (·.var_ name i b.code)⟩

/-- `var x: T` without a value: it takes its place among what the block holds (§4.3.1). -/
def noValue (N : Names) (name : String) (t : Ty) : W (Val t) := do
  let i ← N.id t
  let e ← modifyGet fun w => let (e, tables) := w.tables.type (.emptyPlus i) (N.weight t); (e, { w with tables })
  let v ← modifyGet (·.var_ name e (.op (.empty e) [] .none))
  return ⟨{ v with type := i, vacant := true }⟩

/-- `x = ...`: what the variable is called from here on. One that nobody holds has no place. -/
def Val.assign {t : Ty} (x : Val t) (N : Names) (name : String) (b : Block t) : W (Val t) := do
  if !N.owns t then b.var N name else
  return ⟨← modifyGet (·.assign x.x name b.code)⟩

/-- The arms of a `case`, one for each tag, with the types of its parts. -/
inductive Arms (t : Ty) : List (String × List Ty) → Type where
  | nil : Arms t []
  | cons {tag : String} {ps : List Ty} {rest : List (String × List Ty)} (arm : Vals ps → W (Block t)) (more : Arms t rest) :
      Arms t ((tag, ps) :: rest)

/-- Names for the parts of a value of which `case` takes a borrow. With `lent`, a slot lends
it, and each part is a loan too, whose copy would stand at the start of the arm. -/
def parts (N : Names) (loc : Loc) (lent : Bool) : (ps : List Ty) → W (List EVar × Vals ps)
  | [] => pure ([], .nil)
  | p :: ps => do
    let i ← N.id p
    let x ← modifyGet (if lent then (·.fresh "p" i) else (·.freshLent "p" i))
    let loan ← if lent && N.owns p then modifyGet fun w =>
        (some w.loans.size, { w with
          holes := w.holes.push [], frames := .hole w.holes.size :: w.frames
          loans := w.loans.push { var := x, raw := x, type := i, loc, hole := w.holes.size, read := none, epoch := w.epoch, last := x } })
      else pure none
    let (xs, vs) ← parts N loc lent ps
    return (x :: xs, .cons ⟨{ atom := .var x, type := i, loan }⟩ vs)

/-- Each arm starts where the `case` stands, and after it as much has run as in the arm in
which the most has. -/
def Arms.run {t : Ty} (N : Names) (loc : Loc) (lent : Bool) : {tags : List (String × List Ty)} → Arms t tags →
    W (List (String × List EVar × Code))
  | _, .nil => pure []
  | (tag, ps) :: _, .cons arm more => do
    let start := (← get).epoch
    let past := (← get).past
    let first := (← get).loans.size
    let outer ← modifyGet (·.start)
    let (xs, vs) ← parts N loc lent ps
    let last := (← get).loans.size
    let b ← arm vs
    -- The parts that became copies: the pattern names what was there, and a scope around the
    -- arm has the copies.
    let copies := ((← get).loans.extract first last).filter (·.copied)
    let code ← if copies.isEmpty then modifyGet fun w => (b.code, w.back outer)
      else modifyGet (·.close outer b.code)
    let xs := xs.map fun x => ((copies.find? (·.var == x)).map (·.raw)).getD x
    let after := (← get).epoch
    let since := (← get).past
    modify ({ · with epoch := start, past })
    let rest ← more.run N loc lent
    if after ≠ start then modify (·.ends)
    modify fun w => { w with past := max w.past since }
    return (tag, xs, code) :: rest

/-- What stands under the tags of a type. -/
inductive Splits (N : Names) : Ty → List (String × List Ty) → Prop where
  | bool : Splits N (.builtin .bool) [("false", []), ("true", [])]
  | option {t : Ty} : Splits N (.option t) [("None", []), ("Some", [t])]
  | result {a e : Ty} : Splits N (.result a e) [("Ok", [a]), ("Err", [e])]
  | decl (s : View) : Splits N s.ty ((N.parts s).map fun (n, ps) => (n, ps.map TyN.ty))

/-- The value for a `case`, which leaves it where it is. -/
def Val.subject {s : Ty} (N : Names) (v : Val s) (loc : Loc) : W Code := do
  let a ← modifyGet (·.use v.x false)
  return if N.owns s then .op .borrow [.atom a] loc else .atom a

def Val.cases {s t : Ty} (N : Names) {tags : List (String × List Ty)} (_ : Splits N s tags) (v : Val s) (arms : Arms t tags)
    (loc : Loc) : W (Val t) := do
  let i ← N.id t
  -- The copy of one part ends the loan of the next one, so two of them need the whole.
  if tags.any fun (_, ps) => (ps.filter N.owns).length ≥ 2 then
    if let some i := v.x.loan then modify (·.lock i)
  -- If the loan has ended before this, it is a copy that is looked at.
  let e ← v.subject N loc
  let as ← arms.run N loc (← lentNow v.x)
  let r ← (fun w => w.branch e as (if t = .void then none else some i) : W (Option Emit.Val))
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

/-- Goes on where `v` has the tag, with its parts, and to `l` where it has another. What a
slot lends is copied first, since the parts are used for as long as the arm goes on. -/
def Val.expect {s : Ty} (N : Names) {tags : List (String × List Ty)} (_ : Splits N s tags) {ps : List Ty} (h : Tag tags ps)
    (v : Val s) (l : Next) (loc : Loc) : W (Vals ps) := do
  let rec go : {tags : List (String × List Ty)} → Tag tags ps → String × List (String × List Ty)
    | (n, _) :: rest, .here => (n, rest)
    | t :: _, .there h => let (n, others) := go h; (n, t :: others)
  let (n, others) := go h
  if let some i := v.x.loan then modify (·.lock i)
  let (xs, vs) ← parts N loc false ps
  let others ← others.mapM fun (n, qs) => do return (n, (← parts N loc false qs).1, Code.jump l.label [])
  let e ← v.subject N loc
  modify (·.push (.arm e n xs others))
  return vs

end Check
