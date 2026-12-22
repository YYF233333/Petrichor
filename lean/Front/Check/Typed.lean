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

mutual

/-- The number of a type. Equal types have equal numbers, since the table has each node
once (`Emit.Tables.type`). -/
def Names.id (N : Names) (t : Ty) : W TyId := do
  let node ← match t with
    | .void => pure (.tuple #[])
    | .variant => pure (.named "Variant" #[])
    | .builtin b => pure (.named (N.builtin b) #[])
    | .cls c as => return ← put (.named (N.host c) (← Names.ids N as).toArray)
    | .iface d as | .struct_ d as => return ← put (.named (N.decl d) (← Names.ids N as).toArray)
    | .enum_ e as => return ← put (.named (N.enum e) (← Names.ids N as).toArray)
    | .packedScene a => return ← put (.named "PackedScene" #[← Names.id N a])
    | .option a => return ← put (.option (← Names.id N a))
    | .result a b => return ← put (.named "Result" #[← Names.id N a, ← Names.id N b])
    | .task a => return ← put (.named "Task" #[← Names.id N a])
    | .settled a => return ← put (.named "Settled" #[← Names.id N a])
    | .array a => return ← put (.named "Array" #[← Names.id N a])
    | .dict a b => return ← put (.named "Dictionary" #[← Names.id N a, ← Names.id N b])
    | .func async req opt rest ret =>
      let ps := (← Names.ids N req) ++ (← Names.ids N opt)
      let r ← match rest with
        | none => pure none
        | some r => some <$> Names.id N r
      let ret ← Names.id N ret
      let ret ← if async then put (.named "Task" #[ret]) else pure ret
      return ← put (.func ps.toArray (.ofNat opt.length) r ret)
    | .signal _ ps => return ← put (.named "Signal" #[← put (.tuple (← Names.ids N ps).toArray)])
    | .record ns ts => return ← put (.record ((ns.map N.field).zip (← Names.ids N ts)).toArray)
    | .param p => pure (.named (N.param p) #[])
  put node
where
  put (n : TyNode) : W TyId := modifyGet fun w =>
    let (i, tables) := w.tables.type n (N.held t)
    (i, { w with tables })

def Names.ids (N : Names) : List Ty → W (List TyId)
  | [] => pure []
  | t :: ts => return (← Names.id N t) :: (← Names.ids N ts)

end

/-! ## Values -/

/-- A value of the type `t`. -/
structure Val (t : Ty) where
  private mk ::
  x : Emit.Val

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

def int (n : Int64) : Val (.builtin .int) := ⟨{ atom := .lit (.int n), type := 0 }⟩
def bool (b : Bool) : Val (.builtin .bool) := ⟨{ atom := .lit (.bool b), type := 0 }⟩

end Val

/-! ## Operations -/

/-- A row of Σ at types, from operands of the types `ps` to an `r`. -/
structure Row (ps : List Ty) (r : Ty) where
  /-- The operation, given the numbers of the types. -/
  op   : List TyId → TyId → W Op
  /-- The operands that are only lent. -/
  lent : List Nat := []

/-- The operands as the places want them, from left to right. -/
def hand (N : Names) (loc : Loc) (lent : List Nat) : Nat → {ts : List Ty} → Vals ts → W (List Code)
  | _, _, .nil => pure []
  | i, _, .cons v vs => do
    let v ← if lent.contains i then pure v.x else modifyGet (·.keep v.x loc)
    return .atom v.atom :: (← hand N loc lent (i + 1) vs)

def Row.run {ps : List Ty} {r : Ty} (N : Names) (row : Row ps r) (vs : Vals ps) (loc : Loc) (hint : String := "t") : W (Val r) := do
  let i ← N.id r
  let op ← row.op (← N.ids ps) i
  let es ← hand N loc row.lent 0 vs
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
