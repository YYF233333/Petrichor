module

public import Front.Check.Meet

public section

/-
The types of literals and conditional expressions (§3.2.1).
-/

namespace Check.Literal
open Types CoreK Out

/-- A literal that has a type of its own. `none` for `None` and for the number that only
stands behind a minus (§2.1.2). -/
def known : Syntax.Literal → Option Builtin
  | .int _ => some .int
  | .float _ => some .float
  | .bool _ => some .bool
  | .string _ => some .string
  | .stringName _ => some .stringName
  | .nodePath _ => some .nodePath
  | .twoTo63 | .null | .none => none

/-- A target inside its layers of `Option`. -/
def inside : View → View
  | .option t => inside t
  | t => t

/-- A string literal can have the requested name or path type. -/
def asWanted (t : View) : Option Builtin :=
  match inside t with
  | .builtin .stringName => some .stringName
  | .builtin .nodePath => some .nodePath
  | _ => none

def literal (c : Cx) (n : UInt32) (l : Syntax.Literal) : Step :=
  match known l, l with
  | some own, l => .typed n do
      let goal ← look (.goal n)
      return .builtin (match l with
        | .string _ => (goal.bind asWanted).getD own
        | _ => own)
  | none, .twoTo63 => c.unwritten "constants" n
  | none, _ => .nothing n

/-- The text `x` that is written at the node `n`, as what the check has found it to be: a string, a name or a path. -/
def text (n : UInt32) (x : String) : Judge St (Builtin × Front.ConstVal) := do
  return match (← look (.got n)).own with
    | some (.builtin .stringName) => (.stringName, .stringName x)
    | some (.builtin .nodePath) => (.nodePath, .nodePath x)
    | _ => (.string, .string x)

/-- The name in `d.x` as a key: the one that `d["x"]` has there (§3.5.2 point 2). -/
def nameKey (x : NameId) : Judge St (Builtin × Front.ConstVal) := return (.string, .string (← .fact (.text x)))

/-! ## What the parts of a literal are for

They are converted when the whole gets its type. A lambda among them wants to know before
(§3.2.1), so its place says what it is for. -/

def goal (n : UInt32) (part : View → Option View) : Judge St (Option View) := do
  return (← look (.goal n)).bind fun t => part (inside t)

def item : View → Option View
  | .array t => some t
  | .builtin .bareArray | .variant => some .variant
  | .builtin b => (b.elem?).map .builtin
  | _ => none

def key : View → Option View
  | .dict k _ => some k
  | .builtin .bareDict | .variant => some .variant
  | _ => none

def entry : View → Option View
  | .dict _ v => some v
  | .builtin .bareDict | .variant => some .variant
  | _ => none

/-- `m` works out `e`, a part of the literal `n`. -/
def part (n e : UInt32) (for_ : View → Option View) (m : Step) : Step :=
  (Step.want e (goal n for_)).seq (m.seq (.mark e))

/-- An arm of the conditional `n`, which is for what the whole is for. -/
def arm (n e : UInt32) (m : Step) : Step := (Step.inheritGoal e n).seq (m.seq (.mark e))

/-- `v0 if c0 else v1 if c1 else last`. The rest of the chain has no node of its own, so it is
put together at `n`, and becomes a part of what is before it. -/
def chain (c : Cx) (n : UInt32) (last : UInt32 × Step) : List ((UInt32 × Step) × (UInt32 × (Way → Way → Step))) → Step
  | [] => (arm n last.1 last.2).seq (.same n last.1)
  | ((v, a), (k, test)) :: rest =>
    let yes : Way := ⟨k, .yes⟩
    let no : Way := ⟨k, .no⟩
    -- Beside its type is known what both arms say, and `n` has what the rest of the chain says so far.
    (c.either n v n yes no ((test yes no).seq (.outcome k yes no)) (arm n v a) (chain c n last rest)).seq
      (.trace n (do return Meet.Trace.meet (← look (.trace v)) (← look (.trace n))))

end Check.Literal
