import Front.Check.Meet

/-
The expressions of the part `goals`: literals, and `a if c else b`. Each of them waits until
its type is decided (`Front.Check.Goal`).
-/

namespace Check.Literal
open Types CoreK Out

/-- A literal that has a type of its own. `none` for `None` and for the number that only
stands behind a minus (§2.1.2). -/
def known : Syntax.Literal → Option (Builtin × CoreK.Lit)
  | .int v => some (.int, .int v)
  | .float b => some (.float, .float b)
  | .bool b => some (.bool, .bool b)
  | .string x => some (.string, .str x)
  | .stringName x => some (.stringName, .name x)
  | .nodePath x => some (.nodePath, .path x)
  | .twoTo63 | .null | .none => none

def text (c : Cx) (n : UInt32) (x : String) : Step :=
  .leaf n (α := fun _ => Unit) (pure ⟨.builtin .string, ()⟩) fun t _ _ => do return some (.lit t.ty (.str x) (← c.N.id t.ty))

/-- A target inside its layers of `Option`. -/
def inside : View → View
  | .option t => inside t
  | t => t

/-- `"jump"` where a name or a path is wanted is one from the start. So nothing is converted
when it runs, which `Input.is_action_pressed("jump")` would do each time. -/
def asWanted (x : String) (t : View) : Option (Builtin × CoreK.Lit) :=
  match inside t with
  | .builtin .stringName => some (.stringName, .name x)
  | .builtin .nodePath => some (.nodePath, .path x)
  | _ => none

def literal (c : Cx) (n : UInt32) (l : Syntax.Literal) : Step :=
  match known l, l with
  | some own, l => .leaf n (α := fun _ => CoreK.Lit)
      (do
        let goal ← look (.goal n)
        let (b, x) := match l with
          | .string s => (goal.bind (asWanted s)).getD own
          | _ => own
        return ⟨.builtin b, x⟩)
      fun t x _ => do return some (.lit t.ty x (← c.N.id t.ty))
  | none, .twoTo63 => c.unwritten "constants" n
  | none, _ => .nothing n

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
def arm (n e : UInt32) (m : Step) : Step := (Step.want e (look (.goal n))).seq (m.seq (.mark e))

/-- `v0 if c0 else v1 if c1 else last`. The rest of the chain has no node of its own, so it is
put together at `n`, and becomes a part of what is before it. -/
def chain (c : Cx) (n : UInt32) (last : UInt32 × Step) : List ((UInt32 × Step) × (UInt32 × (Way → Way → Step))) → Step
  | [] => (arm n last.1 last.2).seq (.same n last.1)
  | ((v, a), (k, test)) :: rest =>
    let yes : Way := ⟨k, .yes⟩
    let no : Way := ⟨k, .no⟩
    -- Beside its type is known what both arms say, and `n` has what the rest of the chain says so far.
    (c.either n v n yes no (test yes no) (arm n v a) (chain c n last rest)).seq
      (.trace n (do return Meet.Trace.meet (← look (.trace v)) (← look (.trace n))))

end Check.Literal
