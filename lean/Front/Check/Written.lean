import Front.Check.Legal
import Front.Check.Cx

/-
A type written in a body: behind `var x:`, `is` and `as`, in brackets, in a lambda (§2.6.1).

It is resolved as in a declaration, with the locals of the body before all else, and what is
wrong with it is reported here, as no item answers for it.
-/

namespace Check
open Out Types
open Front (DeclView Written Named)

namespace Written

mutual

/-- The names in a written type that are looked up from where it stands, with their nodes. -/
def roots : Written → List (UInt32 × NameId)
  | .name at_ n => [(at_, n)]
  | .member _ w _ | .option _ w => roots w
  | .apply _ w args => roots w ++ rootsIn args
  | .func _ _ req opt rest ret => rootsIn req ++ rootsIn opt ++ rootsAt rest ++ rootsAt ret
  | .preload .. | .value _ | .hole _ => []

def rootsIn : List Written → List (UInt32 × NameId)
  | [] => []
  | w :: ws => roots w ++ rootsIn ws

def rootsAt : Option Written → List (UInt32 × NameId)
  | none => []
  | some w => roots w

end

/-- The nearest alias among the locals `xs`, which have one name. The others are values, and hide no
type (§2.3.3). -/
def alias : List LocalId → Judge St (Option Named)
  | [] => return none
  | x :: xs => do
    match ← look (.alias x) with
    | some t => return some t
    | none => alias xs

/-- The local aliases that a written type names. -/
def aliases (w : Written) : Judge St (List (NameId × Named)) := do
  let xs ← (roots w).mapM fun (_, n) => do return (← alias (← look (.named n))).map (n, ·)
  return xs.filterMap id

/-- The type that a lookup finds, or what is wrong. -/
def told (p : Piece) (f : Front.DeclView → Front.DeclView.Res Ty) (stays : ∀ {v w}, v.Mends w → Front.Stays (f v) (f w)) : Judge St Ty where
  run v _ := match f v with
    | .ok t => (.ok t, [])
    | .error (.quiet r) => (.error r, [])
    | .error (.value at_) => (.error (.here ⟨p, .node at_⟩), [ofWhy p none at_ (.notType none)])
    | .error (.error at_ why) => (.error (.here ⟨p, .node at_⟩), [ofWhy p none at_ why])
  known {v w s t a} m _ h := by
    rcases stays m with ⟨r, e⟩ | e
    · simp [e] at h
    · rw [← e]; exact h
  quiet {v w s t} m _ := by
    rcases stays m with ⟨r, e⟩ | e
    · intro d h; simp [e] at h
    · rw [← e]; exact .refl _

/-- The type that `w` names, or what is wrong with it. -/
def resolved (p : Piece) (sc : Front.Scope) (void : Bool) (w : Written) : Judge St Ty :=
  told p (·.typeAt sc void w) fun m => Front.typeAt_stays m sc void w

/-- `x` with the type arguments `ts`, which stand at the node `n`. -/
def put (p : Piece) (n : UInt32) (x : Named) (ts : List Ty) : Judge St Ty :=
  told p (·.put n x ts) fun m => .inr (Front.put_same m.facts n x ts)

/-- Whether `w`, which stands where a value can too, is a type. One with an error is, and what is
wrong with it is reported when it is resolved as one. -/
def isType (sc : Front.Scope) (w : Written) : Judge St Bool where
  run v _ := match v.resolve sc .all w with
    | .ok _ | .error (.error ..) => (.ok true, [])
    | .error (.value _) => (.ok false, [])
    | .error (.quiet r) => (.error r, [])
  known {v w' s t a} m _ h := by
    rcases Front.resolve_stays m sc .all w with ⟨r, e⟩ | e
    · simp [e] at h
    · rw [← e]; exact h
  quiet {v w' s t} m _ := by
    rcases Front.resolve_stays m sc .all w with ⟨r, e⟩ | e
    · intro d h; simp [e] at h
    · rw [← e]; exact .refl _

/-- The type `w` in a body. With `void`, it is what a function gives. -/
def inBody (c : Cx) (w : Written) (void : Bool := false) : Judge St View := do
  let p := c.site.piece
  let sc : Front.Scope := { decl := c.site.decl, locals := ← Written.aliases w }
  let t ← Written.resolved p sc void w
  .each <| (applied w).map fun (of, args) =>
    argsMeet_2_7_2_1 { piece := p, why := .here ⟨p, .node of.at_⟩, scope := sc } c.Δ of args
  -- No signal type can be written, so there are no names to keep (§2.6.1).
  return t.unnamed

end Written

/-- The type that the source writes there. With `void`, it is what a function gives. -/
def Cx.written (c : Cx) (t : Syntax.TypeExpr) (void : Bool := false) : Judge St View := Written.inBody c (.ofType t) void

/-- Whether an argument names a type, and no value. This reports nothing. -/
def Cx.isTypeArg (c : Cx) (e : Syntax.Expr) : Judge St Bool := do
  let w := Front.Written.ofArg Front.Word.preload e
  for (_, n) in Written.roots w do
    if let x :: _ ← look (.named n) then if (← look (.alias x)).isNone then return false
  Written.isType { decl := c.site.decl, locals := ← Written.aliases w } w

/-- The type that an argument names, if it is one and no value. -/
def Cx.typeArg (c : Cx) (e : Syntax.Expr) : Judge St (Option View) := do
  if ← c.isTypeArg e then some <$> Written.inBody c (Front.Written.ofArg Front.Word.preload e) else return none

end Check
