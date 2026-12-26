import Front.Check.Literal
import Front.Check.Lookup

/-
Choosing among several signatures (§3.3 point 2): the constructors of the engine's types, its
functions with several forms, and operators.

The operands are looked at first, as shapes, and a literal among them waits. A candidate is
left if each operand fits its parameter, which the type layer decides (`Types.fits`). Of those
that are left, one is chosen that is nowhere worse and somewhere better than each other. Only
then the operands become what it wants, where they stand.
-/

namespace Check.Choice
open Types CoreK Out
open Front (DeclView)

/-! ## Questions that report nothing -/

/-- The shape fits the type, on types that a project can have. -/
def fitsIn (Δ : Env) (s : Shape) (t : Ty) (v : DeclView) : Bool :=
  if shapedEnv v.hier Δ && s.srcs.all (shapedSrc v.hier Δ) then s.srcs.all fun g => Types.fits v.hier Δ g t else false

def fitsReads (Δ : Env) (s : Shape) (t : Ty) (v : DeclView) : List Front.Item :=
  let own d := (v.decl? d).isSome
  Front.srcsReads own Δ s.srcs ++ Front.fitReads own Δ t

/-- Whether `s` becomes a `t`. -/
def fits (Δ : Env) (s : Shape) (t : Ty) : Judge St Bool :=
  match s with
  | .val _ u _ => if u.ty = t then pure true else .rests (fitsReads Δ s t) (fitsIn Δ s t)
  | _ => .rests (fitsReads Δ s t) (fitsIn Δ s t)

/-! ## Which is better -/

/-- Of two candidates at one operand, or at all. -/
inductive Better where
  | same | first | second
  /-- One here, the other there. -/
  | mixed
  deriving DecidableEq, Repr

def Better.and : Better → Better → Better
  | .same, x | x, .same => x
  | x, y => if x = y then x else .mixed

/-- How well `s` goes to `t`: as it is, up without a change, converted, or as any `Variant`. -/
def rank (Δ : Env) (s : Shape) (t : Ty) : Judge St Nat := do
  match s with
  | .val _ u _ =>
    if u.ty = t then return 0
    if t = .variant then return 3
    return if ← standsFor Δ u.ty t then 1 else 2
  | _ => return if t = .variant then 3 else 1

mutual

/-- Which of the types `a` and `b` is better for `s`. -/
def compare (Δ : Env) (s : Shape) (a b : Ty) : Judge St Better := do
  if a = b then return .same
  let x ← rank Δ s a
  let y ← rank Δ s b
  if x < y then return .first
  if y < x then return .second
  -- What is built alike outside is compared by what goes into it.
  let inner ← match s with
    | .some _ s => match a, b with
      | .option a, .option b => compare Δ s a b
      | _, _ => pure .same
    | .array _ es => match (Literal.item a.unnamed).map TyN.ty, (Literal.item b.unnamed).map TyN.ty with
      | some a, some b => compareAll Δ es a b
      | _, _ => pure .same
    | .cond _ x y => do return (← compare Δ x a b).and (← compare Δ y a b)
    | _ => pure .same
  let types ← if ← standsFor Δ a b then pure .first else if ← standsFor Δ b a then pure .second else pure .same
  return inner.and types

def compareAll (Δ : Env) : List Shape → (a b : Ty) → Judge St Better
  | [], _, _ => pure .same
  | s :: ss, a, b => do return (← compare Δ s a b).and (← compareAll Δ ss a b)

end

/-! ## The choice -/

/-- The type that an operand has by itself. A conditional has that of its arms, where it is one. -/
def alone : Shape → Option Ty
  | .val _ t _ => some t.ty
  | .cond _ a b => match alone a, alone b with
    | some s, some t => if s = t then some s else none
    | _, _ => none
  | _ => none

mutual

/-- A bare operand is a view at its use, not a typed container in a
temporary. A bare dictionary can even have keys that a typed dictionary
cannot share with the host (§6.1.2). Local bindings keep their indices. -/
def rebind {Γ : List Ty} {t : Ty} (Δ : List Ty) : Form Γ t → Option (Form Δ t)
  | .arg i _ =>
    if h : Δ[i]? = some t then some (.arg i h)
    else if h : Δ[i]? = some (.builtin .bareArray) then
      if g : t = .array .variant then some (g ▸ Builtin.of1 Builtin.asArray (.arg i h)) else none
    else if h : Δ[i]? = some (.builtin .bareDict) then
      if g : t = .dict .variant .variant then some (g ▸ Builtin.of1 Builtin.asDictionary (.arg i h)) else none
    else none
  | .int n => some (.int n)
  | .float x => some (.float x)
  | .bool b => some (.bool b)
  | .text x k => some (.text x k)
  | .unit => some .unit
  | .row r es => return .row r (← rebindAll Δ es)
  | .call f es => return .call (← rebind Δ f) (← rebindAll Δ es)
  | .case e tags arms => return .case (← rebind Δ e) tags (← rebindArms Δ arms)
  | .keep a b => return .keep (← rebind Δ a) (← rebind (Δ ++ [_]) b)
  | .on es f => return .on (← rebindAll Δ es) f
  | .scope a => return .scope (← rebind Δ a)
  | .seq a b => return .seq (← rebind Δ a) (← rebind Δ b)
  | .loop (state := ts) init test step done => do
    return .loop (← rebindAll Δ init) (← rebind (Δ ++ ts) test) (← rebindAll (Δ ++ ts) step) (← rebind (Δ ++ ts) done)
  | .number a => return .number (← rebind Δ a)
  | .openEnum a => return .openEnum (← rebind Δ a)

def rebindAll {Γ ts : List Ty} (Δ : List Ty) : Forms Γ ts → Option (Forms Δ ts)
  | .nil => some .nil
  | .cons x xs => return .cons (← rebind Δ x) (← rebindAll Δ xs)

def rebindArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} (Δ : List Ty) :
    FormArms Γ tags t → Option (FormArms Δ tags t)
  | .nil => some .nil
  | .cons (ps := ps) x xs => return .cons (← rebind (Δ ++ ps) x) (← rebindArms Δ xs)
  | .raise k xs => return .raise k (← rebindArms Δ xs)
  | .raiseWith (ps := ps) k e xs => return .raiseWith k (← rebind (Δ ++ ps) e) (← rebindArms Δ xs)

end

def Candidate.bare (k : Candidate) (ss : List Shape) : Candidate :=
  let kind : Shape × Ty → Ty
    | (s, t) => match alone s, t with
      | some (.builtin .bareArray), .array .variant => .builtin .bareArray
      | some (.builtin .bareDict), .dict .variant .variant => .builtin .bareDict
      | _, _ => t
  let Γ := (ss.zip k.wants).map kind
  if Γ = k.wants then k
  else match rebind Γ k.form with
    | some form => { k with wants := Γ, form }
    | none => k

def fitsAll (Δ : Env) : List Shape → List Ty → Judge St Bool
  | [], [] => pure true
  | s :: ss, t :: ts => do if ← fits Δ s t then fitsAll Δ ss ts else return false
  | _, _ => pure false

def order (Δ : Env) : List Shape → (a b : List Ty) → Judge St Better
  | s :: ss, a :: as, b :: bs => do return (← compare Δ s a b).and (← order Δ ss as bs)
  | _, _, _ => pure .same

/-- Those of `cs` that all operands fit. -/
def possible (Δ : Env) (ss : List Shape) : List Candidate → Judge St (List Candidate)
  | [] => pure []
  | c :: cs => do
    let rest ← possible Δ ss cs
    return if ← fitsAll Δ ss c.wants then c :: rest else rest

/-- `c` is better than each of `cs`. -/
def beats (Δ : Env) (ss : List Shape) (c : Candidate) : List Candidate → Judge St Bool
  | [] => pure true
  | d :: ds => do
    if (← order Δ ss c.wants d.wants) = .first then beats Δ ss c ds else return false

/-- The best of `cs`; `none` if there is no such, though there are some. -/
def best (Δ : Env) (ss : List Shape) (cs : List Candidate) : Judge St (Option Candidate) :=
  go cs.length [] cs
where
  go : Nat → List Candidate → List Candidate → Judge St (Option Candidate)
    | n + 1, before, c :: after => do
      if ← beats Δ ss c (before ++ after) then return some c else go n (c :: before) after
    | _, _, _ => pure none

/-- Of several that want the same, as the language's `P(P)` and the engine's, the first. -/
def distinct : List Candidate → List (List Ty) → List Candidate
  | [], _ => []
  | c :: cs, seen => if seen.contains c.wants then distinct cs seen else c :: distinct cs (c.wants :: seen)

/-- One candidate for the operands `ss`, or why there is none. One that wants of each operand
what it is, beats all others, so no question is asked for it. -/
def choose (w : Where) (n : UInt32) (cs : List Candidate) (ss : List Shape) (only : Bool := true) : Judge St Candidate := do
  let types := ss.mapM alone
  if let some ts := types then if let some c := cs.find? (·.wants = ts) then return c
  -- `null` has no other type than the one that its place wants.
  let cs := if ss matches [.none _] then cs else cs.filter (!·.exact)
  let cs ← match distinct cs [] with
    | [c] => if only then pure [c] else possible w.Δ ss [c]
    | cs => possible w.Δ ss cs
  match cs with
  | [c] => return c
  | [] => .refuse (.overload (Shape.allTypes ss) false) (w.at_ n)
  | cs => match cs.find? (·.own) <|> (← best w.Δ ss cs) with
    | some c => return c
    | none => .refuse (.overload (Shape.allTypes ss) true) (w.at_ n)

/-! ## The operands as it wants them -/

/-- `none` if the numbers differ, which the count of arguments has seen to. -/
def buildAll (w : Where) : (ss : List Shape) → (ts : List Ty) → Judge St (Option (Builds ss ts))
  | [], [] => return some .nil
  | s :: ss, t :: ts => do
    let (b, bs) ← .both (fit w s t) (buildAll w ss ts)
    return bs.map (.cons b ·)
  | _, _ => return none

end Check.Choice
