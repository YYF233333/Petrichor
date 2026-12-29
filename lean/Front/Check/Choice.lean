module

public import Front.Check.Literal
public import Front.Check.Lookup

public section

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
    | .dict _ ks vs =>
      match Literal.key a.unnamed, Literal.key b.unnamed, Literal.entry a.unnamed, Literal.entry b.unnamed with
      | some ak, some bk, some av, some bv => do
        return (← compareAll Δ ks ak.ty bk.ty).and (← compareAll Δ vs av.ty bv.ty)
      | _, _, _, _ => pure .same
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

/-- The candidate for the operands `ss`, where a bare container goes to a parameter that is one of
Variants: a borrow of it is seen as that. No conversion does this (§3.1.1), so only an operation
that says what it does with a bare one has such a parameter (`Infer.inward`). -/
def Candidate.bare (k : Candidate) (ss : List Shape) : Candidate :=
  let kind : Shape × Ty → Ty
    | (s, t) => match alone s, t with
      | some (.builtin .bareArray), .array .variant => .builtin .bareArray
      | some (.builtin .bareDict), .dict .variant .variant => .builtin .bareDict
      | _, _ => t
  let Γ := (ss.zip k.wants).map kind
  if Γ = k.wants then k
  else
    let rec all : (i : Nat) → (ts : List Ty) → Option (Forms Γ ts)
      | _, [] => some .nil
      | i, t :: ts => do
        let x ← Builtin.seen Γ i t
        return .cons x (← all (i + 1) ts)
    match all 0 k.wants with
    | some es => { k with wants := Γ, form := .on es k.form }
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
  let cs := cs.map (·.bare ss)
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

/-- Beside an open `T?`, the empty arm of `v if c else None` is the empty
`T?` handed to the same Variant target. This keeps it outermost for either
number of layers that `T` can bring (§3.5.1). -/
def openEmpty (Δ : Env) (s : Shape) (t u : Ty) : Bool :=
  mayBeNullable Δ u.peel.2 && t.peel.2 == .variant && t.peel.1 == u.peel.1 &&
    s.srcs.all (·.peel.1 ≤ u.peel.1)

private def emptyAs : {s : Shape} → {t : Ty} → Build s t → Ty → Build s t
  | _, _, .cond a b, u => .cond (emptyAs a u) (emptyAs b u)
  | _, _, .some b, .option u => .some (emptyAs b u)
  | _, .option t, .none, .option u => .then_ (.none (t := u)) (.row (nativeOption _ t))
  | _, _, b, _ => b

/-- `none` if the numbers differ, which the count of arguments has seen to. -/
def buildAll (w : Where) (ss : List Shape) (ts : List Ty) (peers : List Ty := []) : Judge St (Option (Builds ss ts)) :=
  match ss, ts with
  | [], [] => return some .nil
  | s :: ss, t :: ts => do
    let (b, bs) ← .both (fit w s t) (buildAll w ss ts peers.tail)
    let b := match peers with
      | u :: _ => if openEmpty w.Δ s t u then emptyAs b u else b
      | [] => b
    return bs.map (.cons b ·)
  | _, _ => return none

end Check.Choice
