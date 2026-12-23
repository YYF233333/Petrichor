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

theorem free_src {v : DeclView} {own : DeclId → Bool} {Δ : Env} : ∀ {gs : List Src}, Front.Free v (Front.srcsReads own Δ gs) →
    ∀ g ∈ gs, Front.Free v (Front.srcReads own Δ g)
  | [], _, _, m => nomatch m
  | g :: gs, o, x, m => by
    simp only [Front.srcsReads] at o
    have o := Front.Free.append.mp o
    cases m with
    | head => exact o.1
    | tail _ m => exact free_src o.2 x m

theorem fits_reads (Δ : Env) (s : Shape) (t : Ty) : ReadsOnly (fitsReads Δ s t) (fitsIn Δ s t) where
  firm v i m := by
    rcases List.mem_append.mp m with m | m
    · rcases srcsReads_header _ i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl
    · rcases fitReads_header _ i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl
  same {v w} h o := by
    have own : (fun d => (v.decl? d).isSome) = fun d => (w.decl? d).isSome := funext fun d => by simp only [Front.decl_same h.facts]
    refine ⟨by simp only [fitsReads, own], ?_⟩
    have o := Front.Free.append.mp o
    unfold fitsIn
    rw [shapedEnv_same h.facts, show s.srcs.all (shapedSrc v.hier Δ) = s.srcs.all (shapedSrc w.hier Δ) from
      congrArg s.srcs.all (funext (shapedSrc_same h.facts Δ))]
    split
    · rename_i c
      simp only [Bool.and_eq_true, List.all_eq_true] at c
      have we := (shapedEnv_iff ..).mp c.1
      have ve := (shapedEnv_iff ..).mp ((shapedEnv_same h.facts Δ).trans c.1)
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun g => forall_congr' fun m => ?_
      have ws := shapedSrc_sound (c.2 g m)
      have vs := shapedSrc_sound ((shapedSrc_same h.facts Δ g).trans (c.2 g m))
      rw [fits_iff h.shaped.1 Δ g t ve vs, fits_iff h.shaped.2 Δ g t we ws]
      exact Front.fits_same h (free_src o.1 g m) o.2
    · rfl

/-- Whether `s` becomes a `t`. -/
def fits (Δ : Env) (s : Shape) (t : Ty) : Judge St Bool :=
  match s with
  | .val _ u _ => if u.ty = t then pure true else .rests (fitsReads Δ s t) (fitsIn Δ s t) (fits_reads Δ s t)
  | _ => .rests (fitsReads Δ s t) (fitsIn Δ s t) (fits_reads Δ s t)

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

/-- An operation at types: what it wants of each operand. -/
structure Candidate where
  wants : List Ty
  gives : Ty
  form  : Form wants gives
  /-- `Entry.exact` -/
  exact : Bool := false
  /-- `Entry.own` -/
  own   : Bool := false
  /-- The types that the operands told, and what they have to be able to do. That is asked of the one
  that is chosen, so that the others report nothing. -/
  types : List Ty := []
  asks  : List Builtin.Ask := []

/-- The candidate for the operands `ss`, where a bare container goes to a parameter that is one of
Variants: a borrow of it is seen as that. No conversion does this (§3.1.1), so only an operation
that says what it does with a bare one has such a parameter (`Infer.inward`). -/
def Candidate.bare (k : Candidate) (ss : List Shape) : Candidate :=
  let kind : Shape × Ty → Ty
    | (.val _ (.builtin .bareArray) _, .array .variant) => .builtin .bareArray
    | (.val _ (.builtin .bareDict) _, .dict .variant .variant) => .builtin .bareDict
    | (_, t) => t
  let Γ := (ss.zip k.wants).map kind
  if Γ = k.wants then k
  else
    let rec all : (i : Nat) → (ts : List Ty) → Option (Forms Γ ts)
      | _, [] => some .nil
      | i, t :: ts => do
        let x : Form Γ t ←
          if h : Γ[i]? = some t then some (.arg i h)
          else if h : Γ[i]? = some (.builtin .bareArray) then
            if g : t = .array .variant then some (g ▸ .row Builtin.asArray (.cons (.arg i h) .nil)) else none
          else if h : Γ[i]? = some (.builtin .bareDict) then
            if g : t = .dict .variant .variant then some (g ▸ .row Builtin.asDictionary (.cons (.arg i h) .nil)) else none
          else none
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

/-- The type that an operand has by itself. A conditional has that of its arms, where it is one. -/
def alone : Shape → Option Ty
  | .val _ t _ => some t.ty
  | .cond _ a b => match alone a, alone b with
    | some s, some t => if s = t then some s else none
    | _, _ => none
  | _ => none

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

/-- How each of the shapes becomes a value of its type. -/
inductive Builds : List Shape → List Ty → Type where
  | nil : Builds [] []
  | cons {s : Shape} {t : Ty} {ss : List Shape} {ts : List Ty} (b : Build s t) (bs : Builds ss ts) : Builds (s :: ss) (t :: ts)

/-- `none` if the numbers differ, which the count of arguments has seen to. -/
def buildAll (w : Where) : (ss : List Shape) → (ts : List Ty) → Judge St (Option (Builds ss ts))
  | [], [] => return some .nil
  | s :: ss, t :: ts => do
    let (b, bs) ← .both (fit w s t) (buildAll w ss ts)
    return bs.map (.cons b ·)
  | _, _ => return none

def Builds.run (N : Names) (loc : UInt32 → Loc) : {ss : List Shape} → {ts : List Ty} → Builds ss ts → PartsAll ss → W (Vals ts)
  | _, _, .nil, .nil => pure .nil
  | _, _, .cons b bs, .cons p ps => do
    let x ← b.run N loc p
    return .cons x (← bs.run N loc ps)

end Check.Choice
