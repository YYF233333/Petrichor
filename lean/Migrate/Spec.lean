import Types

/-
Which type migration writes for a GDScript variable that has no annotation and
starts as an array or dictionary literal.

The rule: the variable gets a typed container when every value that goes into
its container goes in unchanged and the container is never handed to a place
without a type. Otherwise it keeps GDScript's type, a bare `Array` or
`Dictionary`.

It runs in rounds. A round writes the choices made so far into the sources,
checks them with the ordinary checker, reads the facts below off that check,
and decides again. What a value's type is, such as that of `a[0].hp` or
`a.slice(1)`, is therefore always the checker's answer and is stated nowhere
here. The last round changes nothing, so its facts come from the very text
that is delivered.

This module says what a round does. It is a relation on facts and choices;
`Migrate/Sound.lean` has what follows from it for the text that is delivered.
-/

namespace Migrate
open Types

/-- A variable to decide, numbered from 0. -/
abbrev Slot := Nat

inductive Kind where
  | array | dict
  deriving DecidableEq, Repr, Inhabited

/-- Where in a container a value goes. -/
inductive Part where
  | elem | key | val
  deriving DecidableEq, Repr, Inhabited

def Kind.parts : Kind → List Part
  | .array => [.elem]
  | .dict => [.key, .val]

/-- What one place in the sources tells about a slot. -/
inductive Fact where
  /-- A value of type `t` is stored at `p`: a literal's item, an argument of
  `append`, the right side of `d[k] = v`. -/
  | put (p : Part) (t : Ty)
  /-- The slot's container is also held as a `t`: `t` was assigned to the
  slot, or the slot was passed or assigned to a place of type `t`. The two
  are one container, so the types must be the same. -/
  | held (t : Ty)
  /-- The slot's container is also slot `s`'s, by an assignment either way. -/
  | same (s : Slot)
  /-- The container goes where no type is known: a `Variant`, a bare
  container, an untyped parameter of the engine, a call or access by name, a
  script that is not migrated, an exported variable that scenes write; or a
  value goes in whose type is not a type of the language, such as `null`. -/
  | escapes
  /-- A value goes in whose type depends on a slot that is not decided, so
  this round cannot tell it. -/
  | open_
  deriving DecidableEq, Inhabited

structure Use where
  slot : Slot
  fact : Fact
  deriving DecidableEq, Inhabited

structure Facts where
  kinds : Array Kind
  uses  : Array Use
  deriving Inhabited

/-- What is decided for a slot. A slot starts `undecided`, for which the
sources have the bare type while a round is checked. -/
inductive Choice where
  | undecided
  | typed (t : Ty)
  | bare
  deriving DecidableEq, Inhabited

abbrev Choices := Slot → Choice

/-! ## The premise on facts -/

/-- `t` is a typed container of kind `k`. -/
def Kind.holds : Kind → Ty → Bool
  | .array, .array _ => true
  | .dict, .dict _ _ => true
  | _, _ => false

/-- The type at `p` of a typed container. -/
def partOf : Ty → Part → Option Ty
  | .array t, .elem => some t
  | .dict k _, .key => some k
  | .dict _ v, .val => some v
  | _, _ => none

/-- `t` has a legal shape and no type parameter, and no interface occurs in
it. GDScript has no interfaces and no type parameters, and with an interface
the least type above two classes need not exist. -/
structure Plain (H : Hier) (t : Ty) : Prop where
  shaped  : ShapedTy H [] t
  noIface : ∀ i as, ¬ Occurs (.iface i as) t

def WfFact (H : Hier) (F : Facts) (k : Kind) : Fact → Prop
  | .put p t => p ∈ k.parts ∧ Plain H t
  | .held t => k.holds t = true ∧ Plain H t
  | .same s => F.kinds[s]? = some k
  | .escapes | .open_ => True

/-- The premise on the facts of a round, checked when they are read. -/
def WfFacts (H : Hier) (F : Facts) : Prop :=
  ∀ u ∈ F.uses, ∃ k, F.kinds[u.slot]? = some k ∧ WfFact H F k u.fact

/-! ## Evidence -/

/-- A value of type `s` goes into a place of type `t` unchanged (`s ⊑ t`), so
that nothing the program can observe differs from GDScript. `int` does not go
into `float`, nor a value into its nullable type. A function goes only into
its own signature: a place written with another one would change what its
callers may pass. -/
def Takes (H : Hier) (t s : Ty) : Prop :=
  Keeps H [] s t ∧ (s.isFunc = true → s = t)

/-- A type migration writes for a part of a container: a container of it can
be shared with the host, as GDScript's was, and it says more than `Variant`. -/
def Writable (H : Hier) (p : Part) (t : Ty) : Prop :=
  Has H [] .elem t ∧ t ≠ .variant ∧ (p = .key → Has H [] .key t)

/-- The slots hold one container. -/
inductive Linked (F : Facts) : Slot → Slot → Prop where
  | refl (s : Slot) : Linked F s s
  | same {u : Use} {s : Slot} : u ∈ F.uses → u.fact = .same s → Linked F u.slot s
  | symm {s t : Slot} : Linked F s t → Linked F t s
  | trans {s t u : Slot} : Linked F s t → Linked F t u → Linked F s u

/-- `f` is a fact about the container of slot `s`. -/
def About (F : Facts) (s : Slot) (f : Fact) : Prop :=
  ∃ u ∈ F.uses, u.fact = f ∧ Linked F u.slot s

/-- The container of slot `s` has a value of type `t` at `p`. A type chosen
before counts, so that a choice only ever moves up. -/
inductive Evidence (F : Facts) (σ : Choices) (s : Slot) (p : Part) (t : Ty) : Prop where
  | put : About F s (.put p t) → Evidence F σ s p t
  | held {u : Ty} : About F s (.held u) → partOf u p = some t → Evidence F σ s p t
  | chosen {s' : Slot} {u : Ty} :
      Linked F s' s → σ s' = .typed u → partOf u p = some t → Evidence F σ s p t

/-- The least type that takes every type of `S`: the nearest class above
classes, or the one type there is. -/
def Joins (H : Hier) (S : Ty → Prop) (t : Ty) : Prop :=
  (∃ s, S s) ∧ Plain H t ∧ (∀ s, S s → Takes H t s) ∧
  ∀ u, Plain H u → (∀ s, S s → Takes H u s) → Takes H u t

/-! ## One round -/

/-- The slot cannot be typed, whatever else goes in. A fact that waits for an
undecided slot is no reason while there is such a slot. -/
inductive Blocked (H : Hier) (F : Facts) (σ : Choices) (s : Slot) : Prop where
  | escapes : About F s .escapes → Blocked H F σ s
  | open_ : About F s .open_ → (∀ s' < F.kinds.size, σ s' ≠ .undecided) → Blocked H F σ s
  | value {p : Part} {t : Ty} : Evidence F σ s p t → ¬ Writable H p t → Blocked H F σ s
  | bare {s' : Slot} : Linked F s' s → σ s' = .bare → Blocked H F σ s

/-- What the facts of the round and the choices so far say of slot `s`. -/
inductive Raised (H : Hier) (F : Facts) (σ : Choices) (s : Slot) (k : Kind) : Choice → Prop where
  | blocked : Blocked H F σ s → Raised H F σ s k .bare
  /-- The values that go in have no type in common that takes them all. -/
  | mixed {p : Part} : p ∈ k.parts → (∃ t, Evidence F σ s p t) →
      (¬ ∃ t, Joins H (Evidence F σ s p) t) → Raised H F σ s k .bare
  | typed {t : Ty} : ¬ Blocked H F σ s → k.holds t = true →
      (∀ p ∈ k.parts, ∃ u, partOf t p = some u ∧ Joins H (Evidence F σ s p) u) →
      Raised H F σ s k (.typed t)
  /-- Nothing is known yet to go in at `p`. -/
  | undecided {p : Part} : ¬ Blocked H F σ s → p ∈ k.parts → (¬ ∃ t, Evidence F σ s p t) →
      (∀ q ∈ k.parts, (∃ t, Evidence F σ s q t) → ∃ t, Joins H (Evidence F σ s q) t) →
      Raised H F σ s k .undecided

/-- `ρ` holds what the facts say of every slot. -/
def Raise (H : Hier) (F : Facts) (σ ρ : Choices) : Prop :=
  ∀ s, match F.kinds[s]? with
    | some k => Raised H F σ s k (ρ s)
    | none => ρ s = σ s

/-- The slot's container is also held as another type than the chosen one. -/
def Clash (F : Facts) (σ : Choices) (s : Slot) : Prop :=
  ∃ t u, σ s = .typed t ∧ About F s (.held u) ∧ u ≠ t

/-- One round from the choices `σ`, whose text gave the facts `F`, to `τ`.

1. If the facts say more than `σ` has, that is the result.
2. Otherwise the choices are steady, and a type that a slot's container is
   held as elsewhere cannot catch up any more: a slot that clashes with one
   becomes bare.
3. Otherwise the slots still undecided wait only for each other, or nothing is
   ever put into them: they become bare.

Each of the three changes something. When none applies, the run is over
(`Done`). -/
inductive Round (H : Hier) (F : Facts) (σ τ : Choices) : Prop where
  | raise : Raise H F σ τ → τ ≠ σ → Round H F σ τ
  | clash : Raise H F σ σ → (∃ s, s < F.kinds.size ∧ Clash F σ s) →
      (∀ s, (s < F.kinds.size ∧ Clash F σ s → τ s = .bare) ∧
        (¬ (s < F.kinds.size ∧ Clash F σ s) → τ s = σ s)) → Round H F σ τ
  | settle : Raise H F σ σ → (¬ ∃ s, s < F.kinds.size ∧ Clash F σ s) →
      (∃ s, s < F.kinds.size ∧ σ s = .undecided) →
      (∀ s, (s < F.kinds.size ∧ σ s = .undecided → τ s = .bare) ∧
        (¬ (s < F.kinds.size ∧ σ s = .undecided) → τ s = σ s)) → Round H F σ τ

/-- The run is over: `σ` holds what the facts say, nothing clashes and nothing
is undecided. The text written with `σ` is the one the facts were read from,
and it is delivered. -/
structure Done (H : Hier) (F : Facts) (σ : Choices) : Prop where
  raised  : Raise H F σ σ
  clash   : ∀ s < F.kinds.size, ¬ Clash F σ s
  decided : ∀ s < F.kinds.size, σ s ≠ .undecided

/-- The choices before the first round. -/
def start : Choices := fun _ => .undecided

end Migrate
