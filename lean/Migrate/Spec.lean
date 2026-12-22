import Types

/-
Which type migration writes at a place of a GDScript project that has none: a
variable, a member, a loop variable, a parameter or a result of a function, a
parameter of a signal.

The rule: the place gets the least type that takes every value that goes in
unchanged, provided all of them are known. An array or a dictionary that
starts as a literal gets the least content that takes everything put into it,
provided it is never handed to a place without a type. Otherwise it is a bare
`Array` or `Dictionary`, and a place that no type fits is a `Variant`.

It runs in rounds. A round writes the choices made so far into the sources,
checks them with the ordinary checker, reads the facts below off that check,
and decides again. What a value's type is, such as that of `a[0].hp` or
`a.slice(1)`, is therefore always the checker's answer and is stated nowhere
here. The last round changes nothing, so its facts come from the very text
that is delivered.

This module says what a round does. It is a relation on facts and choices;
`Migrate/Sound.lean` has what follows from it for the text that is delivered.
`Migrate/Gather.lean` says how the checker's facts get here.
-/

namespace Migrate
open Types

/-- A place to decide, numbered from 0. -/
abbrev Slot := Nat

inductive Kind where
  | array | dict
  deriving DecidableEq, Repr, Inhabited

/-- Where a value goes: into the slot itself, or into the container it holds. -/
inductive Part where
  | whole | elem | key | val
  deriving DecidableEq, Repr, Inhabited

/-! ## Facts -/

/-- What is known of a value that goes in. -/
inductive Value where
  /-- It has the type `t`. -/
  | of (t : Ty)
  /-- It is written `null`. -/
  | null
  /-- No type is known: it comes from a `Variant`, a call or access by name, a
  script that is not migrated, or a scene that writes an exported variable. -/
  | unknown
  /-- Its type depends on a slot that is not decided, so this round cannot tell
  it. -/
  | open_
  deriving DecidableEq, Inhabited

/-- What one place in the sources tells about a slot. `S` names slots.

The checker has to tell all of it; no theorem here can. Besides what is written
in the bodies:

- What the engine passes to a function that it calls, and what it takes from
  its result, by the engine's signature: `_process(delta)`, a handler of a
  signal with a signature, a connection in a scene.
- A function that may be called by name without a record gets an `unknown` for
  each parameter, and so does a signal that is emitted by name with values
  that have no type.
- What goes into a parameter of a signal goes into the parameter of each
  handler that is connected to it (`flow`).
- An override follows its base: what goes into the base's parameter goes into
  the override's, and the override's result into the base's (`flow`).
- A function without a `return e` gives `void` and has no slot for its result.
  Where only some paths return a value, or the end can be reached, a `null`
  goes into the result. A call that gives `void` and is used as a value, as in
  `return do_it()`, is a `null` too, which it is in GDScript.
- A script of the project that is already in Petrichor can give a value with an
  interface in its type, or take one. Migration writes no such type: the value
  is `unknown`, and a container that goes there `escapes`.

A value put into a container that no slot reaches, as by `outer[0].append(1)`,
tells nothing here. Where the checker converts such a value, the report says
so.

A slot that gets an `int` and a `float` is a `Variant`, on which no arithmetic
is legal, since `5` would turn into `5.0`. That is frequent, and only a person
can decide it, so the report shows such a slot with every place that a value
comes from.

A value that the host cannot hold, such as an `Array[int?]`, goes into no
`Variant` and no bare container either (03:23). Where its slot ends as one of
these, or it is put into a bare container, the delivered text has an error at
that place, and the report shows it. -/
inductive Fact (S : Type) where
  /-- A value goes in at `p`: an assignment, an argument, a `return`, a default
  value, an item of a literal, an argument of `append`, the right side of
  `d[k] = v`. Where `x[k] = v` does not tell an array from a dictionary, it is
  a fact for each. The value does not come straight from a slot (`flow`). -/
  | put (p : Part) (v : Value)
  /-- A new array or dictionary literal goes in. Its items are `put`s. -/
  | fresh (k : Kind)
  /-- What slot `s` holds goes in, as by `b = a` for `b`, or by `f(a)` for the
  parameter of `f`. -/
  | flow (s : S)
  /-- What the slot holds also goes to a place that has the type `t`. -/
  | held (t : Ty)
  /-- What the slot holds goes to a place without a type that can keep it or
  write to it: a variable or a container of `Variant`s, a bare container, a
  call or an access by name, a script that is not migrated, most parameters of
  the engine without a type.

  A function that only reads its argument is no such place: `print`, `str` and
  `len` of the language (§3.5.3), and those of the engine that neither keep nor
  change it, such as `JSON.stringify`, of which the checker has a list. Nor is
  a place whose type depends on a slot that is not decided; it tells nothing in
  this round. -/
  | escapes
  deriving DecidableEq, Inhabited

/-- A fact with the place in the sources it was read from. No rule looks at the
place; the report shows it. -/
structure Use (S P : Type) where
  slot  : S
  fact  : Fact S
  place : P
  deriving Inhabited

/-- The facts of a round about the slots below `size`. -/
structure Facts (P : Type) where
  size : Nat
  uses : Array (Use Slot P)
  deriving Inhabited

/-- What is decided for a slot, from the lowest to the highest; a choice only
moves up. While a slot is `undecided` the sources have GDScript's type for it.
Among types, a bare container is above every typed one of its kind. -/
inductive Choice where
  | undecided
  | typed (t : Ty)
  | variant
  deriving DecidableEq, Inhabited

abbrev Choices := Slot → Choice

/-- What is known of a value that comes from a slot. -/
def Choice.value : Choice → Value
  | .undecided => .open_
  | .typed t => .of t
  | .variant => .unknown

/-! ## The premise on facts -/

/-- `t` has a legal shape and no type parameter, and no interface occurs in
it. GDScript has no interfaces and no type parameters, and with an interface
the least type above two classes need not exist.

That type arguments meet their constraints, and that a scene's root is a `Node`
(02:170, 02:285), is not asked here, as every type that the checker gives does.
The least type above two such scenes has its root at `Node` or below. -/
structure Plain (H : Hier) (t : Ty) : Prop where
  shaped  : ShapedTy H [] t
  noIface : ∀ i as, ¬ Occurs (.iface i as) t

def WfFact (H : Hier) (n : Nat) : Fact Slot → Prop
  | .put _ (.of t) | .held t => Plain H t
  | .flow s => s < n
  | _ => True

/-- The premise on the facts of a round, checked when they are read. -/
def WfFacts {P : Type} (H : Hier) (F : Facts P) : Prop :=
  ∀ u ∈ F.uses, u.slot < F.size ∧ WfFact H F.size u.fact

/-! ## Slots that hold one container -/

section
variable {P : Type} (F : Facts P)

/-- Slot `s` holds a container of kind `k` that starts as a literal: one goes
in, or comes from a slot that has one. -/
inductive Boxed : Slot → Kind → Prop where
  | fresh {u : Use Slot P} {k : Kind} : u ∈ F.uses → u.fact = .fresh k → Boxed u.slot k
  | flow {u : Use Slot P} {s : Slot} {k : Kind} :
      u ∈ F.uses → u.fact = .flow s → Boxed s k → Boxed u.slot k

/-- The slots hold one container. Its items have one type, whichever slot they
go in through, so the slots get one type. A slot whose value is no such
container is linked to none: `log(node)` and `log(arr)` do not tie `node` to
`arr`. -/
inductive Linked : Slot → Slot → Prop where
  | refl (s : Slot) : Linked s s
  | flow {u : Use Slot P} {s : Slot} {k : Kind} :
      u ∈ F.uses → u.fact = .flow s → Boxed F s k → Linked s u.slot
  | symm {s t : Slot} : Linked s t → Linked t s
  | trans {s t u : Slot} : Linked s t → Linked t u → Linked s u

/-- `f` is a fact about slot `s` or about the container it holds. -/
def About (s : Slot) (f : Fact Slot) : Prop :=
  ∃ u ∈ F.uses, u.fact = f ∧ Linked F u.slot s

/-- `f` is a fact about slot `s` itself. -/
def Own (s : Slot) (f : Fact Slot) : Prop :=
  ∃ u ∈ F.uses, u.fact = f ∧ u.slot = s

end

/-! ## Types that take values unchanged -/

/-- `t` is a typed container of kind `k`. -/
def Kind.holds : Kind → Ty → Bool
  | .array, .array _ => true
  | .dict, .dict _ _ => true
  | _, _ => false

def Kind.bare : Kind → Ty
  | .array => .builtin .bareArray
  | .dict => .builtin .bareDict

def Kind.parts : Kind → List Part
  | .array => [.elem]
  | .dict => [.key, .val]

/-- The type at `p` of a value of type `t`. -/
def partOf : Ty → Part → Option Ty
  | t, .whole => some t
  | .array t, .elem => some t
  | .dict k _, .key => some k
  | .dict _ v, .val => some v
  | _, _ => none

/-- A function lies in `t`, inside layers that go up with their content. -/
def hasFunc : Ty → Bool
  | .func .. => true
  | .option t | .task t | .settled t => hasFunc t
  | .result s t => hasFunc s || hasFunc t
  | _ => false

/-- A value of type `s` goes into a place of type `t` unchanged, so that nothing
the program can observe differs from GDScript, but for the text of a nullable
object (06:143), which the report covers. `int` does not go into `float`. -/
inductive Takes (H : Hier) : Ty → Ty → Prop where
  /-- `s ⊑ t`. A function goes only into its own signature: a place written with
  another one would change what its callers may pass. -/
  | keeps {s t : Ty} : Keeps H [] s t → (hasFunc s = true → s = t) → Takes H t s
  /-- For the host `O?` is the reference itself, or a null pointer (06:17). -/
  | nullable {s t : Ty} : IsObject [] s → Sub H [] s t → Takes H (.option t) s
  /-- The same container, whose content is not told. It has to be one that the
  host can hold (03:23, 06:18). What migration writes itself always is
  (`Fits.elem`), but a value may come with another type: `names.map(func(n):
  return hp.get(n))` is an `Array[int?]` for an `hp: Dictionary[String, int]`,
  and that goes into no `Array`. -/
  | bare {k : Kind} {s : Ty} : k.holds s = true → Has H [] .native s → Takes H k.bare s
  /-- The same function, whose signature is not told, as GDScript has it. A place
  that gets functions of several signatures is a `Callable`, which can be called,
  and not a `Variant`, which cannot (03:170, 03:222). -/
  | callable {ps qs : List Ty} {r : Option Ty} {t : Ty} :
      Has H [] .native (.func false ps qs r t) →
      Takes H (.builtin .bareCallable) (.func false ps qs r t)
  /-- The same signal. Its type has no spelling, so a place that gets signals is a
  `Signal`, which can be awaited (03:205). A signal of a script goes in only if it
  is marked `@reflect` (06:20), which its type does not tell: at another one the
  delivered text has an error, and the report shows it. -/
  | signal {ps : List Ty} :
      (∀ p ∈ ps, Has H [] .native p) → Takes H (.builtin .bareSignal) (.signal () ps)

/-- The same for a value of which this much is known. `null` goes into a nullable
type. -/
def TakesValue (H : Hier) (t : Ty) : Value → Prop
  | .of s => Takes H t s
  | .null => ∃ u, t = .option u
  | .unknown | .open_ => False

/-- `t` can be written in the sources: a signal with a signature and the record
that awaiting one gives have no spelling (02:181). -/
def Spelled (t : Ty) : Prop :=
  ∀ u, Occurs u t → (∀ n ps, u ≠ .signal n ps) ∧ ∀ ns ts, u ≠ .record ns ts

/-- What migration may write at `p`. It says more than `Variant`. A container
with it can be shared with the host, as GDScript's was. -/
structure Fits (H : Hier) (p : Part) (t : Ty) : Prop where
  plain : Plain H t
  says  : t ≠ .variant
  whole : p = .whole → Spelled t
  elem  : p ≠ .whole → Has H [] .elem t
  key   : p = .key → Has H [] .key t

/-- `t` can take the place of `s` when the choices that `s` depends on move up. A
type then moves with every type inside it: with `var outer = [inner]`,
`Array[Array[Button]]` becomes `Array[Array[Node]]` as `inner` goes from
`Array[Button]` to `Array[Node]`, and the type of a lambda follows its
parameters. This only keeps runs from going on for ever; what a type has to
take is said by `Takes`, of the values of the current round. -/
inductive Grows (H : Hier) : Ty → Ty → Prop where
  | sub {s t : Ty} : Sub H [] s t → Grows H s t
  | nullable {s t : Ty} : IsObject [] s → Sub H [] s t → Grows H s (.option t)
  | bare {k : Kind} {s : Ty} : k.holds s = true → Grows H s k.bare
  | callable {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty} :
      Grows H (.func a ps qs r t) (.builtin .bareCallable)
  | option {s t : Ty} : Grows H s t → (IsObject [] s → IsObject [] t) → Grows H (.option s) (.option t)
  | array {s t : Ty} : Grows H s t → Grows H (.array s) (.array t)
  | task {s t : Ty} : Grows H s t → Grows H (.task s) (.task t)
  | settled {s t : Ty} : Grows H s t → Grows H (.settled s) (.settled t)
  | dict {k v k' v' : Ty} : Grows H k k' → Grows H v v' → Grows H (.dict k v) (.dict k' v')
  | result {s t s' t' : Ty} :
      Grows H s s' → Grows H t t' → Grows H (.result s t) (.result s' t')
  | func {a : Bool} {ps ps' qs qs' : List Ty} {r : Option Ty} {t t' : Ty} :
      ps.length = ps'.length → (∀ x ∈ ps.zip ps', Grows H x.1 x.2) →
      qs.length = qs'.length → (∀ x ∈ qs.zip qs', Grows H x.1 x.2) →
      Grows H t t' → Grows H (.func a ps qs r t) (.func a ps' qs' r t')

/-! ## The least type for a set of values -/

/-- The least type that may be written at `p` and takes every value of `S`: the
nearest class above classes, nullable if one of the values is; or the one type
there is; or a bare container, for containers of several types, a `Callable` for
functions of several, and a `Signal`. `null` alone tells no type. -/
def Joins (H : Hier) (p : Part) (S : Value → Prop) (t : Ty) : Prop :=
  (∃ s, S (.of s)) ∧ Fits H p t ∧ (∀ v, S v → v ≠ .open_ → TakesValue H t v) ∧
  ∀ u, Fits H p u → (∀ v, S v → v ≠ .open_ → TakesValue H u v) → Takes H u t

/-- What the values that go in at one place say of its type. -/
inductive Answer where
  /-- Not enough is known yet. -/
  | wait
  | type (t : Ty)
  /-- No type takes them all, or one of them is unknown. -/
  | none
  deriving DecidableEq, Inhabited

/-- A value that waits for an undecided slot is left out as long as there is one
(`last` says that there is none): what is known already may let that slot be
decided. -/
inductive Says (H : Hier) (last : Prop) (p : Part) (S : Value → Prop) : Answer → Prop where
  | open_ : S .open_ → last → Says H last p S .none
  | none : S .unknown ∨ (∃ s, S (.of s)) → (¬ ∃ t, Joins H p S t) → Says H last p S .none
  | type {t : Ty} : ¬ (S .open_ ∧ last) → Joins H p S t → Says H last p S (.type t)
  | wait : ¬ (S .open_ ∧ last) → ¬ S .unknown → (¬ ∃ s, S (.of s)) → Says H last p S .wait

/-! ## The type of a container -/

section
variable {P : Type} (H : Hier) (F : Facts P) (σ : Choices)

/-- Every slot is decided. -/
def Last : Prop := ∀ s < F.size, σ s ≠ .undecided

/-- A value of type `t`, which is no container that starts as a literal, goes
into a slot that holds the container of `s`. -/
inductive Beside (s : Slot) (t : Ty) : Prop where
  | put : About F s (.put .whole (.of t)) → Beside s t
  | flow {s' : Slot} :
      About F s (.flow s') → (∀ k, ¬ Boxed F s' k) → σ s' = .typed t → Beside s t

/-- What goes in at `p` of the container of slot `s`. -/
inductive Content (s : Slot) (p : Part) : Value → Prop where
  | put {v : Value} : About F s (.put p v) → Content s p v
  /-- A slot that holds this container also gets a typed one, or this one goes
  to a place for typed ones: they can only agree if the types are the same. -/
  | beside {t u : Ty} : Beside F σ s t → partOf t p = some u → Content s p (.of u)
  | held {t u : Ty} : About F s (.held t) → partOf t p = some u → Content s p (.of u)

/-- The container of slot `s` cannot have a typed content. -/
inductive Loose (s : Slot) (k : Kind) : Prop where
  /-- Whoever gets it there may put anything in. -/
  | escapes : About F s .escapes → Loose s k
  /-- So may whoever gets it through a slot that is a `Variant` or a bare
  container. That slot may have become so in the last round, as `x` does in
  `log(arr)` and `log(node)`. -/
  | slot {s' : Slot} :
      Linked F s' s → σ s' = .variant ∨ (∃ t, σ s' = .typed t ∧ k.holds t = false) → Loose s k
  | content {p : Part} : p ∈ k.parts → Says H (Last F σ) p (Content F σ s p) .none → Loose s k
  /-- Nothing is known to go in, and no slot is left that could tell. -/
  | empty {p : Part} :
      p ∈ k.parts → Last F σ → Says H (Last F σ) p (Content F σ s p) .wait → Loose s k

/-- What is known of the container of kind `k` that slot `s` holds. -/
inductive BoxValue (s : Slot) (k : Kind) : Value → Prop where
  | bare : Loose H F σ s k → BoxValue s k (.of k.bare)
  | typed {t : Ty} : ¬ Loose H F σ s k → k.holds t = true →
      (∀ p ∈ k.parts, ∃ u, partOf t p = some u ∧
        Says H (Last F σ) p (Content F σ s p) (.type u)) → BoxValue s k (.of t)
  | open_ {p : Part} : ¬ Loose H F σ s k → p ∈ k.parts →
      Says H (Last F σ) p (Content F σ s p) .wait → BoxValue s k .open_

/-! ## One round -/

/-- What goes into slot `s` itself, when `B k` is what is known of a container
of kind `k` in it. -/
inductive Gets (B : Kind → Value → Prop) (s : Slot) : Value → Prop where
  | put {v : Value} : Own F s (.put .whole v) → Gets B s v
  | flow {s' : Slot} :
      Own F s (.flow s') → (∀ k, ¬ Boxed F s' k) ∨ σ s' = .variant → Gets B s (σ s').value
  | box {k : Kind} {v : Value} : Boxed F s k → B k v → Gets B s v

/-- Only containers of kind `k` go into slot `s`. -/
def OnlyBox (s : Slot) (k : Kind) : Prop :=
  (∃ v, Gets F σ (fun k v => v = .of k.bare) s v) ∧
  ∀ v, Gets F σ (fun k v => v = .of k.bare) s v → TakesValue H k.bare v

/-- Where a slot goes that cannot keep or get a typed content: to a bare
container if only containers of one kind go in, and to `Variant` otherwise. So
`var a = []` that nothing is put into is an `Array`, and `var a = [1]` with a
later `a = 5` is a `Variant`. -/
inductive Falls (s : Slot) : Choice → Prop where
  | bare {k : Kind} : OnlyBox H F σ s k → (∀ u, σ s = .typed u → Grows H u k.bare) →
      Falls s (.typed k.bare)
  | variant : (¬ ∃ k, OnlyBox H F σ s k ∧ ∀ u, σ s = .typed u → Grows H u k.bare) →
      Falls s .variant

/-- What the facts of the round and the choices so far say of slot `s`. -/
inductive Raised (s : Slot) : Choice → Prop where
  | stays : σ s = .variant → Raised s .variant
  | none : σ s ≠ .variant → Says H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s) .none →
      Raised s .variant
  | typed {t : Ty} : σ s ≠ .variant →
      Says H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s) (.type t) →
      (∀ u, σ s = .typed u → Grows H u t) → Raised s (.typed t)
  | undecided : σ s = .undecided →
      Says H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s) .wait → Raised s .undecided
  /-- The type chosen before does not lead to the one the facts ask for now, or
  they ask for none any more. -/
  | turned {u : Ty} {a : Answer} {c : Choice} : σ s = .typed u →
      Says H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s) a →
      a = .wait ∨ (∃ t, a = .type t ∧ ¬ Grows H u t) → Falls H F σ s c → Raised s c

/-- `ρ` holds what the facts say of every slot. -/
def Raise (ρ : Choices) : Prop :=
  ∀ s, (s < F.size → Raised H F σ s (ρ s)) ∧ (¬ s < F.size → ρ s = σ s)

/-- The chosen type does not agree with how the slot is used. -/
inductive Clash (s : Slot) : Prop where
  /-- The container goes to a place for another type. -/
  | held {k : Kind} {t u : Ty} : σ s = .typed t → Boxed F s k → k.holds t = true →
      About F s (.held u) → u ≠ t → Clash s
  /-- A value that the typed container in the slot does not take unchanged is put
  in, as by `b.append(1)` for `b = floats.slice(1)`. -/
  | put {t w : Ty} {p : Part} {v : Value} : σ s = .typed t → Own F s (.put p v) →
      p ≠ .whole → partOf t p = some w → ¬ TakesValue H w v → (v = .open_ → Last F σ) → Clash s

/-- One round from the choices `σ`, whose text gave the facts `F`, to `τ`.

1. If the facts say more than `σ` has, that is the result.
2. Otherwise the choices are steady, and nothing will bring a slot that
   clashes with its uses together with them any more: it falls.
3. Otherwise the slots still undecided wait only for each other, or nothing is
   ever put into them: they fall.

Each of the three changes something. When none applies, the run is over
(`Done`). -/
inductive Round (τ : Choices) : Prop where
  | raise : Raise H F σ τ → τ ≠ σ → Round τ
  | clash : Raise H F σ σ → (∃ s, s < F.size ∧ Clash H F σ s) →
      (∀ s, (s < F.size ∧ Clash H F σ s → Falls H F σ s (τ s)) ∧
        (¬ (s < F.size ∧ Clash H F σ s) → τ s = σ s)) → Round τ
  | settle : Raise H F σ σ → (¬ ∃ s, s < F.size ∧ Clash H F σ s) → ¬ Last F σ →
      (∀ s, (s < F.size ∧ σ s = .undecided → Falls H F σ s (τ s)) ∧
        (¬ (s < F.size ∧ σ s = .undecided) → τ s = σ s)) → Round τ

/-- The run is over: `σ` holds what the facts say, nothing clashes and nothing
is undecided. The text written with `σ` is the one the facts were read from,
and it is delivered. -/
structure Done : Prop where
  raised  : Raise H F σ σ
  clash   : ∀ s < F.size, ¬ Clash H F σ s
  decided : Last F σ

end

/-- The choices before the first round. -/
def start : Choices := fun _ => .undecided

end Migrate
