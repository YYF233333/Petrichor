import Front.Out
import Front.Proof.Quiet
import Std.Data.HashMap

/-
What the checker knows on its way through one body, and the steps that change it.

`Known α` is something found out, or the reason why it is not known. The state
gives a `Known` for each `Key`: the type of a node, what flow has shown of a
local, ... One state knows less than another if whatever it knows the other knows
too, and the same of it (`Info St`). A step keeps that order (`Step.keeps`), and
the reports are part of the state, so a checker made of steps is `Out.Quiet`
(`Step.is_quiet`): no error follows from another one.

A step is put together from

- `Step.put`: a judge (`Out.Judge`) looks at the state and decides, and what it
  found goes under some keys;
- `Step.seq`, `Step.each`: one after the other;
- `Step.under`, `Step.branches`: on another flow than what comes after;
- `Step.on`: by something that is always known, such as how the blocks nest.

The code is in the state too (`St.code`), and no key leads to it. So nothing that is
reported can depend on code, and what writes code needs no proof here.

`Out.Move` gives its reports beside the state. A step is one on states with the
reports in them (`Step.move`): then a list of any length is checked in a loop.
-/

namespace Check
open Out Types
open Front (DeclView ConstVal)

abbrev Known := Except Reason

/-! ## What there is to know -/

/-- A local of the body, a parameter or a captured one, by its place in the order
of their declarations. -/
abbrev LocalId := Nat

/-- A place whose value only the code of this body can change (§3.7.1): a local, or
a field of a struct in one. -/
structure Path where
  local_ : LocalId
  fields : List NameId := []
  deriving DecidableEq, Repr, Inhabited

/-- What the value of an expression is worth as a constant (§3.6.3). -/
inductive Worth where
  /-- It is no constant, because of the expression at this node. -/
  | not (at_ : UInt32)
  /-- Computing it is certain to fail, by the operation that stands there. -/
  | fails (at_ : CoreK.Spot)
  | is (v : ConstVal)
  deriving Inhabited

/-- What is known of a value beside its type. -/
structure Trace where
  /-- A signal of the engine or one marked `@reflect` (§6.1.1). -/
  origin : Origin := {}
  /-- Of a `Callable`: the signature that it was made with (§3.7.1). -/
  sig    : Option View := none
  /-- An `async` method of an object that is known, which a signal can start
  (§3.4.1). -/
  bound  : Bool := false
  /-- Where it was read from, if that is a `Path`. -/
  path   : Option Path := none
  /-- The constant whose value it is part of, which nothing can change
  (§3.5.5). -/
  const  : Option DeclId := none
  deriving DecidableEq, Inhabited

/-- What tests have shown of a path: the type it is read as, and how many layers of
`Option` of the declared type that leaves out (§3.7.1). -/
structure Shown where
  view   : View
  layers : Nat
  deriving DecidableEq, Inhabited

inductive LocalKind where
  | var | const | param | loop | pattern
  /-- Of a function around this lambda, which cannot be assigned here (§3.3). -/
  | captured
  /-- The name of a lambda in its own body (§2.3). -/
  | self
  deriving DecidableEq, Repr, Inhabited

/-- What the source says of a local. -/
structure LocalDecl where
  name : NameId
  kind : LocalKind
  /-- The node that declares it. -/
  node : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- What the state is asked for. -/
inductive Key where
  /-- Of a node: the type of its value, `void` for none. -/
  | type (n : UInt32)
  | worth (n : UInt32)
  | trace (n : UInt32)
  /-- The type that the place of the node wants, if it wants one. -/
  | goal (n : UInt32)
  /-- The declared type of a local, the value of a local constant, and the type that
  it names, if it is an alias (§2.3). -/
  | declared (x : LocalId)
  | constant (x : LocalId)
  | alias (x : LocalId)
  /-- The flow can get here (§3.7.1). -/
  | live
  /-- The local has no value yet. -/
  | empty (x : LocalId)
  | shown (p : Path)
  /-- What is known of the value in a local. -/
  | held (x : LocalId)
  /-- What the source alone decides, so it is always known. -/
  | locals
  | named (n : NameId)
  deriving DecidableEq, Repr

abbrev Key.Val : Key → Type
  | .type _ | .declared _ => View
  | .worth _ => Worth
  | .trace _ | .held _ => Trace
  | .goal _ => Option View
  | .constant _ => Worth
  | .alias _ => Option Front.Named
  | .live | .empty _ => Bool
  | .shown _ => Option Shown
  | .locals => Array LocalDecl
  | .named _ => Option LocalId

/-! ## The state -/

/-- The code of one value, for whoever takes it. -/
structure Made where
  code : Code := .values []
  deriving Inhabited

structure Slot where
  type  : Known View
  worth : Known Worth
  trace : Known Trace
  goal  : Known (Option View)
  made  : Made := {}

/-- Nobody asks a node before it has been checked. If somebody does, the reason
that he gets holds nowhere, and `Out.bodyChecks` fails. -/
def unset {α : Type} : Known α := .error (.syntax 0xFFFFFFFF)

instance : Inhabited Slot := ⟨⟨unset, unset, unset, unset, {}⟩⟩

structure Local where
  decl     : LocalDecl
  type     : Known View
  constant : Known Worth
  alias    : Known (Option Front.Named)
  deriving Inhabited

/-- A local as the flow has it. `var` is its name in the code. -/
structure Now where
  empty : Known Bool
  held  : Known Trace
  var   : CoreE.EVar
  deriving Inhabited

structure Flow where
  live  : Known Bool := .ok true
  now   : Array Now := #[]
  /-- The paths of which tests have shown something, each once. -/
  shown : List (Path × Known (Option Shown) × CoreE.EVar) := []
  deriving Inhabited

/-- What the code is put together from (`Front.Check.Emit`). -/
structure Writer where
  nextVar : UInt32 := 0
  deriving Inhabited

structure St where
  slots   : Array Slot := #[]
  locals  : Array Local := #[]
  /-- The locals that a name can mean, the inner ones first in each. -/
  names   : Std.HashMap NameId (List LocalId) := {}
  flow    : Flow := {}
  reports : List Diag := []
  code    : Writer := {}
  deriving Inhabited

namespace St

@[inline] def slot (s : St) (n : UInt32) : Slot := s.slots.getD n.toNat default
@[inline] def «local» (s : St) (x : LocalId) : Local := s.locals.getD x ⟨default, unset, unset, unset⟩
@[inline] def now (s : St) (x : LocalId) : Now := s.flow.now.getD x ⟨unset, unset, 0⟩

/-- All that a judge can learn from a state. -/
def at_ (s : St) : (k : Key) → Known k.Val
  | .type n => (s.slot n).type
  | .worth n => (s.slot n).worth
  | .trace n => (s.slot n).trace
  | .goal n => (s.slot n).goal
  | .declared x => (s.local x).type
  | .constant x => (s.local x).constant
  | .alias x => (s.local x).alias
  | .live => s.flow.live
  | .empty x => (s.now x).empty
  | .shown p => match s.flow.shown.lookup p with | some x => x.1 | none => .ok none
  | .held x => (s.now x).held
  | .locals => .ok (s.locals.map (·.decl))
  | .named n => .ok ((s.names.getD n []).head?)

end St

structure St.Le (s t : St) : Prop where
  at_ : ∀ k x, s.at_ k = .ok x → t.at_ k = .ok x
  reports : fewer s.reports t.reports

theorem fewer.trans {a b c : List Diag} (h : fewer a b) (k : fewer b c) : fewer a c := by
  intro d m
  obtain ⟨e, he, q⟩ := h d m
  obtain ⟨f, hf, r⟩ := k e he
  exact ⟨f, hf, r.trans q⟩

instance : Info St where
  le := St.Le
  refl _ := ⟨fun _ _ h => h, .refl _⟩
  trans h k := ⟨fun q x e => k.at_ q x (h.at_ q x e), fewer.trans h.reports k.reports⟩

@[inline] def St.say (s : St) (ds : List Diag) : St :=
  match ds with
  | [] => s
  | ds => { s with reports := ds ++ s.reports }

theorem St.say_eq (s : St) (ds : List Diag) : s.say ds = { s with reports := ds ++ s.reports } := by
  cases ds <;> rfl

theorem St.Le.say {s t : St} (l : St.Le s t) {ds es : List Diag} (q : fewer ds es) :
    St.Le (s.say ds) (t.say es) := by
  rw [say_eq, say_eq]
  exact ⟨fun k x e => l.at_ k x e, q.append l.reports⟩

/-! ## Looking -/

/-- What the state knows under a key. -/
@[inline] def look (k : Key) : Judge St k.Val := .look (·.at_ k) fun l e => l.at_ k _ e

/-- What the facts alone decide. -/
@[inline] def ofFacts {σ α : Type} [Info σ] (f : DeclView → α) (same : ∀ v w, v.fact = w.fact → f v = f w) :
    Judge σ α where
  run v _ := (.ok (f v), [])
  known m _ h := by rw [← same _ _ m.facts]; exact h
  quiet _ _ := .refl _

/-! ## Steps -/

structure Step where
  run   : DeclView → St → St
  keeps : ∀ {v w s t}, v.Mends w → St.Le s t → St.Le (run v s) (run w t)

namespace Step

def stay : Step := ⟨fun _ s => s, fun _ l => l⟩

@[inline] def seq (m n : Step) : Step where
  run v s := n.run v (m.run v s)
  keeps h l := n.keeps h (m.keeps h l)

/-- One after the other, for a list of any length. -/
def each : List Step → Step
  | [] => stay
  | m :: ms => m.seq (each ms)

/-- What the judge finds, or why it finds nothing, goes into the state. -/
@[inline] def put {α : Type} (j : Judge St α) (f : Known α → St → St)
    (keeps : ∀ {x y s t}, (∀ a, x = .ok a → y = .ok a) → St.Le s t → St.Le (f x s) (f y t)) : Step where
  run v s := let (x, ds) := j.run v s; (f x s).say ds
  keeps h l := (keeps (fun _ e => j.known h l e) l).say (j.quiet h l)

/-- By something that is known in any case: both states have the same. -/
@[inline] def on {α : Type} (f : St → α) (same : ∀ {s t}, St.Le s t → f s = f t) (k : α → Step) : Step where
  run v s := (k (f s)).run v s
  keeps h l := by rw [same l]; exact (k _).keeps h l

/-! ### Flow -/

/-- `s` with the flow of `t`. -/
@[inline] def _root_.Check.St.withFlow (s : St) (f : Flow) : St := { s with flow := f }

/-- What a state says of its flow follows from the flow, and the rest does not. -/
theorem _root_.Check.St.Le.flow {s t s' t' : St} (l : St.Le s t) (k : St.Le s' t') :
    St.Le (s.withFlow s'.flow) (t.withFlow t'.flow) where
  at_ q x e := by
    cases q with
    | live => exact k.at_ .live x e
    | empty y => exact k.at_ (.empty y) x e
    | shown y => exact k.at_ (.shown y) x e
    | held y => exact k.at_ (.held y) x e
    | _ => exact l.at_ _ x e
  reports := l.reports

/-- `m` on the flow that `enter` makes, and then the flow from before. -/
@[inline] def under (enter m : Step) : Step where
  run v s := let f := s.flow; (m.run v (enter.run v s)).withFlow f
  keeps h l := (m.keeps h (enter.keeps h l)).flow l

/-- Two ways from one flow, which meet again: `m`, then `n` from where `m` began.
Whatever is no flow goes through both. -/
@[inline] def branches (m n : Step) (meet : Flow → Flow → Flow)
    (keeps : ∀ {s t s' t' : St}, St.Le s t → St.Le s' t' →
      St.Le (s'.withFlow (meet s.flow s'.flow)) (t'.withFlow (meet t.flow t'.flow))) : Step where
  run v s :=
    let f := s.flow
    let a := m.run v s
    let g := a.flow
    let b := n.run v (a.withFlow f)
    b.withFlow (meet g b.flow)
  keeps {v w s t} h l := by
    have a := m.keeps h l
    exact keeps a (n.keeps h (a.flow l))

/-- The reports of a step, as a call gives them back. -/
def move (m : Step) : Move St where
  run v s := let t := m.run v s; (t, t.reports)
  keeps h l := m.keeps h l
  quiet h l := (m.keeps h l).reports

/-- **A checker made of steps makes no second error.** -/
theorem is_quiet (m : Step) (start : DeclView → St) (less : ∀ v w, v.Mends w → St.Le (start v) (start w)) :
    Quiet fun v => (m.run v (start v)).reports :=
  fun v w h => (m.keeps h (less v w h)).reports

end Step

end Check
