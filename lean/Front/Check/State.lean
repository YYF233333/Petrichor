import Front.Out
import Front.Proof.Quiet
import Front.Check.Entry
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
open Front (DeclView ConstVal Named HostMember HostRef HostFunc)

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

/-- A class that `new` creates, at its type arguments. -/
structure Created where
  cls  : ClassRef
  args : List View
  /-- The nearest `_init` up the chain of scripts, and whose it is. -/
  init : Option (DeclId × List View)
  deriving DecidableEq, Inhabited

inductive Thing where
  | «local» (x : LocalId)
  /-- Declared by a script of this language. `args` are for the type parameters of
  the declarations around `d`, the outermost first; its own are still open. -/
  | decl (d : DeclId) (args : List View)
  /-- A member that `owner` itself declares, or the engine outside every class. -/
  | host (owner : HostRef) (name : NameId) (m : HostMember)
  /-- A type or a generic declaration, also through an alias. -/
  | type (t : Named)
  | new (c : Created)
  /-- An object that has a global name (§6.6.2), or an engine class that has only
  one (§6.2). -/
  | autoload (name : NameId) (cls : Option ClassRef)
  | singleton (cls : ClassRef)
  /-- An enum, constant or function of the engine outside every class. -/
  | global (name : NameId) (g : Front.Global)
  /-- What the language itself has: `Some`, `len`, `PI`; after a dot a method that
  `Front.Check.Builtin` lists for the type before it. -/
  | language (name : NameId)
  /-- `_0` or a parameter's name, of an awaited signal's record (§3.4.3). -/
  | part (i : Nat) (type : View)
  /-- `d.hp` for `d["hp"]` (§3.5.2). -/
  | key (name : NameId)
  deriving DecidableEq, Inhabited

/-- What a call goes to. -/
inductive Target where
  /-- The code of a function, whatever the receiver is: a static one, `super.m`. -/
  | entry (d : DeclId)
  /-- An instance method of a script, as the class of the receiver has it (§3.3). -/
  | method (d : DeclId)
  | host (owner : HostRef) (name : NameId) (f : HostFunc)
  | create (c : Created)
  /-- An operation of the language or of the engine's value types: one of these. The first
  has the parameters that the call shows its arguments. -/
  | oneOf (es : List Builtin.Entry)
  deriving Inhabited

/-- What a call at some place goes to, and what it takes and gives there. Its arguments
want these types, so it is found before they are looked at. -/
structure Callee where
  target : Target
  params : List View
  /-- So many of them have to be given. -/
  least  : Nat
  rest   : Option View := none
  result : View
  deriving Inhabited

/-- What the `i`-th argument is for. -/
def Callee.param (c : Callee) (i : Nat) : Option View := c.params[i]?.or c.rest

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
  /-- Of a name or a link that has no value: a type, a method before its call. -/
  | thing (n : UInt32)
  /-- Of a call. -/
  | callee (n : UInt32)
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
  | .thing _ => Thing
  | .callee _ => Callee
  | .constant _ => Worth
  | .alias _ => Option Front.Named
  | .live | .empty _ => Bool
  | .shown _ => Option Shown
  | .locals => Array LocalDecl
  | .named _ => Option LocalId

/-! ## The state -/

/-- The value of a node in the code. It has the type that the state says of the node, so
whoever has learnt that type has a value of it (`Step.node`). -/
def Made : Known View → Type
  | .ok t => Option (Val t.ty)
  | .error _ => Unit

def Made.none : (t : Known View) → Made t
  | .ok _ => Option.none
  | .error _ => ()

structure Slot where
  type   : Known View
  made   : Made type
  worth  : Known Worth
  trace  : Known Trace
  goal   : Known (Option View)
  thing  : Known Thing
  callee : Known Callee

/-- Nobody asks a node before it has been checked. If somebody does, the reason
that he gets holds nowhere, and `Out.bodyChecks` fails. -/
def unset {α : Type} : Known α := .error (.syntax 0xFFFFFFFF)

instance : Inhabited Slot := ⟨⟨unset, (), unset, unset, unset, unset, unset⟩⟩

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
  /-- What each local is in the code from here on. Its type is that of the declaration,
  which stands apart, so who reads it compares (`Val.checked`). -/
  vals  : Array (Option Any) := #[]
  /-- The paths of which tests have shown something, each once. -/
  shown : List (Path × Known (Option Shown) × CoreE.EVar) := []
  deriving Inhabited

structure St where
  slots   : Array Slot := #[]
  locals  : Array Local := #[]
  /-- The locals that a name can mean, the inner ones first in each. -/
  names   : Std.HashMap NameId (List LocalId) := {}
  flow    : Flow := {}
  reports : List Diag := []
  code    : Emit.Writer := {}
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
  | .thing n => (s.slot n).thing
  | .callee n => (s.slot n).callee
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

/-- Runs `m` on the code. The state gives the writer away for that time: as long as two have
an array, each push copies all of it. -/
@[inline] def St.emit {α : Type} (m : W α) (s : St) : α × St :=
  match s with
  | { slots, locals, names, flow, reports, code } =>
    let (a, code) := m code
    (a, { slots, locals, names, flow, reports, code })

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

/-- What no part does yet, by the name of the part in tests/front/parts.txt. The program that
runs the cases of the spec counts it apart; any other `internal` is a defect. -/
def unwritten {α : Type} (part : String) (at_ : Place) : Judge St α := .refuse (.internal s!"{part}: not written yet") at_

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

end Step

/-! ### Nodes -/

@[inline] def St.put (s : St) (n : UInt32) (x : Slot) : St := { s with slots := s.slots.put n.toNat x default }

theorem St.slot_put (s : St) (n m : UInt32) (x : Slot) : (s.put n x).slot m = if m = n then x else s.slot m := by
  unfold St.put St.slot
  rw [Array.getD_put]
  simp only [UInt32.toNat_inj]

/-- What is known of a slot, the other knows too. -/
structure Slot.Le (x y : Slot) : Prop where
  type   : ∀ a, x.type = .ok a → y.type = .ok a
  worth  : ∀ a, x.worth = .ok a → y.worth = .ok a
  trace  : ∀ a, x.trace = .ok a → y.trace = .ok a
  goal   : ∀ a, x.goal = .ok a → y.goal = .ok a
  thing  : ∀ a, x.thing = .ok a → y.thing = .ok a
  callee : ∀ a, x.callee = .ok a → y.callee = .ok a

theorem St.Le.slot {s t : St} (l : St.Le s t) (n : UInt32) : Slot.Le (s.slot n) (t.slot n) :=
  ⟨l.at_ (.type n), l.at_ (.worth n), l.at_ (.trace n), l.at_ (.goal n), l.at_ (.thing n), l.at_ (.callee n)⟩

/-- Another type leaves the rest of a slot as it is. -/
theorem Slot.Le.typed {x y : Slot} (k : Slot.Le x y) {a b : Known View} {p : Made a} {q : Made b} (h : ∀ t, a = .ok t → b = .ok t) :
    Slot.Le { x with type := a, made := p } { y with type := b, made := q } :=
  ⟨h, k.worth, k.trace, k.goal, k.thing, k.callee⟩

theorem St.Le.put {s t : St} (l : St.Le s t) (n : UInt32) {x y : Slot} (k : Slot.Le x y) :
    St.Le (s.put n x) (t.put n y) where
  at_ q a e := by
    cases q with
    | type m | worth m | trace m | goal m | thing m | callee m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split <;> rename_i c <;> simp only [c, ite_true, ite_false] at e
      · first | exact k.type a e | exact k.worth a e | exact k.trace a e | exact k.goal a e | exact k.thing a e | exact k.callee a e
      · first | exact (l.slot m).type a e | exact (l.slot m).worth a e | exact (l.slot m).trace a e
              | exact (l.slot m).goal a e | exact (l.slot m).thing a e | exact (l.slot m).callee a e
    | _ => exact l.at_ _ a e
  reports := l.reports

/-- The code is under no key. -/
theorem St.Le.withCode {s t : St} (l : St.Le s t) (c d : Emit.Writer) :
    St.Le { s with code := c } { t with code := d } :=
  ⟨fun q x e => by cases q <;> exact l.at_ _ x e, l.reports⟩

/-- The types of the nodes, or why one has none. -/
def St.types (s : St) : List UInt32 → Known (List View)
  | [] => .ok []
  | n :: ns => match (s.slot n).type, s.types ns with
    | .ok t, .ok ts => .ok (t :: ts)
    | .error r, _ => .error r
    | _, .error r => .error r

/-- Their values, each of the type that the state says of it. `none` if one is a gap. -/
def St.vals (s : St) : (ns : List UInt32) → (ts : List View) → s.types ns = .ok ts → Option (Vals (ts.map TyN.ty))
  | [], ts, h => by cases h; exact some .nil
  | n :: ns, ts, h => by
    unfold St.types at h
    have m := (s.slot n).made
    cases e : (s.slot n).type with
    | error r => simp [e] at h
    | ok t =>
      cases f : s.types ns with
      | error r => simp [e, f] at h
      | ok us =>
        simp only [e, f] at h
        rw [e] at m
        cases h
        exact m.bind fun v => (vals s ns us f).map (.cons v)

theorem St.Le.types {s t : St} (l : St.Le s t) : ∀ {ns ts}, s.types ns = .ok ts → t.types ns = .ok ts := by
  intro ns
  induction ns with
  | nil => exact id
  | cons n ns ih =>
    intro ts h
    unfold St.types at h ⊢
    cases e : (s.slot n).type with
    | error r => simp [e] at h
    | ok a =>
      cases f : s.types ns with
      | error r => simp [e, f] at h
      | ok as =>
        simp only [e, f] at h
        rw [(l.slot n).type a e, ih f]
        exact h

namespace Step

/-- What `node` leaves of a node. -/
@[inline] def result (s : St) (n : UInt32) (t : Known View) (m : Made t) : Slot :=
  { s.slot n with type := t, made := m }

section
variable (n : UInt32) (ns : List UInt32) {α : List View → View → Type}
  (k : (ts : List View) → Judge St ((t : View) × α ts t))
  (code : (ts : List View) → (t : View) → α ts t → Vals (ts.map TyN.ty) → W (Val t.ty))

/-- What becomes of the state once `k` has answered. -/
@[inline] def answer (s : St) (ts : List View) (x : Known ((t : View) × α ts t) × List Diag)
    (vs : Option (Vals (ts.map TyN.ty))) : St :=
  match x with
  | (.error r, ds) => (s.put n (result s n (.error r) ())).say ds
  | (.ok ⟨t, a⟩, ds) =>
    match vs with
    | none => (s.put n (result s n (.ok t) none)).say ds
    | some vs =>
      let (x, s) := s.emit (code ts t a vs)
      (s.put n (result s n (.ok t) (some x))).say ds

@[inline] def nodeRun (v : DeclView) (s : St) : St :=
  match h : s.types ns with
  | .error r => s.put n (result s n (.error r) ())
  | .ok ts => answer n code s ts ((k ts).run v s) (s.vals ns ts h)

theorem nodeRun_error {v : DeclView} {s : St} {r : Reason} (h : s.types ns = .error r) :
    nodeRun n ns k code v s = s.put n (result s n (.error r) ()) := by
  unfold nodeRun
  split
  · rename_i q e; rw [h] at e; cases e; rfl
  · rename_i ts e; rw [h] at e; cases e

theorem nodeRun_ok {v : DeclView} {s : St} {ts : List View} (h : s.types ns = .ok ts) :
    ∃ vs, nodeRun n ns k code v s = answer n code s ts ((k ts).run v s) vs := by
  unfold nodeRun
  split
  · rename_i q e; rw [h] at e; cases e
  · rename_i us e
    obtain rfl : ts = us := by rw [h] at e; cases e; rfl
    exact ⟨_, rfl⟩

/-- Of the state that `answer` makes, all but the code. -/
theorem answer_le {s t : St} (l : St.Le s t) {ts : List View} {x y : Known ((t : View) × α ts t) × List Diag}
    (vs us : Option (Vals (ts.map TyN.ty))) (h : ∀ a, x.1 = .ok a → y.1 = .ok a) (q : fewer x.2 y.2) :
    St.Le (answer n code s ts x vs) (answer n code t ts y us) := by
  have same {a b : Known View} (p : Made a) (q : Made b) (h : ∀ x, a = .ok x → b = .ok x) :
      St.Le (s.put n (result s n a p)) (t.put n (result t n b q)) :=
    l.put n ((l.slot n).typed h)
  obtain ⟨x, ds⟩ := x
  obtain ⟨y, es⟩ := y
  have fails {r : Reason} {b : Known View} : ∀ x, (Except.error r : Known View) = .ok x → b = .ok x := by simp
  cases x with
  | error r =>
    cases y with
    | error r' => exact (same _ _ fails).say q
    | ok b =>
      cases us with
      | none => exact (same _ _ fails).say q
      | some us => exact ((same _ _ fails).withCode s.code _).say q
  | ok a =>
    obtain rfl := by simpa using h a rfl
    cases vs <;> cases us
    · exact (same _ _ fun _ h => h).say q
    · exact ((same _ _ fun _ h => h).withCode s.code _).say q
    · exact ((same _ _ fun _ h => h).withCode _ t.code).say q
    · exact ((same _ _ fun _ h => h).withCode _ _).say q

/-- The node `n` with the operands `ns`. `k` decides on the types of the operands and gives
the type of the node with whatever the code needs; `code` gets the operands' values, of
**the same types**, and gives one of the type decided. So neither has to be compared with
the other, and what the code needs can say in its type which operands it is for. -/
@[inline] def node : Step where
  run := nodeRun n ns k code
  keeps {v w s t} m l := by
    cases h : s.types ns with
    | ok ts =>
      obtain ⟨vs, e⟩ := nodeRun_ok n ns k code (v := v) h
      obtain ⟨us, f⟩ := nodeRun_ok n ns k code (v := w) (l.types h)
      rw [e, f]
      exact answer_le n code l vs us (fun _ e => (k ts).known m l e) ((k ts).quiet m l)
    | error r =>
      rw [nodeRun_error n ns k code h]
      -- Whatever `t` comes to, `s` knows nothing of the node and says nothing.
      have less (b : Known View) (q : Made b) : St.Le (s.put n (result s n (.error r) ())) (t.put n (result t n b q)) :=
        l.put n ((l.slot n).typed (by simp))
      have quiet (ds : List Diag) : fewer [] ds := fun _ h => nomatch h
      cases h' : t.types ns with
      | error r' => rw [nodeRun_error n ns k code h']; exact less _ _
      | ok ts =>
        obtain ⟨us, f⟩ := nodeRun_ok n ns k code (v := w) h'
        rw [f]
        unfold answer
        split
        · exact (less _ _).say (quiet _)
        · split
          · exact (less _ _).say (quiet _)
          · exact ((less _ _).withCode s.code _).say (quiet _)

end

/-! For nodes with no operand and with two, the most frequent ones, without lists. -/

/-- The node `n` gets `x`, after code was written that no key leads to. -/
theorem done_le {s t : St} (l : St.Le s t) (n : UInt32) {x y : Known View} (p : Made x) (q : Made y) (c d : Emit.Writer)
    (h : ∀ a, x = .ok a → y = .ok a) :
    St.Le { s.put n (result s n x p) with code := c } { t.put n (result t n y q) with code := d } :=
  St.Le.withCode (l.put n (x := result s n x p) (y := result t n y q)
    ((l.slot n).typed h)) c d

theorem emit_state {β : Type} (m : W β) (s : St) : (s.emit m).2 = { s with code := (m s.code).2 } := rfl

/-- What becomes of the state once a judge has answered for `n`, and `code` has written a
value of the type that it gave, or none. -/
@[inline] def wrote (n : UInt32) (s : St) {α : View → Type} (x : Known ((t : View) × α t) × List Diag)
    (code : (t : View) → α t → W (Option (Val t.ty))) : St :=
  match x with
  | (.error r, ds) => (s.put n (result s n (.error r) ())).say ds
  | (.ok ⟨t, a⟩, ds) =>
    let (x, s) := s.emit (code t a)
    (s.put n (result s n (.ok t) x)).say ds

theorem wrote_le {s t : St} (l : St.Le s t) (n : UInt32) {α : View → Type} {x y : Known ((t : View) × α t) × List Diag}
    (c d : (t : View) → α t → W (Option (Val t.ty))) (h : ∀ a, x.1 = .ok a → y.1 = .ok a) (q : fewer x.2 y.2) :
    St.Le (wrote n s x c) (wrote n t y d) := by
  obtain ⟨x, ds⟩ := x
  obtain ⟨y, es⟩ := y
  cases x with
  | error r =>
    cases y with
    | error r' => exact (done_le l n _ _ s.code t.code (by simp)).say q
    | ok b => exact (done_le l n _ _ s.code _ (by simp)).say q
  | ok a =>
    obtain rfl := by simpa using h a rfl
    exact (done_le l n _ _ _ _ fun _ h => h).say q

/-- Where a state knows nothing of `n` and says nothing, the other may do anything with it. -/
theorem less_wrote {s t : St} (l : St.Le s t) (n : UInt32) (r : Reason) {u : St}
    (h : ∃ b, ∃ q : Made b, ∃ d ds, u = St.say { t.put n (result t n b q) with code := d } ds) :
    St.Le (s.put n (result s n (.error r) ())) u := by
  obtain ⟨b, q, d, ds, rfl⟩ := h
  exact (done_le l n (x := .error r) () q s.code d (by simp)).say (ds := []) (by intro _ h; cases h)

theorem wrote_form (n : UInt32) (t : St) {α : View → Type} (x : Known ((t : View) × α t) × List Diag)
    (c : (t : View) → α t → W (Option (Val t.ty))) :
    ∃ b, ∃ q : Made b, ∃ d ds, wrote n t x c = St.say { t.put n (result t n b q) with code := d } ds := by
  unfold wrote
  split
  · exact ⟨_, _, t.code, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

/-- A node that needs no other: a name, a literal. `code` sees what the locals are now. -/
@[inline] def leaf (n : UInt32) {α : View → Type} (k : Judge St ((t : View) × α t))
    (code : (t : View) → α t → Array (Option Any) → W (Option (Val t.ty))) : Step where
  run v s := let vals := s.flow.vals; wrote n s (k.run v s) fun t a => code t a vals
  keeps m l := wrote_le l n _ _ (fun _ e => k.known m l e) (k.quiet m l)

/-- `node` for two operands. -/
@[inline] def two (n x y : UInt32) {α : View → View → View → Type} (k : (a b : View) → Judge St ((t : View) × α a b t))
    (code : (a b t : View) → α a b t → Val a.ty → Val b.ty → W (Val t.ty)) : Step where
  run v s :=
    match s.slot x, s.slot y with
    | { type := .ok a, made := p, .. }, { type := .ok b, made := q, .. } =>
      wrote n s ((k a b).run v s) fun t z => match p, q with
        | some p, some q => some <$> code a b t z p q
        | _, _ => pure none
    | { type := .error r, .. }, _ | _, { type := .error r, .. } => s.put n (result s n (.error r) ())
  keeps {v w s t} m l := by
    have lx := (l.slot x).type
    have ly := (l.slot y).type
    generalize s.slot x = sx at lx ⊢
    generalize s.slot y = sy at ly ⊢
    generalize t.slot x = tx at lx ⊢
    generalize t.slot y = ty at ly ⊢
    obtain ⟨a | a, p, _, _, _⟩ := sx <;> obtain ⟨b | b, q, _, _, _⟩ := sy <;>
      obtain ⟨a' | a', p', _, _, _⟩ := tx <;> obtain ⟨b' | b', q', _, _, _⟩ := ty <;>
      simp only [Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true] at lx ly ⊢
    all_goals first
      | exact less_wrote l n _ ⟨_, _, t.code, [], rfl⟩
      | exact less_wrote l n _ (wrote_form ..)
      | (subst lx; subst ly; exact wrote_le l n _ _ (fun _ e => (k _ _).known m l e) ((k _ _).quiet m l))

/-! ### Calls

What a call goes to is found first. Then each argument knows what its place wants (`want`),
is looked at, and becomes that (`deliver`). The type of the call follows from what it goes
to alone, so one wrong argument makes no second error (`given`). -/

/-- A value with its type, for each of the nodes that has one. -/
def _root_.Check.St.anys (s : St) : List UInt32 → List (Option Any)
  | [] => []
  | n :: ns =>
    (match s.slot n with
      | { type := .ok t, made := m, .. } => Option.map (Sigma.mk t.ty) m
      | _ => none) :: anys s ns

/-- The values, if each has the type that is wanted of it. -/
def _root_.Check.Vals.of : List (Option Any) → (ts : List Ty) → Option (Vals ts)
  | [], [] => some .nil
  | some ⟨_, v⟩ :: xs, t :: ts => do return .cons (← v.checked t) (← Vals.of xs ts)
  | _, _ => none

/-- The node `n`, whose type its operands `ns` do not decide. They have to have become what
`wants` says: where one has not, there was an error with it, and the node has a type and a
gap in the code. -/
@[inline] def given (n : UInt32) (ns : List UInt32) {α : View → Type} (k : Judge St ((t : View) × α t))
    (wants : (t : View) → α t → List View)
    (code : (t : View) → (a : α t) → Vals ((wants t a).map TyN.ty) → W (Option (Val t.ty))) : Step where
  run v s :=
    let xs := s.anys ns
    wrote n s (k.run v s) fun t a => match Vals.of xs ((wants t a).map TyN.ty) with
      | some vs => code t a vs
      | none => pure none
  keeps m l := wrote_le l n _ _ (fun _ e => k.known m l e) (k.quiet m l)

/-- The place of the node `n` wants a value of this type, or has no wish. -/
@[inline] def want (n : UInt32) (k : Judge St (Option View)) : Step :=
  put k (fun x s => s.put n { s.slot n with goal := x }) fun h l =>
    l.put n ⟨(l.slot n).type, (l.slot n).worth, (l.slot n).trace, h, (l.slot n).thing, (l.slot n).callee⟩

/-- The name or link `n` stands for this, and has no value. -/
@[inline] def means (n : UInt32) (k : Judge St Thing) : Step :=
  put k (fun x s => s.put n { s.slot n with thing := x }) fun h l =>
    l.put n ⟨(l.slot n).type, (l.slot n).worth, (l.slot n).trace, (l.slot n).goal, h, (l.slot n).callee⟩

/-- The call `n` goes to this. -/
@[inline] def calls (n : UInt32) (k : Judge St Callee) : Step :=
  put k (fun x s => s.put n { s.slot n with callee := x }) fun h l =>
    l.put n ⟨(l.slot n).type, (l.slot n).worth, (l.slot n).trace, (l.slot n).goal, (l.slot n).thing, h⟩

/-- Without the type of `n`, a state knows less. -/
theorem forget_le {s t : St} (l : St.Le s t) (n : UInt32) (r : Reason) : St.Le (s.put n (result s n (.error r) ())) t where
  at_ q a e := by
    cases q with
    | type m | worth m | trace m | goal m | thing m | callee m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split at e
      · rename_i c
        subst c
        first
          | (simp [result] at e; done)
          | exact (l.slot _).worth a e | exact (l.slot _).trace a e | exact (l.slot _).goal a e | exact (l.slot _).thing a e
          | exact (l.slot _).callee a e
      · first | exact (l.slot m).type a e | exact (l.slot m).worth a e | exact (l.slot m).trace a e
              | exact (l.slot m).goal a e | exact (l.slot m).thing a e | exact (l.slot m).callee a e
    | _ => exact l.at_ _ a e
  reports := l.reports

/-- The node becomes a value of the type that its place wants, if it wants one. `k` finds the
way from the one to the other, and `code` goes it. -/
@[inline] def deliver (n : UInt32) {α : View → View → Type} (k : (s t : View) → Judge St (α s t))
    (code : (s t : View) → α s t → Val s.ty → W (Val t.ty)) : Step where
  run v s :=
    match s.slot n with
    | { goal := .ok none, .. } => s
    | { goal := .ok (some t), type := .ok a, made := p, .. } =>
      wrote n s (α := fun r => { _x : α a t // r = t }) ((do return ⟨t, ← k a t, rfl⟩ : Judge St _).run v s) fun _ ⟨x, h⟩ => match p with
        | some p => do return some (h ▸ (← code a t x p))
        | none => pure none
    | { goal := .error r, .. } | { type := .error r, .. } => s.put n (result s n (.error r) ())
  keeps {v w s t} m l := by
    have lg := (l.slot n).goal
    have lt := (l.slot n).type
    have same := forget_le l n
    generalize e : s.slot n = x at lg lt ⊢
    generalize f : t.slot n = y at lg lt ⊢
    obtain ⟨a | a, p, _, _, g | g | g, _⟩ := x <;> obtain ⟨b | b, q, _, _, h | h | h, _⟩ := y <;>
      simp only [Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, Option.some.injEq] at lg lt ⊢
    all_goals first
      | exact l
      | exact same _
      | exact less_wrote l n _ ⟨_, _, t.code, [], rfl⟩
      | exact less_wrote l n _ (wrote_form ..)
      | (subst lt; subst lg; exact wrote_le l n _ _ (fun _ e => Judge.known _ m l e) (Judge.quiet _ m l))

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
