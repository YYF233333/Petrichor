import Front.Out
import Front.Proof.Quiet
import Front.Check.Entry
import Front.Check.Shape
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
- `Step.under`: on another flow than what comes after;
- `Step.on`: by something that is always known, such as how the blocks nest.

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
  /-- Computing it is certain to fail with this program error, by the operation that stands
  there. -/
  | fails (at_ : CoreK.Spot) (kind : String)
  | is (v : ConstVal)
  /-- It could be known now, but `Front.Check.FoldRow` does not compute this row. To whom `later`
  is enough, this is too. -/
  | uncomputed (at_ : UInt32) (row : Lean.Name)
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
  /-- Nothing but its own value: `xs[0]`. -/
  | value
  deriving DecidableEq, Inhabited

inductive Wrap where
  | some | ok | err
  deriving DecidableEq, Repr, Inhabited

/-- What a call goes to. -/
inductive Target where
  | static (d : DeclId)
  /-- The code of this very method on a value or object of the type `C`: of a struct's, or of
  one after `super`. -/
  | direct (d : DeclId) (C : Ty)
  /-- A method that the class or interface `c` declares, whose objects have the type `C`, as
  the class of the receiver has it (§3.3). -/
  | method (d c : DeclId) (C : Ty)
  | create (c : Created)
  /-- A struct, or the case of an enum with this name, is made of these fields. -/
  | build (fields : List DeclId) (tag : Option NameId)
  /-- An operation of the language or of the engine's value types: one of these. The first
  has the parameters that the call shows its arguments. -/
  | oneOf (es : List Builtin.Entry)
  /-- `Some(x)`, `Ok(x)`, `Err(x)`: it waits for its type as a literal does (§3.2.1). -/
  | wrap (w : Wrap)
  /-- `f.bind(...)`, where `f` stands before the dot (§3.3 point 4). -/
  | bind
  deriving Inhabited

/-- What an argument is for beside what its place takes, where a call names a member in a string
(§7.1.2). -/
inductive Meant where
  /-- The call hands it on to a place of this type. -/
  | goes (t : View)
  /-- It is the object of which the text at the node `at_` names a member. -/
  | object (name : Front.NameArg) (at_ : UInt32) (text : String)
  deriving DecidableEq, Inhabited

/-- What a call at some place goes to, and what it takes and gives there. Its arguments
want these types, so it is found before they are looked at. -/
structure Callee where
  target : Target
  params : List View
  /-- So many of them have to be given. -/
  least  : Nat
  rest   : Option View := none
  result : View
  /-- Where the arguments are given by name (§2.1.2, §2.1.4): the name for each of `params`,
  and whether it can be left out. -/
  fields : List (NameId × Bool) := []
  /-- This construction accepts member assignments by name (§5.1.2). -/
  setsMembers : Bool := false
  /-- The members of the new object that the arguments with names set, and what goes there. -/
  sets   : List (NameId × View) := []
  /-- The arguments decide which signature it is, or which types it has. So they keep the form
  that they have until all are known. -/
  waits  : Bool := false
  /-- Each argument has the type that it has by itself, also a literal: `len([1, 2])`. -/
  alone  : Bool := false
  /-- By the places of the arguments. -/
  meant  : List (Nat × Meant) := []
  /-- Where it says that a type cannot do what is asked of it. -/
  spot   : CoreK.Spot := .node 0
  deriving Inhabited

/-- What the `i`-th argument is for, or the one with this name. -/
def Callee.param (c : Callee) (i : Nat) (name : Option NameId := none) : Option View :=
  match name with
  | none => c.params[i]?.or c.rest
  | some x => ((c.fields.findIdx? (·.1 == x)).bind (c.params[·]?)).or (c.sets.lookup x)

/-- What is known of a value beside its type. -/
structure Trace where
  /-- A signal of the engine or one marked `@reflect` (§6.1.1). -/
  origin : Origin := {}
  /-- Of a `Callable`: the signature that it was made with (§3.7.1). -/
  sig    : Option View := none
  /-- An `async` method of an object that is known, which a signal can start
  (§3.4.1). -/
  bound  : Bool := false
  /-- It is a constant or stands in the value of one, which nothing can change (§3.5.5 point 1,
  §3.6.3 point 1). An object that a constant names is not: only containers are. -/
  const  : Bool := false
  /-- It is the node at this path from `self` (§6.6.2 point 2). -/
  node   : Option String := none
  deriving DecidableEq, Inhabited

/-- What tests have shown of a path: the type it is read as, how many layers of `Option` of
the declared type that leaves out, and the declared type (§3.7.1). -/
structure Shown where
  view   : View
  layers : Nat
  base   : View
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
  /-- The block in which each name stands once (§2.3.2), by its node. -/
  block : UInt32 := 0
  deriving DecidableEq, Repr, Inhabited

/-- What there is to know of the flow at one point of the code. -/
inductive FlowKey where
  /-- The flow can get here (§3.7.1). -/
  | live
  /-- The local has no value yet. -/
  | empty (x : LocalId)
  | shown (p : Path)
  /-- What tests have shown of every path that nothing is said of. -/
  | rest
  /-- What is known of the value in a local. -/
  | held (x : LocalId)
  deriving DecidableEq, Repr

abbrev FlowKey.Val : FlowKey → Type
  | .live | .empty _ => Bool
  | .shown _ | .rest => Option Shown
  | .held _ => Trace

inductive WayKind where
  /-- A condition or a pattern holds, or does not. -/
  | yes | no
  /-- What comes after the statement: the end of an arm, `break`. -/
  | after
  /-- The next round of a loop: the end of its body, `continue`. -/
  | again
  /-- Out of the function: `return`, `?`. -/
  | out
  deriving DecidableEq, Repr, Inhabited

/-- A point where ways of the program meet, by the form that it belongs to. **How many ways lead
there follows from the syntax alone**, also of code that nothing reaches: what depends on
anything else, a type or a constant, is whether one is `live`. So two states of the same code
have the same ways, and what is known of each can be compared one by one. -/
structure Way where
  node : UInt32
  kind : WayKind
  deriving DecidableEq, Repr, Inhabited

/-- What is known of the value of a node. -/
inductive Got where
  /-- Nothing, for this reason. -/
  | no (r : Reason)
  /-- It has this type, `void` for no value. -/
  | val (t : View)
  /-- It becomes a value when its type is decided (`Front.Check.Shape`). -/
  | waits (s : Shape)
  deriving Inhabited

def Got.type : Got → Known View
  | .no r => .error r
  | .val t => .ok t
  -- Whoever wants the type has it decided first (`Step.resolve`).
  | .waits _ => .error (.syntax 0xFFFFFFFF)

def Got.known : Got → Known Got
  | .no r => .error r
  | g => .ok g

/-- What is known of a value, whoever knows more knows too. -/
def Got.Le : Got → Got → Prop
  | .no _, _ => True
  | .val a, .val b => a = b
  | .waits a, .waits b => a = b
  | _, _ => False

theorem Got.Le.none {r : Reason} {b : Got} : Got.Le (.no r) b := trivial

theorem Got.Le.refl : (a : Got) → Got.Le a a
  | .no _ => trivial
  | .val _ | .waits _ => rfl

theorem Got.Le.type {a b : Got} (h : Got.Le a b) (t : View) (e : a.type = .ok t) : b.type = .ok t := by
  cases a <;> cases b <;> simp_all [Got.Le, Got.type]

theorem Got.Le.got {a b : Got} (h : Got.Le a b) (g : Got) (e : a.known = .ok g) : b.known = .ok g := by
  cases a <;> cases b <;> simp_all [Got.Le, Got.known]

theorem Got.Le.of {a b : Got} (h : ∀ g, a.known = .ok g → b.known = .ok g) : Got.Le a b := by
  cases a <;> cases b <;> simp_all [Got.Le, Got.known]

/-- What the state is asked for. -/
inductive Key where
  /-- Of a node: the type of its value, `void` for none. -/
  | type (n : UInt32)
  /-- The same, or how it waits for a type. It never answers `Got.no`. -/
  | got (n : UInt32)
  | worth (n : UInt32)
  | trace (n : UInt32)
  /-- Where the value of the node stands, if that is a `Path`. That never hangs on the value, so it is
  known also where the value has an error. -/
  | path (n : UInt32)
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
  /-- Of the flow here, and of the `i`-th way that leads to a point, the last one first. -/
  | now (k : FlowKey)
  | way (w : Way) (i : Nat) (k : FlowKey)
  /-- What the source alone decides, so it is always known. -/
  | ways (w : Way)
  | locals
  | named (n : NameId)
  deriving DecidableEq, Repr

namespace Key
abbrev live : Key := .now .live
abbrev empty (x : LocalId) : Key := .now (.empty x)
abbrev shown (p : Path) : Key := .now (.shown p)
abbrev held (x : LocalId) : Key := .now (.held x)
end Key

abbrev Key.Val : Key → Type
  | .type _ | .declared _ => View
  | .got _ => Got
  | .worth _ => Worth
  | .trace _ => Trace
  | .path _ => Option Path
  | .goal _ => Option View
  | .thing _ => Thing
  | .callee _ => Callee
  | .constant _ => Worth
  | .alias _ => Option Front.Named
  | .now k | .way _ _ k => k.Val
  | .ways _ => Nat
  | .locals => Array LocalDecl
  | .named _ => List LocalId

/-! ## The state -/

structure Slot where
  got    : Got
  worth  : Known Worth
  trace  : Known Trace
  path   : Known (Option Path)
  goal   : Known (Option View)
  thing  : Known Thing
  callee : Known Callee

/-- Until a node has been checked it has no value. The file number stands for no file. -/
def unset {α : Type} : Known α := .error (.syntax 0xFFFFFFFF)

/-- A place wants nothing until it says so, and a value has no trace. -/
instance : Inhabited Slot := ⟨⟨.no (.syntax 0xFFFFFFFF), unset, .ok {}, .ok none, .ok none, unset, unset⟩⟩

structure Local where
  decl     : LocalDecl
  type     : Known View
  constant : Known Worth
  alias    : Known (Option Front.Named)
  deriving Inhabited

/-- A local as the flow has it. -/
structure Now where
  empty : Known Bool
  held  : Known Trace
  deriving Inhabited

/-- A path of which tests have shown something. -/
structure Seen where
  path : Path
  what : Known (Option Shown)
  deriving Inhabited

structure Flow where
  live  : Known Bool := .ok true
  now   : Array Now := #[]
  /-- Each path once. -/
  shown : List Seen := []
  /-- What tests have shown of all others: nothing, or nobody knows, because a test has an error
  and might have shown something of any of them. -/
  rest  : Known (Option Shown) := .ok none
  deriving Inhabited

namespace Flow

@[inline] def local_ (f : Flow) (x : LocalId) : Now := f.now.getD x ⟨unset, unset⟩
@[inline] def seen (f : Flow) (p : Path) : Option Seen := f.shown.find? (·.path == p)

/-- All that a judge can learn from a flow. -/
def at_ (f : Flow) : (k : FlowKey) → Known k.Val
  | .live => f.live
  | .empty x => (f.local_ x).empty
  | .held x => (f.local_ x).held
  | .shown p => match f.seen p with | some x => x.what | none => f.rest
  | .rest => f.rest

/-- What is known in `f`, is known in `g` too. -/
def Le (f g : Flow) : Prop := ∀ k x, f.at_ k = .ok x → g.at_ k = .ok x

theorem Le.refl (f : Flow) : Le f f := fun _ _ h => h

end Flow

structure St where
  slots   : Array Slot := #[]
  locals  : Array Local := #[]
  /-- The locals that a name can mean, the inner ones first in each. -/
  names   : Std.HashMap NameId (List LocalId) := {}
  flow    : Flow := {}
  /-- The ways that have not met yet, the last one first. -/
  exits   : List (Way × Flow) := []
  reports : List Diag := []
  deriving Inhabited

namespace St

@[inline] def slot (s : St) (n : UInt32) : Slot := s.slots.getD n.toNat default
@[inline] def «local» (s : St) (x : LocalId) : Local := s.locals.getD x ⟨default, unset, unset, unset⟩

/-- The ways that lead to `w`. -/
def to (s : St) (w : Way) : List Flow := (s.exits.filter (·.1 == w)).map (·.2)

/-- All that a judge can learn from a state. -/
def at_ (s : St) : (k : Key) → Known k.Val
  | .type n => (s.slot n).got.type
  | .got n => (s.slot n).got.known
  | .worth n => (s.slot n).worth
  | .trace n => (s.slot n).trace
  | .path n => (s.slot n).path
  | .goal n => (s.slot n).goal
  | .thing n => (s.slot n).thing
  | .callee n => (s.slot n).callee
  | .declared x => (s.local x).type
  | .constant x => (s.local x).constant
  | .alias x => (s.local x).alias
  | .now k => s.flow.at_ k
  | .way w i k => match (s.to w)[i]? with | some e => e.at_ k | none => unset
  | .ways w => .ok (s.to w).length
  | .locals => .ok (s.locals.map (·.decl))
  | .named n => .ok (s.names.getD n [])

end St

structure St.Le (s t : St) : Prop where
  at_ : ∀ k x, s.at_ k = .ok x → t.at_ k = .ok x
  reports : fewer s.reports t.reports

theorem fewer.trans {a b c : List Diag} (h : fewer a b) (k : fewer b c) : fewer a c := by
  intro d m
  obtain ⟨e, he, q⟩ := h d m
  obtain ⟨f, hf, r⟩ := k e he
  exact ⟨f, hf, r.trans q⟩

theorem St.Le.trans' {a b c : St} (h : St.Le a b) (k : St.Le b c) : St.Le a c :=
  ⟨fun q x e => k.at_ q x (h.at_ q x e), fewer.trans h.reports k.reports⟩

instance : Info St where
  le := St.Le
  refl _ := ⟨fun _ _ h => h, .refl _⟩
  trans h k := h.trans' k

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

/-- What the judge reports, and nothing else. -/
def report (j : Judge St Unit) : Step where
  run v s := s.say (j.run v s).2
  keeps h l := l.say (j.quiet h l)

/-- What the judge finds, or why it finds nothing, goes into the state. -/
@[inline] def put {α : Type} (j : Judge St α) (f : Known α → St → St)
    (keeps : ∀ {x y s t}, (∀ a, x = .ok a → y = .ok a) → St.Le s t → St.Le (f x s) (f y t)) : Step where
  run v s := let (x, ds) := j.run v s; (f x s).say ds
  keeps h l := (keeps (fun _ e => j.known h l e) l).say (j.quiet h l)

/-- By something that is known in any case: both states have the same. -/
@[inline] def on {α : Type} (f : St → α) (same : ∀ {s t}, St.Le s t → f s = f t) (k : α → Step) : Step where
  run v s := (k (f s)).run v s
  keeps h l := by rw [same l]; exact (k _).keeps h l

/-- By a fact. -/
@[inline] def byFact (f : Front.Fact) (k : f.Ans → Step) : Step where
  run v s := (k (v.fact f)).run v s
  keeps h l := by rw [h.facts]; exact (k _).keeps h l

/-! ### Flow -/

/-- `s` with the flow of `t`. -/
@[inline] def _root_.Check.St.withFlow (s : St) (f : Flow) : St := { s with flow := f }

theorem _root_.Check.St.Le.now {s t : St} (l : St.Le s t) : Flow.Le s.flow t.flow := fun k => l.at_ (.now k)

/-- What a state says of its flow follows from the flow, and the rest does not. -/
theorem _root_.Check.St.Le.onFlow {s t : St} (l : St.Le s t) {f g : Flow} (h : Flow.Le f g) :
    St.Le (s.withFlow f) (t.withFlow g) where
  at_ q x e := by
    cases q with
    | now k => exact h k x e
    | _ => exact l.at_ _ x e
  reports := l.reports

theorem _root_.Check.St.Le.flow {s t s' t' : St} (l : St.Le s t) (k : St.Le s' t') :
    St.Le (s.withFlow s'.flow) (t.withFlow t'.flow) := l.onFlow k.now

/-- `m` on the flow that `enter` makes, and then the flow from before. -/
@[inline] def under (enter m : Step) : Step where
  run v s := let f := s.flow; (m.run v (enter.run v s)).withFlow f
  keeps h l := (m.keeps h (enter.keeps h l)).flow l

end Step

/-! ### Ways -/

/-- As many ways, and what is known of each. -/
def Flow.LeAll : List Flow → List Flow → Prop
  | [], [] => True
  | a :: as, b :: bs => Flow.Le a b ∧ LeAll as bs
  | _, _ => False

/-- What the `i`-th of them knows. -/
def Flow.get (es : List Flow) (i : Nat) (k : FlowKey) : Known k.Val :=
  match es[i]? with | some e => e.at_ k | none => unset

theorem Flow.LeAll.length : ∀ {as bs : List Flow}, LeAll as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (length h.2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Flow.LeAll.get : ∀ {as bs : List Flow}, LeAll as bs → ∀ i k x, Flow.get as i k = .ok x → Flow.get bs i k = .ok x
  | [], [], _, i, k, x, e => by simp [Flow.get, unset] at e
  | a :: as, b :: bs, h, 0, k, x, e => h.1 k x e
  | a :: as, b :: bs, h, i + 1, k, x, e => by
    have := get h.2 i k x
    simp only [Flow.get, List.getElem?_cons_succ] at this e ⊢
    exact this e
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

theorem Flow.LeAll.of : ∀ {as bs : List Flow}, as.length = bs.length →
    (∀ i k x, Flow.get as i k = .ok x → Flow.get bs i k = .ok x) → LeAll as bs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, n, h =>
    ⟨fun k x e => h 0 k x e, of (Nat.succ.inj n) fun i k x e => by
      have := h (i + 1) k x
      simp only [Flow.get, List.getElem?_cons_succ] at this e ⊢
      exact this e⟩
  | [], _ :: _, n, _ | _ :: _, [], n, _ => by simp at n

theorem Flow.LeAll.append : ∀ {as bs cs ds : List Flow}, LeAll as bs → LeAll cs ds → LeAll (as ++ cs) (bs ++ ds)
  | [], [], _, _, _, k => k
  | _ :: _, _ :: _, _, _, h, k => ⟨h.1, append h.2 k⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

theorem St.Le.ways {s t : St} (l : St.Le s t) (w : Way) : Flow.LeAll (s.to w) (t.to w) :=
  .of (by simpa [St.at_] using (l.at_ (.ways w) _ rfl).symm) fun i k x e => l.at_ (.way w i k) x e

/-- A state with other ways, of which as much is known. -/
theorem St.Le.withExits {s t : St} (l : St.Le s t) {es fs : List (Way × Flow)}
    (h : ∀ w, Flow.LeAll (St.to { s with exits := es } w) (St.to { t with exits := fs } w)) :
    St.Le { s with exits := es } { t with exits := fs } where
  at_ q x e := by
    cases q with
    | way w i k => exact (h w).get i k x e
    | ways w =>
      simp only [St.at_, Except.ok.injEq] at e ⊢
      rw [← (h w).length]; exact e
    | _ => exact l.at_ _ x e
  reports := l.reports

theorem St.to_push (s : St) (w u : Way) (e : Flow) :
    St.to { s with exits := (w, e) :: s.exits } u = if w = u then e :: s.to u else s.to u := by
  unfold St.to
  by_cases h : w = u <;> simp [h]

/-- The ways to `w` are taken out of the state. -/
@[inline] def St.without (s : St) (w : Way) : St := { s with exits := s.exits.filter (·.1 != w) }

theorem St.Le.without {s t : St} (l : St.Le s t) (w : Way) : St.Le (s.without w) (t.without w) :=
  l.withExits fun u => by
    have h := l.ways u
    unfold St.to at h ⊢
    simp only [List.filter_filter]
    by_cases c : u = w
    · subst c
      have none_ (es : List (Way × Flow)) : es.filter (fun a => a.1 == u && a.1 != u) = [] :=
        List.filter_eq_nil_iff.mpr fun a _ => by cases h : a.1 == u <;> simp_all
      simp only [none_, List.map_nil]
      trivial
    · have all_ (es : List (Way × Flow)) : es.filter (fun a => a.1 == u && a.1 != w) = es.filter (·.1 == u) :=
        List.filter_congr fun a _ => by
          by_cases d : a.1 = u
          · simp [d, c]
          · simp [d]
      simp only [all_]
      exact h

namespace Step

/-- `live` where `also` holds too. -/
def both : Known Bool → Known Bool → Known Bool
  | .ok false, _ | _, .ok false => .ok false
  | .ok true, b => b
  | a, .ok true => a
  | .error r, _ => .error r

theorem both_mono {a b c d : Known Bool} (h : ∀ x, a = .ok x → c = .ok x) (k : ∀ x, b = .ok x → d = .ok x) (x : Bool)
    (e : both a b = .ok x) : both c d = .ok x := by
  rcases a with r | _ | _ <;> rcases b with r' | _ | _ <;> simp_all [both]
  all_goals rcases c with r'' | _ | _ <;> simp_all

/-- The flow goes on as it is, but only if `live` holds too. -/
@[inline] def _root_.Check.Flow.only (f : Flow) (live : Known Bool) : Flow := { f with live := both f.live live }

theorem _root_.Check.Flow.Le.only {f g : Flow} (h : Flow.Le f g) {a b : Known Bool} (k : ∀ x, a = .ok x → b = .ok x) :
    Flow.Le (f.only a) (g.only b) := by
  intro q x e
  cases q with
  | live => exact both_mono (h .live) k x e
  | _ => exact h _ x e

/-- A way to `w` from here, if `live` holds too, with what `more` adds to the flow. -/
@[inline] def _root_.Check.St.way (s : St) (w : Way) (live : Known Bool) (more : Flow → Flow) : St :=
  { s with exits := (w, more (s.flow.only live)) :: s.exits }

theorem _root_.Check.St.Le.way {s t : St} (l : St.Le s t) (w : Way) {a b : Known Bool} (k : ∀ x, a = .ok x → b = .ok x)
    {f g : Flow → Flow} (h : ∀ {x y}, Flow.Le x y → Flow.Le (f x) (g y)) :
    St.Le (s.way w a f) (t.way w b g) :=
  l.withExits fun u => by
    rw [St.to_push, St.to_push]
    split
    · exact ⟨h (l.now.only k), l.ways u⟩
    · exact l.ways u

/-- The flow leaves to `w`. Nothing reaches what stands behind this, and it is checked with what
was known here (§3.7.1 point 5). -/
def leave (w : Way) : Step where
  run _ s :=
    let s := s.way w (.ok true) id
    s.withFlow (s.flow.only (.ok false))
  keeps _ l :=
    have k := l.way w (fun _ h => h) (f := id) (g := id) id
    k.onFlow (k.now.only fun _ h => h)

/-- After the block, merge the paths that reach `w`. -/
@[inline] def region (w : Way) (f : DeclView → St → List Flow → Flow)
    (keeps : ∀ {v v' s t as bs}, v.Mends v' → St.Le s t → Flow.LeAll as bs → Flow.Le (f v s as) (f v' t bs))
    (m : Step) : Step where
  run v s :=
    let s := m.run v s
    let after := s.without w
    after.withFlow (f v after (s.to w))
  keeps h l :=
    have k := m.keeps h l
    (k.without w).onFlow (keeps h (k.without w) (k.ways w))

end Step

/-! ### Nodes -/

/-- `a` with `x` at `n`. -/
def _root_.Array.put {α : Type} (a : Array α) (n : Nat) (x d : α) : Array α :=
  if n < a.size then a.setIfInBounds n x else (a ++ Array.replicate (n - a.size) d).push x

theorem _root_.Array.getD_put {α : Type} (a : Array α) (n m : Nat) (x d : α) :
    (a.put n x d).getD m d = if m = n then x else a.getD m d := by
  unfold Array.put
  split
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases e : n = m <;> simp_all [eq_comm]
  · rename_i h
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_append, Array.size_replicate]
    have e : a.size + (n - a.size) = n := by omega
    rw [e]
    by_cases c : m = n
    · simp [c]
    · simp only [c, ite_false, Array.getElem?_append, Array.getElem?_replicate]
      split
      · rfl
      · have : a[m]? = none := by simp; omega
        rw [this]
        split <;> rfl

@[inline] def St.put (s : St) (n : UInt32) (x : Slot) : St := { s with slots := s.slots.put n.toNat x default }

theorem St.slot_put (s : St) (n m : UInt32) (x : Slot) : (s.put n x).slot m = if m = n then x else s.slot m := by
  unfold St.put St.slot
  rw [Array.getD_put]
  simp only [UInt32.toNat_inj]

/-- What is known of a slot, the other knows too. -/
structure Slot.Le (x y : Slot) : Prop where
  got    : Got.Le x.got y.got
  worth  : ∀ a, x.worth = .ok a → y.worth = .ok a
  trace  : ∀ a, x.trace = .ok a → y.trace = .ok a
  path   : ∀ a, x.path = .ok a → y.path = .ok a
  goal   : ∀ a, x.goal = .ok a → y.goal = .ok a
  thing  : ∀ a, x.thing = .ok a → y.thing = .ok a
  callee : ∀ a, x.callee = .ok a → y.callee = .ok a

theorem St.Le.slot {s t : St} (l : St.Le s t) (n : UInt32) : Slot.Le (s.slot n) (t.slot n) :=
  ⟨.of (l.at_ (.got n)), l.at_ (.worth n), l.at_ (.trace n), l.at_ (.path n), l.at_ (.goal n), l.at_ (.thing n), l.at_ (.callee n)⟩

/-- Another type leaves the rest of a slot as it is. -/
theorem Slot.Le.typed {x y : Slot} (k : Slot.Le x y) {a b : Got} (h : Got.Le a b) :
    Slot.Le { x with got := a } { y with got := b } :=
  ⟨h, k.worth, k.trace, k.path, k.goal, k.thing, k.callee⟩

/-- Whether it matters where a value of the type comes from (§6.1.1): that of a signal. -/
def asksOrigin : View → Bool
  | .option t => asksOrigin t
  | .signal .. | .builtin .bareSignal => true
  | _ => false

/-- Where a value of the type `t` comes from, of which `trace` is known. Of most nobody asks it, so an
error in what else is known of them is none here. -/
def originOf (t : View) (trace : Known Trace) : Known Origin := if asksOrigin t then trace.map (·.origin) else .ok {}

def Slot.origin (x : Slot) : Known Origin :=
  match x.got with
  | .val t => originOf t x.trace
  | _ => unset

theorem originOf_mono {t : View} {a b : Known Trace} (h : ∀ x, a = .ok x → b = .ok x) (o : Origin) (e : originOf t a = .ok o) :
    originOf t b = .ok o := by
  unfold originOf at e ⊢
  split at e
  · rename_i c
    rw [ite_eq_left c]
    cases a with
    | error r => simp [Except.map] at e
    | ok x => rw [h x rfl]; exact e
  · rename_i c
    rw [ite_eq_right c]; exact e

theorem Slot.Le.origin {x y : Slot} (k : Slot.Le x y) (o : Origin) (e : x.origin = .ok o) : y.origin = .ok o := by
  have lt := k.got
  unfold Slot.origin at e ⊢
  cases f : x.got with
  | no r | waits a => simp [f, unset] at e
  | val a =>
    rw [f] at lt e
    cases g : y.got with
    | no r | waits b => rw [g] at lt; exact lt.elim
    | val b =>
      rw [g] at lt
      obtain rfl : a = b := lt
      exact originOf_mono k.trace o e

theorem St.Le.put {s t : St} (l : St.Le s t) (n : UInt32) {x y : Slot} (k : Slot.Le x y) :
    St.Le (s.put n x) (t.put n y) where
  at_ q a e := by
    cases q with
    | type m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split <;> rename_i c <;> simp only [c, ite_true, ite_false] at e
      · exact k.got.type a e
      · exact (l.slot m).got.type a e
    | got m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split <;> rename_i c <;> simp only [c, ite_true, ite_false] at e
      · exact k.got.got a e
      · exact (l.slot m).got.got a e
    | worth m | trace m | path m | goal m | thing m | callee m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split <;> rename_i c <;> simp only [c, ite_true, ite_false] at e
      · first | exact k.worth a e | exact k.trace a e | exact k.path a e | exact k.goal a e | exact k.thing a e | exact k.callee a e
      · first | exact (l.slot m).worth a e | exact (l.slot m).trace a e | exact (l.slot m).path a e
              | exact (l.slot m).goal a e | exact (l.slot m).thing a e | exact (l.slot m).callee a e
    | _ => exact l.at_ _ a e
  reports := l.reports

namespace Step

/-- Record the type of a node or the shape that still needs a target type. -/
def record (n : UInt32) (j : Judge St Got) : Step :=
  put j (fun x s => s.put n { s.slot n with got := match x with
    | .ok g => g
    | .error r => .no r }) fun {x y s t} h l => by
      refine l.put n ((l.slot n).typed ?_)
      cases x with
      | error => exact .none
      | ok g => rw [h g rfl]; exact .refl g

def typed (n : UInt32) (j : Judge St View) : Step := record n (.val <$> j)

/-- The place of the node `n` wants a value of this type, or has no wish. -/
@[inline] def want (n : UInt32) (k : Judge St (Option View)) : Step :=
  put k (fun x s => s.put n { s.slot n with goal := x }) fun h l =>
    l.put n ⟨(l.slot n).got, (l.slot n).worth, (l.slot n).trace, (l.slot n).path, h, (l.slot n).thing, (l.slot n).callee⟩

/-- What `n` is worth as a constant (§3.6.3). -/
@[inline] def worth (n : UInt32) (k : Judge St Worth) : Step :=
  put k (fun x s => s.put n { s.slot n with worth := x }) fun h l =>
    l.put n ⟨(l.slot n).got, h, (l.slot n).trace, (l.slot n).path, (l.slot n).goal, (l.slot n).thing, (l.slot n).callee⟩

/-- What is known of the value of `n` beside its type. -/
@[inline] def trace (n : UInt32) (k : Judge St Trace) : Step :=
  put k (fun x s => s.put n { s.slot n with trace := x }) fun h l =>
    l.put n ⟨(l.slot n).got, (l.slot n).worth, h, (l.slot n).path, (l.slot n).goal, (l.slot n).thing, (l.slot n).callee⟩

/-- Where the value of `n` stands. -/
@[inline] def path (n : UInt32) (k : Judge St (Option Path)) : Step :=
  put k (fun x s => s.put n { s.slot n with path := x }) fun h l =>
    l.put n ⟨(l.slot n).got, (l.slot n).worth, (l.slot n).trace, h, (l.slot n).goal, (l.slot n).thing, (l.slot n).callee⟩

/-- The name or link `n` stands for this. Its value, if it has one, is under `Key.got`. -/
@[inline] def means (n : UInt32) (k : Judge St Thing) : Step :=
  put k (fun x s => s.put n { s.slot n with thing := x }) fun h l =>
    l.put n ⟨(l.slot n).got, (l.slot n).worth, (l.slot n).trace, (l.slot n).path, (l.slot n).goal, h, (l.slot n).callee⟩

/-- The call `n` goes to this. -/
@[inline] def calls (n : UInt32) (k : Judge St Callee) : Step :=
  put k (fun x s => s.put n { s.slot n with callee := x }) fun h l =>
    l.put n ⟨(l.slot n).got, (l.slot n).worth, (l.slot n).trace, (l.slot n).path, (l.slot n).goal, (l.slot n).thing, h⟩

/-- A value with the type `a` is what its place wants. One of `void` is none. -/
def fits (a : View) : Option View → Bool
  | none => a ≠ .void
  | some t => a = t ∧ a ≠ .void

/-- What the node contributes to a larger literal or to overload resolution. -/
def shape (n : UInt32) : Judge St Shape := do
  match ← look (.got n) with
  | .no r => .stop r
  | .waits s => return s
  | .val t =>
    let o ← Judge.look (fun s : St => (s.slot n).origin) fun l e => (l.slot n).origin _ e
    return .val n t o

/-- Check against a requested type. Without one the expression needs a type of its own. -/
def resolve (n : UInt32) (k : Shape → Option View → Judge St View) : Judge St View := do
  let g ← look (.got n)
  let goal ← look (.goal n)
  if let .val a := g then
    if fits a goal then return a
  k (← shape n) goal

def mark (n : UInt32) : Step := record n (.waits <$> shape n)

def nothing (n : UInt32) : Step := record n (pure (.waits (.none n)))

/-- All that is known of the node `e` is known of `n` too: `(e)`. What its place wants stays. -/
def same (n e : UInt32) : Step where
  run _ s := s.put n { s.slot e with goal := (s.slot n).goal }
  keeps _ l := l.put n { l.slot e with goal := (l.slot n).goal }

def array (n : UInt32) (es : List UInt32) : Step :=
  record n do return .waits (.array n (← es.mapM shape))

def dict (n : UInt32) (ks vs : List UInt32) : Step :=
  record n do return .waits (.dict n (← ks.mapM shape) (← vs.mapM shape))

/-- Select an operation once all its operands have a type or a literal shape. -/
def parts (n : UInt32) (ns : List UInt32) {α : List Shape → View → Type}
    (k : (ss : List Shape) → Judge St ((t : View) × α ss t)) : Step :=
  typed n do return (← k (← ns.mapM shape)).1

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
