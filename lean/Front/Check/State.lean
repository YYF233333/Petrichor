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
  /-- A static function. With `ensure`, that class has to be initialized first (§5.2.1). -/
  | static (d : DeclId) (ensure : Option Ty)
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

/-- What becomes of the object that a call makes, once the members that the call names are set
(§5.1.2 point 2). -/
inductive Makes where
  /-- It makes none. -/
  | nothing
  /-- It is of a class of the engine, and is right as it is. -/
  | plain
  /-- Every node in it has to have what it needs. -/
  | delivered
  deriving DecidableEq, Repr, Inhabited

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
  makes  : Makes := .nothing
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
  -- Whoever wants the type has it decided first (`Step.deliver`).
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

/-- The value of a node in the code. It has the type that the state says of the node, so
whoever has learnt that type has a value of it (`Step.node`). `none` is a gap. -/
def Made : Got → Type
  | .no _ => Unit
  | .val t => Option (Val t.ty)
  | .waits s => Option (Parts s)

structure Slot where
  got    : Got
  made   : Made got
  worth  : Known Worth
  trace  : Known Trace
  path   : Known (Option Path)
  goal   : Known (Option View)
  thing  : Known Thing
  callee : Known Callee
  /-- What the code has found of it beside the value: of a property the array that the object keeps
  (`Place.half`), of an element the key under which it stands (`Builtin.Lock`). -/
  early  : Option Any := none

/-- Nobody asks a node before it has been checked. If somebody does, the reason
that he gets holds nowhere, and `Out.bodyChecks` fails. -/
def unset {α : Type} : Known α := .error (.syntax 0xFFFFFFFF)

/-- A place wants nothing until it says so, and a value has no trace. -/
instance : Inhabited Slot := ⟨⟨.no (.syntax 0xFFFFFFFF), (), unset, .ok {}, .ok none, .ok none, unset, unset, none⟩⟩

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
  /-- What it is in the code from here on, as the type that was shown. -/
  val  : Option Any
  deriving Inhabited

/-- A value that a test has shown a local or a part of it to be, where that has a holding of its
own: `x is Item` on an `Object`. It has to go at the moment when the local is assigned, or the
old object would live longer than anybody has it (§4.3.1). -/
structure Kept where
  root : LocalId
  val  : Any

instance : Inhabited Kept := ⟨⟨0, .void, nothing .void⟩⟩

structure Flow where
  live  : Known Bool := .ok true
  now   : Array Now := #[]
  /-- What each local is in the code from here on. Its type is that of the declaration,
  which stands apart, so who reads it compares (`Val.checked`). -/
  vals  : Array (Option Any) := #[]
  /-- Each path once. -/
  shown : List Seen := []
  /-- What tests have shown of all others: nothing, or nobody knows, because a test has an error
  and might have shown something of any of them. -/
  rest  : Known (Option Shown) := .ok none
  /-- What the code holds beside the locals, the oldest first. A block has those that it found and
  its own behind them. -/
  kept  : Array Kept := #[]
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

/-- What the locals and all that was shown are called in the code. -/
structure Called where
  vals : Array (Option Any)
  kept : Array Kept
  seen : Path → Option Any
  deriving Inhabited

@[inline] def revalue (f : Flow) (c : Called) : Flow :=
  { f with vals := c.vals, kept := c.kept, shown := f.shown.map fun s => { s with val := c.seen s.path } }

theorem revalue_at (f : Flow) (c : Called) (k : FlowKey) : (f.revalue c).at_ k = f.at_ k := by
  cases k with
  | shown p =>
    unfold at_ revalue Flow.seen
    simp only [List.find?_map]
    have : ((fun x : Seen => x.path == p) ∘ fun s : Seen => { s with val := c.seen s.path }) = fun x : Seen => x.path == p := rfl
    rw [this]
    cases f.shown.find? (·.path == p) <;> rfl
  | _ => rfl

theorem Le.revalue {f g : Flow} (h : Le f g) (c d : Called) : Le (f.revalue c) (g.revalue d) := fun k x e => by
  rw [revalue_at] at e ⊢
  exact h k x e

end Flow

/-- A way to somewhere: the flow on it, and its jumps in the code. There are several if a test
takes several steps, each of which can fail, and none if the code before it has ended already, so
that nothing gets there. -/
structure Exit where
  flow  : Flow
  jumps : List Emit.Jump
  deriving Inhabited

structure St where
  slots   : Array Slot := #[]
  locals  : Array Local := #[]
  /-- The locals that a name can mean, the inner ones first in each. -/
  names   : Std.HashMap NameId (List LocalId) := {}
  flow    : Flow := {}
  /-- The ways that have not met yet, the last one first. -/
  exits   : List (Way × Exit) := []
  reports : List Diag := []
  code    : Emit.Writer := {}
  deriving Inhabited

namespace St

@[inline] def slot (s : St) (n : UInt32) : Slot := s.slots.getD n.toNat default
@[inline] def «local» (s : St) (x : LocalId) : Local := s.locals.getD x ⟨default, unset, unset, unset⟩

/-- The ways that lead to `w`. -/
def to (s : St) (w : Way) : List Exit := (s.exits.filter (·.1 == w)).map (·.2)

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
  | .way w i k => match (s.to w)[i]? with | some e => e.flow.at_ k | none => unset
  | .ways w => .ok (s.to w).length
  | .locals => .ok (s.locals.map (·.decl))
  | .named n => .ok (s.names.getD n [])

end St

/-- Runs `m` on the code. The state gives the writer away for that time: as long as two have
an array, each push copies all of it. -/
@[inline] def St.emit {α : Type} (m : W α) (s : St) : α × St :=
  match s with
  | { slots, locals, names, flow, exits, reports, code } =>
    let (a, code) := m code
    (a, { slots, locals, names, flow, exits, reports, code })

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
def tells (j : Judge St Unit) : Step where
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

/-- The code is under no key. -/
theorem _root_.Check.St.Le.withCode {s t : St} (l : St.Le s t) (c d : Emit.Writer) :
    St.Le { s with code := c } { t with code := d } :=
  ⟨fun q x e => by cases q <;> exact l.at_ _ x e, l.reports⟩

theorem _root_.Check.St.Le.emit {s t : St} (l : St.Le s t) {β γ : Type} (m : W β) (k : W γ) : St.Le (s.emit m).2 (t.emit k).2 :=
  l.withCode _ _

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
def Exit.LeAll : List Exit → List Exit → Prop
  | [], [] => True
  | a :: as, b :: bs => Flow.Le a.flow b.flow ∧ LeAll as bs
  | _, _ => False

/-- What the `i`-th of them knows. -/
def Exit.get (es : List Exit) (i : Nat) (k : FlowKey) : Known k.Val :=
  match es[i]? with | some e => e.flow.at_ k | none => unset

theorem Exit.LeAll.length : ∀ {as bs : List Exit}, LeAll as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (length h.2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Exit.LeAll.get : ∀ {as bs : List Exit}, LeAll as bs → ∀ i k x, Exit.get as i k = .ok x → Exit.get bs i k = .ok x
  | [], [], _, i, k, x, e => by simp [Exit.get, unset] at e
  | a :: as, b :: bs, h, 0, k, x, e => h.1 k x e
  | a :: as, b :: bs, h, i + 1, k, x, e => by
    have := get h.2 i k x
    simp only [Exit.get, List.getElem?_cons_succ] at this e ⊢
    exact this e
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

theorem Exit.LeAll.of : ∀ {as bs : List Exit}, as.length = bs.length →
    (∀ i k x, Exit.get as i k = .ok x → Exit.get bs i k = .ok x) → LeAll as bs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, n, h =>
    ⟨fun k x e => h 0 k x e, of (Nat.succ.inj n) fun i k x e => by
      have := h (i + 1) k x
      simp only [Exit.get, List.getElem?_cons_succ] at this e ⊢
      exact this e⟩
  | [], _ :: _, n, _ | _ :: _, [], n, _ => by simp at n

theorem Exit.LeAll.append : ∀ {as bs cs ds : List Exit}, LeAll as bs → LeAll cs ds → LeAll (as ++ cs) (bs ++ ds)
  | [], [], _, _, _, k => k
  | _ :: _, _ :: _, _, _, h, k => ⟨h.1, append h.2 k⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

theorem St.Le.ways {s t : St} (l : St.Le s t) (w : Way) : Exit.LeAll (s.to w) (t.to w) :=
  .of (by simpa [St.at_] using (l.at_ (.ways w) _ rfl).symm) fun i k x e => l.at_ (.way w i k) x e

/-- A state with other ways, of which as much is known. -/
theorem St.Le.withExits {s t : St} (l : St.Le s t) {es fs : List (Way × Exit)}
    (h : ∀ w, Exit.LeAll (St.to { s with exits := es } w) (St.to { t with exits := fs } w)) :
    St.Le { s with exits := es } { t with exits := fs } where
  at_ q x e := by
    cases q with
    | way w i k => exact (h w).get i k x e
    | ways w =>
      simp only [St.at_, Except.ok.injEq] at e ⊢
      rw [← (h w).length]; exact e
    | _ => exact l.at_ _ x e
  reports := l.reports

theorem St.to_push (s : St) (w u : Way) (e : Exit) :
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
      have none_ (es : List (Way × Exit)) : es.filter (fun a => a.1 == u && a.1 != u) = [] :=
        List.filter_eq_nil_iff.mpr fun a _ => by cases h : a.1 == u <;> simp_all
      simp only [none_, List.map_nil]
      trivial
    · have all_ (es : List (Way × Exit)) : es.filter (fun a => a.1 == u && a.1 != w) = es.filter (·.1 == u) :=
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
@[inline] def _root_.Check.St.way (s : St) (w : Way) (live : Known Bool) (more : Flow → Flow) (jumps : List Emit.Jump) : St :=
  { s with exits := (w, { flow := more (s.flow.only live), jumps }) :: s.exits }

theorem _root_.Check.St.Le.way {s t : St} (l : St.Le s t) (w : Way) {a b : Known Bool} (k : ∀ x, a = .ok x → b = .ok x)
    {f g : Flow → Flow} (h : ∀ {x y}, Flow.Le x y → Flow.Le (f x) (g y)) (i j : List Emit.Jump) :
    St.Le (s.way w a f i) (t.way w b g j) :=
  l.withExits fun u => by
    rw [St.to_push, St.to_push]
    split
    · exact ⟨h (l.now.only k), l.ways u⟩
    · exact l.ways u

/-- The flow leaves to `w`. Nothing reaches what stands behind this, and it is checked with what
was known here (§3.7.1 point 5). -/
def leave (w : Way) : Step where
  run _ s :=
    let (j, s) := s.emit (·.leave)
    let s := s.way w (.ok true) id j.toList
    s.withFlow (s.flow.only (.ok false))
  keeps _ l :=
    have k := (l.emit (·.leave) (·.leave)).way w (fun _ h => h) (f := id) (g := id) id _ _
    k.onFlow (k.now.only fun _ h => h)

/-- `m` in a block of its own, and behind it the place where its ways to `w` meet. `f` says what is
known there, and `code` puts the join in the code, given the flow from before the block. -/
@[inline] def region (w : Way) (f : DeclView → St → List Exit → Flow)
    (keeps : ∀ {v v' s t as bs}, v.Mends v' → St.Le s t → Exit.LeAll as bs → Flow.Le (f v s as) (f v' t bs))
    (code : DeclView → St → Flow → List Exit → Flow → Emit.Writer.Outer → W Flow.Called) (m : Step) : Step where
  run v s :=
    let before := s.flow
    let start := s.emit (·.start)
    let s := m.run v start.2
    let es := s.to w
    let s := s.without w
    let g := f v s es
    let block := s.emit fun c => (c.hand, c.back start.1)
    let s := block.2
    -- The state is only asked, and has no writer that anybody could share.
    let names := s.emit (code v { s with code := {} } before es g block.1)
    names.2.withFlow (g.revalue names.1)
  keeps h l := by
    have k := m.keeps h (l.emit (·.start) (·.start))
    exact St.Le.onFlow (St.Le.emit (St.Le.emit (k.without w) _ _) _ _) ((keeps h (k.without w) (k.ways w)).revalue _ _)

end Step

/-! ### Nodes -/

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
theorem Slot.Le.typed {x y : Slot} (k : Slot.Le x y) {a b : Got} {p : Made a} {q : Made b} (h : Got.Le a b) :
    Slot.Le { x with got := a, made := p } { y with got := b, made := q } :=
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

/-- The types of the nodes, or why one has none. -/
def St.types (s : St) : List UInt32 → Known (List View)
  | [] => .ok []
  | n :: ns => match (s.slot n).got.type, s.types ns with
    | .ok t, .ok ts => .ok (t :: ts)
    | .error r, _ => .error r
    | _, .error r => .error r

/-- Their values, each of the type that the state says of it. `none` if one is a gap. -/
def St.vals (s : St) : (ns : List UInt32) → (ts : List View) → s.types ns = .ok ts → Option (Vals (ts.map TyN.ty))
  | [], ts, h => by cases h; exact some .nil
  | n :: ns, ts, h => by
    unfold St.types at h
    have m := (s.slot n).made
    cases e : (s.slot n).got with
    | no r => simp [e, Got.type] at h
    | waits a => simp [e, Got.type] at h
    | val t =>
      cases f : s.types ns with
      | error r => simp [e, f, Got.type] at h
      | ok us =>
        simp only [e, f, Got.type] at h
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
    cases e : (s.slot n).got.type with
    | error r => simp [e] at h
    | ok a =>
      cases f : s.types ns with
      | error r => simp [e, f] at h
      | ok as =>
        simp only [e, f] at h
        rw [(l.slot n).got.type a e, ih f]
        exact h

namespace Step

/-- What `node` leaves of a node. -/
@[inline] def result (s : St) (n : UInt32) (g : Got) (m : Made g) : Slot :=
  { s.slot n with got := g, made := m }

section
variable (n : UInt32) (ns : List UInt32) {α : List View → View → Type}
  (k : (ts : List View) → Judge St ((t : View) × α ts t))
  (code : (ts : List View) → (t : View) → α ts t → Vals (ts.map TyN.ty) → W (Val t.ty))

/-- What becomes of the state once `k` has answered. -/
@[inline] def answer (s : St) (ts : List View) (x : Known ((t : View) × α ts t) × List Diag)
    (vs : Option (Vals (ts.map TyN.ty))) : St :=
  match x with
  | (.error r, ds) => (s.put n (result s n (.no r) ())).say ds
  | (.ok ⟨t, a⟩, ds) =>
    match vs with
    | none => (s.put n (result s n (.val t) none)).say ds
    | some vs =>
      let (x, s) := s.emit (code ts t a vs)
      (s.put n (result s n (.val t) (some x))).say ds

@[inline] def nodeRun (v : DeclView) (s : St) : St :=
  match h : s.types ns with
  | .error r => s.put n (result s n (.no r) ())
  | .ok ts => answer n code s ts ((k ts).run v s) (s.vals ns ts h)

theorem nodeRun_error {v : DeclView} {s : St} {r : Reason} (h : s.types ns = .error r) :
    nodeRun n ns k code v s = s.put n (result s n (.no r) ()) := by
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
  have same {a b : Got} (p : Made a) (q : Made b) (h : Got.Le a b) :
      St.Le (s.put n (result s n a p)) (t.put n (result t n b q)) :=
    l.put n ((l.slot n).typed h)
  obtain ⟨x, ds⟩ := x
  obtain ⟨y, es⟩ := y
  have fails {r : Reason} {b : Got} : Got.Le (.no r) b := trivial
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
    · exact (same _ _ (.refl _)).say q
    · exact ((same _ _ (.refl _)).withCode s.code _).say q
    · exact ((same _ _ (.refl _)).withCode _ t.code).say q
    · exact ((same _ _ (.refl _)).withCode _ _).say q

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
      have less (b : Got) (q : Made b) : St.Le (s.put n (result s n (.no r) ())) (t.put n (result t n b q)) :=
        l.put n ((l.slot n).typed trivial)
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
theorem done_le {s t : St} (l : St.Le s t) (n : UInt32) {x y : Got} (p : Made x) (q : Made y) (c d : Emit.Writer)
    (h : Got.Le x y) :
    St.Le { s.put n (result s n x p) with code := c } { t.put n (result t n y q) with code := d } :=
  St.Le.withCode (l.put n (x := result s n x p) (y := result t n y q)
    ((l.slot n).typed h)) c d

theorem emit_state {β : Type} (m : W β) (s : St) : (s.emit m).2 = { s with code := (m s.code).2 } := rfl

/-- What becomes of the state once a judge has answered for `n`, and `code` has written a
value of the type that it gave, or none. -/
@[inline] def wrote (n : UInt32) (s : St) {α : View → Type} (x : Known ((t : View) × α t) × List Diag)
    (code : (t : View) → α t → W (Option (Val t.ty))) : St :=
  match x with
  | (.error r, ds) => (s.put n (result s n (.no r) ())).say ds
  | (.ok ⟨t, a⟩, ds) =>
    let (x, s) := s.emit (code t a)
    (s.put n (result s n (.val t) x)).say ds

theorem wrote_le {s t : St} (l : St.Le s t) (n : UInt32) {α : View → Type} {x y : Known ((t : View) × α t) × List Diag}
    (c d : (t : View) → α t → W (Option (Val t.ty))) (h : ∀ a, x.1 = .ok a → y.1 = .ok a) (q : fewer x.2 y.2) :
    St.Le (wrote n s x c) (wrote n t y d) := by
  obtain ⟨x, ds⟩ := x
  obtain ⟨y, es⟩ := y
  cases x with
  | error r =>
    cases y with
    | error r' => exact (done_le l n _ _ s.code t.code .none).say q
    | ok b => exact (done_le l n _ _ s.code _ .none).say q
  | ok a =>
    obtain rfl := by simpa using h a rfl
    exact (done_le l n _ _ _ _ (.refl _)).say q

/-- Where a state knows nothing of `n` and says nothing, the other may do anything with it. -/
theorem less_wrote {s t : St} (l : St.Le s t) (n : UInt32) (r : Reason) {u : St}
    (h : ∃ b, ∃ q : Made b, ∃ d ds, u = St.say { t.put n (result t n b q) with code := d } ds) :
    St.Le (s.put n (result s n (.no r) ())) u := by
  obtain ⟨b, q, d, ds, rfl⟩ := h
  exact (done_le l n (x := .no r) () q s.code d .none).say (ds := []) (by intro _ h; cases h)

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
    | { got := .val a, made := p, .. }, { got := .val b, made := q, .. } =>
      wrote n s ((k a b).run v s) fun t z => match p, q with
        | some p, some q => some <$> code a b t z p q
        | _, _ => pure none
    | { got := .no r, .. }, _ | _, { got := .no r, .. } => s.put n (result s n (.no r) ())
    | _, _ => s.put n (result s n (.no (.syntax 0xFFFFFFFF)) ())
  keeps {v w s t} m l := by
    have lx := (l.slot x).got
    have ly := (l.slot y).got
    generalize s.slot x = sx at lx ⊢
    generalize s.slot y = sy at ly ⊢
    generalize t.slot x = tx at lx ⊢
    generalize t.slot y = ty at ly ⊢
    obtain ⟨a | a | a, p, _, _, _⟩ := sx <;> obtain ⟨b | b | b, q, _, _, _⟩ := sy <;>
      obtain ⟨a' | a' | a', p', _, _, _⟩ := tx <;> obtain ⟨b' | b' | b', q', _, _, _⟩ := ty <;>
      simp only [Got.Le] at lx ly ⊢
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
      | { got := .val t, made := m, .. } => Option.map (Sigma.mk t.ty) m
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

/-- Without the type of `n`, a state knows less. -/
theorem forget_le {s t : St} (l : St.Le s t) (n : UInt32) (r : Reason) : St.Le (s.put n (result s n (.no r) ())) t where
  at_ q a e := by
    cases q with
    | type m | got m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split at e
      · simp [result, Got.type, Got.known] at e
      · first | exact (l.slot m).got.type a e | exact (l.slot m).got.got a e
    | worth m | trace m | path m | goal m | thing m | callee m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split at e
      · rename_i c
        subst c
        first
          | exact (l.slot _).worth a e | exact (l.slot _).trace a e | exact (l.slot _).path a e | exact (l.slot _).goal a e
          | exact (l.slot _).thing a e
          | exact (l.slot _).callee a e
      · first | exact (l.slot m).worth a e | exact (l.slot m).trace a e | exact (l.slot m).path a e
              | exact (l.slot m).goal a e | exact (l.slot m).thing a e | exact (l.slot m).callee a e
    | _ => exact l.at_ _ a e
  reports := l.reports

/-- A value with the type `a` is what its place wants. One of `void` is none. -/
def fits (a : View) : Option View → Bool
  | none => a ≠ .void
  | some t => a = t ∧ a ≠ .void

/-- The node `n` gets the type that is decided for it: that which its place wants, or, if it
wants none, its own. `k` finds how a shape becomes a value of the type, and `code` makes it. A
value that has its type already stays as it is. -/
@[inline] def deliver (n : UInt32) {α : Shape → View → Type} (k : (s : Shape) → Option View → Judge St ((t : View) × α s t))
    (code : (s : Shape) → (t : View) → α s t → Parts s → W (Val t.ty)) : Step where
  run v s :=
    let become (x : Shape) (p : Option (Parts x)) (goal : Option View) : St :=
      wrote n s ((k x goal).run v s) fun t a => match p with
        | some p => some <$> code x t a p
        | none => pure none
    match s.slot n with
    | { got := .no r, .. } | { goal := .error r, .. } => s.put n (result s n (.no r) ())
    | { got := .waits x, made := p, goal := .ok goal, .. } => become x p goal
    | { got := .val a, made := p, goal := .ok goal, .. } =>
      if fits a goal then s else match (s.slot n).origin with
        | .ok o => become (.val n a o) (p.map fun v => .val v none) goal
        | .error r => s.put n (result s n (.no r) ())
  keeps {v w s t} m l := by
    have lg := (l.slot n).goal
    have lr := (l.slot n).origin
    have lt := (l.slot n).got
    have same := forget_le l n
    generalize (s.slot n).origin = o at lr ⊢
    generalize (t.slot n).origin = o' at lr ⊢
    generalize s.slot n = x at lg lt ⊢
    generalize t.slot n = y at lg lt ⊢
    obtain ⟨a | a | a, p, _, _, _, g | g, _, _⟩ := x <;> obtain ⟨b | b | b, q, _, _, _, h | h, _, _⟩ := y <;>
      rcases o with o | o <;> rcases o' with o' | o' <;> simp only [Got.Le, Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true] at lg lr lt ⊢
    all_goals (repeat' split)
    all_goals first
      | exact l
      | exact same _
      | exact less_wrote l n _ ⟨_, _, t.code, [], rfl⟩
      | exact less_wrote l n _ (wrote_form ..)
      | (subst lt; subst lg; first | contradiction | (subst lr; exact wrote_le l n _ _ (fun _ e => (k _ _).known m l e) ((k _ _).quiet m l)))
      | (subst lt; subst lg; exact wrote_le l n _ _ (fun _ e => (k _ _).known m l e) ((k _ _).quiet m l))
      | (subst lt; exact wrote_le l n _ _ (fun _ e => (k _ _).known m l e) ((k _ _).quiet m l))

/-! ### Values that wait -/

/-- What is known of the node `n` as a part of something: its shape, and what it is made of. -/
@[inline] def _root_.Check.St.part (s : St) (n : UInt32) : Known ((x : Shape) × Option (Parts x)) :=
  match s.slot n, (s.slot n).origin with
  | { got := .no r, .. }, _ => .error r
  | { got := .waits x, made := p, .. }, _ => .ok ⟨x, p⟩
  | { got := .val t, made := v, .. }, .ok o => .ok ⟨.val n t o, v.map fun v => .val v none⟩
  | _, .error r => .error r

theorem part_le {s t : St} (l : St.Le s t) (n : UInt32) {a p} (h : s.part n = .ok ⟨a, p⟩) : ∃ q, t.part n = .ok ⟨a, q⟩ := by
  have lt := (l.slot n).got
  have lr := (l.slot n).origin
  unfold St.part at h ⊢
  generalize (s.slot n).origin = o at lr h
  generalize (t.slot n).origin = o' at lr ⊢
  generalize s.slot n = x at lt h
  generalize t.slot n = y at lt ⊢
  obtain ⟨a | a | a, p, _, _, _, _, _, _⟩ := x <;> obtain ⟨b | b | b, q, _, _, _, _, _, _⟩ := y <;>
    rcases o with o | o <;> rcases o' with o' | o' <;> simp only [Got.Le, Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true] at lt lr h ⊢
  all_goals first
    | (cases h; subst lt; subst lr; exact ⟨_, rfl⟩)
    | (cases h; subst lt; exact ⟨_, rfl⟩)

/-- The nodes as the parts of one thing. -/
def _root_.Check.St.partsOf (s : St) : List UInt32 → Known ((xs : List Shape) × Option (PartsAll xs))
  | [] => .ok ⟨[], some .nil⟩
  | n :: ns => match s.part n, s.partsOf ns with
    | .ok ⟨x, p⟩, .ok ⟨xs, ps⟩ => .ok ⟨x :: xs, match p, ps with | some p, some ps => some (.cons p ps) | _, _ => none⟩
    | .error r, _ | _, .error r => .error r

theorem partsOf_le {s t : St} (l : St.Le s t) : ∀ {ns a p}, s.partsOf ns = .ok ⟨a, p⟩ → ∃ q, t.partsOf ns = .ok ⟨a, q⟩ := by
  intro ns
  induction ns with
  | nil => intro a p h; exact ⟨p, h⟩
  | cons n ns ih =>
    intro a p h
    unfold St.partsOf at h ⊢
    cases e : s.part n with
    | error r => simp [e] at h
    | ok x =>
      cases f : s.partsOf ns with
      | error r => simp [e, f] at h
      | ok xs =>
        obtain ⟨x, u⟩ := x
        obtain ⟨xs, us⟩ := xs
        obtain ⟨q, hq⟩ := part_le l n e
        obtain ⟨qs, hqs⟩ := ih f
        rw [e, f] at h
        rw [hq, hqs]
        cases h
        exact ⟨_, rfl⟩

/-- The node `n` waits for its type, as `x`. -/
@[inline] def wait (n : UInt32) (x : Known ((x : Shape) × Option (Parts x))) (s : St) : St :=
  match x with
  | .error r => s.put n (result s n (.no r) ())
  | .ok ⟨x, p⟩ => s.put n (result s n (.waits x) p)

theorem wait_le {s t : St} (l : St.Le s t) (n : UInt32) {x y : Known ((x : Shape) × Option (Parts x))}
    (more : ∀ {a p}, x = .ok ⟨a, p⟩ → ∃ q, y = .ok ⟨a, q⟩) : St.Le (wait n x s) (wait n y t) := by
  cases x with
  | error r => cases y <;> exact l.put n ((l.slot n).typed .none)
  | ok a =>
    obtain ⟨a, p⟩ := a
    obtain ⟨q, rfl⟩ := more rfl
    exact l.put n ((l.slot n).typed (.refl _))

/-- The node `n` waits: `f` puts it together from the nodes that it is made of. -/
@[inline] def waits (n : UInt32) (f : St → Known ((x : Shape) × Option (Parts x)))
    (more : ∀ {s t}, St.Le s t → ∀ {a p}, f s = .ok ⟨a, p⟩ → ∃ q, f t = .ok ⟨a, q⟩) : Step where
  run _ s := wait n (f s) s
  keeps _ l := wait_le l n (more l)

/-- `None`, whose type nothing in it tells. -/
def nothing (n : UInt32) : Step :=
  waits n (fun _ => .ok ⟨.none n, some .none⟩) fun {_ _} _ {_ p} h => ⟨p, h⟩

/-- `n` is `mk` of the node `e`: `Some`, `Ok`, `Err`. -/
@[inline] def wraps (n e : UInt32) (mk : Shape → Shape) (make : ∀ {x}, Parts x → Parts (mk x)) : Step :=
  waits n (fun s => match s.part e with
      | .error r => .error r
      | .ok ⟨x, p⟩ => .ok ⟨mk x, p.map make⟩) <| by
    intro s t l a p h
    cases f : s.part e with
    | error r => simp [f] at h
    | ok x =>
      obtain ⟨x, u⟩ := x
      obtain ⟨q, hq⟩ := part_le l e f
      rw [f] at h
      cases h
      exact ⟨q.map make, by rw [hq]⟩

/-- All that is known of the node `e` is known of `n` too: `(e)`. What its place wants stays. -/
def same (n e : UInt32) : Step where
  run _ s := s.put n { s.slot e with goal := (s.slot n).goal }
  keeps _ l := l.put n { l.slot e with goal := (l.slot n).goal }

/-- `[a, b]`. -/
def array (n : UInt32) (es : List UInt32) : Step :=
  waits n (fun s => match s.partsOf es with
      | .error r => .error r
      | .ok ⟨xs, ps⟩ => .ok ⟨.array n xs, ps.map .array⟩) <| by
    intro s t l a p h
    cases f : s.partsOf es with
    | error r => simp [f] at h
    | ok x =>
      obtain ⟨x, u⟩ := x
      obtain ⟨q, hq⟩ := partsOf_le l f
      rw [f] at h
      cases h
      exact ⟨q.map .array, by rw [hq]⟩

/-- `{k: v}`. -/
def dict (n : UInt32) (ks vs : List UInt32) : Step :=
  waits n (fun s => match s.partsOf ks, s.partsOf vs with
      | .ok ⟨xs, ps⟩, .ok ⟨ys, qs⟩ => .ok ⟨.dict n xs ys, match ps, qs with | some ps, some qs => some (.dict ps qs) | _, _ => none⟩
      | .error r, _ | _, .error r => .error r) <| by
    intro s t l a p h
    cases f : s.partsOf ks with
    | error r => simp [f] at h
    | ok x =>
      cases g : s.partsOf vs with
      | error r => simp [f, g] at h
      | ok y =>
        obtain ⟨x, u⟩ := x
        obtain ⟨y, w⟩ := y
        obtain ⟨q, hq⟩ := partsOf_le l f
        obtain ⟨q', hq'⟩ := partsOf_le l g
        rw [f, g] at h
        cases h
        exact ⟨_, by rw [hq, hq']⟩

/-- The value of `n` has just been worked out, and what becomes of it, once its type is
decided, is written here (`Mark`). A literal needs no place. -/
def markRun (n : UInt32) (s : St) : St :=
  match s.slot n, (s.slot n).origin with
  | { got := .val t, made := v, .. }, .ok o =>
    let (p, s) := s.emit fun w => match v with
      | none => (none, w)
      | some v => if v.x.atom matches .lit _ then (some (.val v none), w) else
        let (spot, w) := Check.mark w
        (some (.val v (some spot)), w)
    s.put n (result s n (.waits (.val n t o)) p)
  | { got := .val _, .. }, .error r => s.put n (result s n (.no r) ())
  | _, _ => s

theorem markRun_val {n : UInt32} {s : St} {t : View} {o : Origin} (h : (s.slot n).got = .val t) (k : (s.slot n).origin = .ok o) :
    ∃ p d, markRun n s = { s.put n (result s n (.waits (.val n t o)) p) with code := d } := by
  unfold markRun
  generalize (s.slot n).origin = q at k ⊢
  generalize s.slot n = x at h ⊢
  obtain ⟨g, m, w, tr, pa, go, th, ca⟩ := x
  subst h; subst k
  exact ⟨_, _, rfl⟩

theorem markRun_error {n : UInt32} {s : St} {t : View} {r : Reason} (h : (s.slot n).got = .val t) (k : (s.slot n).origin = .error r) :
    markRun n s = s.put n (result s n (.no r) ()) := by
  unfold markRun
  generalize (s.slot n).origin = q at k ⊢
  generalize s.slot n = x at h ⊢
  obtain ⟨g, m, w, tr, pa, go, th, ca⟩ := x
  subst h; subst k
  rfl

theorem markRun_else {n : UInt32} {s : St} (h : ∀ t, (s.slot n).got ≠ .val t) : markRun n s = s := by
  unfold markRun
  generalize (s.slot n).origin = q
  generalize s.slot n = x at h ⊢
  obtain ⟨g, m, w, tr, pa, go, th, ca⟩ := x
  cases g with
  | val t => exact absurd rfl (h t)
  | _ => rfl

/-- Where nothing is known of `n`, saying so changes nothing. -/
theorem still_less {s : St} {n : UInt32} {r : Reason} (h : (s.slot n).got = .no r) : St.Le s (s.put n (result s n (.no r) ())) where
  at_ q a e := by
    cases q with
    | type m | got m | worth m | trace m | path m | goal m | thing m | callee m =>
      simp only [St.at_, St.slot_put] at e ⊢
      split
      · rename_i c
        subst c
        first | exact e | (rw [h] at e; exact e)
      · exact e
    | _ => exact e
  reports := .refl _

/-- The value of `n` has just been worked out, and what becomes of it, once its type is
decided, is written here (`Mark`). -/
def mark (n : UInt32) : Step where
  run _ s := markRun n s
  keeps {v w s t} _ l := by
    have lt := (l.slot n).got
    have lr := (l.slot n).origin
    cases e : (s.slot n).got with
    | no r =>
      rw [markRun_else (s := s) (by simp [e])]
      refine St.Le.trans' (still_less e) ?_
      cases f : (t.slot n).got with
      | val b =>
        cases g : (t.slot n).origin with
        | ok o => obtain ⟨p, d, h⟩ := markRun_val f g; rw [h]; exact less_wrote l n _ ⟨_, _, d, [], rfl⟩
        | error r' => rw [markRun_error f g]; exact less_wrote l n _ ⟨_, _, t.code, [], rfl⟩
      | _ => rw [markRun_else (by simp [f])]; exact forget_le l n _
    | waits a =>
      rw [e] at lt
      rw [markRun_else (s := s) (by simp [e]), markRun_else (s := t) (by intro b f; rw [f] at lt; exact lt)]
      exact l
    | val a =>
      rw [e] at lt
      cases f : (t.slot n).got with
      | no r | waits b => rw [f] at lt; exact lt.elim
      | val b =>
        rw [f] at lt
        obtain rfl : a = b := lt
        cases g : (s.slot n).origin with
        | ok o =>
          obtain ⟨p, d, h⟩ := markRun_val e g
          obtain ⟨p', d', h'⟩ := markRun_val f (lr _ g)
          rw [h, h']
          exact done_le l n _ _ d d' (.refl _)
        | error r =>
          rw [markRun_error e g]
          cases g' : (t.slot n).origin with
          | ok o => obtain ⟨p, d, h⟩ := markRun_val f g'; rw [h]; exact less_wrote l n _ ⟨_, _, d, [], rfl⟩
          | error r' => rw [markRun_error f g']; exact less_wrote l n _ ⟨_, _, t.code, [], rfl⟩

/-- The node `n` is made of the nodes `ns`, each as it is known: a value, or something that
waits for a type. `k` decides on the shapes, and `code` gets the parts of just these. -/
@[inline] def parts (n : UInt32) (ns : List UInt32) {α : List Shape → View → Type} (k : (ss : List Shape) → Judge St ((t : View) × α ss t))
    (code : (ss : List Shape) → (t : View) → α ss t → PartsAll ss → W (Val t.ty)) : Step where
  run v s := match s.partsOf ns with
    | .error r => s.put n (result s n (.no r) ())
    | .ok ⟨ss, ps⟩ => wrote n s ((k ss).run v s) fun t a => match ps with
      | some ps => some <$> code ss t a ps
      | none => pure none
  keeps {v w s t} m l := by
    cases e : s.partsOf ns with
    | error r =>
      cases t.partsOf ns with
      | error r' => exact l.put n ((l.slot n).typed .none)
      | ok x => exact less_wrote l n r (wrote_form ..)
    | ok x =>
      obtain ⟨a, p⟩ := x
      obtain ⟨q, h⟩ := partsOf_le l e
      rw [h]
      exact wrote_le l n _ _ (fun _ e => (k a).known m l e) ((k a).quiet m l)

/-! ### One step or another

Which step a node takes can hang on what a call goes to. Where that is not known, the node is
not known either, and that has to be less than whatever each of the steps does. -/

/-- The step changes nothing but the node `n`, where that is not known. -/
def Only (n : UInt32) (m : Step) : Prop := ∀ {v : DeclView} {s : St} {r : Reason}, (s.slot n).got = .no r → St.Le s (m.run v s)

theorem only_wrote {s u : St} {n : UInt32} {r : Reason} (h : (s.slot n).got = .no r)
    (f : ∃ b, ∃ q : Made b, ∃ d ds, u = St.say { s.put n (result s n b q) with code := d } ds) : St.Le s u :=
  (still_less h).trans' (less_wrote (Info.refl s) n r f)

theorem only_mark (n : UInt32) : Only n (mark n) := fun {_ s _} h => by
  show St.Le s (markRun n s)
  rw [markRun_else (by simp [h])]
  exact Info.refl s

theorem only_deliver (n : UInt32) {α : Shape → View → Type} (k : (s : Shape) → Option View → Judge St ((t : View) × α s t))
    (code : (s : Shape) → (t : View) → α s t → Parts s → W (Val t.ty)) : Only n (deliver n k code) := fun {v s r} h => by
  refine only_wrote h ⟨.no r, (), s.code, [], ?_⟩
  unfold deliver
  simp only
  generalize e : s.slot n = x at h ⊢
  obtain ⟨g, p, _, tr, go, _, _⟩ := x
  subst h
  rfl

theorem only_parts (n : UInt32) (ns : List UInt32) {α : List Shape → View → Type} (k : (ss : List Shape) → Judge St ((t : View) × α ss t))
    (code : (ss : List Shape) → (t : View) → α ss t → PartsAll ss → W (Val t.ty)) : Only n (parts n ns k code) := fun {v s r} h => by
  refine only_wrote h ?_
  unfold parts
  simp only
  split
  · exact ⟨.no _, (), s.code, [], rfl⟩
  · exact wrote_form ..

theorem only_wraps (n e : UInt32) (mk : Shape → Shape) (make : ∀ {x}, Parts x → Parts (mk x)) : Only n (wraps n e mk make) := fun {_ s r} h => by
  show St.Le s (wait n _ s)
  unfold wait
  split
  · exact (still_less h).trans' ((Info.refl s).put n (((Info.refl s : St.Le s s).slot n).typed .none))
  · exact (still_less h).trans' ((Info.refl s).put n (((Info.refl s : St.Le s s).slot n).typed .none))

/-- What the node `n` does by what the call `m` goes to. -/
def by_ (n m : UInt32) (f : Callee → Step) (only : ∀ k, Only n (f k)) : Step where
  run v s := match (s.slot m).callee with
    | .error r => s.put n (result s n (.no r) ())
    | .ok k => (f k).run v s
  keeps {v w s t} h l := by
    have lc := (l.slot m).callee
    cases e : (s.slot m).callee with
    | error r =>
      cases f' : (t.slot m).callee with
      | error r' => exact l.put n ((l.slot n).typed .none)
      | ok k =>
        have own : ((s.put n (result s n (.no r) ())).slot n).got = .no r := by rw [St.slot_put]; simp [result]
        exact (only k (v := v) own).trans' ((f k).keeps h (forget_le l n r))
    | ok k =>
      rw [lc k e]
      exact (f k).keeps h l

/-- `m` on the flow `f`, in a block that stays open. `epoch` is where both arms begin. -/
@[inline] def arm (m : Step) (v : DeclView) (f : Flow) (epoch : Nat) (s : St) : Opened × St :=
  let outer := (s.withFlow f).emit (·.start)
  (m.run v outer.2).emit (openArm outer.1 epoch)

theorem arm_le {v w : DeclView} (h : v.Mends w) (m : Step) {f g : Flow} (i j : Nat) {s t : St} (k : Flow.Le f g) (l : St.Le s t) :
    St.Le (arm m v f i s).2 (arm m w g j t).2 :=
  (m.keeps h ((l.onFlow k).emit _ _)).emit _ _

/-- What is known of `x if c else y`, by its arms. -/
def choice (n x y : UInt32) (yes no : Opened) (test : Fork) (spot : Mark) (s : St) : Known ((x : Shape) × Option (Parts x)) :=
  match s.part x, s.part y with
  | .ok ⟨x, p⟩, .ok ⟨y, q⟩ => .ok ⟨.cond n x y, do return .cond test yes (← p) no (← q) spot⟩
  | .error r, _ | _, .error r => .error r

theorem choice_le {s t : St} (l : St.Le s t) {n x y : UInt32} (yes no yes' no' : Opened) (f f' : Fork) (m m' : Mark) {a p}
    (h : choice n x y yes no f m s = .ok ⟨a, p⟩) : ∃ q, choice n x y yes' no' f' m' t = .ok ⟨a, q⟩ := by
  unfold choice at h ⊢
  cases f : s.part x with
  | error r => simp [f] at h
  | ok i =>
    cases g : s.part y with
    | error r => simp [f, g] at h
    | ok j =>
      obtain ⟨i, u⟩ := i
      obtain ⟨j, u'⟩ := j
      obtain ⟨q, hq⟩ := part_le l x f
      obtain ⟨q', hq'⟩ := part_le l y g
      rw [f, g] at h
      rw [hq, hq']
      cases h
      exact ⟨_, rfl⟩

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
