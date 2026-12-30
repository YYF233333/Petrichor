module

public import Front.Out
public import Front.Signature
public import Front.Check.Chosen
public import Front.Check.Exits
public import Front.Check.Program.Slot

public section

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
  /-- The language computes this row at compile time, but the compiler does not support it yet. -/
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
  | remote (send : NameId)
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

/-- What an operation does with the value before the dot, or with `self` where nothing stands there. -/
inductive Receiver where
  /-- Nothing: it is a function or a static method. -/
  | unused
  /-- It is the first operand. -/
  | read
  /-- It is the first operand, a container that the operation changes in place (§4.3.2 point 3). -/
  | changed
  deriving DecidableEq, Repr

inductive Connection where
  | connect | disconnect | connected
  deriving DecidableEq

/-- What a call goes to. -/
inductive Target where
  /-- A static function selected by the named class, or by the receiver when `chosen`. -/
  | static (owner : DeclId) (fn : Front.FuncUse) (chosen : Bool)
  /-- A direct call through `super`. -/
  | direct (owner : DeclId) (fn : Front.FuncUse)
  /-- Dispatch on the receiver of a method declared by a class or interface. -/
  | method (owner : DeclId) (fn : Front.FuncUse)
  | structMethod (fn : Front.FuncUse) (static : Bool)
  | create (cls : DeclId)
  /-- A struct, or the case of an enum with this name, is made of these fields. -/
  | build (fields : List DeclId) (tag : Option NameId)
  /-- An operation of the language or of the engine's value types: one of these. The first
  has the parameters that the call shows its arguments. -/
  | oneOf (es : List Builtin.Entry) (on : Receiver)
  | observe (name : NameId)
  | remote (send : NameId) (method : String)
  /-- `f.callv(xs)`, where `f` stands before the dot. -/
  | unpack
  | connection (op : Connection) (ps : List Ty)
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

/-- A selected field. An instance field still needs its receiver. -/
inductive FieldRef where
  | of (slot : Front.Check.Program.Slot)
  | static (field : Front.Check.Program.ScriptField)

/-- The member selected for a named assignment and the type it accepts. -/
structure Setting where
  member : Front.Check.Program.Slot
  type   : View

/-- A generic function, struct or class that is called or created without its type arguments (§2.7.2 point 3). -/
structure Inferred where
  decl  : DeclId
  /-- The type arguments of the class around it, which are known. -/
  outer : List View
  super : Bool
  deriving Inhabited

/-- Where an argument has what it tells of the types that are open at its place (§3.5.4). -/
inductive Teller where
  /-- In its own value. -/
  | value
  /-- In the result of a call whose lambda can need a target. -/
  | nested
  /-- In what a lambda gives. -/
  | returns (rs : List Syntax.Exit)
  /-- In the type that a lambda has for its result, at this node. -/
  | result (fn : UInt32)
  /-- In the type that a lambda writes for the parameter at this node. -/
  | param (k : UInt32) (rest : Bool := false)
  deriving Inhabited

/-- An argument whose place is open. -/
structure Told where
  arg   : UInt32
  by_   : Teller := .value
  /-- What the place wants, of a lambda only that part of it. -/
  place : View
  /-- What the place says of the parameters that a lambda has without a type. It waits for these. -/
  after : List View := []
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
  /-- Where the arguments are given by name (§2.1.2, §2.1.4): the name for each of `params`,
  and whether it can be left out. -/
  fields : List (NameId × Bool) := []
  /-- This construction accepts member assignments by name (§5.1.2). -/
  setsMembers : Bool := false
  /-- The members of the new object that the arguments with names set, and what goes there. -/
  sets   : List (NameId × Setting) := []
  /-- What the type variables of the only signature are, unless it `waits`. -/
  types  : List Ty := []
  /-- The arguments decide which signature it is, or which types it has. So they keep the form
  that they have until all are known. -/
  waits  : Bool := false
  /-- The arguments decide the type arguments of this declaration, which are open in the types until then. -/
  infers : Option Inferred := none
  /-- Of the arguments that are given, those whose places are open until then. -/
  told   : List Told := []
  /-- Some arguments can still bring inputs of their own. -/
  looking : Bool := false
  /-- What was open and is put in already, as the arguments have told just what it is (`Infer.settle`). -/
  exact  : Subst SigNames := []
  /-- Open types solved by SCC fixing during glance (`Infer.solveOpens`). -/
  solved : Subst SigNames := []
  /-- Open types whose inputs disagreed during glance, to report once on the final pass. -/
  conflicts : List (Nat × UInt32 × List Shape) := []
  /-- Open types blocked by an error in a non-circular argument during glance. -/
  blocked : List (Nat × Reason) := []
  /-- Arguments whose glance has already completed. -/
  glanced : List UInt32 := []
  /-- Circular lambdas glanced with open parameter types. -/
  circular : List UInt32 := []
  /-- Position upper-bound hints collected from operators and strict conditions (§3.5.4 point 2). -/
  hints : List (Nat × Ty) := []
  /-- The glance pass finished; final-pass defaults must not leak into peers (§3.5.4 point 4). -/
  frozen : Bool := false
  /-- Each argument has the type that it has by itself, also a literal: `len([1, 2])`. -/
  alone  : Bool := false
  /-- By the places of the arguments. -/
  meant  : List (Nat × Meant) := []
  /-- The arguments are the items of the one array that is written in the call (§3.2.4). -/
  items  : Bool := false
  /-- Where it says that a type cannot do what is asked of it. -/
  spot   : CoreK.Spot := .node 0
  deriving Inhabited

/-- The arguments keep the form that they have until a signature is chosen for them. -/
def Callee.open_ (k : Callee) : Bool := k.waits && !k.alone

/-- What the `i`-th argument is for, or the one with this name. -/
def Callee.param (c : Callee) (i : Nat) (name : Option NameId := none) : Option View :=
  match name with
  | none => c.params[i]?.or c.rest
  | some x => ((c.fields.findIdx? (·.1 == x)).bind (c.params[·]?)).or ((c.sets.lookup x).map (·.type))

/-- Keep the parameters open for nested calls that can supply their own types. -/
def Callee.put (c : Callee) (σ : Subst SigNames) : Callee :=
  { c with
    result := c.result.subst σ
    told := c.told.map fun t => { t with place := t.place.subst σ, after := t.after.map (·.subst σ) }
    exact := c.exact ++ σ }

def Callee.knownSubst (c : Callee) : Subst SigNames := c.exact ++ c.solved

def Callee.putSolved (c : Callee) (σ : Subst SigNames) : Callee :=
  if σ.isEmpty then c else
    { c with
      result := c.result.subst σ
      told := c.told.map fun t => { t with place := t.place.subst σ, after := t.after.map (·.subst σ) }
      solved := c.solved ++ σ }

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

namespace Read

/-- Where the value of a name comes from. A property may return a copy of a packed array, which matters when checking an
assignment through it. -/
inductive Source : View → Type where
  | runtime {t : View} : Source t
  | variable_ {t : View} (slot : FieldRef) : Source t
  | self {t : View} : Source t
  | local_ {t : View} (x : LocalId) : Source t
  | field {t : View} (s : DeclId) (x : NameId) : Source t
  | case {t : View} : Source t
  | constant {t : View} (v : ConstVal) : Source t
  /-- Read the host value directly at runtime. A supplied value is for folding. -/
  | free {t : View} (f : Form [] t.ty) (known : Option ConstVal := none) : Source t
  /-- A component such as `position.x`. The update produces a new enclosing value. -/
  | component {t : View} {R : Ty} (read : Form [R] t.ty) (write : Form [R, t.ty] R) : Source t
  /-- Reading `Node.owner` uses the promise on the receiver. A write uses the original property. -/
  | nodeOwner {t : View} (p : Front.Check.Program.HostProp)
      (read : Form [.cls (.engine Front.Word.Node) []] t.ty) : Source t
  /-- The name stands for a function or a type, and that is taken for a value (`Read.asValue`). -/
  | itself {t : View} : Source t
  | function {t : View} (fn : Front.FuncUse) : Source t
  /-- A function of the engine, called with the receiver first where it has one. There is a call for each number of arguments,
  the least first. -/
  | method {t : View} (which : Front.Check.Program.Identity) (calls : List Choice.Candidate) : Source t
  /-- A method of a value, or a function of the language or the engine. Each time that it is taken it is another function, which
  keeps `kept`: the value before the dot, and what `extra` tells of (§4.2.3 point 2). There is a call for each number of arguments,
  the least first, which takes these before them. -/
  | operation {t : View} (kept : List Ty) (extra : Option Builtin.Extra) (calls : List Choice.Candidate) : Source t
  /-- The same for a method of the struct `on`. -/
  | structMethod {t : View} (on : Ty) (fn : Front.FuncUse) : Source t
  /-- `C.new` of a script's class, with the signature that it has by itself. -/
  | maker {t : View} (cls : DeclId) (args : List Ty) (sig : FuncSig) : Source t
  /-- The resource of a class, and what it is as a constant. -/
  | script {t : View} (cls : DeclId) (known : ConstVal) : Source t

/-- What the read of a name finds, before tests have shown more of it. -/
structure Found where
  type  : View
  source : Source type := .runtime
  trace : Trace := {}
  /-- The accessor reads this backing slot here. A simple assignment does not read it. -/
  backingRead : Option DeclId := none

end Read

/-- Whether the type of a value already proves what `is` or `as` asks of it. -/
inductive Probe where
  | sure
  | possible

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

/-- A point where paths meet. The syntax determines the incoming paths,
including unreachable ones. Flow facts determine which are live. -/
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
  /-- Its place has made a value of this type of it. -/
  | made (m : Became)
  deriving Inhabited

def Got.type : Got → Known View
  | .no r => .error r
  | .val t => .ok t
  -- Whoever wants the type has it decided first (`Step.resolve`).
  | .waits _ => .error (.syntax 0xFFFFFFFF)
  | .made m => .ok m.type

def Got.known : Got → Known Got
  | .no r => .error r
  | g => .ok g

/-- The type that the value has by itself, before its place makes another of it. None if it waits for that place. -/
def Got.own : Got → Option View
  | .val t | .waits (.val _ t _) | .made ⟨.val _ t _, _, _⟩ => some t
  | _ => none

/-- The work at entry to one round (§3.7.3). A view test runs only when
the loop reaches the item, even if all the inputs are already available. -/
inductive ItemStep where
  | same
  | convert {s t : Ty} (how : How s t)
  | test (sure ours : Bool)
  | receive {t : Ty} (how : Form [.variant] t)

inductive IterItems : List Shape → Type where
  | nil : IterItems []
  | cons {s : Shape} {t : Ty} {ss : List Shape} (take : Build s t) (step : ItemStep) (rest : IterItems ss) :
      IterItems (s :: ss)

structure IterCall (wants : Ty) where
  owner : DeclId
  fn    : Front.FuncUse
  param : Ty
  pass  : Form [wants] param

structure Column (d k : Ty) where
  item : Ty
  snapshot : Form [d] (.array item)
  read : Form [.array item, .builtin .int] k

/-- How a `for` loop obtains its items. The checker chooses the two operations
of an indexed source together, and keeps the conversions of a literal. -/
inductive IterSource where
  | range
  | count
  | indexed {box elem : Ty} (size : Form [box] (.builtin .int)) (read : Form [box, .builtin .int] elem)
  | keys {box k : Ty} (source : Column box k)
  | literal {ss : List Shape} (items : IterItems ss)
  | custom (init next : IterCall (.builtin .bareArray)) (get : IterCall .variant)

structure Iteration where
  source : IterSource
  type : View
  step : ItemStep := .same

/-- How a pattern tests the value at its position (§3.8, §4.5.3). The source supplies
the order of the parts, the presence of `..` and the names to bind. -/
inductive PatternTest where
  | equal {subject value : Ty} (op : Form [subject, value] (.builtin .bool))
  | empty {subject : Ty} (op : Form [subject] (.builtin .bool))
  | tag (which : Match.Tag) (part : Option View)
  /-- The types in declaration order and, for each written part in order, its place in that list. -/
  | fields (which : Match.Tag) (parts : List View) (indices : List Nat)
  | array (item : View)
  | dict (key value : View)

inductive Tried where
  | shape (s : Shape)
  | plan {ps : List Ty} {ret : Ty} (exit : Form ps ret) (always : Bool)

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
  /-- The `i`-th operation of the node, in the order in which they run: those of `a + b - c` share one node. A subscript, a
  key behind a dot, a call and what has one operator have only the first. -/
  | chosen (n : UInt32) (i : Nat)
  /-- Read and write operations for an indexed assignment. -/
  | element (n : UInt32)
  | absence (n : UInt32)
  | iteration (n : UInt32)
  | pattern (n : UInt32)
  | tried (n : UInt32)
  /-- Of a name or a member that is a value: the type that it is read as, by what tests have shown of it. It stays
  when the place of the node wants another one (`type`). -/
  | read (n : UInt32)
  /-- Of a name or a member: what its read has found. None if it stands for no value there. -/
  | found (n : UInt32)
  /-- Of a type behind `is` or `as`: how the value before it is tested. None if it can never be one, which is an error. -/
  | probe (n : UInt32)
  /-- Of a condition: whether it can hold where it stands, and whether it can fail (§3.7.1 point 5). -/
  | outcome (n : UInt32)
  /-- The declared type of a local, the value of a local constant, and the type that
  it names, if it is an alias (§2.3). -/
  | declared (x : LocalId)
  | constant (x : LocalId)
  | alias (x : LocalId)
  /-- The local is declared without a value, and its type has none for it: an assignment gives it the first one. -/
  | late (x : LocalId)
  /-- Of the current flow. -/
  | now (k : FlowKey)
  /-- What the source alone decides, so it is always known. -/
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
  | .type _ | .read _ | .declared _ => View
  | .outcome _ => Bool × Bool
  | .got _ => Got
  | .worth _ => Worth
  | .trace _ => Trace
  | .path _ => Option Path
  | .goal _ => Option View
  | .thing _ => Thing
  | .callee _ => Callee
  | .chosen .. => Chosen
  | .element _ => Option Element
  | .absence _ => Option Absence
  | .iteration _ => Iteration
  | .pattern _ => PatternTest
  | .tried _ => Option Tried
  | .found _ => Option Read.Found
  | .probe _ => Option Probe
  | .constant _ => Worth
  | .alias _ => Option Front.Named
  | .late _ => Bool
  | .now k => k.Val
  | .locals => Array LocalDecl
  | .named _ => List LocalId

/-! ## The state -/

/-- Until a node has been checked it has no value. The file number stands for no file. -/
@[expose] def unset {α : Type} : Known α := .error (.syntax 0xFFFFFFFF)

structure Local where
  decl     : LocalDecl
  type     : Known View
  constant : Known Worth
  alias    : Known (Option Front.Named)
  late     : Known Bool := .ok false
  deriving Inhabited

/-- The declarations inside a checked lambda. Their numbers are local to its body:
another lambda can put a different parameter at the same number. -/
structure LambdaScope where
  body     : Syntax.Block
  defaults : List (Option Syntax.Expr) := []
  self     : Option LocalId := none
  first    : LocalId
  locals   : Array Local

/-- Build the saved arguments once. Their conversions depend on how many
arguments the eventual call supplies (§3.3 point 4). -/
structure BoundCall where
  fn     : Ty
  sig    : FuncSig
  type   : View
  shapes : List Shape
  kept   : List Ty
  build  : Choice.Builds shapes kept
  lands  : List (List Choice.ItemConversion)

inductive Nested where
  | lambda (scope : LambdaScope)
  | bind (call : BoundCall)

structure Slot where
  nested : Option Nested := none
  got    : Got := .no (.syntax 0xFFFFFFFF)
  worth  : Known Worth := unset
  trace  : Known Trace := .ok {}
  path   : Known (Option Path) := .ok none
  goal   : Known (Option View) := .ok none
  /-- A signal lookup supplies parameter types but no call length for `bind` (§3.4.1). -/
  prefixOnly : Bool := false
  thing  : Known Thing := unset
  callee : Known Callee := unset
  read   : Known View := unset
  outcome : Known (Bool × Bool) := unset
  chosen : Array (Known Chosen) := #[]
  found  : Known (Option Read.Found) := unset
  probe  : Known (Option Probe) := unset
  element : Known (Option Element) := .ok none
  absence : Known (Option Absence) := .ok none
  iteration : Known Iteration := unset
  pattern : Known PatternTest := unset
  tried   : Known (Option Tried) := .ok none
  solved  : Option (Subst SigNames × Subst SigNames × List (Nat × UInt32 × List Shape) × List (Nat × Reason)) := none
  glanced : Bool := false
  /-- The types that it can still have while it waits for an open one, as `[int, float]` for `acc + 1` (§3.5.4 point 2). -/
  choices : List Ty := []

instance : Inhabited Slot := ⟨{}⟩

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

@[expose, inline] def local_ (f : Flow) (x : LocalId) : Now := f.now.getD x ⟨unset, unset⟩
@[expose, inline] def seen (f : Flow) (p : Path) : Option Seen := f.shown.find? (·.path == p)

/-- All that a judge can learn from a flow. -/
@[expose] def at_ (f : Flow) : (k : FlowKey) → Known k.Val
  | .live => f.live
  | .empty x => (f.local_ x).empty
  | .held x => (f.local_ x).held
  | .shown p => match f.seen p with | some x => x.what | none => f.rest
  | .rest => f.rest

end Flow

/-- What a single round takes for a fact that its loop can change. -/
inductive Guess where
  | entry
  | bare
  | unknown (why : Reason)

inductive Rounds where
  | retries (left : Nat)
  | once (guess : Guess)

structure St where
  slots   : Array Slot := #[]
  locals  : Array Local := #[]
  /-- The locals that a name can mean, the inner ones first in each. -/
  names   : Std.HashMap NameId (List LocalId) := {}
  flow    : Flow := {}
  /-- The ways that have not met yet, the last one first. -/
  exits   : List (Way × Flow) := []
  reports : List Diag := []
  /-- How the loops inside of a loop are checked. -/
  rounds  : Option Rounds := none
  /-- A nested connection cannot be part of a constant flag. Look ahead only once. -/
  readingFlags : Bool := false
  deriving Inhabited

namespace St

def left (s : St) : Nat :=
  match s.rounds with
  | some (.retries n) => n
  | _ => 0

@[inline] def slot (s : St) (n : UInt32) : Slot := s.slots.getD n.toNat default
@[expose, inline] def «local» (s : St) (x : LocalId) : Local := s.locals.getD x ⟨default, unset, unset, unset, unset⟩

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
  | .chosen n i => (s.slot n).chosen.getD i unset
  | .element n => (s.slot n).element
  | .absence n => (s.slot n).absence
  | .iteration n => (s.slot n).iteration
  | .pattern n => (s.slot n).pattern
  | .tried n => (s.slot n).tried
  | .found n => (s.slot n).found
  | .probe n => (s.slot n).probe
  | .read n => (s.slot n).read
  | .outcome n => (s.slot n).outcome
  | .declared x => (s.local x).type
  | .constant x => (s.local x).constant
  | .alias x => (s.local x).alias
  | .late x => (s.local x).late
  | .now k => s.flow.at_ k
  | .locals => .ok (s.locals.map (·.decl))
  | .named n => .ok (s.names.getD n [])

end St

@[inline] def St.say (s : St) (ds : List Diag) : St :=
  match ds with
  | [] => s
  | ds => { s with reports := ds ++ s.reports }

theorem St.say_eq (s : St) (ds : List Diag) : s.say ds = { s with reports := ds ++ s.reports } := by
  cases ds <;> rfl

/-! ## Looking -/

/-- What the state knows under a key. -/
@[inline] def look (k : Key) : Judge St k.Val := .look (·.at_ k)

/-- `Walk.ofScript` resolved the preload at `n` to a script type. -/
def preloadedType (n : UInt32) : Judge St Bool :=
  .look fun s => .ok ((s.slot n).thing matches .ok (.type _))

/-- What no part does yet, by the name of the part in tests/front/parts.txt. A missing check is a compiler error,
so an incomplete result cannot pass as a successful check. -/
def unwritten {α : Type} (part : String) (at_ : Place) : Judge St α := .refuse (.internal s!"{part}: not written yet") at_

/-- What the facts alone decide. -/
@[inline] def ofFacts {σ α : Type} (f : DeclView → α) (_ : ∀ v w, v.fact = w.fact → f v = f w) :
    Judge σ α where
  run v _ := (.ok (f v), [])

/-! ## Steps -/

structure Step where
  run : DeclView → St → St

namespace Step

def stay : Step := ⟨fun _ s => s⟩

@[inline] def seq (m n : Step) : Step where
  run v s := n.run v (m.run v s)

/-- One after the other, for a list of any length. -/
def each : List Step → Step
  | [] => stay
  | m :: ms => m.seq (each ms)

/-- What the judge reports, and nothing else. -/
def report (j : Judge St Unit) : Step where
  run v s := s.say (j.run v s).2

/-- What the judge finds, or why it finds nothing, goes into the state. -/
@[inline] def put {α : Type} (j : Judge St α) (f : Known α → St → St) : Step where
  run v s := let (x, ds) := j.run v s; (f x s).say ds

@[inline] def on {α : Type} (f : St → α) (k : α → Step) : Step where
  run v s := (k (f s)).run v s

/-- By a fact. -/
@[inline] def byFact (f : Front.Fact) (k : f.Ans → Step) : Step where
  run v s := (k (v.fact f)).run v s

/-! ### Flow -/

/-- Replace the flow, keeping the rest of the state. -/
@[inline] def _root_.Check.St.withFlow (s : St) (f : Flow) : St := { s with flow := f }

end Step

/-! ### Ways -/

/-- The ways to `w` are taken out of the state. -/
@[inline] def St.without (s : St) (w : Way) : St := { s with exits := s.exits.filter (·.1 != w) }

namespace Step

/-- `live` where `also` holds too. -/
def both : Known Bool → Known Bool → Known Bool
  | .ok false, _ | _, .ok false => .ok false
  | .ok true, b => b
  | a, .ok true => a
  | .error r, _ => .error r

/-- The flow goes on as it is, but only if `live` holds too. -/
@[inline] def _root_.Check.Flow.only (f : Flow) (live : Known Bool) : Flow := { f with live := both f.live live }

/-- A way to `w` from here, if `live` holds too, with what `more` adds to the flow. -/
@[inline] def _root_.Check.St.way (s : St) (w : Way) (live : Known Bool) (more : Flow → Flow) : St :=
  { s with exits := (w, more (s.flow.only live)) :: s.exits }

/-- The flow leaves to `w`. Nothing reaches what stands behind this, and it is checked with what
was known here (§3.7.1 point 5). -/
def leave (w : Way) : Step where
  run _ s :=
    let s := s.way w (.ok true) id
    s.withFlow (s.flow.only (.ok false))

/-- After the block, merge the paths that reach `w`. -/
@[inline] def region (w : Way) (f : DeclView → St → List Flow → Flow)
    (m : Step) : Step where
  run v s :=
    let s := m.run v s
    let after := s.without w
    after.withFlow (f v after (s.to w))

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
  | .made m => originOf m.type x.trace
  | _ => unset

namespace Step

/-- Record the type of a node or the shape that still needs a target type. -/
def record (n : UInt32) (j : Judge St Got) : Step :=
  put j (fun x s => s.put n { s.slot n with got := match x with
    | .ok g => g
    | .error r => .no r })

def typed (n : UInt32) (j : Judge St View) : Step := record n (.val <$> j)

/-- The place of the node `n` wants a value of this type, or has no wish. -/
@[inline] def want (n : UInt32) (k : Judge St (Option View)) (prefixOnly := false) : Step :=
  put k (fun x s => s.put n { s.slot n with goal := x, prefixOnly })

def inheritGoal (n outer : UInt32) : Step where
  run _ s :=
    let from_ := s.slot outer
    s.put n { s.slot n with goal := from_.goal, prefixOnly := from_.prefixOnly }

/-- What `n` is worth as a constant (§3.6.3). -/
@[inline] def worth (n : UInt32) (k : Judge St Worth) : Step :=
  put k (fun x s => s.put n { s.slot n with worth := x })

/-- What is known of the value of `n` beside its type. -/
@[inline] def trace (n : UInt32) (k : Judge St Trace) : Step :=
  put k (fun x s => s.put n { s.slot n with trace := x })

/-- Where the value of `n` stands. -/
@[inline] def path (n : UInt32) (k : Judge St (Option Path)) : Step :=
  put k (fun x s => s.put n { s.slot n with path := x })

/-- The name or link `n` stands for this. Its value, if it has one, is under `Key.got`. -/
@[inline] def means (n : UInt32) (k : Judge St Thing) : Step :=
  put k (fun x s => s.put n { s.slot n with thing := x })

/-- The call `n` goes to this. -/
@[inline] def calls (n : UInt32) (k : Judge St Callee) : Step :=
  put k (fun x s => s.put n { s.slot n with callee := x })

/-- The value before the type that is written at `n` is tested for it so. -/
@[inline] def probes (n : UInt32) (k : Judge St (Option Probe)) : Step :=
  put k (fun x s => s.put n { s.slot n with probe := x })

/-- A value with the type `a` is what its place wants. One of `void` is none. -/
def fits (a : View) : Option View → Bool
  | none => a ≠ .void
  | some t => a = t ∧ a ≠ .void

/-- What the node contributes to a larger literal or to overload resolution. -/
def shape (n : UInt32) : Judge St Shape := do
  match ← look (.got n) with
  | .no r => .stop r
  | .waits s => return s
  | .val t => value t
  | .made m => value m.type
where
  value (t : View) : Judge St Shape := do
    let o ← Judge.look (fun s : St => (s.slot n).origin)
    return .val n t o

/-- What the reached ones of `es` give to the result of their lambda, which is inferred. -/
def given (es : List Syntax.Exit) : Judge St (List Shape) :=
  return (← es.mapM fun
    | .return_ n e => do if (← look (.goal n)).isSome then some <$> shape e else return none
    | .try_ n => do match ← look (.tried n) with | some (.shape s) => return some s | _ => return none).filterMap id

/-- Check against a requested type. Without one the expression needs a type of its own. -/
def resolve (n : UInt32) (k : Shape → Option View → Judge St Became) : Judge St Became := do
  let g ← look (.got n)
  let goal ← look (.goal n)
  match g with
  | .val a => if fits a goal then return ⟨.val n a {}, a, .val .same⟩
  | .made m => if fits m.type goal then return m
  | _ => pure ()
  k (← shape n) goal

def mark (n : UInt32) : Step := record n (.waits <$> shape n)

def nothing (n : UInt32) : Step := record n (pure (.waits (.none n)))

/-- All that is known of the node `e` is known of `n` too: `(e)`. What its place wants stays. -/
def same (n e : UInt32) : Step where
  run _ s := s.put n { s.slot e with goal := (s.slot n).goal, prefixOnly := (s.slot n).prefixOnly }

def array (n : UInt32) (es : List UInt32) : Step :=
  record n do return .waits (.array n (← es.mapM shape))

def dict (n : UInt32) (ks vs : List UInt32) : Step :=
  record n do return .waits (.dict n (← ks.mapM shape) (← vs.mapM shape))

def absence (n : UInt32) (j : Judge St Absence) : Step :=
  put j fun x s => s.put n { s.slot n with absence := x.map some }

def tried (n : UInt32) (j : Judge St (Option Tried)) : Step :=
  put j fun x s => s.put n { s.slot n with tried := x }

/-- What the value at `n` can still be, while it waits for an open type. The reason names the node that waits, so a local has
the choices of its first value. -/
def _root_.Check.St.choices (s : St) (n : UInt32) : List Ty :=
  match (s.slot n).got with
  | .no (.syntax m) => (s.slot m).choices
  | _ => []

/-- An arm that waits, beside one that may have a type: the value at `n`, without what it is. -/
def _root_.Check.Shape.waiting (n : UInt32) : Shape := .val n (.param ⟨⟨0xFFFFFFFE, 0xFFFFFFFF⟩, 0⟩) {}

/-- Record a position upper-bound hint on an enclosing call's open variable (§3.5.4 point 2). -/
def _root_.Check.St.hintOpen (s : St) (n : UInt32) (t : Ty) : St :=
  let open? := match (s.slot n).got with
    | .val u => match u.ty with | .param ⟨⟨0xFFFFFFFE, m⟩, j⟩ => some (m, j) | _ => none
    | .made b => match b.type.ty with | .param ⟨⟨0xFFFFFFFE, m⟩, j⟩ => some (m, j) | _ => none
    | _ => none
  match open? with
  | none => s
  | some (m, j) => match (s.slot m).callee with
    | .ok k =>
      if k.hints.any fun (i, u) => i == j && u == t then s
      else s.put m { s.slot m with callee := .ok { k with hints := (j, t) :: k.hints } }
    | .error _ => s

def hintOpen (n : UInt32) (t : Ty) : Step where
  run _ s := s.hintOpen n t

/-- The `i`-th operation of the node `n` is this. -/
def chooses (n : UInt32) (i : Nat) (j : Judge St Chosen) : Step :=
  put j fun x s => s.put n { s.slot n with chosen := (s.slot n).chosen.put i x unset }

/-- Select the `i`-th operation of the node `n`, on operands of these shapes. Its result is that of `n` so far. -/
def operation (n : UInt32) (i : Nat) (operands : Judge St (List Shape)) (k : (ss : List Shape) → Judge St ((t : View) × Operator.Use ss t)) : Step :=
  (chooses n i do
    let ss ← operands
    let ⟨t, use⟩ ← k ss
    return ⟨ss, t, use⟩).seq (typed n do return (← look (.chosen n i)).type)

/-- The same, once the nodes `ns` all have a type or a literal shape. -/
def parts (n : UInt32) (i : Nat) (ns : List UInt32) (k : (ss : List Shape) → Judge St ((t : View) × Operator.Use ss t)) : Step :=
  operation n i (ns.mapM shape) k

end Step

end Check
