import Front.Check.Form
import Front.Place
import Front.Naming
import Front.Scene.Model

/- The input and output of whole-project checking. Emission consumes the checked
classes, bodies and external bindings without a source tree or declaration view. -/

namespace Front.Check.Program
open Types

/-! ## The input -/

structure Source where
  /-- The full `res://` path. -/
  path  : String
  bytes : ByteArray

/-- The project as it was at one moment. The `i`-th script is the file `i + 1`, as file 0 is the prelude. -/
structure Snapshot where
  debug   : Bool
  scripts : List Source
  /-- The project beside its scripts, whose files have the numbers behind those of the scripts. None where nobody has
  supplied it, which says nothing of what is there. -/
  world   : Option Scene.World := none

/-! ## What a body does -/

/-- A local of a body: a parameter, a variable, or a value that the checker keeps. They are numbered by their
places in `Body.vars`. -/
abbrev VarId := Nat

structure Var where
  name : String
  type : Ty

/-- An operation that was chosen. It can convert an operand itself. Any other conversion is an operation of its own,
so that the operands have the types that it wants. -/
structure Op where
  {wants : List Ty}
  {gives : Ty}
  form : Check.Form wants gives
  /-- A method can run other script code even if its result is a primitive value. -/
  method : Bool := false

/-- A property of the engine as its class declares it, with the methods by which the engine reaches it. -/
structure HostProp where
  /-- The class of the engine that declares it. -/
  owner : NameId
  name  : NameId
  read  : Ty
  /-- The type of what is written. None if nothing can be. -/
  write : Option Ty
  get   : Option NameId
  set   : Option NameId
  index : Option Int32
  deriving DecidableEq

namespace HostProp

/-- A property with an index passes that index immediately after the receiver.
All reads, including those used to write a copy back, use the same operation. -/
def getter {Γ : List Ty} (p : HostProp) (on : Check.Form Γ (.cls (.engine p.owner) [])) :
    Option (Check.Form Γ p.read) := do
  let call := Check.Builtin.Host.call p.owner (← p.get)
  return match p.index with
    | none => .row ⟨call⟩ (.cons on .nil)
    | some i => .row ⟨call⟩ (.cons on (.cons (.int i.toInt64) .nil))

def setter {Γ : List Ty} {t : Ty} (p : HostProp) (on : Check.Form Γ (.cls (.engine p.owner) [])) (v : Check.Form Γ t) :
    Option (Check.Form Γ .void) := do
  if p.write != some t then none else
  let call := Check.Builtin.Host.call p.owner (← p.set)
  return match p.index with
    | none => .row ⟨call⟩ (.cons on (.cons v .nil))
    | some i => .row ⟨call⟩ (.cons on (.cons (.int i.toInt64) (.cons v .nil)))

end HostProp

/-- What an object has under a name, where a value is read and written. -/
inductive Slot where
  /-- The variable `d`, which the class `owner` declares, as others see it: its accessor, or its storage where it has none
  for that direction (§2.2 point 4). -/
  | member (owner d : DeclId)
  /-- The storage of that variable itself, for its first value and for its own accessors. -/
  | backing (owner d : DeclId)
  /-- The property `d` that the interface `owner` asks for. What does it, the class of the object says. -/
  | asked (owner d : DeclId)
  | prop (p : HostProp)
  deriving DecidableEq

mutual

/-- The object that a step is about. -/
inductive Recv where
  /-- The one whose code this is, with nothing written that counts a reference to it (§4.3.1 point 3). -/
  | self
  /-- The value of `e`, a class or an interface, perhaps one below that which declares what is used of it. It is
  evaluated before the rest of the step and held to its end. -/
  | on (e : Exp)

/-- What a call goes to. `d` is the function that the call sees, whose signature the arguments and the result have, and
`owner` the class or interface that declares it. -/
inductive Target where
  /-- The nearest implementation from the class on that the object really is of: `x.m()`, `self.m()` and `m()`. -/
  | dispatch (on : Recv) (owner d : DeclId)
  /-- `d` itself, on `self` and the binding of this code: `super.m()`. -/
  | super (owner d : DeclId)
  /-- The static function `d` itself, once its class has been set up: `C.m()`, and `super.m()`. -/
  | static (owner d : DeclId)
  /-- The nearest static function from the class on that the object really is of, which is found by its binding, behind the
  arguments: `x.m()`, and `m()` in the code of an object. Then the class that declares it is set up. It gets no object
  (§2.6.3 point 2). -/
  | chosen (on : Recv) (owner d : DeclId)

/-- What holds a value. -/
inductive Cell where
  | of (on : Recv) (x : Slot)
  /-- The static variable `d` of the class `owner`, once that has been set up: as `Slot.member`, or its storage itself. -/
  | static (owner d : DeclId)
  | backing (owner d : DeclId)
  /-- The object that the autoload of this name is now (§6.6.2), and the one that the engine has by the name of its class.
  Nothing writes these. -/
  | autoload (name : NameId)
  | singleton (cls : NameId)

/-- An expression, whose operands are evaluated from left to right. -/
inductive Exp where
  /-- A literal, at a type that it has without a conversion. -/
  | const (type : Ty) (value : ConstVal)
  | var (x : VarId) (type : Ty)
  /-- `self` as a value, which counts as any other (§4.3.1 point 3). -/
  | self (at_ : Out.Place) (type : Ty)
  | read (at_ : Out.Place) (from_ : Cell) (type : Ty)
  /-- `args` have the types `op.wants`. -/
  | op (at_ : Out.Place) (op : Op) (args : List Exp)
  /-- `args` are those that the source gives, as the types of the parameters that the call sees. One that is left out is not
  among them, and `None` that is written is: whoever is called has the defaults (§4.1.1 point 1). -/
  | call (at_ : Out.Place) (to : Target) (args : List Exp) (type : Ty)
  /-- `C.new(args, x = e)`: first `args` and `sets` are evaluated, then the object is made and gets what `sets` say
  (§5.1.2 point 2). `args` are for the nearest `_init` above `cls`, as those of a call. -/
  | new (at_ : Out.Place) (cls : DeclId) (args : List Exp) (sets : List Given) (type : Ty)
  /-- `yes if cond else no`. `a and b` is `b if a else false`. -/
  | pick (cond yes no : Exp) (type : Ty)
  /-- What is inside of `e` under the layers of `Option` that `type` does not have. Tests have shown that it is there
  (§3.7.1), so this is no conversion and cannot fail. -/
  | shown (type : Ty) (e : Exp)
  /-- `first`, whose value nobody wants, and then `last`: `x.LIMIT`. -/
  | after (first last : Exp)

/-- `x = e` among the arguments of `new`, at the name of `x`. -/
inductive Given where
  | mk (at_ : Out.Place) (x : Slot) (e : Exp)

end

def Exp.type : Exp → Ty
  | .const t _ | .var _ t | .self _ t | .read _ _ t | .call _ _ _ t | .new _ _ _ _ t | .pick _ _ _ t | .shown t _ => t
  | .op _ o _ => o.gives
  | .after _ e => e.type

/-- A list of statements has only what can be reached (§3.7.1 point 5): nothing stands behind one that leaves
(`Stm.leaves`), and what a condition rules out is empty. -/
inductive Stm where
  /-- Evaluates it and drops its value, if it has one. -/
  | run (e : Exp)
  /-- Declares the local `x`, which lives up to the end of the list that this stands in. -/
  | bind (x : VarId) (e : Exp)
  | set (x : VarId) (e : Exp)
  /-- Evaluates `e`, then the object of `to`, and writes the value there (§4.3.2 point 1). -/
  | store (at_ : Out.Place) (to : Cell) (e : Exp)
  /-- What they bind ends with them: the parts of one statement. -/
  | block (body : List Stm)
  /-- `known`: the check has found that the condition comes out only so. It is evaluated all the same. -/
  | if_ (cond : Exp) (known : Option Bool) (yes no : List Stm)
  | while_ (cond : Exp) (known : Option Bool) (body : List Stm)
  | break_
  | continue_
  /-- None where the function gives nothing. -/
  | return_ (e : Option Exp)

mutual

/-- The locals that it assigns. -/
def Stm.sets : Stm → List VarId
  | .set x _ => [x]
  | .block ss | .while_ _ _ ss => setsIn ss
  | .if_ _ _ a b => setsIn a ++ setsIn b
  | _ => []

def setsIn : List Stm → List VarId
  | [] => []
  | s :: ss => Stm.sets s ++ setsIn ss

end

mutual

/-- It can end the loop around it. -/
def Stm.breaks : Stm → Bool
  | .break_ => true
  | .block ss => breaksIn ss
  | .if_ _ _ yes no => breaksIn yes || breaksIn no
  | _ => false

def breaksIn : List Stm → Bool
  | [] => false
  | s :: ss => s.breaks || breaksIn ss

end

mutual

/-- Nothing gets behind it. -/
def Stm.leaves : Stm → Bool
  | .break_ | .continue_ | .return_ _ => true
  | .block ss => leavesIn ss
  | .if_ _ known yes no => (known == some false || leavesIn yes) && (known == some true || leavesIn no)
  | .while_ _ known body => known == some true && !breaksIn body
  | _ => false

def leavesIn : List Stm → Bool
  | [] => false
  | s :: ss => s.leaves || leavesIn ss

end

inductive Code where
  /-- An initial value, or the default of a parameter, at the type of what it is for. The parameters before that one are the
  first of `Body.vars`. -/
  | value (e : Exp)
  /-- A function, or an accessor. Its parameters are the first of `Body.vars`. If `result` is not `void`, nothing gets to the end of
  `body` (`leavesIn`). -/
  | block (result : Ty) (body : List Stm)

structure Body where
  id   : BodyId
  vars : List Var
  code : Code

/-! ## What a class is made of -/

/-- What the source gives a variable for the read or the write of it, in place of its storage (§2.2 point 4). -/
inductive Through where
  /-- Code that is written out with the variable. -/
  | code
  /-- The function of this name that the class has. -/
  | func (name : String)
  deriving DecidableEq

/-- How a field receives its initial value. A delayed initializer runs at ready. -/
inductive Initial where
  | empty
  | written
  | ready
  /-- The owner supplies an implicit value body. Other files need only the field type. -/
  | default

structure Member where
  decl  : DeclId
  name  : String
  type  : Ty
  getter : Option Through := none
  setter : Option Through := none
  /-- Where its first value comes from. Both explicit and implicit values use `Role.init`. -/
  first : Initial
  /-- The class that declares it asks for a value (`Check.asks`): its slot has to be full when an object is handed over (§5.1.2
  point 2). A class below can ask for one too (`Class.needs`). -/
  required : Bool
  /-- The host can read and write it by its name (§6.3.1): it is marked `@reflect`, or exported. -/
  reflect : Bool

/-- What a call passes, and what it gets. -/
structure Sig where
  /-- Of the parameters in their order, without the variadic tail. -/
  params : List Ty
  /-- A call gives so many of them at least. The grammar has those that can be left out behind the others. -/
  least  : Nat
  /-- Of one argument in the variadic tail. -/
  rest   : Option Ty
  /-- Of an `async` function, what it completes with. -/
  result : Ty
  async  : Bool
  deriving DecidableEq

inductive FuncKind where
  | method
  | static
  /-- `_init` and `_static_init`, which every class has for itself (§2.2 point 2). -/
  | init
  | staticInit
  deriving DecidableEq

/-- A function of a class, or a method that an interface asks for. -/
structure Func extends Sig where
  decl : DeclId
  name : String
  kind : FuncKind
  /-- Not so where it is `@abstract`, and in an interface. -/
  body : Bool
  /-- The host calls it by its name, and that begins here: it is marked `@reflect`, or it is the first one of the scripts'
  classes that overrides this virtual method of the engine. One that overrides it further down, unmarked, is called
  through this one (§6.3.1). -/
  hosted : Bool

/-- The host calls that of each class by itself, and not only the nearest one (§6.3.2 point 3). -/
def Func.layered (f : Func) : Bool := f.kind == .method && f.name == "_notification"

/-- A call by the object can go to one below. So it has a slot (`SlotName.call`), in the class or interface that declares it. -/
def Func.slotted (f : Func) : Bool := f.kind == .method || f.kind == .static

/-- How a function answers for a declaration with another signature (§2.6.3 point 2). Each operation has one operand. There
is none where the two types are the same. -/
structure Adapt where
  /-- For each parameter of the declaration that is asked: from its type to what the function takes there. -/
  params : List (Option Op)
  /-- From what the function gives to what the declaration does. -/
  result : Option Op

/-- What the objects of a class have in a slot. -/
structure Fill where
  /-- The function whose slot it is: of this class, of one above it, or of an interface. -/
  asked : DeclId
  /-- The function that runs, of this class or of one above it. -/
  runs  : DeclId
  /-- None if the two have the same signature. -/
  adapt : Option Adapt

/-- A property that an interface asks for (§2.1.3 point 1). It has a slot for the read, and one for the write if it has that. -/
structure Asked where
  decl : DeclId
  name : String
  type : Ty
  /-- Not so where it is `@readonly`. -/
  writes : Bool

/-- What the objects of a class have for such a property (§2.6.3 point 4). -/
structure Serve where
  asked : DeclId
  /-- The variable of a class or the property of the engine, which the read and the write come to. -/
  by_   : Slot
  /-- From what is read there to the type that is asked for. None if the two are the same. -/
  read  : Option Op
  /-- From the type that is asked for to what is written there. -/
  write : Option Op
  /-- The rows by which a program reads and writes it: the storage of the variable, or the engine's methods. -/
  rows  : String × String

/-- A class or an interface of a script. -/
structure Class where
  decl : DeclId
  /-- By which `Sym.text` names it and all that belongs to it. It says nothing of its identity: that is `decl`. -/
  name : TypeName
  /-- Of its file. -/
  path : String
  /-- The class that it stands in. -/
  outer : Option DeclId
  isAbstract : Bool
  /-- The immediate base, absent for an interface. -/
  parent : Option ClassRef
  /-- The source name in run-time diagnostics. -/
  display : String
  /-- Whether the script can be attached to a reference-counted object. -/
  counts : Bool
  /-- The initializer used by both new and host attachment, including an inherited one. -/
  initializer : Option DeclId
  /-- The function that runs after this class initializes its static storage. -/
  startup : Option DeclId
  /-- The interfaces that it names itself. -/
  implements : List DeclId
  /-- Its own, in the order of the source. `members` are the variables of its objects, and `statics` those of the class
  itself, which no object has a slot for. `Member.required` of one of these is about the setup of the class (§5.2.2). -/
  members : List Member
  statics : List Member
  /-- The variables of classes above it whose slots have to be full in its own objects, because an accessor here reads them
  (§2.2 point 4). Objects of those classes, and of others below them, do not need that. -/
  needs   : List Sym := []
  funcs   : List Func
  /-- For each slot above it and of its own that has another answer from this class on than in its base: where it declares the
  name, and where the slot is one of an interface that is not above its base. So the nearest class that has the slot here is
  right for all below it. What has no answer is not here, and then the class is `@abstract`. -/
  fills : List Fill
  /-- The properties that an interface asks for itself. -/
  asks   : List Asked := []
  /-- For each property that an interface above asks for, what has it, by the same rule as `fills`. -/
  serves : List Serve := []
  /-- How the inspector shows and scenes store its exported variables, in the order of the source (§6.5). The host can read
  and write each of them (`Member.reflect`). One that is only marked `@reflect` is not here. -/
  properties : List CoreK.HostProperty
  /-- What the check of other files can see of it, as a text for a fingerprint. The order of the declarations is not in it, and
  of the bodies only which variables the construction leaves without a value. -/
  surface : String

def Class.isIface (c : Class) : Bool := c.parent.isNone

def Class.base (c : Class) : Option DeclId :=
  match c.parent with
  | some (.script d) => some d
  | _ => none

/-- The storage that has to be full when an object of it, or of a class below, is handed over, beside what the classes above it
ask for. -/
def Class.required (c : Class) : List String :=
  (c.needs ++ (c.members.filter (·.required)).map fun m => Sym.of c.name (.member m.name)).map Sym.text

/-- The checked declaration behind a reference from another body. -/
inductive ClassItem where
  | field (m : Member) (static : Bool)
  | func (f : Func)
  | property (p : Asked)

def ClassItem.name : ClassItem → String
  | .field m _ => m.name
  | .func f => f.name
  | .property p => p.name

def ClassItem.static : ClassItem → Bool
  | .field _ s => s
  | .func f => f.kind == .static || f.kind == .staticInit
  | .property _ => false

/-- The classes and interfaces of all scripts whose text could be read. -/
structure Classes where
  all   : Std.HashMap DeclId Class := {}
  /-- Exact references to checked declarations, indexed together with their owners. -/
  items : Std.HashMap DeclId (DeclId × ClassItem) := {}

namespace Classes
variable (cs : Classes)

def find? (d : DeclId) : Option Class := cs.all.get? d

def field? (d : DeclId) : Option Member := do
  let (_, .field m _) ← cs.items.get? d | none
  return m

/-- `c` and the scripts' classes above it, the nearest first. There are no more than there are classes. -/
def line (c : Class) : List Class := go cs.all.size c
where
  go : Nat → Class → List Class
    | 0, c => [c]
    | n + 1, c => c :: ((c.base.bind cs.find?).map (go n)).getD []

/-- The interfaces above `c`, each once: what a class names comes before what its base does, and an interface before its
parents. -/
def ifaces (c : Class) : List Class :=
  ((cs.line c).flatMap (·.implements)).foldl (go cs.all.size) []
where
  go : Nat → List Class → DeclId → List Class
    | 0, seen, _ => seen
    | n + 1, seen, d =>
      if seen.any (·.decl == d) then seen else match cs.find? d with
      | some i => i.implements.foldl (go n) (seen ++ [i])
      | none => seen

/-- The nearest function `name` from `c` upwards. -/
def nearest? (c : Class) (name : String) : Option (Class × Func) :=
  (cs.line c).findSome? fun k => (k.funcs.find? (·.name == name)).map (k, ·)

/-- The functions whose slots the objects of `c` answer for. -/
def asked (c : Class) : List (Class × Func) :=
  (cs.line c ++ cs.ifaces c).flatMap fun k => (k.funcs.filter (·.slotted)).map (k, ·)

/-- The property `d` that an interface asks for, and that interface. -/
def asked? (d : DeclId) : Option Asked := do
  let (_, .property a) ← cs.items.get? d | none
  return a

/-- The variable `name` of the objects of `c`. No other class above it has one of that name (§2.2 point 2). -/
def variable? (c : Class) (name : String) : Option (Class × Member) :=
  (cs.line c).findSome? fun k => (k.members.find? (·.name == name)).map (k, ·)

/-- The properties whose slots the objects of `c` answer for. -/
def demands (c : Class) : List (Class × Asked) := (cs.ifaces c).flatMap fun k => k.asks.map (k, ·)

end Classes

/-! ## Places -/

/-- From 1 on. -/
structure Position where
  line   : UInt32
  column : UInt32
  deriving DecidableEq

/-- A place as every text of the compiler has it. -/
def placeText (path : String) : Option Position → String
  | some at_ => s!"{path}:{at_.line}:{at_.column}"
  | none => path

/-- As every text of the compiler begins. -/
def placed (path : String) (at_ : Option Position) (text : String) : String := s!"{placeText path at_}: {text}"

/-- Words of a file: from the one with the number `first` on, up to and without `stop`. -/
structure Span where
  first : UInt32
  stop  : UInt32
  deriving DecidableEq

/-! ## What the parts give -/

/-- Why there is no program of a file, as the user reads it. -/
structure Problem where
  /-- The compiler does not support it yet, so it says nothing against the source. -/
  unsupported : Bool
  at_  : Option Position
  text : String
  /-- What it is about, where that is known and in the file itself. -/
  span : Option Span := none

/-- A warning or a hint, as the user reads it. It takes no program away (§7.1.2), so it is no `Problem`. -/
structure Notice where
  hint : Bool
  /-- By which `@warning_ignore` knows it. -/
  code : String
  at_  : Option Position
  text : String

/-- What the program of a file is written from. `bodies` has each body of `cls` and `inner` once. -/
structure Checked where
  debug  : Bool
  cls    : Class
  inner  : List Class
  /-- Of all files. The program names what it uses of them by their declarations, and has none of their bodies. -/
  classes : Classes
  bodies : List Body
  /-- The classes and interfaces of other files that the file goes by (`File.uses`). The program has their rows, whether its
  code is in need of them or not. -/
  uses   : List DeclId := []
  loc    : Out.Place → CoreK.Loc
  line   : Out.Place → Option UInt32

/-- A warning or a hint as it goes out. -/
structure Told where
  hint : Bool
  /-- What `@warning_ignore` takes. -/
  code : String
  /-- With its place, as an error has it. -/
  text : String

/-- An error in a scene, a resource file or the settings. -/
structure Fault where
  code : String
  /-- With its place, as an error of a script has it. -/
  text : String

/-- What was not checked in a scene, and why. It is no error. -/
structure Gap where
  /-- The compiler does not support it yet. Otherwise something in the project could not be read. -/
  unsupported : Bool
  text : String

/-- What the check of a scene or resource file has found, or that of the settings, whose path is `res://project.godot`.
It takes no program away. -/
structure SceneBuilt where
  path    : String
  errors  : List Fault
  notices : List Told
  /-- Empty only if all of it was checked. -/
  gaps    : List Gap

/-- Linkage information for names selected by the checker. The host supplies
its ABI on demand. A method has one range per operand, including the receiver
and rest array when present. -/
structure Externals where
  text : NameId → String
  engineBase : NameId → Option (Option NameId)
  ranges : NameId → NameId → Option (List (Option IntRange))
  libraryType : DeclId → Option String

/-- Each file has its own result. Emission cannot query a script for an alternative. -/
structure Analysis where
  externals : Externals
  debug : Bool
  position : Out.Place → Option Position
  files : List (String × Except (List Problem) Checked × List Notice)
  scenes : Option (List SceneBuilt)

end Front.Check.Program
