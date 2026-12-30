module

public import Front.Check.Program.Slot
public import Front.SourcePlace
public import Front.Signature
public import Front.Values
public import Front.Naming

public section

/- The result of whole-project checking. Emission consumes the checked
classes, bodies and external bindings without a source tree or declaration view. -/

namespace Front.Check.Program
open Types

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
  /-- What comes out takes the operands over, as the fields of a new struct: nothing else holds them to the end of the statement
  (§4.3.1 point 1). The form uses each of them once. -/
  handsOver : Bool := false
  inConst : Bool := false

/-- `none` names the captured receiver. -/
structure Capture where
  x    : Option VarId
  type : Ty

structure ClosureHead where
  cls      : DeclId
  /-- The function or variable in whose code it stands, with the type arguments of a `FuncUse`. -/
  decl     : DeclId
  typeArgs : List Ty
  name     : Of
  captures : List Capture
  params   : List VarId
  sig      : FuncSig
  type     : View
  identity : Option Identity := none
  self     : Option VarId := none
  /-- It is `f.bind(...)`, whose first capture is `f`. A signal takes it for that function (§4.2.3 point 5). -/
  binds    : Bool := false

mutual

/-- The object that a step is about. -/
inductive Recv where
  /-- The one whose code this is, with nothing written that counts a reference to it (§4.3.1 point 3). -/
  | self
  /-- The value of `e`, a class or an interface, perhaps one below that which declares what is used of it. It is
  evaluated before the rest of the step and held to its end. -/
  | on (e : Exp)

/-- The receiver and dispatch of a selected function. -/
inductive Target where
  /-- The nearest implementation from the class on that the object really is of: `x.m()`, `self.m()` and `m()`. -/
  | dispatch (on : Recv) (owner : DeclId) (fn : FuncUse)
  /-- The function itself, on `self` and the binding of this code: `super.m()`. -/
  | super (owner : DeclId) (fn : FuncUse)
  /-- The static function itself, once its class has been set up: `C.m()`, and `super.m()`. -/
  | static (owner : DeclId) (fn : FuncUse)
  | structMethod (fn : FuncUse) (on : Option Recv)
  /-- The nearest static function from the class on that the object really is of, which is found by its binding, behind the
  arguments: `x.m()`, and `m()` in the code of an object. Then the class that declares it is set up. It gets no object
  (§2.6.3 point 2). -/
  | chosen (on : Recv) (owner : DeclId) (fn : FuncUse)

/-- What holds a value. -/
inductive Cell where
  | of (on : Recv) (x : Slot)
  /-- A static field, once its declaring class has been set up. -/
  | static (field : ScriptField)
  /-- The object that the autoload of this name is now (§6.6.2), and the one that the engine has by the name of its class.
  Nothing writes these. -/
  | autoload (name : NameId)
  | singleton (cls : NameId)

/-- An expression, whose operands are evaluated from left to right. -/
inductive Exp where
  /-- A literal, at a type that it has without a conversion. -/
  | const (type : Ty) (value : ConstVal)
  | var (x : VarId) (type : Ty) (at_ : Option Out.Place := none)
  /-- `self` as a value, which counts as any other (§4.3.1 point 3). -/
  | self (at_ : Out.Place) (type : Ty)
  | read (at_ : Out.Place) (from_ : Cell) (type : Ty)
  /-- A static function can have a receiver too (§2.6.3 point 2). -/
  | function (at_ : Out.Place) (on : Option Recv) (owner : DeclId) (fn : FuncUse)
  /-- `ownerArgs` are the type arguments of the class `owner`, as in a `ScriptField`. -/
  | signal (at_ : Out.Place) (on : Recv) (owner : DeclId) (name : String) (type : Ty) (ownerArgs : List Ty)
  | closure (at_ : Out.Place) (head : ClosureHead) (values : List Exp)
  /-- `args` have the types `op.wants`. -/
  | op (at_ : Out.Place) (op : Op) (args : List Exp)
  /-- A container that is written out, with the values of all its parts in turn. The container takes them over, so nothing else
  holds them to the end of the statement (§4.3.1 point 1). -/
  | filled (at_ : Out.Place) {part : List Ty} {type : Ty} (how : Check.Filling part type) (values : List Exp)
  /-- `args` are those that the source gives, as the types of the parameters that the call sees. One that is left out is not
  among them, and `None` that is written is: whoever is called has the defaults (§4.1.1 point 1). -/
  | call (at_ : Out.Place) (to : Target) (args : List Exp)
  /-- `C.new(args, x = e)`: first `args` and `sets` are evaluated, then the object is made and gets what `sets` say
  (§5.1.2 point 2). `args` are for the nearest `_init` above `cls`, as those of a call. -/
  | new (at_ : Out.Place) (cls : DeclId) (args : List Exp) (sets : List Given) (type : Ty)
  /-- `yes if cond else no`. `a and b` is `b if a else false`. -/
  | pick (cond yes no : Exp) (type : Ty) (at_ : Option Out.Place := none)
  /-- What is inside of `e` under the layers of `Option` that `type` does not have. Tests have shown that it is there
  (§3.7.1), so this is no conversion and cannot fail. -/
  | shown (type : Ty) (e : Exp)
  /-- `first`, whose value nobody wants, and then `last`: `x.LIMIT`. -/
  | after (first last : Exp)
  /-- `e`, once the class `owner` has been set up. -/
  | started (at_ : Out.Place) (owner : DeclId) (ownerArgs : List Ty) (e : Exp)
  /-- Publish the value once, independently of class initialization (§3.6.3). -/
  | shared (at_ : Out.Place) (field : ScriptField) (make : Exp)
  /-- `e?` (§3.4.4): unwraps `e`, or returns `exit` from the function. `always`: known constant `None`/`Err`. -/
  | try_ (at_ : Out.Place) (e : Exp) (type : Ty) (exit : Op) (always : Bool)

/-- `x = e` among the arguments of `new`, at the name of `x`. -/
inductive Given where
  | mk (at_ : Out.Place) (x : Slot) (e : Exp)

end

def Target.result : Target → Ty
  | .dispatch _ _ f | .super _ f | .static _ f | .structMethod f _ | .chosen _ _ f => f.sig.gives

def Exp.type : Exp → Ty
  | .const t _ | .var _ t _ | .self _ t | .read _ _ t | .new _ _ _ _ t | .pick _ _ _ t _ | .shown t _ | .try_ _ _ t _ _ => t
  | .function _ _ _ f => f.sig.ty
  | .call _ target _ => target.result
  | .closure _ h _ => h.type.ty
  | .signal _ _ _ _ t _ => t
  | .op _ o _ => o.gives
  | .filled _ (type := t) _ _ => t
  | .after _ e | .started _ _ _ e | .shared _ _ e => e.type

inductive TrialStep where
  | test (e : Exp)
  /-- Keep the fields in declaration order if the tag matches, otherwise try the next pattern. -/
  | split (e : Exp) (tag : String) (parts : List VarId)
  | bind (x : VarId) (e : Exp) (candidate : Bool)

abbrev Trial := List TrialStep

def candidates (ts : Trial) : List VarId := ts.filterMap fun
  | .bind x _ true => some x
  | _ => none

structure MatchArm (α : Type) where
  trials : List Trial
  /-- Coverage rules out a fallthrough past this arm (§3.8). -/
  full : Bool
  setup : List α := []
  guard : Option (Exp × Option Bool) := none
  views : List VarId := []
  body : List α

def MatchArm.off {α : Type} (a : MatchArm α) : Bool := a.guard.any (·.2 == some false)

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
  /-- A lexical scope. `head` binds locals in one temporary scope, whose temporaries end before `body`. -/
  | scope (head : List (VarId × Exp)) (body : List Stm)
  /-- `known`: the check has found that the condition comes out only so. It is evaluated all the same. -/
  | if_ (cond : Exp) (known : Option Bool) (yes no : List Stm)
  | match_ (x : VarId) (subject : Exp) (arms : List (MatchArm Stm))
  | while_ (cond : Exp) (known : Option Bool) (body : List Stm)
  | break_
  | continue_
  /-- None where the function gives nothing. -/
  | return_ (e : Option Exp)

mutual

/-- The locals that it assigns. -/
def Stm.sets : Stm → List VarId
  | .set x _ => [x]
  | .block ss | .scope _ ss | .while_ _ _ ss => setsIn ss
  | .if_ _ _ a b => setsIn a ++ setsIn b
  | .match_ _ _ arms => setsInArms arms
  | _ => []

def setsInArms : List (MatchArm Stm) → List VarId
  | [] => []
  | a :: as => setsIn a.body ++ setsInArms as

def setsIn : List Stm → List VarId
  | [] => []
  | s :: ss => Stm.sets s ++ setsIn ss

end

mutual

/-- Evaluating the expression always leaves the enclosing function (§3.4.4c). -/
def Exp.leaves : Exp → Bool
  | .const .. | .var .. | .self .. | .function _ none .. => false
  | .read _ x _ => x.leaves
  | .function _ (some on) .. | .signal _ on .. => on.leaves
  | .closure _ _ es | .op _ _ es | .filled _ _ es => expsLeave es
  | .call _ to es => to.leaves || expsLeave es
  | .new _ _ es xs _ => expsLeave es || givensLeave xs
  | .pick c a b .. => c.leaves || (a.leaves && b.leaves)
  | .shown _ e | .started _ _ _ e | .shared _ _ e => e.leaves
  | .after a b => a.leaves || b.leaves
  | .try_ _ e _ _ always => always || e.leaves

def Recv.leaves : Recv → Bool
  | .self => false
  | .on e => e.leaves

def Target.leaves : Target → Bool
  | .dispatch on .. | .chosen on .. | .structMethod _ (some on) => on.leaves
  | .super .. | .static .. | .structMethod _ none => false

def Cell.leaves : Cell → Bool
  | .of on _ => on.leaves
  | .static .. | .autoload _ | .singleton _ => false

def Given.leaves : Given → Bool
  | .mk _ _ e => e.leaves

def expsLeave : List Exp → Bool
  | [] => false
  | e :: es => e.leaves || expsLeave es

def givensLeave : List Given → Bool
  | [] => false
  | x :: xs => x.leaves || givensLeave xs

end

mutual

/-- It can end the loop around it. -/
def Stm.breaks : Stm → Bool
  | .break_ => true
  | .block ss => breaksIn ss
  | .scope head body => !head.any (·.2.leaves) && breaksIn body
  | .if_ c known yes no => !c.leaves && ((known != some false && breaksIn yes) || (known != some true && breaksIn no))
  | .match_ _ e arms => !e.leaves && breaksInArms arms
  | _ => false

def breaksInArms : List (MatchArm Stm) → Bool
  | [] => false
  | a :: as => (!(a.off || leavesIn a.setup || a.guard.any (·.1.leaves)) && breaksIn a.body) || (!a.full && breaksInArms as)

def breaksIn : List Stm → Bool
  | [] => false
  | s :: ss => s.breaks || (!s.leaves && breaksIn ss)

/-- Nothing gets behind it. -/
def Stm.leaves : Stm → Bool
  | .break_ | .continue_ | .return_ _ => true
  | .run e | .bind _ e | .set _ e => e.leaves
  | .store _ x e => e.leaves || x.leaves
  | .block ss => leavesIn ss
  | .scope head body => head.any (·.2.leaves) || leavesIn body
  | .if_ c known yes no => c.leaves || ((known == some false || leavesIn yes) && (known == some true || leavesIn no))
  | .while_ c known body => c.leaves || (known == some true && !breaksIn body)
  | .match_ _ e arms => e.leaves || leavesInArms arms

def leavesInArms : List (MatchArm Stm) → Bool
  | [] => false
  | a :: as => (a.off || leavesIn a.setup || a.guard.any (·.1.leaves) || leavesIn a.body) && (a.full || leavesInArms as)

def leavesIn : List Stm → Bool
  | [] => false
  | s :: ss => s.leaves || leavesIn ss

/-- It can lead to the next round of the loop around it. -/
def continues : Stm → Bool
  | .continue_ => true
  | .block ss => continuesIn ss
  | .scope head body => !head.any (·.2.leaves) && continuesIn body
  | .if_ c known yes no => !c.leaves && ((known != some false && continuesIn yes) || (known != some true && continuesIn no))
  | .match_ _ e arms => !e.leaves && continuesInArms arms
  | _ => false

def continuesInArms : List (MatchArm Stm) → Bool
  | [] => false
  | a :: as => (!(a.off || leavesIn a.setup || a.guard.any (·.1.leaves)) && continuesIn a.body) || (!a.full && continuesInArms as)

def continuesIn : List Stm → Bool
  | [] => false
  | s :: ss => continues s || (!s.leaves && continuesIn ss)

end

def MatchArm.guardLeaves (a : MatchArm Stm) : Bool :=
  leavesIn a.setup || a.guard.any (·.1.leaves)

/-- Behind it there is no other round of the loop around it. -/
def endsLoop (ss : List Stm) : Bool := leavesIn ss && !continuesIn ss

inductive Code where
  /-- An initial value, or the default of a parameter, at the type of what it is for. The parameters before that one are the
  first of `Body.vars`. -/
  | value (e : Exp)
  /-- A function, or an accessor. Its parameters are the first of `Body.vars`. If `result` is not `void`, nothing gets to the end of
  `body` (`leavesIn`). -/
  | block (result : Ty) (body : List Stm)

structure Closure where
  head : ClosureHead
  vars : List Var
  /-- One for each number of arguments that a call can give, the least first. -/
  bodies : List (List Stm)

structure Body where
  id   : BodyId
  vars : List Var
  code : Code
  closures : List Closure := []
  constantDefault : Bool := false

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
  /-- A constant with its own initializer and shared storage. -/
  | loaded
  /-- A folded container, initialized once before the class's static variables. -/
  | constant (value : Exp)

structure Member where
  decl  : DeclId
  name  : String
  type  : Ty
  getter : Option Through := none
  setter : Option Through := none
  first : Initial
  /-- The class that declares it asks for a value (`Check.asks`): its slot has to be full when an object is handed over (§5.1.2
  point 2). A class below can ask for one too (`Class.needs`). -/
  required : Bool
  /-- The host can read and write it by its name (§6.3.1): it is marked `@reflect`, or exported. -/
  reflect : Bool
  computed : Bool := false
  /-- Start filling the leaves with field defaults at the member's turn (§6.5.2). -/
  assemble : Bool := false

/-- A script or the host accesses this field from outside its own accessors. -/
def Member.slot (m : Member) (owner : DeclId) : Slot :=
  .member (.outside owner m.decl m.getter m.setter)

inductive FuncKind where
  | method
  | static
  /-- `_init` and `_static_init`, which every class has for itself (§2.2 point 2). -/
  | init
  | staticInit
  deriving DecidableEq

/-- A function of a class, or a method that an interface asks for. -/
structure Func extends FuncSig where
  decl : DeclId
  name : String
  kind : FuncKind
  /-- Not so where it is `@abstract`, and in an interface. -/
  body : Bool
  /-- A declaration that publishes its name supplies the conversion for its concrete result type.
  Overrides inherit the published signature (§6.3.1). -/
  publish : Option (Ty → Option Op) := none
  /-- Those that its types can name, the ones of the scopes around it first. -/
  typeParams : List TypeParamId := []
  /-- What stands for them in an instance (`Func.at_`). The declaration itself has none. -/
  typeArgs : List Ty := []
  /-- What the names of an instance have behind those of the declaration. -/
  mark : String := ""

def Func.declared (f : Func) : FuncUse := ⟨f.decl, f.typeArgs, f.toFuncSig⟩

def Func.hostResult (f : Func) : Option Op := f.publish.bind (· f.ret)

/-- What the code of an instance has for each type parameter. -/
def Func.given (f : Func) : Subst Unit := f.typeParams.zip f.typeArgs

/-- Type arguments with which the project uses a generic function. Different ones have different marks. -/
structure Instance where
  args : List Ty
  mark : String

/-- All type arguments go in at once (§2.7.3 point 3). -/
def Func.at_ (f : Func) (i : Instance) : Func :=
  { f with toFuncSig := f.toFuncSig.subst (f.typeParams.zip i.args), typeArgs := i.args, mark := i.mark }

def Func.layered (f : Func) : Bool := f.kind == .method && layeredHook f.name

/-- A call by the object can go to one below. So it has a slot (`SlotName.call`), in the class or interface that declares it. -/
def Func.slotted (f : Func) : Bool := f.kind == .method || f.kind == .static

/-- How a function answers for a declaration with another signature (§2.6.3 point 2). Each operation has one operand. There
is none where the two types are the same. -/
structure Adapt where
  /-- For each parameter position covered before the rest: from the asked type to what the function takes there. -/
  params : List (Option Op)
  /-- For elements of a variadic tail when both signatures have one. -/
  rest   : Option Op := none
  /-- From what the function gives to what the declaration does. -/
  result : Option Op

/-- What the objects of a class have in a slot. -/
structure Fill where
  /-- The function whose slot it is: of this class, of one above it, or of an interface. -/
  asked : DeclId
  /-- The type arguments that the class which declares it has here. -/
  askedArgs : List Ty := []
  /-- The function that runs, of this class or of one above it. -/
  runs  : DeclId
  runsArgs : List Ty := []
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

/-- A closed enum in declaration order, including aliases (§2.1.4). -/
structure Numbered where
  decl  : DeclId
  name  : String
  cases : List (String × Int64)

/-- The declaration order is also the order of the arguments to Core-E's `make`. -/
structure ValueField where
  decl : DeclId
  name : String
  type : Ty
  written : Bool

abbrev Fields := List ValueField

inductive Layout where
  | record (fields : Fields)
  | sum (cases : List (String × Fields))

structure DataType where
  type : Ty
  name : TypeName
  layout : Layout
  funcs : List Func := []
  /-- As in a `Class`. -/
  typeParams : List TypeParamId := []

def DataType.fields (v : DataType) : Fields :=
  match v.layout with
  | .record fs => fs
  | .sum cases => cases.flatMap (·.2)

def DataType.initials (v : DataType) : Fields :=
  match v.layout with
  | .record fs => fs.filter (·.written)
  | .sum _ => []

/-- The host can ask for a signal even if no expression of the project reads it (§6.3.2). -/
structure HostedSignal where
  decl : DeclId
  name : String
  names : List String
  type : Ty

structure ExportRow extends CoreK.HostProperty where
  type : View := .void
  initial : ConstVal := .later
  specialize : Option (Ty → CoreK.HostProperty) := none

def ExportRow.subst (σ : Subst Unit) (r : ExportRow) : ExportRow :=
  match r.specialize with
  | none => r
  | some describe =>
    let type := r.type.subst (σ.map fun (p, t) => (p, Ty.unnamed t))
    { r with type, toHostProperty := describe type.ty, specialize := none }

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
  /-- The interfaces that it names itself, with their type arguments. -/
  implements : List (DeclId × List Ty)
  /-- Its own, in the order of the source. `members` are the variables of its objects, and `statics` those of the class
  itself, which no object has a slot for. `Member.required` of one of these is about the setup of the class (§5.2.2). -/
  members : List Member
  statics : List Member
  enums : List Numbered := []
  values : List (DeclId × DataType) := []
  signals : List HostedSignal := []
  rpcs : List CoreK.HostRpc := []
  /-- The variables of classes above it whose slots have to be full in its own objects, because an accessor here reads them
  (§2.2 point 4). Objects of those classes, and of others below them, do not need that. -/
  needs   : List DeclId := []
  /-- An override of an accessor reads the slot of this inherited property (§2.2 point 4). -/
  inheritedReads : List String := []
  funcs   : List Func
  /-- For each slot above it and of its own that has another answer from this class on than in its base: where it declares the
  name, and where the slot is one of an interface that is not above its base. So the nearest class that has the slot here is
  right for all below it. What has no answer is not here, and then the class is `@abstract`. -/
  fills : List Fill
  /-- The properties that an interface asks for itself. -/
  asks   : List Asked := []
  /-- For each property that an interface above asks for, what has it, by the same rule as `fills`. -/
  serves : List Serve := []
  /-- The script's property list in source order. Only exports have inspector values (§6.5). -/
  properties : List ExportRow
  /-- What the check of other files can see of it, as a text for a fingerprint. The order of the declarations is not in it, and
  of the bodies only which variables the construction leaves without a value. -/
  surface : String
  /-- Those that its parts can name, the ones of the scopes around it first. -/
  typeParams : List TypeParamId := []
  /-- The type arguments of the base, and of the class that declares `initializer`. -/
  parentArgs : List Ty := []
  initArgs : List Ty := []

def Class.isIface (c : Class) : Bool := c.parent.isNone

def Class.base (c : Class) : Option DeclId :=
  match c.parent with
  | some (.script d) => some d
  | _ => none

/-- What it names itself in `implements`, where its own type arguments are `args`. -/
def Class.implementsAt (c : Class) (args : List Ty) : List (DeclId × List Ty) :=
  c.implements.map fun (d, as) => (d, as.map (Ty.subst (c.typeParams.zip args)))

/-- The storage that has to be full when an object of it, or of a class below, is handed over, beside what the classes above it
ask for. -/
def Class.required (c : Class) : List DeclId :=
  c.needs ++ (c.members.filter (·.required)).map (·.decl)

/-- The checked declaration behind a reference from another body. -/
inductive ClassItem where
  | field (m : Member) (static : Bool)
  | func (f : Func)
  | property (p : Asked)
  | part (f : ValueField)

def ClassItem.name : ClassItem → String
  | .field m _ => m.name
  | .func f => f.name
  | .property p => p.name
  | .part f => f.name

def ClassItem.static : ClassItem → Bool
  | .field _ s => s
  | .func f => f.kind == .static || f.kind == .staticInit
  | .property _ => false
  | .part _ => true

inductive DeclDefault where
  | absent
  | zero
  | record (params : List TypeParamId) (fields : Fields)

/-- The classes and interfaces of all scripts whose text could be read. -/
structure Classes where
  all   : Std.HashMap DeclId Class := {}
  enums : Std.HashMap DeclId (DeclId × Numbered) := {}
  values : Std.HashMap DeclId (DeclId × DataType) := {}
  /-- Exact references to checked declarations, indexed together with their owners. -/
  items : Std.HashMap DeclId (DeclId × ClassItem) := {}
  /-- The original field types and declarations survive specialization (§2.2.3). -/
  defaults : Std.HashMap DeclId DeclDefault := {}
  /-- Of each generic function that the project uses. The check of a body needs none of them, so they are listed only before
  emission. -/
  instances : Std.HashMap DeclId (List Instance) := {}
  /-- What a class with type parameters is at type arguments that the project uses, and so each of its variables and functions:
  a declaration of its own. Listed as `instances` are. -/
  atArgs : Std.HashMap DeclId (List (List Ty × DeclId)) := {}

def Classes.of (cs : List Class) : Classes where
  all := cs.foldl (init := {}) fun all c => all.insert c.decl c
  enums := cs.foldl (init := {}) fun all c => c.enums.foldl (fun a e => a.insert e.decl (c.decl, e)) all
  values := cs.foldl (init := {}) fun all c => c.values.foldl (fun a (d, t) => a.insert d (c.decl, t)) all
  items := cs.foldl (init := {}) fun items c =>
    let items := c.values.foldl (fun a (d, v) =>
      let a := v.initials.foldl (fun a f => a.insert f.decl (d, .part f)) a
      v.funcs.foldl (fun a f => a.insert f.decl (d, .func f)) a) items
    let items := c.members.foldl (fun a m => a.insert m.decl (c.decl, .field m false)) items
    let items := c.statics.foldl (fun a m => a.insert m.decl (c.decl, .field m true)) items
    let items := c.asks.foldl (fun a p => a.insert p.decl (c.decl, .property p)) items
    c.funcs.foldl (fun a f => a.insert f.decl (c.decl, .func f)) items

namespace Classes
variable (cs : Classes)

def find? (d : DeclId) : Option Class := cs.all.get? d

/-- What `d` is where its class has the type arguments `args`. None if it is not listed at these. -/
def at_? (d : DeclId) (args : List Ty) : Option DeclId := ((cs.atArgs.getD d []).find? (·.1 == args)).map (·.2)

/-- The functions that the program has for the declaration `f`: itself, or its instances if it is generic. -/
def forms (f : Func) : List Func :=
  if f.typeParams.isEmpty then [f] else (cs.instances.getD f.decl []).map f.at_

/-- `c` and the scripts' classes above it, the nearest first. There are no more than there are classes. -/
def line (c : Class) : List Class := go cs.all.size c
where
  go : Nat → Class → List Class
    | 0, c => [c]
    | n + 1, c => c :: ((c.base.bind cs.find?).map (go n)).getD []

/-- The same, each with the type arguments that it has for `c`. -/
def lineAt (c : Class) : List (Class × List Ty) := go cs.all.size c (c.typeParams.map .param)
where
  go : Nat → Class → List Ty → List (Class × List Ty)
    | 0, c, args => [(c, args)]
    | n + 1, c, args => (c, args) :: match c.base.bind cs.find? with
      | some b => go n b (c.parentArgs.map (Ty.subst (c.typeParams.zip args)))
      | none => []

/-- The interfaces above `c` with the type arguments that they have for `c`, each once: what a class names comes before what
its base does, and an interface before its parents. -/
def ifacesAt (c : Class) : List (Class × List Ty) :=
  ((cs.lineAt c).flatMap fun (k, args) => k.implementsAt args).foldl (go cs.all.size) []
where
  go : Nat → List (Class × List Ty) → DeclId × List Ty → List (Class × List Ty)
    | 0, seen, _ => seen
    | n + 1, seen, (d, args) =>
      if seen.any (fun (i, as) => i.decl == d && as == args) then seen else match cs.find? d with
      | some i => (i.implementsAt args).foldl (go n) (seen ++ [(i, args)])
      | none => seen

def ifaces (c : Class) : List Class := (cs.ifacesAt c).map (·.1)

/-- `c` and all above it, with the type arguments that they have for `c`. -/
def aboveAt (c : Class) : List (Class × List Ty) := cs.lineAt c ++ cs.ifacesAt c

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

/-- The host method entries that `c` emits (§6.3.1): each method `c` opens itself, and each concrete synchronous override
of a method opened above, paired with its publisher and the override's `Fill` from `c.fills`. -/
def hostsOf (c : Class) : List (Func × Func × Option Adapt) :=
  if c.isIface then [] else
  c.funcs.filterMap fun f =>
    if f.publish.isSome then some (f, f, none)
    else if f.kind != .method || f.layered || !f.body || f.async then none
    else do
      let asked ← (cs.line c).findSome? fun k =>
        k.funcs.find? fun g => g.publish.isSome && !g.layered && g.name == f.name
      let fill ← c.fills.find? fun fill => fill.asked == asked.decl && fill.runs == f.decl
      return (asked, f, fill.adapt)

end Classes

namespace Selected
open _root_.Check

def assemble {Γ : List Ty} (type : Ty) (tag : String) (fields : List ((t : Ty) × Form Γ t)) : Form Γ type :=
  let args := fields.foldr (init := (⟨[], .nil⟩ : (ts : List Ty) × Forms Γ ts))
    fun ⟨t, f⟩ ⟨ts, fs⟩ => ⟨t :: ts, .cons f fs⟩
  .row ⟨.str `make tag⟩ args.2

/-- The explicit operands have already been evaluated in source order.
Only omitted fields call an initializer, in declaration order (§5.1.2). -/
def construct (type : Ty) (tag : String) (fields : List (DeclId × Ty)) («given» : List (DeclId × Exp)) :
    Option (Form ((given.map Prod.snd).map Exp.type) type) := do
  let Γ := (given.map Prod.snd).map Exp.type
  let ownerArgs := match type with | .struct_ _ args => args | _ => []
  let fs ← fields.mapM fun (d, t) => do
    let some i := given.findIdx? (·.1 == d) | return (⟨t, .initial d ownerArgs⟩ : (t : Ty) × Form Γ t)
    if h : Γ[i]? = some t then return ⟨t, .arg i h⟩
    else none
  return assemble type tag fs

end Selected

/-- Materialize a default already authorized by the checker (§2.2.3). -/
def initialFor (classes : Option Classes) (t : Ty) : Option (Check.Form [] t) := do
  if let .struct_ d args := t then
    let .record params fs ← classes.bind (·.defaults.get? d) | none
    let fields := fs.map fun f => (f.decl, Ty.subst (params.zip args) f.type)
    return ← Selected.construct t "" fields []
  Check.Builtin.fresh t

def defaultOf (classes : Option Classes) (at_ : Out.Place) (t : Ty) : Option Exp := do
  return .op at_ { wants := [], gives := t, form := ← initialFor classes t } []

/-- Resolve a type parameter. No answer leaves the type open or unsupported.
An absent default fails only when a new array item is actually requested. -/
def Classes.default? (cs : Classes) (t : Ty) : Option (Check.Form [] (.option t)) := do
  let has ← match t with
    | .param _ => none
    | .struct_ d _ | .enum_ (.script d) _ => (cs.defaults.get? d).map fun v => !(v matches .absent)
    | _ => some (Check.Builtin.fresh t).isSome
  if has then return .row Check.makeSome (.cons (← initialFor (some cs) t) .nil)
  return .row Check.makeNone .nil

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
  /-- `Issue.code`, where the problem comes from one. -/
  code : String := ""
  at_  : Option Position
  text : String
  /-- Where the problem may have hidden warnings. None if the whole file is in doubt. -/
  span : Option Span := none

/-- As the user reads it, without its place. A file can have both kinds, so each problem says which it is. -/
def Problem.said (p : Problem) : String := if p.unsupported then s!"[unsupported] {p.text}" else p.text

/-- A warning or a hint, as the user reads it. It takes no program away (§7.1.2), so it is no `Problem`. -/
structure Notice where
  hint : Bool
  /-- By which `@warning_ignore` knows it. -/
  code : String
  at_  : Option Position
  text : String
  span : Option Span

/-- What the program of a file is written from. `bodies` has each body of `cls` and `inner` once. -/
structure Checked where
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

/-- A precondition of an engine method, in operand order (§6.2). -/
inductive ArgumentCheck where
  | alive
  | fits (bounds : Int64 × Int64)

/-- The request chosen by the source row. Only the ABI ranges come from the
snapshot separately. The result and operand types already include the
checker's decisions for accessors and calls with a more precise view. -/
structure MethodCall where
  name : String
  checks : List (Nat × ArgumentCheck)
  failure : Option String

/-- Linkage information for names selected by the checker. The checker derives
the request and its preconditions on demand from the host snapshot. -/
structure Externals where
  text : NameId → String
  engineBase : NameId → Option (Option NameId)
  methodCall : Lean.Name → List Ty → Ty → Except String (Option MethodCall)
  libraryType : DeclId → Option String
  /-- Includes the enums of the prelude, which have no script class. -/
  plainEnum : EnumRef → Bool

/-- Each file has its own result. Emission cannot query a script for an alternative. -/
structure Analysis where
  externals : Externals
  debug : Bool
  position : Out.Place → Option Position
  /-- The source of these words of a file, whose number is that of the snapshot. -/
  excerpt : (file : UInt32) → Span → Option String
  files : List (String × Except (List Problem) Checked × List Notice)
  scenes : Option (List SceneBuilt)

end Front.Check.Program
