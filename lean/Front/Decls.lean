import CoreK.Loc
import Language.Words
import Types

/-
What the front end asks about the declarations of the project and the engine
(PLAN D3), who answers, and in what order.

A question is a `Fact`, which C++ answers from its own data (the outlines, the
global names, the engine's tables, the scenes) and which is always ready but for
the two of `mayAskFact`, or an `Item`, which an earlier
call of the front end worked out and C++ stores and hands back unchanged.
Lean asks through a callback, `DeclView`: within one call an answer is a
function of the view, and an answer once given as ready never changes.

An item may not be worked out yet. The call then gets a placeholder, C++ notes
the first such item, and the caller gets that item in place of the call's
result (`Front.Solve` says why the first one, and why this finds exactly the
cycles that no order of work resolves). So nothing here says whether an answer
was ready, and the type relations need no third answer.

What a call may ask follows from `DeclView.stratum`: only items of a lower
stratum, and of its own stratum only what decides its answer. Whatever serves
to check, and does not decide the answer, is asked by a call that nobody waits
for. A § is a section of docs/spec.
-/

namespace Front
open Types

/-! ## Facts about a script's declarations, from its outline -/

inductive DeclKind where
  | cls | struct_ | iface | enum_
  /-- A case of an enum. -/
  | case
  | var | const | func | signal
  /-- A field of a struct, or of a case's payload. -/
  | field
  deriving DecidableEq, Repr, Inhabited

/-- A parameter as written. -/
structure ParamDecl where
  name    : Option NameId
  typed   : Bool
  /-- It has a default, which is a body of the function (`Role.default`). -/
  default : Bool
  /-- Written `= ...`, where a function has no body (§1.4.1). -/
  elided  : Bool
  rest    : Bool
  deriving DecidableEq, Repr, Inhabited

def ParamDecl.optional (p : ParamDecl) : Bool := p.default || p.elided

/-- An accessor of a property (§2.2): written out, or the name of a method. -/
inductive Accessor where
  | inline
  | named (method : NameId)
  deriving DecidableEq, Repr, Inhabited

/-- One declaration as its source shows it, without what has to be looked up
elsewhere: its types and values are items. It holds no position, so an edit
beside it leaves it equal. -/
structure Decl where
  kind : DeclKind
  /-- The declaration around it; none for the class of a file. -/
  parent : Option DeclId
  /-- For the class of a file its `class_name`. None where the source has none:
  such a class, an anonymous enum, a syntax error. -/
  name : Option NameId
  pub    : Bool := false
  static : Bool := false
  async  : Bool := false
  /-- Its type is written: of a variable, constant or field, the result of a
  function. -/
  typed : Bool := false
  /-- It has an initializer, a default, or for a case a number. -/
  init : Bool := false
  /-- A function with a body. -/
  body : Bool := false
  /-- An enum some of whose cases have fields (§2.1.4). -/
  payload : Bool := false
  /-- The parser has passed over something among its members, so one of them can
  be missing here. -/
  skipped : Bool := false
  /-- Its own type parameters. -/
  typeParams : List NameId := []
  params : List ParamDecl := []
  getter : Option Accessor := none
  setter : Option Accessor := none
  /-- The annotations on it, without arguments: `abstract`, `late`, ... -/
  annotations : List NameId := []
  deriving DecidableEq, Repr, Inhabited

/-- The functions that each class has for itself (§2.2 point 2): `_init` for its objects, and
`_static_init` for the class. A variable of the name is one like any other. -/
def Decl.isInit (e : Decl) : Bool := e.kind == .func && e.name == some Word._init
def Decl.isStaticInit (e : Decl) : Bool := e.kind == .func && e.name == some Word._static_init

/-! ## Values -/

/-- A value as far as it is known before the program runs: a constant's
(§3.6.3), or one that a scene or resource file stores. -/
inductive ConstVal where
  /-- Known only once the script is loaded, or not readable in the file. -/
  | later
  /-- `None` and `null`. -/
  | none
  | some (v : ConstVal)
  | bool (b : Bool)
  | int (n : Int64)
  | float (bits : UInt64)
  | string (s : String)
  | stringName (s : String)
  | nodePath (s : String)
  /-- Any other value of the type, and all that a scene or resource file stores
  of a math type or a packed array. No rule looks into it. -/
  | value (t : Builtin)
  | enum_ (e : EnumRef) (n : Int64)
  | ok (v : ConstVal)
  | err (v : ConstVal)
  /-- A struct, or a case of an enum with fields: the fields in the order of
  their declarations. A constant pattern covers what its parts do (§3.8). -/
  | fields (d : DeclId) (vs : List ConstVal)
  /-- A preloaded file. -/
  | resource (file : UInt32)
  /-- An object of the same scene or resource file (`Saved.objects`), also where
  the file writes the path to a node. -/
  | object (i : Nat)
  /-- `of`: the type that a stored container carries. A constant's type is an
  item of its own. -/
  | array (of : Option View) (vs : List ConstVal)
  | dict (of : Option (View × View)) (kvs : List (ConstVal × ConstVal))
  /-- Of a constant, a math value by its `storedMembers` or a packed array by its
  elements (§3.6.3). Each is what reading it gives, after it was cut or rounded to
  the width in which the value holds it (§4.4.1, `HostBuiltin.single`). An empty
  `Callable`, `Signal` or `RID` has none. -/
  | parts (t : Builtin) (vs : List ConstVal)
  deriving Inhabited

mutual
def ConstVal.beq : ConstVal → ConstVal → Bool
  | .later, .later | .none, .none => true
  | .some v, .some w | .ok v, .ok w | .err v, .err w => v.beq w
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a == b
  | .string a, .string b | .stringName a, .stringName b | .nodePath a, .nodePath b => a == b
  | .value a, .value b => a == b
  | .enum_ e a, .enum_ f b => e == f && a == b
  | .fields d vs, .fields e ws => d == e && ConstVal.beqList vs ws
  | .resource a, .resource b => a == b
  | .object a, .object b => a == b
  | .array t vs, .array u ws => decide (t = u) && ConstVal.beqList vs ws
  | .dict t vs, .dict u ws => decide (t = u) && ConstVal.beqPairs vs ws
  | .parts t vs, .parts u ws => t == u && ConstVal.beqList vs ws
  | _, _ => false

def ConstVal.beqList : List ConstVal → List ConstVal → Bool
  | [], [] => true
  | v :: vs, w :: ws => v.beq w && ConstVal.beqList vs ws
  | _, _ => false

def ConstVal.beqPairs : List (ConstVal × ConstVal) → List (ConstVal × ConstVal) → Bool
  | [], [] => true
  | (k, v) :: vs, (l, w) :: ws => k.beq l && v.beq w && ConstVal.beqPairs vs ws
  | _, _ => false
end

theorem ConstVal.beq_iff (v w : ConstVal) : v.beq w = true ↔ v = w := by
  constructor
  · induction v, w using ConstVal.beq.induct
      (motive_2 := fun vs ws => ConstVal.beqPairs vs ws = true → vs = ws)
      (motive_3 := fun vs ws => ConstVal.beqList vs ws = true → vs = ws) with
    | _ => intros; simp_all [ConstVal.beq, ConstVal.beqList, ConstVal.beqPairs]
  · rintro rfl
    induction v using ConstVal.rec
      (motive_2 := fun vs => ConstVal.beqList vs vs = true)
      (motive_3 := fun vs => ConstVal.beqPairs vs vs = true)
      (motive_4 := fun p => p.1.beq p.1 = true ∧ p.2.beq p.2 = true) with
    | _ => simp_all [ConstVal.beq, ConstVal.beqList, ConstVal.beqPairs]

instance : DecidableEq ConstVal := fun v w => decidable_of_iff _ (ConstVal.beq_iff v w)

/-! ## Facts about what the host declares

The engine's classes and value types, and external scripts through what their
language shows of them (§7.3.1). C++ gives every type as the language sees it:
`T?` for an object that may be null (§6.2), `Variant` for what is untyped, `int`
for a bitfield (§2.1.4). -/

/-- Engine integers narrower than 64 bits, which a value is checked against
before the call (§6.2). -/
inductive IntRange where
  | int8 | int16 | int32 | uint8 | uint16 | uint32 | char32
  deriving DecidableEq, Repr, Inhabited

structure HostParam where
  name    : NameId
  type    : View
  /-- What a call that leaves it out passes: the engine's functions take every
  argument (§6.2). `later` where the host does not tell it. -/
  default : Option ConstVal := none
  range   : Option IntRange := none
  deriving DecidableEq, Inhabited

def HostParam.optional (p : HostParam) : Bool := p.default.isSome

inductive NameKind where
  | method | property | signal
  deriving DecidableEq, Repr, Inhabited

/-- An argument that names a member (§7.1.2): the parameter `index` names a
member of the object at `target`, or of the receiver. -/
structure NameArg where
  index  : Nat
  target : Option Nat
  kind   : NameKind
  /-- The method asks whether the member exists. -/
  query  : Bool
  /-- A path such as `"position:x"`. -/
  path   : Bool
  /-- The parameter that is assigned to the property. -/
  value  : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- A method, constructor or utility function of the host. -/
structure HostFunc where
  params  : List HostParam
  /-- The type of the arguments after `params`. -/
  rest    : Option View := none
  result  : View
  static  : Bool := false
  /-- A script may override it. -/
  virtual : Bool := false
  /-- It changes the container that it is called on, as the engine describes it: the method is not
  `is_const` in extension_api.json. Of a method of an object nobody says it here. -/
  changes : Bool := false
  /-- By which the engine finds it; 0 where it has none. -/
  hash    : UInt32 := 0
  range   : Option IntRange := none
  /-- The parameter that names the class of the objects in the result
  (§6.2). -/
  filter  : Option Nat := none
  /-- The static method that tells why it returned nothing; the function has a
  `try_` form (§6.2). -/
  error   : Option NameId := none
  names   : List NameArg := []
  deriving DecidableEq, Inhabited

inductive HostMember where
  | method (f : HostFunc)
  /-- `write` is the type a write takes. `get`, `set` and `index` say how the
  engine reaches it. -/
  | prop (read : View) (write : Option View) (get set : Option NameId) (index : Option Int32)
      (range : Option IntRange)
  /-- Of an external script a bare `Signal`: whatever its declaration says, the engine delivers what
  is emitted. -/
  | signal (type : View)
  /-- A constant or a case of an enum, with its number if it is one. -/
  | const (type : View) (value : Option Int64)
  /-- An enum or a bitfield. As a type, the first is itself and the second
  `int`. -/
  | enum_ (bitfield : Bool)
  /-- A class inside an external script. -/
  | cls (c : ClassRef)
  /-- The class is an external script, and which members it has nobody could say, for
  instance because it does not compile. So it may have this one, and of any kind. -/
  | unknown
  deriving DecidableEq, Inhabited

/-- A class of the engine or of an external script. -/
structure HostClass where
  /-- None for `Object` alone. -/
  base : Option ClassRef
  depth : Nat
  /-- What `new` takes, where it is allowed (§6.2). None for an external script, whose `new` is
  a member (`Fact.hostMember`): what it takes, only the compiled script tells. -/
  create : Option HostFunc
  /-- Its name is an object too, such as `Input`. -/
  singleton : Bool := false
  /-- An extension brings it. Its objects may take further names, which ClassDB does not
  tell (`_set`). -/
  extension : Bool := false
  /-- Of an external script its global name, by which the engine finds it. -/
  global : Option NameId := none
  deriving DecidableEq, Inhabited

def HostClass.entry (h : HostClass) : ClassEntry :=
  { base := h.base.map ({ cls := · }), depth := h.depth }

structure HostEnum where
  cases    : List (NameId × Int64)
  bitfield : Bool
  /-- Its range contains 0 (§2.2). -/
  hasZero  : Bool
  deriving DecidableEq, Repr, Inhabited

/-- What an engine value type has beside its members: its constructors, and
what `v[i]` reads. -/
structure HostBuiltin where
  create : List HostFunc
  index  : Option View
  /-- It holds a `float` in 32 bits: `Color` always, vectors and what is made of
  them unless the engine was built with double precision. -/
  single : Bool
  deriving DecidableEq, Inhabited

/-- Whose members a host question is about. -/
inductive HostRef where
  | cls (c : ClassRef)
  | builtin (b : Builtin)
  deriving DecidableEq, Repr, Inhabited

/-! ## Facts about names, files and scenes -/

/-- What has a name outside every class, where nobody has supplied more than that
(`Global.unsupplied`). -/
inductive Unsupplied where
  /-- An autoload with a global name. -/
  | autoload
  /-- A script in another language, by its `class_name`. -/
  | script
  deriving DecidableEq, Repr, Inhabited

/-- One meaning of a name outside every class (§2.3). The names that the
language itself gives a meaning (`int`, `Result`, `Some`, `len`, `Ord`) are not
among them: Lean has their list. -/
inductive Global where
  /-- A class of this language by its `class_name`, or one of the two types
  that the language declares itself (§2.6.1). -/
  | decl (d : DeclId)
  /-- An autoload with a global name (§6.6.2) and the class of its object, which
  is missing where the scene cannot be read. -/
  | autoload (type : Option ClassRef)
  /-- A class of the engine, or of an external script by its global name. -/
  | host (c : ClassRef)
  /-- An enum of the engine outside every class. -/
  | enum_ (bitfield : Bool)
  | const (type : View) (value : Option Int64)
  | utility (f : HostFunc)
  /-- The name is taken. Of which class the autoload is, or which class the script
  declares, nobody has supplied to a compiler that has only the scripts
  (`Front.Build`). So the name hides what is behind it and clashes as any other, and only
  code that needs to know more is not supported. -/
  | unsupplied (what : Unsupplied)
  deriving DecidableEq, Inhabited

/-- What the compiler lacks, for `Issue.internal`. -/
def Unsupplied.text : Unsupplied → String
  | .autoload => "autoloads"
  | .script => "classes of other languages"

/-- No `class_name` can be the same (§2.1.1 point 2): the point lists classes and autoloads,
and no enum, constant or function of the engine. -/
def Global.isTaken : Global → Bool
  | .decl _ | .autoload _ | .host _ | .unsupplied _ => true
  | .enum_ _ | .const .. | .utility _ => false

def Global.isAutoload : Global → Bool
  | .autoload _ | .unsupplied .autoload => true
  | _ => false

/-- What a path to a file leads to (§6.6.3). -/
inductive Resource where
  | missing
  | script (c : ClassRef)
  /-- A scene, and the class of its root if it is known. -/
  | scene (root : Option ClassRef)
  /-- Any other resource: the class that the engine gives it, and its script, if it has
  one. -/
  | other (cls : NameId) (script : Option ClassRef)
  /-- There is a file, but nothing tells what it holds. -/
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- A node by the class the engine gives it and its script, if it has one
(§6.6.2). -/
structure NodeClass where
  native : NameId
  script : Option ClassRef
  deriving DecidableEq, Repr, Inhabited

/-- What a path leads to from the nodes that run a class, in every scene of the
project as it opens (§6.6.2). -/
structure Nodes where
  /-- Each class once, in the order in which the scenes, by their paths, and their
  nodes have them. -/
  hits    : List NodeClass
  /-- The scenes in which it leads nowhere from some of those nodes, by their
  paths. -/
  missing : List UInt32
  /-- It leads out of a scene that the project does not open by itself, or some
  scene could not be read in full. -/
  unknown : Bool
  deriving DecidableEq, Repr, Inhabited

/-! A compiler that has only the scripts (`Front.Build`) says of the scenes and of all other files
that nobody has supplied them, and not that nothing is there. It does so with the prelude, the file
0: no path leads to it, and it is no scene. Whoever asks says that the compiler lacks it
(`Check.Engine.unsupplied`). -/

def Resource.unsupplied : Resource := .script (.script ⟨0, 0⟩)
def Nodes.unsupplied : Nodes := { hits := [], missing := [0], unknown := true }

/-- The members that a math value holds. The engine works out the others from
them, such as `Rect2.end` and `Color.h`; `x`, `y` and `z` of a `Plane` are those of
its `normal`. -/
def storedMembers : Builtin → List String
  | .vector2 | .vector2i => ["x", "y"]
  | .vector3 | .vector3i | .basis => ["x", "y", "z"]
  | .vector4 | .vector4i | .quaternion | .projection => ["x", "y", "z", "w"]
  | .rect2 | .rect2i | .aabb => ["position", "size"]
  | .transform2D => ["x", "y", "origin"]
  | .transform3D => ["basis", "origin"]
  | .plane => ["normal", "d"]
  | .color => ["r", "g", "b", "a"]
  | _ => []

/-- A value that is stored for an object. -/
structure SavedValue where
  /-- The name of the property or of the exported leaf (`hit/damage`, §6.5.1). -/
  name  : String
  value : ConstVal
  /-- See `Saved`. -/
  own   : Bool := true
  deriving Inhabited

/-- What nobody knows of an object, because a file that it rests on could not be read. All that the object says of
itself holds, but it can be less than there is (§6.6.1). -/
structure Unsure where
  /-- The engine can have made it of a class below `cls.native`. -/
  native : Bool := false
  /-- It can have a script, where `cls` has none. -/
  script : Bool := false
  /-- Other values can be stored for it. That can be so of an object whose script is known: one that a file puts on
  the root of a scene that nobody has read takes over what that scene stores there. -/
  given  : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- An object that opening the file creates. -/
structure SavedObject where
  /-- The path of a node from the root, which is `.` itself. None for a
  resource. -/
  path   : Option String
  cls    : NodeClass
  /-- Of a node. The owner of a node in an instance is the root of the
  instance. -/
  parent : Option Nat
  owner  : Option Nat
  /-- The file itself gives it its class or its script (`Saved`). -/
  own    : Bool := true
  /-- The file itself puts it under its parent, as it does with the root of an
  instance. Of a resource the same as `own`. -/
  placed : Bool := true
  /-- Where the file puts another script on a node of a scene inside: the class that the
  node has in there. -/
  was    : Option NodeClass := none
  /-- Each name once, in the order in which it is first stored, from the innermost
  scene outwards. The outermost value counts. `script` is in `cls`. -/
  given  : List SavedValue
  unsure : Unsure := {}
  deriving Inhabited

/-- A connection that the file or a scene in it stores (§7.1.2). -/
structure SavedConnection where
  source  : Nat
  signal  : String
  target  : Option Nat
  method  : String
  flags   : UInt32
  unbinds : Nat
  binds   : List ConstVal
  own     : Bool := true
  deriving Inhabited

/-- A member that an animation or a synchronizer of the file names. -/
structure SavedUse where
  /-- None where the path leads to no node. -/
  target : Option Nat
  kind   : NameKind
  name   : String
  /-- Of a method track: the arguments. -/
  args   : List ConstVal
  /-- The file itself gives the animation or the synchronizer to the node. The name can
  stand in a resource file that several scenes use. -/
  own    : Bool := true
  deriving Inhabited

/-- Who uses a scene or resource file (§6.6.1). -/
inductive SavedRole where
  /-- The project opens it by itself: the main scene, or an autoload. -/
  | entry
  /-- Another scene or resource file names it, or a string in a script is its
  path. -/
  | used
  | alone
  deriving DecidableEq, Repr, Inhabited

/-- A scene or resource file with everything it inherits, instances and
overrides put together (§6.6.1). `own` of a part says that this file writes it, and
no scene that it inherits or has an instance of: a mistake is one error, in the file
that makes it. Another script on a node of such a scene can make a mistake of what was
right there (`SavedObject.was`). -/
structure Saved where
  /-- The nodes as the tree has them, each before its children. Then the
  resources without a file of their own that values lead to, in the order in
  which they are met. The resource of a resource file is the first object. -/
  objects     : List SavedObject
  /-- Of the innermost scenes first. -/
  connections : List SavedConnection
  uses        : List SavedUse
  /-- Something of it could not be read, and which parts that bears on is not told. So of
  nothing that is not here is it known to be missing (§6.6.1), whatever the objects say.
  Where it is told, `SavedObject.unsure` has it and this is not set. -/
  partial_    : Bool
  role        : SavedRole
  deriving Inhabited

/-- An autoload as `project.godot` lists it (§6.6.2). If nobody has supplied the list, it has one
whose `resource` says so. -/
structure Autoload where
  name     : String
  resource : Resource
  /-- It has a global name. -/
  global   : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## Questions to C++ -/

/-- Each is the least power of two above the number that is meant, so that a new
declaration seldom changes the answer and what was checked with it stays
valid. -/
structure Counts where
  /-- The classes in the project's scripts and the prelude. -/
  classes : Nat
  /-- The structs and enums. -/
  datas   : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Fact where
  /-- The text of a name. -/
  | text (n : NameId)
  /-- The name with this text. -/
  | name (s : String)
  /-- The `res://` path of a file. -/
  | path (file : UInt32)
  | counts
  /-- A declaration of a script of this language, or of the prelude. -/
  | decl (d : DeclId)
  /-- The declarations directly in it, in source order. -/
  | members (d : DeclId)
  /-- Those of them with this name, in source order. The cases of an anonymous
  enum are among the names of its class (§2.1.4). -/
  | named (d : DeclId) (n : NameId)
  /-- The meanings of a name outside every class, the project's before the
  engine's. -/
  | global (n : NameId)
  | hostClass (c : ClassRef)
  /-- The names a host class declares itself, as far as they are known. -/
  | hostNames (c : ClassRef)
  /-- The nearest member of this name, up the chain of host classes, and the
  class that declares it. C++ gives every member that the engine finds by its
  name, also one that the language does not offer, such as the getter of a
  property: no script may publish its name (§6.3.1). "Nothing there" says that no such
  class has it. Where the members of an external script are not known, it is what the
  engine's class above has, and otherwise `unknown`. The `new` of such a script is a static
  method, and `unknown` where no `_init` tells what it takes (§7.3.1). -/
  | hostMember (h : HostRef) (n : NameId)
  /-- An enum of the engine: in a class or a value type, or outside. -/
  | hostEnum (owner : Option NameId) (n : NameId)
  | builtin (b : Builtin)
  /-- The engine's operators with this left operand: the type of the right one,
  and of the result. `op` is numbered as `SyntaxKinds.BinaryOp` and
  `UnaryOp` are. -/
  | operators (unary : Bool) (op : UInt8) (left : Builtin)
  /-- The file that a path names: relative to the folder of the file `within`
  for `preload` and `extends`, to the project for `load` (§6.6.3). -/
  | resource (within : Option UInt32) (path : String)
  /-- What a path leads to from the nodes that run the class `c` or one derived
  from it. -/
  | nodes (c : ClassRef) (path : String)
  /-- Where a resource that a node running the class `c` has stored in `leaf` is
  used more than once (§7.1.2): each scene that as it opens has the resource in two
  places, and, if two files store it themselves, those. By their paths. -/
  | sharers (c : DeclId) (leaf : String)
  | saved (file : UInt32)
  | autoloads
  /-- The first file whose `class_name` the parser could not read. Which name
  the project lacks for it, nobody knows. -/
  | headless
  deriving DecidableEq, Repr, Inhabited

@[reducible] def Fact.Ans : Fact → Type
  | .text _ | .path _ => String
  | .name _ => NameId
  | .counts => Counts
  | .decl _ => Option Decl
  | .members _ | .named .. => List DeclId
  | .global _ => List Global
  | .hostClass _ => Option HostClass
  | .hostNames _ => List NameId
  | .hostMember .. => Option (Option ClassRef × HostMember)
  | .hostEnum .. => Option HostEnum
  | .builtin _ => HostBuiltin
  | .operators .. => List (Option View × View)
  | .resource .. => Resource
  | .nodes .. => Nodes
  | .sharers .. => List UInt32
  | .saved _ => Option Saved
  | .autoloads => List Autoload
  | .headless => Option UInt32

/-- "Nothing there". -/
instance : (f : Fact) → Inhabited f.Ans
  | .text _ | .path _ => ⟨""⟩
  | .name _ => ⟨0⟩
  | .counts => ⟨default⟩
  | .decl _ | .hostClass _ | .hostMember .. | .hostEnum .. | .saved _ | .headless => ⟨none⟩
  | .members _ | .named .. | .global _ | .hostNames _ | .operators .. | .sharers .. | .autoloads => ⟨[]⟩
  | .builtin _ => ⟨default⟩
  | .resource .. => ⟨.missing⟩
  | .nodes .. => ⟨default⟩

/-! ## Items: what earlier calls worked out -/

/-- What a type path stands for before type arguments are put in. -/
inductive Named where
  /-- A type that takes none. -/
  | type (t : Ty)
  /-- A class, struct, interface or enum of a script. `outer` are the arguments
  of the declarations around it; its own are still to come, if it takes any. -/
  | decl (d : DeclId) (outer : List Ty)
  /-- `Array`, `Dictionary` and `PackedScene` are types without arguments too
  (§2.7.2). -/
  | array | dict | packedScene | result | task | settled
  | void
  /-- One of the five names that only a constraint can use (§2.7.1). -/
  | cap (c : Cap)
  deriving DecidableEq, Inhabited

inductive AliasAns where
  /-- An error has been reported. -/
  | failed
  /-- The constant is no alias of a type (§2.3). -/
  | value
  | named (n : Named)
  deriving DecidableEq, Inhabited

/-- Part of a declaration's header, for the type relations. `fault`: an error
in it, or in the header of a declaration above, made Lean put a substitute in
its place. Without a fault it is what the source says. -/
structure Header (α : Type) where
  says  : α
  fault : Bool
  deriving DecidableEq, Inhabited

/-- What a class says of the declarations above it. -/
structure ClassLinks where
  base       : ClassApp
  implements : List IfaceApp
  depth      : Nat
  deriving DecidableEq, Inhabited

structure IfaceLinks where
  parents : List IfaceApp
  depth   : Nat
  deriving DecidableEq, Inhabited

/-- Which type of a declaration. -/
inductive Part where
  /-- Of a variable, constant or field. -/
  | value
  /-- Of a parameter of a function or signal. -/
  | param (i : Nat)
  /-- What a function returns; of an `async` one, what it completes with. -/
  | result
  /-- The type in `@parent(T)` or `@owner(T)` on a class (§6.6.2). -/
  | parent
  | owner
  deriving DecidableEq, Repr, Inhabited

inductive ConstAns where
  | failed
  | value (v : ConstVal)
  /-- The default of a struct's field that is no constant. That is no error, unless a constant
  uses the default (§3.6.3 point 1). -/
  | loose
  deriving Inhabited

/- What a body is of its owner. -/
export CoreK (Role)

structure BodyId where
  owner : DeclId
  role  : Role
  deriving DecidableEq, Repr, Inhabited

/-- A place that creates an instance and gives some fields by name. Whether they
are enough is asked once every `_init` has been checked (§5.1.2). -/
structure Creation where
  node  : UInt32
  cls   : DeclId
  given : List DeclId := []
  /-- By a scene whose root is known to be a `cls` and no more, so that fields it
  can store do not count as missing (§6.6.3). -/
  scene : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What others need to know of a checked body. Where the body has an error, a
summary makes none elsewhere: `assigns` and `superInit` hold as far as some way
to repair it could make them so, and the rest is only what is certain
(`Summary.le`). -/
structure Summary where
  /-- Of `_init`: the fields it has assigned whole at every normal exit
  (§5.1.2). -/
  assigns : List DeclId := []
  /-- Of `_init`: `super(...)` has returned at every normal exit. -/
  superInit : Bool := false
  /-- Of an accessor: the properties whose backing slot it reads (§2.2). -/
  reads : List DeclId := []
  /-- The files whose loading has to end before this file's does (§6.6.3),
  each once, and the node that first asks for it, which the error of a cycle
  points to. -/
  loads : List (UInt32 × UInt32) := []
  creations : List Creation := []
  deriving DecidableEq, Repr, Inhabited

/-- One declaration can have several items, each waited for on its own, so
that code waits only for what decides it. -/
inductive Item where
  /-- The constant `k` as an alias (§2.3). With `under := some c`, as the
  `extends` of class `c` reads it: without the names that `c` inherits
  (§2.3). -/
  | alias (k : DeclId) (under : Option DeclId)
  /-- What `extends` names. -/
  | base (c : DeclId)
  /-- The constraints of the type parameters that a declaration itself has, one
  for each in order. -/
  | params (d : DeclId)
  /-- What stands above a class in `extends` and `implements`, once nothing
  there leads back to it. -/
  | cls (c : DeclId)
  | iface (i : DeclId)
  /-- The type of a part, written or inferred. -/
  | type (d : DeclId) (p : Part)
  /-- The value of a constant or of a case, and of a field's default as a
  constant (§3.6.3). -/
  | const (d : DeclId)
  /-- Whether the types in the declaration's header and parts meet every
  constraint (`Front.Legal`). -/
  | legal (d : DeclId)
  | body (b : BodyId)
  /-- The slots of `C` that its construction does not guarantee: `required(C)`
  less what `_init` assigns (§5.1.2). -/
  | required (c : DeclId)
  /-- That a file can be loaded: every file it has to wait for can. -/
  | loaded (file : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- The class whose `extends` the call reads, so that no base of it is known yet (§2.3). -/
def Item.under : Item → Option DeclId
  | .alias _ under => under
  | .base c => some c
  | _ => none

def Item.owner : Item → DeclId
  | .alias k _ => k
  | .base d | .params d | .cls d | .iface d | .type d _ | .const d | .legal d | .required d => d
  | .body b => b.owner
  | .loaded file => ⟨file, 0⟩

@[reducible] def Item.Ans : Item → Type
  | .alias .. => AliasAns
  | .base _ => Option ClassApp
  | .params _ => Header (List Bound)
  | .cls _ => Header ClassLinks
  | .iface _ => Header IfaceLinks
  | .type .. => Option View
  | .const _ => ConstAns
  | .legal _ => Bool
  | .body _ => Summary
  | .required _ => List DeclId
  | .loaded _ => Unit

instance : (i : Item) → Inhabited i.Ans
  | .alias .. => ⟨.failed⟩
  | .base _ => ⟨none⟩
  | .params _ => ⟨⟨[], true⟩⟩
  | .cls _ => ⟨⟨default, true⟩⟩
  | .iface _ => ⟨⟨default, true⟩⟩
  | .type .. => ⟨none⟩
  | .const _ => ⟨.failed⟩
  | .legal _ => ⟨false⟩
  | .body _ => ⟨{}⟩
  | .required _ => ⟨[]⟩
  | .loaded _ => ⟨()⟩

/-- The answer says that an error has been reported where the item is
declared, or on something it rests on. A judgement that fails and has read
such an answer reports nothing, and names the item as its reason. -/
def Item.failed : (i : Item) → i.Ans → Bool
  | .alias .., .failed => true
  | .alias .., _ => false
  | .base _, a => a.isNone
  | .params _, a => a.fault
  | .cls _, a => a.fault
  | .iface _, a => a.fault
  | .type .., a => a.isNone
  | .const _, .failed => true
  | .const _, _ => false
  | .legal _, a => !a
  | .body _, _ | .required _, _ | .loaded _, _ => false

/-! ## Headers that a type is compared by

A relation between types climbs from the lower one to the other. Whether it holds
rests on the headers above the lower one (`Front.Reads`). -/

section
-- `own d`: the class `d` is of this language, so it has a header.
variable (own : DeclId → Bool) (Δ : Env)

def clsRead : ClassRef → List Item
  | .script d => if own d then [.cls d] else []
  | .engine _ => []

def upperRead : Upper → List Item
  | .cls a => clsRead own a.cls
  | .iface a => [.iface a.iface]

mutual

/-- The headers that a relation climbs from in a type that is the lower side, or
with `low = false` the upper one. Type arguments of classes, arrays and
dictionaries are compared as they are, so nothing in them is climbed from. -/
def lows (low : Bool) : Ty → List Item
  | .cls c _ => if low then clsRead own c else []
  | .iface i _ => if low then [.iface i] else []
  | .param p => if low then (Δ.bound? p).elim [] fun b => b.uppers.flatMap (upperRead own) else []
  | .option t | .task t | .settled t | .packedScene t => lows low t
  | .result t e => lows low t ++ lows low e
  | .func _ ps qs r t => lowsAll (!low) ps ++ lowsAll (!low) qs ++ lowsRest (!low) r ++ lows low t
  | _ => []

def lowsAll (low : Bool) : List Ty → List Item
  | [] => []
  | t :: ts => lows low t ++ lowsAll low ts

def lowsRest (low : Bool) : Option Ty → List Item
  | none => []
  | some t => lows low t

end
end

/-- The types by which a member is compared with another one. Those of a signal
have to be the same, so nothing is climbed from. -/
def _root_.Types.MemberKind.compared : MemberKind → List Ty
  | .method m _ => m.sig.ret :: (m.sig.req ++ m.sig.opt ++ m.sig.rest.toList ++
      m.typeParams.flatMap (·.bound.uppers.map Upper.ty))
  | .prop r w => r :: w.toList
  | .signal _ | .other | .unknown => []

/-! ## The language's own declarations

They are in the prelude (src/compiler/outline/decl_facts.cpp), a script of its own. C++
takes its file and its declarations in before any other (base::ProjectTables), so their
numbers are fixed, like those of the words. -/

def conversionError : DeclId := ⟨0, 1⟩
def cancelReason : DeclId := ⟨0, 3⟩

/-- `Object`, below which every class stands: the base in place of a wrong
one. -/
def object : ClassApp := ⟨.engine Word.Object, []⟩

/-! ## The view -/

structure DeclView where
  fact : (f : Fact) → f.Ans
  item : (i : Item) → i.Ans

namespace DeclView
variable (v : DeclView)

def decl? (d : DeclId) : Option Decl := v.fact (.decl d)

def name (s : String) : NameId := v.fact (.name s)

/-- The type of the part is written in the source. -/
def written (d : DeclId) (p : Part) : Bool :=
  match p with
  | .value | .result => (v.decl? d).any (·.typed)
  | .param i => (v.decl? d).any fun e => e.params[i]?.any (·.typed)
  | .parent | .owner => true

/-- The cases that stand before the case `c` in its enum, in the order of the
source. A bare name in the number of `c` means one of them first, and without a
number `c` follows the last one (§2.1.4). -/
def casesBefore (c : DeclId) : List DeclId :=
  match v.decl? c with
  | some { kind := .case, parent := some e, .. } => (v.fact (.members e)).takeWhile (· != c)
  | _ => []

/-! ### Order of work -/

/-- An item asks only for items of a lower stratum, and of its own stratum for
those that `asksAlike` allows. -/
def stratum : Item → Nat
  | .alias .. | .base _ => 1
  | .params _ | .cls _ | .iface _ => 2
  | .type d p => if v.written d p then 2 else 3
  | .const _ => 3
  | .legal _ => 4
  | .body _ => 5
  | .required _ | .loaded _ => 6

/-- Items of one stratum that may wait for one another. So a cycle of waiting
items is one of these, and each is an error of the program:

- `alias` and `base`: an alias that leads to itself (§2.3), or a base class
  that is only found through itself;
- `cls` and `iface`: `extends` or `implements` that leads back (§2.1.1). They ask
  for the ones above only for their depth;
- inferred `type`s and `const`s: §3.2.2, §3.6.3. Of its own enum a case asks only
  for the ones before it: any other in its number is an error at once (§2.1.4);
- `loaded`: files that wait for each other to load (§6.6.3).

A `legal` asks for those of the declaration's own members, whose heads the call
does not get, and of the aliases that its head names. No member asks for its
owner's, and an alias that leads to itself has failed before. -/
def asksAlike : Item → Item → Bool
  | .alias .., .alias .. | .alias .., .base _ | .base _, .alias .. | .base _, .base _ => true
  | .cls _, .cls _ | .cls _, .iface _ | .iface _, .iface _ => true
  | .type d p, .type .. | .type d p, .const _ => !v.written d p
  | .const _, .type .. => true
  | .const c, .const d =>
    match v.decl? c, v.decl? d with
    | some { kind := .case, parent := p, .. }, some { kind := .case, parent := q, .. } =>
      p != q || (v.casesBefore c).contains d
    | _, _ => true
  | .loaded _, .loaded _ => true
  | .legal d, .legal m => (v.decl? m).any fun e => e.parent == some d || e.kind == .const && !e.typed
  | _, _ => false

/-- Whether the call that works out `i` may ask for `j`. -/
def mayAsk (i j : Item) : Bool :=
  v.stratum j < v.stratum i || (v.stratum j == v.stratum i && asksAlike v i j)

/-- Whether it may ask for `f`. To know which nodes run a class or one derived
from it, C++ reads the `base` of the classes in the scenes, and waits for one
that is not worked out as for any item. -/
def mayAskFact (i : Item) : Fact → Bool
  | .nodes .. | .sharers .. => 1 < v.stratum i
  | _ => true

/-! ### Type parameters -/

/-- `d` and the declarations around it, `d` first. C++ numbers a path after the
path it extends, so the walk ends. -/
def around (d : DeclId) : List DeclId :=
  match v.decl? d with
  | some { parent := some p, .. } => if _h : p.path < d.path then d :: around p else [d]
  | _ => [d]
termination_by d.path.toNat
decreasing_by exact UInt32.lt_iff_toNat_lt.mp _h

/-- How many type parameters `d` has itself. -/
def arity (d : DeclId) : Nat := (v.decl? d).elim 0 (·.typeParams.length)

/-- Those that `d` has itself. How many there are and which, the source says;
only their constraints are looked up, and only where there are any. So whether
a type has the right number of arguments never depends on an item. -/
def ownParams (d : DeclId) : List TypeParam :=
  if v.arity d = 0 then []
  else
    let bounds := (v.item (.params d)).says
    (List.range (v.arity d)).map fun i => ⟨⟨d, i⟩, bounds.getD i {}⟩

/-- The type parameters in scope in `d`, those of the outermost declaration
first (§2.7.3). -/
def env (d : DeclId) : Env := (v.around d).reverse.flatMap v.ownParams

/-! ### Entries for the type relations -/

/-- The first of a list of declarations that is of kind `k`. -/
def firstOf (k : DeclKind) (ds : List DeclId) : Option DeclId :=
  ds.find? fun d => (v.decl? d).any (·.kind == k)

/-- The members of `d` of kind `k` that have a name, by name, the first of
each name. A second one of the same name is an error (§2.2) that the check of
`d` reports. -/
def membersOf (d : DeclId) (k : DeclKind) : List (NameId × DeclId) :=
  (v.fact (.members d)).foldr (init := []) fun m rest =>
    match v.decl? m with
    | some { kind, name := some n, .. } =>
      if kind == k then (n, m) :: rest.filter (·.1 != n) else rest
    | _ => rest

/-- The type of a part, or `int` in place of one that has an error.

Only a demand may rest on that (`Out.Judge.demand`): that a type is ordered, can
be encoded or built, or meets a constraint. `int` does all of it, so where the
answer is no, it is no whatever the type should have been. A yes says nothing if
such a part has a say in it. Whoever goes on with a yes, or compares the type with
another one, as members of classes and interfaces are, asks the item itself. -/
def partTy (d : DeclId) (p : Part) : Ty := ((v.item (.type d p)).map TyN.ty).getD (.builtin .int)

def cls? (c : ClassRef) : Option ClassEntry :=
  match c with
  | .engine _ => (v.fact (.hostClass c)).map (·.entry)
  | .script d =>
    match v.decl? d with
    | some e =>
      if e.kind == .cls then
        let up := (v.item (.cls d)).says
        some { typeParams := v.env d, base := some up.base, implements := up.implements, depth := up.depth }
      else none
    | none => (v.fact (.hostClass c)).map (·.entry)

/-- How far up the walk from a class or an interface can go. What needs only
this asks here: the whole entry also asks for constraints. -/
def classDepth (c : ClassRef) : Nat :=
  match c with
  | .script d =>
    if (v.decl? d).isSome then (v.item (.cls d)).says.depth
    else (v.fact (.hostClass c)).elim 0 (·.depth)
  | .engine _ => (v.fact (.hostClass c)).elim 0 (·.depth)

def ifaceDepth (i : DeclId) : Nat := (v.item (.iface i)).says.depth

def iface? (i : DeclId) : Option IfaceEntry :=
  match v.decl? i with
  | some e =>
    if e.kind == .iface then
      let up := (v.item (.iface i)).says
      some { typeParams := v.env i, parents := up.parents, depth := up.depth }
    else none
  | none => none

def struct? (s : DeclId) : Option StructEntry :=
  match v.decl? s with
  | some e =>
    if e.kind == .struct_ then
      some
        { typeParams := v.env s
          fields := (v.membersOf s .field).map fun f =>
            { name := f.1, hasDefault := (v.decl? f.2).any (·.init) } }
    else none
  | none => none

def enum? (d : DeclId) : Option EnumEntry :=
  match v.decl? d with
  | some e =>
    if e.kind == .enum_ then
      let cases := v.membersOf d .case
      some
        { typeParams := v.env d
          cases :=
            if e.payload then
              .payload (cases.map fun c =>
                (c.1, (v.membersOf c.2 .field).map fun f => (f.1, v.partTy f.2 .value)))
            else .plain (cases.map (·.1)) }
    else none
  | none => none

def fieldTy? (s : DeclId) (n : NameId) : Option Ty :=
  (v.firstOf .field (v.fact (.named s n))).map (v.partTy · .value)

/-- The number of a case, or 0 in place of one that has an error. A demand may
rest on that as on `partTy`: an enum with a 0 has a default value (§2.2). -/
def caseNumber? (e : DeclId) (n : NameId) : Option Int64 :=
  (v.firstOf .case (v.fact (.named e n))).map fun c =>
    match v.item (.const c) with
    | .value (.int k) => k
    | _ => 0

/-! ### Signatures -/

end DeclView

/-- A signature with the names of the signals in it. -/
structure SigView where
  async : Bool
  req   : List View
  opt   : List View
  rest  : Option View
  ret   : View
  deriving Inhabited

def SigView.sig (s : SigView) : FuncSig where
  async := s.async
  req := s.req.map TyN.ty
  opt := s.opt.map TyN.ty
  rest := s.rest.map TyN.ty
  ret := s.ret.ty

def SigView.view (s : SigView) : View := .mkFunc s.async s.req s.opt s.rest s.ret

/-- The type of one argument of a variadic tail declared `...xs: t`. -/
def restElem : View → View
  | .array t => t
  | _ => .variant

namespace DeclView
variable (v : DeclView)

/-- The types of the parameters, with what the source says of each; none if one
has an error. -/
def paramViews (d : DeclId) (e : Decl) : Option (List (ParamDecl × View)) :=
  e.params.zipIdx.mapM fun (p, i) => (v.item (.type d (.param i))).map (p, ·)

/-- The signature of a function; none if a part of it has an error. It asks for
every part, so what needs only the result asks for `.type d .result`. -/
def sigView? (d : DeclId) : Option SigView :=
  match v.decl? d with
  | some e => do
    let ps ← v.paramViews d e
    let ret ← v.item (.type d .result)
    let fixed := ps.filter (!·.1.rest)
    some
      { async := e.async
        req := (fixed.filter (!·.1.optional)).map (·.2)
        opt := (fixed.filter (·.1.optional)).map (·.2)
        rest := (ps.find? (·.1.rest)).map (restElem ·.2)
        ret }
  | none => none

/-- A signal's type. Its parameter names are its own (§3.4.3). -/
def signalView? (d : DeclId) : Option View :=
  match v.decl? d with
  | some e => do
    let ps ← v.paramViews d e
    some (.signal (e.params.mapM (·.name)) (ps.map (·.2)))
  | none => none

/-! ### Members

What two classes or interfaces are compared by (§3.1.3). Listed is every
name that a class below cannot take for something else (§2.2): fields and
properties, methods, signals, and as `.other` static members, constants, nested
types and the cases of an anonymous enum. A member that is not `pub` is listed
as well, since it still takes the name; `pub := false` says that it serves no
interface.

Not listed: the functions `_init` and `_static_init`, which every class has of its
own (§2.2); type parameters (§2.2); declarations without a name. A name
declared twice counts as its first declaration. -/

/-- The names of `d` itself. -/
def scriptNames (d : DeclId) : List NameId :=
  let own := (v.fact (.members d)).flatMap fun m =>
    match v.decl? m with
    | some e@{ name := some n, .. } => if e.isInit || e.isStaticInit then [] else [n]
    -- The cases of an anonymous enum are names of the class.
    | some { kind := .enum_, name := none, .. } => (v.membersOf m .case).map (·.1)
    | _ => []
  own.eraseDups

/-- The class `d` or a script class above it declares the method `n` as `pub`,
so that every method overriding it is public too (§2.4). `depth` bounds the
walk. -/
def publicAbove (n : NameId) : Nat → DeclId → Bool
  | 0, _ => false
  | k + 1, d =>
    (v.fact (.named d n)).any (fun m => (v.decl? m).any fun e => e.kind == .func && e.pub) ||
    match (v.item (.cls d)).says.base.cls with
    | .script b => (v.decl? b).isSome && publicAbove n k b
    | .engine _ => false

/-- The constraints around `d` have no error. -/
def bounded (d : DeclId) : Bool :=
  (v.around d).all fun a => v.arity a == 0 || !(v.item (.params a)).fault

/-- A member for a comparison in the scope `Δ`. It is `unknown` where a header
that the comparison climbs from has a fault, as that of `Broken` in
`var x: Broken`: it could fail for no other reason. -/
def known (Δ : Env) (k : MemberKind) : MemberKind :=
  let own d := (v.decl? d).isSome
  let ts := k.compared
  if (lowsAll own Δ true ts ++ lowsAll own Δ false ts).all fun i => !i.failed (v.item i) then k else .unknown

/-- What the declaration `m` of `d` says of its name. It is `unknown` also where
one of its types or a constraint around it has an error. -/
def scriptMember? (d m : DeclId) (e : Decl) : Option Member :=
  let ofIface := (v.decl? d).any (·.kind == .iface)
  let pub := ofIface || e.pub
  let known (k : Option MemberKind) : MemberKind :=
    match k with
    | some k => if v.bounded m then v.known (v.env m) k else .unknown
    | none => .unknown
  match e.kind with
  | .var =>
    if e.static then some ⟨pub, .other⟩
    else some ⟨pub, known ((v.item (.type m .value)).map fun t =>
      .prop t.ty (if ofIface && e.annotations.contains Word.readonly then none else some t.ty))⟩
  | .func =>
    if e.static then some ⟨pub, .other⟩
    else some
      ⟨pub || (match e.name with
          | some n => v.publicAbove n (v.classDepth (.script d) + 1) d
          | none => false),
        known ((v.sigView? m).map fun s => .method ⟨v.ownParams m, s.sig⟩ false)⟩
  | .signal => some ⟨pub, known ((v.paramViews m e).map fun ps => .signal (ps.map (·.2.ty)))⟩
  | _ => some ⟨pub, .other⟩

/-- An engine method that is not virtual cannot be overridden (§2.6.3), and a
method of an external script by no class of this language (§7.3.1). -/
def hostMember : HostMember → Member
  | .method f =>
    if f.static then ⟨true, .other⟩
    else
      let fixed := f.params.filter (!·.optional)
      ⟨true, .method
        ⟨[], { async := false, req := fixed.map (·.type.ty)
               opt := (f.params.filter (·.optional)).map (·.type.ty)
               rest := f.rest.map TyN.ty, ret := f.result.ty }⟩
        (!f.virtual)⟩
  | .prop r w _ _ _ _ => ⟨true, .prop r.ty (w.map TyN.ty)⟩
  | .signal t =>
    match t with
    | .signal _ ps => ⟨true, .signal (ps.map TyN.ty)⟩
    | _ => ⟨true, .other⟩
  | .const .. | .enum_ _ | .cls _ | .unknown => ⟨true, .other⟩

def memberNames : OwnerRef → List NameId
  | .iface i => v.scriptNames i
  | .cls (.script d) =>
    if (v.decl? d).isSome then v.scriptNames d else v.fact (.hostNames (.script d))
  | .cls c => v.fact (.hostNames c)

def hostMember? (c : ClassRef) (n : NameId) : Option Member :=
  match v.fact (.hostMember (.cls c) n) with
  | some (some o, m) =>
    -- A script of another language can name a class of this one.
    if o == c then some { hostMember m with kind := v.known [] (hostMember m).kind } else none
  | _ => none

def member? (o : OwnerRef) (n : NameId) : Option Member :=
  let script (d : DeclId) : Option Member :=
    match v.fact (.named d n) with
    | m :: _ => (v.decl? m).bind (v.scriptMember? d m)
    | [] => none
  match o with
  | .iface i => script i
  | .cls (.script d) => if (v.decl? d).isSome then script d else v.hostMember? (.script d) n
  | .cls c => v.hostMember? c n

/-! ### The view as the type relations read it -/

/-- The relations ask for it at every step, so it is made without a question. -/
def hier : Hier where
  objectId := Word.Object
  refCountedId := Word.RefCounted
  resourceId := Word.Resource
  packedSceneId := Word.PackedScene
  nodeId := Word.Node
  conversionErrorId := conversionError
  cancelReasonId := cancelReason
  positional i := v.name s!"_{i}"
  cls? := v.cls?
  iface? := v.iface?
  struct? := v.struct?
  enum? := v.enum?
  engineEnum? o n :=
    match v.fact (.hostEnum o n) with
    | some e => if e.bitfield then none else some ⟨e.hasZero⟩
    | none => none
  fieldTy? := v.fieldTy?
  caseNumber? := v.caseNumber?
  memberNames := v.memberNames
  member? := v.member?
  declCount _ := (v.fact .counts).datas

end DeclView

/-! ## The nearest engine class -/

/-- The first engine class on the way up from `c` (`nativeBase`, §2.1.1). -/
inductive NativeBase (H : Hier) : ClassRef → NameId → Prop where
  | engine (n : NameId) : NativeBase H (.engine n) n
  | up {d : DeclId} {e : ClassEntry} {b : ClassApp} {n : NameId} :
      H.cls? (.script d) = some e → e.base = some b → NativeBase H b.cls n →
      NativeBase H (.script d) n

def nativeFrom (H : Hier) : Nat → ClassRef → NameId
  | _, .engine n => n
  | 0, _ => H.objectId
  | k + 1, .script d =>
    match (H.cls? (.script d)).bind (·.base) with
    | some b => nativeFrom H k b.cls
    | none => H.objectId

/-- `nativeBase(c)`. It is worked out from the entries when asked, so no stored
answer can disagree with them. -/
def nativeBase (H : Hier) (c : ClassRef) : NameId :=
  nativeFrom H ((H.cls? c).elim 0 (·.depth)) c

end Front
