module

public import Front.Decls

public section

/-
What a build gets about the project beside its scripts: which files there are, what the scene and
resource files say, each by itself and as it is written, and the settings that lead to scenes.

C++ reads the files (src/compiler/scene/scene_model.h) and hands them over. Where a path leads, what a
scene is once it is open and what nobody knows of it is worked out here (`Front.Scene.Open`).
-/

namespace Front.Scene

/-- From 1 on. What the engine has read has none. -/
structure Mark where
  line   : UInt32
  column : UInt32
  deriving DecidableEq, Repr, Inhabited

/-! ## Values -/

/-- The type of what is in a typed container. -/
inductive Elem where
  /-- By its name in the engine: `int`, `Node`. -/
  | engine (name : String)
  /-- An `External` by its id. -/
  | script (id : String)
  /-- Such as a script inside the file. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- A value as the file has it. -/
inductive Value where
  | null
  | bool (b : Bool)
  | int (n : Int64)
  | float (bits : UInt64)
  | string (s : String)
  | stringName (s : String)
  | nodePath (s : String)
  /-- `Vector2(1, 2)`, `PackedInt32Array(…)`, `RID()`: only the type. No rule looks into it. -/
  | construct (type : String)
  | array (of : Option Elem) (vs : List Value)
  | dict (of : Option (Elem × Elem)) (kvs : List (Value × Value))
  /-- An `External` by its id. -/
  | ext (id : String)
  /-- One of `Layer.subs` by its id. -/
  | sub (id : String)
  /-- `Resource("res://…")` -/
  | file (path : String)
  /-- `Object(Gradient, "offsets": …)` -/
  | object (cls : String) (props : List (String × Value))
  /-- The reader could not read it. -/
  | unread
  deriving Inhabited

structure Prop_ where
  name    : String
  value   : Value
  /-- The paths in the value stand for the nodes themselves (`node_paths`). -/
  toNodes : Bool := false
  mark    : Option Mark := none
  deriving Inhabited

/-- The last one of a name counts. -/
def find? (props : List Prop_) (name : String) : Option Prop_ :=
  props.foldl (init := none) fun found p => if p.name == name then some p else found

/-- The script instance stores this list before the containers whose labels it restores. -/
def storedContainers (props : List Prop_) : List String :=
  match find? props ":pet_containers" with
  | some { value := .string names, .. } => names.splitOn ","
  | _ => []

/-! ## A file -/

/-- Another file, as this one names it. -/
structure External where
  id   : String
  path : String
  uid  : Option String

/-- A resource inside the file, or the one that a resource file has. -/
structure Sub where
  id    : String
  type  : String
  props : List Prop_
  /-- Of its header. -/
  mark  : Option Mark := none
  deriving Inhabited

inductive Script_ where
  /-- The file says nothing of it. -/
  | kept
  /-- `script = null` -/
  | cleared
  | set (v : Value)
  deriving Inhabited

structure Node where
  name        : String
  /-- The path from the root of the file, as written; none for the root. -/
  parent      : Option String
  /-- The ids of the owners on the way and of the node, by which the engine finds one whose path has
  changed. So for the owner and the ends of a connection. -/
  parentIds   : List Int32
  /-- 0 for none. -/
  id          : Int32
  /-- None where the file only changes a node of an inner scene, and for an instance. -/
  type        : Option String
  /-- The scene that it is an instance of, by the id of an `External`; of the root the scene it inherits. -/
  inst        : Option String
  /-- The path of a scene that the game loads later. -/
  placeholder : Option String
  owner       : Option String
  ownerIds    : List Int32
  /-- The place among its siblings, or -1. -/
  index       : Int32
  script      : Script_
  props       : List Prop_
  /-- Of its name. -/
  mark        : Option Mark

structure Connection where
  signal     : String
  source     : String
  target     : String
  method     : String
  sourceIds  : List Int32
  targetIds  : List Int32
  flags      : UInt32
  unbinds    : Nat
  binds      : List Value
  signalMark : Option Mark
  methodMark : Option Mark
  deriving Inhabited

/-- The engine takes nothing of a file with a mistake. -/
structure Broken where
  mark : Option Mark
  text : String

/-- What one file says, without anything from another. -/
structure Layer where
  externals   : List External
  subs        : List Sub
  /-- Of a resource file. A scene has none. -/
  own         : Option Sub
  nodes       : List Node
  connections : List Connection
  /-- Where the reader has stopped. What stands before that is here. -/
  broken      : Option Broken

inductive Base where
  | file (path : String)
  | engine (name : String)

/-- A script in another language. -/
structure Foreign where
  /-- Its global name. -/
  name     : Option String
  base     : Option Base
  /-- The texts in it that may be paths of scenes and resources. -/
  mentions : List String

/-- Why nobody has what is in a scene or resource file. -/
inductive Unread where
  | unreadable
  /-- The engine did not load it. -/
  | refused
  /-- Nobody has asked the engine to. -/
  | notAsked
  deriving DecidableEq, Repr, Inhabited

inductive Held where
  | layer (l : Layer)
  | script (s : Foreign)
  | unread (why : Unread)
  /-- Neither a script nor a scene nor a resource with properties. -/
  | other

structure File where
  path : String
  /-- The class that the engine gives it, or nothing if it has not said. -/
  type : String
  held : Held

/-! ## The project -/

structure Autoload where
  name   : String
  path   : String
  /-- It has a global name. -/
  global : Bool

structure World where
  /-- Every file but the scripts of this language, by the paths. -/
  files     : List File
  /-- The folders that nobody has looked into. Each ends with a slash. -/
  skipped   : List String
  /-- The path of each uid that some file writes and the engine knows. -/
  uids      : List (String × String)
  main      : Option String
  autoloads : List Autoload

end Front.Scene
