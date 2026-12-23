import Front.Check.Cx
import Front.Check.Scene
import Front.Check.Scenes

/-
What the project says of the engine's objects, beyond the engine's API (§6.6): the node at a
written path, the parent and the owner that a class names, what a resource file holds, and the
class that an argument names.

Here are the facts, each a judge that gives a type. The operations that take these types are in
`Front.Check.Scenes`, and `Read` and `Call` bring the two together.

**What C++ says of a path is in three parts** (`Front.Nodes`): what it leads to, the scenes in
which it leads nowhere, and whether something could not be read or lies in a scene that the
project does not open by itself. Only the second makes an error. The last one takes nothing away
from the first two, and is never a node that is missing.
-/

namespace Check.Engine
open Types Out
open Front (HostFunc HostMember Nodes NodeClass Resource Part)
open Builtin (nodeTy resourceTy)

section
variable {σ : Type} [Info σ]

/-- The class of a script that a receiver of the type `t` has. -/
def scriptOf : View → Option (DeclId × List View)
  | .cls (.script d) args => some (d, args)
  | _ => none

/-! ## The parent and the owner (§6.6.2 point 3) -/

/-- What `@parent` or `@owner` says for a receiver of the type `of`, on its class or on one
above. -/
def relative (p : Part) (of : View) : J σ (Option Ty) := do
  let some (d, args) := scriptOf of | return none
  return (← marked p (match p with | .parent => "parent" | _ => "owner") (← walkBound) d args).map (·.1)

/-! ## Paths to nodes (§6.6.2 point 2) -/

/-- Where a path goes. -/
inductive Goes where
  /-- To the parent of the node itself, and no further. -/
  | parent
  /-- `/root/X` -/
  | root (name : String)
  /-- Any other path from the root of the tree. -/
  | far
  /-- From the node on, through a scene. -/
  | near
  deriving DecidableEq, Repr

def goes (path : String) : Goes :=
  let steps := (path.splitOn "/").filter fun s => !s.isEmpty && s != "."
  if path.startsWith "/" then
    match steps with
    | ["root", x] => .root x
    | _ => .far
  else if steps == [".."] then .parent else .near

/-- A type that a node can be asked to have: what a place wants of `$Path`, or of the node in
`get_node_or_null(...)`. -/
def asked : Option View → Option Ty
  | some (.option t) => asked (some t)
  | some t => match t with
    | .cls c _ => if c = .engine Front.Word.Object then none else some t.ty
    | .iface .. => some t.ty
    | _ => none
  | none => none

/-- The nearest class above all of them (§3.2.3 point 4). -/
def nearest (Δ : Env) (cs : List NodeClass) : J σ Ty := do
  let ts := cs.map typeOfClass
  match ts with
  | [] => return nodeTy
  | t :: rest =>
    if rest.all (· == t) then return t
    let gs := ts.map fun t => .val {} t
    return (← .rests (Front.commonReads Δ gs) (commonIn Δ gs) (common_reads Δ gs)).getD nodeTy

/-- What an autoload is. -/
def classOfFile : Resource → Ty
  | .script c | .scene (some c) => .cls c []
  | _ => nodeTy

/-- The autoload with the global name `name`. -/
def autoloadAt (name : String) : J σ (Option Ty) := do
  return ((← .fact .autoloads).find? fun a => a.global && a.name == name).map fun a => classOfFile a.resource

/-- The scenes that lack a node, each by its root. -/
def lacking (ns : Nodes) : List Stand := ns.missing.map fun f => .saved f (.object 0)

/-- The type of the node at a path from the node that runs the code, whose class is `of`.
`want`: what its place asks for. `maybe`: it may be missing (`get_node_or_null`). -/
def fromSelf (Δ : Env) (at_ : Place) (of : View) (path : String) (maybe : Bool) (want : Option Ty) : J σ Ty := do
  let some (d, _) := scriptOf of | return want.getD nodeTy
  let ns ← .fact (.nodes (.script d) path)
  if !ns.missing.isEmpty then
    if !maybe then
      -- Of a node that is nowhere there is no type either.
      if ns.hits.isEmpty then .refuse (.noNode path) at_ (lacking ns)
      .report ⟨.noNode path, .code at_, lacking ns⟩
    else if ns.hits.isEmpty && !ns.unknown then .report ⟨.nodeNowhere path, .code at_, []⟩
  match want with
  | none => nearest Δ ns.hits
  | some t =>
    -- Each of them by its script or by the class that the engine gives it.
    for c in ns.hits do
      if !(← isA c t) then .refuse (.notTestable (typeOfClass c) t) at_
    return t

/-- The same from another object, whose static type is `of`: only what all places that are known
agree on, and nothing is asked of the places. -/
def fromOther (of : View) (path : String) : J σ Ty := do
  let .cls c@(.script _) _ := of | return nodeTy
  match (← .fact (.nodes c path)).hits.map typeOfClass with
  | [] => return nodeTy
  | t :: ts => return if ts.all (· == t) then t else nodeTy

end

/-! ## With the state -/

/-- The type of the object that something is asked of. `on` is the node before the dot; without
one it is `self`. -/
def receiver (c : Cx) (on : Option UInt32) : Judge St View :=
  match on with
  | some b => look (.type b)
  | none => pure c.view

/-- The name `x` alone means the autoload here: nothing nearer has that name. -/
def means (c : Cx) (x : NameId) : Judge St Bool := do
  if !(← look (.named x)).isEmpty then return false
  for a in c.here.levels do
    if (← levelIn c.here x true a).1.isSome then return false
  return (← .fact (.global x)).any (· matches .autoload _)

/-- The type of the node at `path`, seen from a receiver of the type `of`. `from_`: the path to
that from the node that runs the code, if it is known. A call puts the `?` of `get_node_or_null`
around it. -/
def nodeAt (c : Cx) (at_ : Place) (of : View) (from_ : Option String) (path : Option String) (maybe : Bool) (goal : Option View) :
    Judge St Ty := do
  let some path := path | return nodeTy
  match goes path with
  | .parent => if maybe then return nodeTy else return (← relative .parent of).getD nodeTy
  | .far => return nodeTy
  | .root x =>
    let some t ← autoloadAt x | return nodeTy
    let name ← .fact (.name x)
    if ← means c name then .report ⟨.rootPath name, .code at_, [.autoload name]⟩
    return t
  | .near => match from_ with
    | some "" => fromSelf c.Δ at_ of path maybe (asked goal)
    -- `$Head.get_node("Cam")` is `$Head/Cam`, but for a path that begins anew.
    | some base => if (goes base) = .near then fromSelf c.Δ at_ c.view (base ++ "/" ++ path) maybe (asked goal) else fromOther of path
    | none => fromOther of path

/-- `$Path` and `%Unique`, which are `self.get_node(...)`. -/
def written (c : Cx) (n : UInt32) (path : Option String) : Judge St ((t : View) × Form [nodeTy] t.ty) := do
  let some p := path | .stop (.syntax n)
  if !c.site.self then .refuse .noSelf (c.at_ n)
  if !(← below c.Δ c.view.ty nodeTy) then .refuse (.mismatch c.view.ty nodeTy) (c.at_ n)
  let t ← nodeAt c (c.at_ n) c.view (some "") (some p) false (← look (.goal n))
  return ⟨t.unnamed, Builtin.nodeAt _ p⟩

/-! ## Resources (§6.6.3 point 2) -/

/-- What a file holds, as a value. -/
def held : Resource → Option Ty
  | .missing => none
  | .script _ => some (.cls (.engine Front.Word.Script) [])
  | .scene (some c) => some (.packedScene (.cls c []))
  | .scene none => some (.cls (.engine Front.Word.PackedScene) [])
  | .other c s => some (.cls (s.getD (.engine c)) [])
  | .unknown => some resourceTy

/-- `path` from the folder of the file `within`, as a path in the project. One with another
beginning, as `uid://`, says all by itself. -/
def absolute (within path : String) : String :=
  let steps (s : String) := s.splitOn "/"
  match path.splitOn "://" with
  | ["res", rest] => from_ [] (steps rest)
  | [_] => from_ (steps (within.dropPrefix "res://").toString).dropLast (steps path)
  | _ => path
where
  from_ (folder ss : List String) : String := "res://" ++ "/".intercalate (ss.foldl (init := folder) fun done s =>
    if s.isEmpty || s == "." then done else if s == ".." then done.dropLast else done ++ [s])

/-! ## What a call says -/

/-- An argument as the source has it: its node, and what it is if it is a literal. -/
structure Arg where
  node    : UInt32
  literal : Option Syntax.Literal := none

def Arg.text (a : Arg) : Option String :=
  match a.literal with
  | some (.string s) | some (.stringName s) | some (.nodePath s) => some s
  | _ => none

/-- `preload("path")`. Its value is there before the code runs, so the operand is not looked at. -/
def preload (c : Cx) (args : List Arg) : Judge St (Option Builtin.Entry) := do
  let [a] := args | return some (.plain [Builtin.string] resourceTy (Builtin.preloaded _ ""))
  let some path := a.text | Check.unwritten "constants" (c.at_ a.node)
  let file := c.site.decl.file
  let some t := held (← .fact (.resource (some file) path)) | .refuse (.noFile path) (c.at_ a.node)
  return some (.plain [Builtin.string] t (Builtin.preloaded t (absolute (← .fact (.path file)) path)))

/-- What the project says of the call of the function `x` of the language: what the file at a
literal path is for `load`. It is looked for when the call runs, so it can still be missing. -/
def aroundCalled (x : NameId) (args : List Arg) : Judge St Builtin.Around := do
  if x != Front.Word.load then return {}
  let some path := args.head?.bind Arg.text | return {}
  return { wanted := held (← .fact (.resource none path)) }

/-- The class with this global name, if a `t` can be one. -/
def classNamed (name : String) (t : Ty) : Judge St (Option Ty) := do
  let class_ : Front.Global → Option Ty
    | .decl d => some (.cls (.script d) [])
    | .host c => some (.cls c [])
    | _ => none
  let some found := (← .fact (.global (← .fact (.name name)))).findSome? class_ | return none
  return if ← below [] found t then some found else none

/-- What the project says of the call of `m`, which the class `k` of the engine declares, on a
receiver of the type `of`, which is the node `on` before the dot, or else `self`. -/
def around (c : Cx) (n : UInt32) (k m : NameId) (f : HostFunc) (of : View) (on : Option UInt32) (args : List Arg) :
    Judge St Builtin.Around := do
  let path := args.head?.bind Arg.text
  let at_ := c.at_ ((args.head?.map (·.node)).getD n)
  if k = Front.Word.Node then
    let look_ (maybe : Bool) : Judge St Builtin.Around := do
      let from_ ← (match on with
        | some b => do return (← look (.trace b)).node
        | none => pure (some "") : Judge St (Option String))
      return { wanted := ← nodeAt c at_ of from_ path maybe (← look (.goal n)) }
    match m with
    | Front.Word.get_node => return ← look_ false
    | Front.Word.get_node_or_null => return ← look_ true
    | Front.Word.get_parent => return { wanted := ← relative .parent of }
    | Front.Word.duplicate =>
      -- Only with `DUPLICATE_SCRIPTS`, which the default has, does the copy get the script.
      let keeps := match args with
        | [] => true
        | a :: _ => match a.literal with
          | some (.int v) => v &&& 4 != 0
          | _ => false
      let .cls r _ := of | return {}
      if keeps then return { wanted := some of.ty }
      return { wanted := some (.cls (.engine (← nativeOf (← walkBound) r)) []) }
    | _ => pure ()
  if k = Front.Word.Resource && (m = Front.Word.duplicate || m = Front.Word.duplicate_deep) then
    return { wanted := if of matches .cls .. then some of.ty else none }
  -- `find_children("*", "Sprite2D")`
  match f.filter.bind (args[·]?.bind Arg.text), f.result with
  | some name, .array t => return { wanted := ← classNamed name t.ty }
  | _, _ => return {}

/-- `C.try_open(...)`, where `x` is not the name of the method `f` itself (`Names.static`). -/
def tried (k x : NameId) (f : HostFunc) : Judge St (Option Builtin.Entry) := do
  let some getter := f.error | return none
  let some of := (← .fact (.text x)).dropPrefix? "try_" | return none
  let error : Ty ← (do
    match ← .fact (.hostMember (.cls (.engine k)) getter) with
    | some (_, .method g) => return g.result.ty
    | _ => return Builtin.errorTy)
  return Builtin.Host.tried k (← .fact (.name of.toString)) f error

/-! ## Properties -/

/-- How the property `x` of the class `k` is read: from an object of which type, what it gives,
and the code. -/
structure Property where
  on   : Ty
  type : View
  form : Form [on] type.ty

/-- `of`: the type of the object. The property has its own type, which can promise more than the
result of the method that reads it (§6.2 point 2). -/
def property (k x : NameId) (t : View) (get : Option NameId) (index : Option Int32) (of : View) : Judge St Property := do
  let name ← .fact (.text x)
  if k = Front.Word.Node && name == "owner" then
    match ← relative .owner of with
    | none => return ⟨_, .option (.cls (.engine Front.Word.Node) []), (Builtin.owner none).2⟩
    | some t => return ⟨_, t.unnamed, (Builtin.owner (some _)).2⟩
  let byName : Property := ⟨_, t, Builtin.Host.readByName (.cls (.engine k) []) name t.ty⟩
  let some get := get | return byName
  match ← .fact (.hostMember (.cls (.engine k)) get) with
  | some (o, .method f) =>
    let above := match o with | some (.engine o) => o | _ => k
    return ((Builtin.Host.accessor above get { f with result := t } index []).map (⟨_, t, ·⟩)).getD byName
  | _ => return byName

/-- How a property of the engine is written, on an object of the type `on` with a value of the
type `type`. -/
structure Setter where
  on   : Ty
  type : View
  form : Form [on, type.ty] .void

/-- `obj.x = v`, where `x` takes a `t` through the method `set`. The caller has seen to it that the
property can be written, for which `HostMember.prop` has no type otherwise. -/
def setter (k x : NameId) (t : View) (set : Option NameId) (index : Option Int32) : Judge St Setter := do
  let byName : Setter := ⟨_, t, Builtin.Host.writeByName (.cls (.engine k) []) (← .fact (.text x)) t.ty⟩
  let some set := set | return byName
  match ← .fact (.hostMember (.cls (.engine k)) set) with
  | some (o, .method f) =>
    let above := match o with | some (.engine o) => o | _ => k
    -- What a setter gives back, nobody reads.
    match Builtin.Host.accessor above set f index [t.ty] with
    | some form => return ⟨_, t, .seq form .unit⟩
    | none => return byName
  | _ => return byName

end Check.Engine
