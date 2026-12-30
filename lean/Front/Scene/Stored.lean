module

public import Front.Place
public import Front.Resolve
public import Front.Scene.Open

public section

/-
What a scene or resource file stores, as the checks take it (`Front.Saved`), and where each part of that is
written.

What nobody knows, each object says of itself (`SavedObject.unsure`). A connection or a use whose end lies in a part
that nobody has read is left out, so one without an end has certainly none. That is why `Saved.partial_` is never set.
-/

namespace Front.Scene
open Types

/-- The files as they were read, and the scenes as they open. `host` answers for the engine. -/
structure Project where
  host    : HostFacts
  paths   : Files
  sources : Std.HashMap UInt32 Source
  opened  : Std.HashMap UInt32 Open

/-- A file, and where in it. -/
abbrev Written := UInt32 × Option Mark

structure Stored where
  saved       : Saved
  objects     : Array Written
  /-- Of each object what stands under a name. -/
  given       : Array (List (String × Written))
  /-- The signal and the method. -/
  connections : Array (Written × Written)
  uses        : Array Written
  deriving Inhabited

def Stored.place (x : Stored) : Out.SavedSpot → Option Written
  | .object i => x.objects[i.toNat]?
  | .given i key => (x.given[i.toNat]?).bind (·.lookup key)
  | .signal i => (x.connections[i.toNat]?).map (·.1)
  | .method i => (x.connections[i.toNat]?).map (·.2)
  | .use i => x.uses[i.toNat]?

namespace Project
variable (p : Project)

def name (s : String) : NameId := p.host (.name s)
def engineClass (c : NameId) : Option HostClass := p.host (.hostClass (.engine c))
def isClass (s : String) : Bool := (p.engineClass (p.name s)).isSome

/-- The class `c` of the engine is `up` or below it. -/
def isBelow (c up : String) : Bool :=
  let rec go : Nat → NameId → Bool
    | 0, _ => false
    | n + 1, c => c == p.name up || match p.engineClass c with
      | some { base := some (.engine b), .. } => go n b
      | _ => false
  go (((p.engineClass (p.name c)).map (·.depth)).getD 0 + 1) (p.name c)

/-- The class of the script that a value is, or why there is none. -/
def scriptAt (s : Source) (v : Value) : Except Why DeclId := Around.scriptAt ⟨p.paths, p.isClass, s, {}⟩ v

end Project

/-! ## Objects by their numbers

The nodes come first, as the tree has them, and then the resources that values lead to, as they are met. -/

structure Found where
  source : Source
  sub    : Sub
  scope  : Nat

structure Numbers where
  first   : Nat
  found   : Array Found := #[]
  /-- By the file, the id there, and the scene that has a copy for itself. -/
  numbers : Std.HashMap (UInt32 × String × Option Nat) Nat := {}

abbrev Counting := StateM Numbers

/-- One more, which nothing else leads to. -/
def another (f : Found) : Counting Nat := modifyGet fun n => (n.first + n.found.size, { n with found := n.found.push f })

def numberOf (f : Found) : Counting Nat := do
  let own := (find? f.sub.props "resource_local_to_scene").any (·.value matches .bool true)
  let key := (f.source.number, f.sub.id, if own then some f.scope else none)
  if let some i := (← get).numbers.get? key then return i
  let i ← another f
  modify fun n => { n with numbers := n.numbers.insert key i }
  return i

/-! ## Values -/

/-- A value type by its name in the engine. -/
def builtinNamed : String → Option Builtin
  | "Array" => some .bareArray
  | "Dictionary" => some .bareDict
  | s => builtinNames.lookup s

def inline (cls : String) (props : List (String × Value)) : Sub where
  id := ""
  type := cls
  props := props.map fun (name, value) => { name, value }

/-- What stands around a value. -/
structure Holder where
  source  : Source
  /-- The root of the instance, whose copy of a resource it is (`SceneState::make_local_resource`,
  scene/resources/packed_scene.cpp:787-815 at 6b1d992). -/
  scope   : Nat := 0

section
-- `places`: which object each node of the scene is.
variable (p : Project) (places : Array Nat)

def elemView (s : Source) : Elem → Option View
  | .engine n => match builtinNamed n with
    | some b => some (.builtin b)
    | none => if p.isClass n then some (.cls (.engine (p.name n)) []) else none
  | .script id => match s.externals.get? id with
    | some (.script d) => some (.cls (.script d) [])
    | _ => none
  | .other => none

def fileVal : Target → ConstVal
  | .script d => .resource d.file
  | .file n => .resource n
  | _ => .later

mutual

def const (h : Holder) : Value → Counting ConstVal
  | .null => return .none
  | .bool b => return .bool b
  | .int n => return .int n
  | .float x => return .float x
  | .string s => return .string s
  | .stringName s => return .stringName s
  | .nodePath s => return .nodePath s
  | .construct t => return ((builtinNamed t).map .value).getD .later
  | .array none vs => return .array none (← consts h vs)
  | .array (some e) vs => do
    let some e := elemView p h.source e | return .later
    return .array (some e) (← consts h vs)
  | .dict none kvs => return .dict none (← entries h kvs)
  | .dict (some (a, b)) kvs => do
    let (some a, some b) := (elemView p h.source a, elemView p h.source b) | return .later
    return .dict (some (a, b)) (← entries h kvs)
  | .ext id => return fileVal (h.source.externals.getD id .missing)
  | .file path => return fileVal (p.paths.find h.source.path path)
  | .sub id => match h.source.subs.get? id with
    | some sub => return .object (← numberOf ⟨h.source, sub, h.scope⟩)
    | none => return .later
  | .object cls props => return .object (← another ⟨h.source, inline cls props, h.scope⟩)
  | .unread => return .later

def consts (h : Holder) : List Value → Counting (List ConstVal)
  | [] => return []
  | v :: vs => return (← const h v) :: (← consts h vs)

def entries (h : Holder) : List (Value × Value) → Counting (List (ConstVal × ConstVal))
  | [] => return []
  | (k, v) :: kvs => return (← const h k, ← const h v) :: (← entries h kvs)

end

/-! ## Objects -/

structure Part where
  object  : SavedObject
  written : Written
  given   : List (String × Written)

/-- `self` is the file that is asked about. -/
def nodePart (self : UInt32) (o : Open) (i : Nat) (n : Live) : Counting Part := do
  let given ← n.given.toList.mapM fun g => do
    let value ← match p.sources.get? g.file with
      | some source => const p { source, scope := scopeOf } g.prop.value
      | none => pure .later
    let paths := if !g.prop.toNodes then none else some (g.ends.map fun (path, goal) =>
      (path, match goal with
        | .node j => ConstVal.object ((places[j]?).getD 0)
        | .null => .none
        | _ => .later))
    let binary := (p.sources.get? g.file).any fun s => s.path.toLower.endsWith ".scn" || s.path.toLower.endsWith ".res"
    return ({ name := g.prop.name, value, paths, restore := g.restore, binary, own := g.file == self : SavedValue }, (g.file, g.prop.mark))
  let cls (script : Option DeclId) : NodeClass := ⟨p.name n.native, script.map .script⟩
  let own := n.clsFrom == self
  return {
    object :=
      { path := some (pathOf o.nodes.size i []), cls := cls n.script
        parent := n.parent.bind (places[·]?), owner := n.owner.bind (places[·]?)
        own, placed := n.placeFrom == self, was := if own then n.was.map cls else none
        given := given.map (·.1), unsure := ⟨n.noNative.isSome, n.noScript.isSome, n.more.isSome⟩ }
    written := (n.headFrom, n.mark)
    given := given.map fun (v, at_) => (v.name, at_) }
where
  scopeOf : Nat := if n.inst then i else n.owner.getD 0
  pathOf : Nat → Nat → List String → String
    | 0, _, names => "/".intercalate names
    | k + 1, i, names => match o.nodes[i]? with
      | some { parent := some j, name, .. } => pathOf k j (name :: names)
      | _ => if names.isEmpty then "." else "/".intercalate names

def subPart (self : UInt32) (f : Found) : Counting Part := do
  let script := (find? f.sub.props "script").map (·.value)
  let containers := storedContainers f.sub.props
  let given ← (f.sub.props.filter (·.name != "script")).mapM fun x => do
    let value ← const p { source := f.source, scope := f.scope } x.value
    return { name := x.name, value, restore := containers.contains x.name, own := f.source.number == self : SavedValue }
  let known := p.isClass f.sub.type
  let (cls, found) : Option DeclId × Bool := match script with
    | none | some Value.null => (none, true)
    | some v => match p.scriptAt f.source v with
      | .ok d => (some d, true)
      | .error _ => (none, false)
  let own := f.source.number == self
  return {
    object :=
      { path := none, cls := ⟨p.name (if known then f.sub.type else "Resource"), cls.map .script⟩
        parent := none, owner := none, own, placed := own, given
        unsure := ⟨!known, !found, f.source.layer.broken.isSome⟩ }
    written := (f.source.number, f.sub.mark)
    given := f.sub.props.map fun x => (x.name, (f.source.number, x.mark)) }

/-- Those of the resources that have a number and are not in `parts` yet. Each can lead to more. They are fewer than
`n`, as an object has a number of 32 bits (`Out.SavedSpot`). -/
def subParts (self : UInt32) : (n : Nat) → Array Part → Counting (Array Part)
  | 0, parts => return parts
  | n + 1, parts => do
    let s ← get
    let some f := s.found[parts.size - s.first]? | return parts
    subParts self n (parts.push (← subPart p self f))

/-! ## What animations and synchronizers name -/

def Value.text? : Value → Option String
  | .string s | .stringName s | .nodePath s => some s
  | _ => none

def Value.entry? (v : Value) (key : String) : Option Value :=
  match v with
  | .dict _ kvs => (kvs.find? fun (k, _) => k.text? == some key).map (·.2)
  | _ => none

/-- The resource behind a value, and the file that it stands in. -/
def subOf (s : Source) : Value → Option (Source × Sub)
  | .sub id => (s.subs.get? id).map (s, ·)
  | .object cls props => some (s, inline cls props)
  | .ext id => match s.externals.get? id with
    | some (.file n) => (p.sources.get? n).bind fun t => t.layer.own.map (t, ·)
    | _ => none
  | _ => none

/-- `base`: from where `path` starts. Without a method the path names a property behind a colon. -/
def use (o : Open) (base : Reached) (own : Bool) (s : Source) (path : String) (mark : Option Mark)
    (method : Option (String × List Value) := none) : Counting (List (SavedUse × Written)) := do
  let path := Path.of path
  if path.absolute || method.isNone && path.property.isEmpty then return []
  let target := match base with
    | .node i => if path.names.isEmpty then base else o.walk i path.names
    | _ => base
  let to (target : Option Nat) : Counting (List (SavedUse × Written)) := do
    let args ← match method with
      | some (_, args) => consts p { source := s } args
      | none => pure []
    return [({ target, kind := if method.isSome then .method else .property, name := (method.map (·.1)).getD path.property
               args, own }, (s.number, mark))]
  match target with
  | .node i => to places[i]?
  | .nowhere => to none
  -- Whatever stands around the scene, or in a part that is not known.
  | _ => return []

/-- The tracks of an animation. -/
def tracks (o : Open) (base : Reached) (own : Bool) (s : Source) (props : List Prop_) : Counting (List (SavedUse × Written)) := do
  let mut uses := []
  for i in List.range props.length do
    let some type := (find? props s!"tracks/{i}/type").bind (·.value.text?) | break
    let some to := find? props s!"tracks/{i}/path" | continue
    let some path := to.value.text? | continue
    if type == "value" || type == "bezier" then uses := uses ++ (← use p places o base own s path to.mark)
    else if type == "method" then
      let some keys := find? props s!"tracks/{i}/keys" | continue
      let some (.array _ calls) := keys.value.entry? "values" | continue
      for call in calls do
        let some method := (call.entry? "method").bind (·.text?) | continue
        let args := match call.entry? "args" with | some (.array _ args) => args | _ => []
        uses := uses ++ (← use p places o base own s path keys.mark (some (method, args)))
  return uses

/-- What the node names, starting at the node that `root_node` or `root_path` leads to, its parent if it stores none
(scene/animation/animation_mixer.cpp:678, modules/multiplayer/multiplayer_synchronizer.h:55 at 6b1d992). -/
def usesOf (self : UInt32) (o : Open) (i : Nat) (n : Live) : Counting (List (SavedUse × Written)) := do
  let plays := p.isBelow n.native "AnimationMixer"
  if !plays && !p.isBelow n.native "MultiplayerSynchronizer" then return []
  let root := ((n.given.find? (·.prop.name == if plays then "root_node" else "root_path")).bind (·.prop.value.text?)).getD ".."
  let base := o.reach i (.of root)
  let mut uses := []
  for g in n.given do
    let some s := p.sources.get? g.file | continue
    let own := g.file == self
    let animation (s : Source) (v : Value) : Counting (List (SavedUse × Written)) := match subOf p s v with
      | some (s, a) => tracks p places o base own s a.props
      | none => return []
    let library (v : Value) : Counting (List (SavedUse × Written)) := match subOf p s v with
      | some (s, l) => match find? l.props "_data" with
        | some { value := .dict _ kvs, .. } => return (← kvs.mapM fun (_, v) => animation s v).flatten
        | _ => return []
      | none => return []
    if plays then
      if g.prop.name == "libraries" then
        if let .dict _ kvs := g.prop.value then uses := uses ++ (← kvs.mapM fun (_, v) => library v).flatten
      else if g.prop.name.startsWith "libraries/" then uses := uses ++ (← library g.prop.value)
      else if g.prop.name.startsWith "anims/" then uses := uses ++ (← animation s g.prop.value)
    else if g.prop.name == "replication_config" then
      let some (s, config) := subOf p s g.prop.value | continue
      for k in List.range config.props.length do
        let some x := find? config.props s!"properties/{k}/path" | break
        if let some path := x.value.text? then uses := uses ++ (← use p places o base own s path x.mark)
  return uses

end

/-! ## A file -/

/-- What the file `n` stores with all that is inside of it. None for a file that is no scene or resource, or that
nobody has read. -/
def Project.stored (p : Project) (role : SavedRole) (n : UInt32) : Option Stored := do
  let source ← p.sources.get? n
  let o := ((p.opened.get? n).getD {}).settled
  let places := o.order.zipIdx.foldl (init := Array.replicate o.nodes.size 0) fun all (i, k) => all.setIfInBounds i k
  let all : Counting Stored := do
    if let some own := source.layer.own then discard <| numberOf ⟨source, own, 0⟩
    let nodes ← o.order.filterMapM fun i => do
      let some node := o.nodes[i]? | return none
      return some (← nodePart p places n o i node)
    let parts ← subParts p n (2 ^ 32) nodes
    let links ← o.links.toList.mapM fun l => do
      let binds ← match p.sources.get? l.file with
        | some source => consts p { source } l.connection.binds
        | none => pure []
      let c := l.connection
      return (({ source := (places[l.source]?).getD 0, signal := c.signal, target := l.target.bind (places[·]?), method := c.method
                 flags := c.flags, unbinds := c.unbinds, binds, own := l.file == n } : SavedConnection),
        ((l.file, c.signalMark), (l.file, c.methodMark)))
    let uses ← o.order.toList.flatMapM fun i => match o.nodes[i]? with
      | some node => usesOf p places n o i node
      | none => return []
    -- What a bind or an argument leads to.
    let parts ← subParts p n (2 ^ 32) parts
    return {
      saved :=
        { objects := parts.toList.map (·.object), connections := links.map (·.1), uses := uses.map (·.1), role
          partial_ := false }
      objects := parts.map (·.written), given := parts.map (·.given)
      connections := (links.map (·.2)).toArray, uses := (uses.map (·.2)).toArray }
  return (all.run { first := o.order.size }).1

end Front.Scene
