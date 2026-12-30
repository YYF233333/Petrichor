module

public import Front.Scene.Model
public import Std.Data.HashMap

public section

/-
Scenes as they open: the scene that one inherits, those that it has instances of and what it changes in
them, put together in the order of the engine (`SceneState::_instantiate`, scene/resources/packed_scene.cpp:226
at 6b1d992). No script runs here.

What cannot be read leaves the rest as it is. A node says of itself what nobody knows of it, and which file
that comes from (`Gap`): its class, its script, what is stored for it, or which nodes stand below it. So a path
that goes through known nodes is answered whatever else is in the scene. What a file says of nodes in a scene that nobody has
read is taken at its word: they are there, and of an unknown class.
-/

namespace Front.Scene
open Types

/-! ## Where a path leads in the project -/

inductive Target where
  /-- The class of a script, of this language or another. -/
  | script (d : DeclId)
  | file (n : UInt32)
  | missing
  /-- Into a folder that nobody has looked into. -/
  | unseen
  /-- To nothing of the project, as `user://save.tres`. -/
  | outside
  deriving DecidableEq, Repr, Inhabited

/-- The files with their numbers: from 1 on the scripts of this language, and then those of the world. -/
structure Files where
  /-- A path in the folder of a file, as a path in the project (`Check.Engine.absolute`). -/
  absolute : (within path : String) → String
  scripts  : Array String
  others   : Array File
  skipped  : List String
  uids     : Std.HashMap String String
  targets  : Std.HashMap String Target

def Files.of (absolute : String → String → String) (scripts : List String) (w : World) : Files :=
  let own := scripts.zipIdx.map fun (path, i) => (path, Target.script ⟨.ofNat (i + 1), 0⟩)
  let others := w.files.zipIdx.map fun (f, i) =>
    let n : UInt32 := .ofNat (scripts.length + 1 + i)
    (f.path, if f.held matches .script _ then .script ⟨n, 0⟩ else .file n)
  { absolute, scripts := scripts.toArray, others := w.files.toArray, skipped := w.skipped
    uids := .ofList w.uids, targets := .ofList (own ++ others) }

namespace Files
variable (p : Files)

/-- None for a script of this language. -/
def other? (n : UInt32) : Option File :=
  if n.toNat ≤ p.scripts.size then none else p.others[n.toNat - p.scripts.size - 1]?

def path (n : UInt32) : String :=
  match p.other? n with
  | some f => f.path
  | none => if n == 0 then "" else (p.scripts[n.toNat - 1]?).getD ""

/-- `within` is the path of the file that names it, or nothing for the project. -/
def find (within path : String) : Target :=
  let full := p.absolute within ((p.uids.get? path).getD path)
  match p.targets.get? full with
  | some t => t
  | none =>
    if full.startsWith "uid://" then .missing
    else if !full.startsWith "res://" then .outside
    else if p.skipped.any fun folder => full.startsWith folder then .unseen
    else .missing

end Files

/-- A scene or resource file, and where the files that it names are. -/
structure Source where
  number    : UInt32
  path      : String
  layer     : Layer
  externals : Std.HashMap String Target
  subs      : Std.HashMap String Sub

/-- A uid that the engine knows counts, whatever the path beside it says
(scene/resources/resource_format_text.cpp:479-500 at 6b1d992). -/
def Files.source (p : Files) (number : UInt32) (path : String) (l : Layer) : Source :=
  { number, path, layer := l
    externals := .ofList <| l.externals.map fun x => (x.id, p.find path ((x.uid.filter p.uids.contains).getD x.path))
    subs := .ofList <| l.subs.map fun x => (x.id, x) }

/-! ## What nobody knows -/

inductive Why where
  /-- What is in this file. -/
  | unread (path : String) (why : Unread)
  | unseen (path : String)
  /-- The script stands inside the scene. -/
  | inside
  /-- The engine has no class of this name, as without the extension that brings it. -/
  | noClass (name : String)
  | missing (path : String)
  /-- There is something else than a scene or a script. -/
  | other (path : String)
  /-- The scene has itself inside. -/
  | itself (path : String)
  | broken (text : String)
  deriving DecidableEq, Repr, Inhabited

/-- The file has a mistake. The others say only that something is not known. -/
def Why.wrong : Why → Bool
  | .missing _ | .other _ | .itself _ | .broken _ => true
  | _ => false

def Why.text : Why → String
  | .unread path .unreadable => s!"Nobody can read \"{path}\"."
  | .unread path .refused => s!"The engine does not load \"{path}\"."
  | .unread path .notAsked => s!"What is in \"{path}\" is not known yet."
  | .unseen path => s!"\"{path}\" is in a folder that the editor leaves out."
  | .inside => "This script stands inside the scene."
  | .noClass name => s!"The engine has no class {name}."
  | .missing path => s!"There is no file \"{path}\"."
  | .other path => s!"\"{path}\" is no scene or script."
  | .itself path => s!"\"{path}\" has this scene inside."
  | .broken text => text

/-- Why a file gives no scene or no script: it may be one as long as the engine has not said what it is. -/
def File.whyNot (f : File) : Why :=
  match f.held with
  | .unread why => .unread f.path why
  | .other => if f.type == "" || f.type == "PackedScene" then .unread f.path .notAsked else .other f.path
  | _ => .other f.path

/-- The file that leaves something open, and where in it. -/
structure Gap where
  file : UInt32
  mark : Option Mark
  why  : Why
  deriving DecidableEq, Repr, Inhabited

/-! ## Paths to nodes -/

/-- A path to a node, taken apart as the engine does it (core/string/node_path.cpp:419 at 6b1d992). -/
structure Path where
  absolute : Bool
  names    : List String
  /-- `a:b` behind the first colon. -/
  property : String

def Path.of (s : String) : Path :=
  let (node, rest) := match s.splitOn ":" with
    | [] => (s, [])
    | node :: rest => (node, rest)
  { absolute := node.startsWith "/", names := (node.splitOn "/").filter (!·.isEmpty), property := ":".intercalate rest }

inductive Reached where
  | node (i : Nat)
  | nowhere
  /-- Out of the scene, with the names that are left. -/
  | above (rest : List String)
  /-- To a unique name that the scene does not have, asked of its root. The engine then looks in the owner of
  the root, which the scene around it gives (scene/main/node.cpp:1960-1968 at 6b1d992). -/
  | ofOwner
  | unknown
  deriving Repr, Inhabited

/-! ## A scene -/

/-- What stands in the place of a path that a file stores for a node itself. -/
inductive Goal where
  | node (i : Nat)
  | null
  | unknown
  deriving Repr, Inhabited

/-- A value that some file stores for a node. -/
structure Given where
  file : UInt32
  prop : Prop_
  restore : Bool := false
  /-- For each path of `prop.toNodes` what it leads to, once that is settled (`Open.settled`). -/
  ends : List (String × Goal) := []

structure Live where
  name      : String
  /-- `Node` if nobody knows it. -/
  native    : String
  script    : Option DeclId := none
  noNative  : Option Gap := none
  noScript  : Option Gap := none
  /-- Other values than those here may be stored for it. A script that a file puts on it changes nothing of that: it
  takes over what the scenes inside store (scene/resources/packed_scene.cpp:473-505 at 6b1d992). -/
  more      : Option Gap := none
  /-- Other nodes than those here may stand below it. -/
  below     : Option Gap := none
  /-- It stands for a scene that the game loads later. -/
  closed    : Bool := false
  /-- The root of an instance. -/
  inst      : Bool := false
  parent    : Option Nat := none
  owner     : Option Nat := none
  children  : Array Nat := #[]
  id        : Int32 := 0
  /-- `%Name` leads to it from its owner, and from what that owns. -/
  unique    : Bool := false
  given     : Array Given := #[]
  /-- What it had for a script in the scenes inside, where `clsFrom` has given it another. -/
  was       : Option (Option DeclId) := none
  /-- The last file that gave it its class or script, the one that put it where it is, and the last one with
  a header for it. -/
  clsFrom   : UInt32
  placeFrom : UInt32
  headFrom  : UInt32
  mark      : Option Mark := none
  deriving Inhabited

structure Link where
  file       : UInt32
  source     : Nat
  /-- None where no node is there. -/
  target     : Option Nat
  connection : Connection

/-- The root is the first node. -/
structure Open where
  nodes : Array Live := #[]
  links : Array Link := #[]
  /-- The nodes as the tree has them, each before its children. -/
  order : Array Nat := #[]
  deriving Inhabited

namespace Open
variable (o : Open)

/-- Of two children with one name the engine finds the last that came. -/
def child (n : Live) (name : String) : Option Nat :=
  n.children.foldl (init := none) fun found i =>
    if (o.nodes[i]?).any (·.name == name) && found.all (· < i) then some i else found

/-- `name` among the unique names that the node owns, and then its owner. -/
def unique (i : Nat) (n : Live) (name : String) : Reached :=
  let owners := i :: n.owner.toList
  match owners.findSome? fun w => o.nodes.findIdx? fun x => x.owner == some w && x.unique && x.name == name with
  | some j => .node j
  | none =>
    if owners.any fun w => (o.nodes[w]?).any (·.below.isSome) then .unknown else if i == 0 then .ofOwner else .nowhere

def walk (i : Nat) : List String → Reached
  | [] => .node i
  | name :: rest =>
    match o.nodes[i]? with
    | none => .nowhere
    | some n =>
      let on : Reached :=
        if name == "." then .node i
        else if name == ".." then match n.parent with
          | some j => .node j
          | none => .above rest
        else if n.closed then .unknown
        else if name.startsWith "%" then o.unique i n (name.drop 1).toString
        else match o.child n name with
          | some j => .node j
          | none => if n.below.isSome then .unknown else .nowhere
      match on with
      | .node j => walk j rest
      | reached => reached

/-- What the engine finds from the node `i`, before the scene is in the tree of the game. -/
def reach (i : Nat) (path : Path) : Reached :=
  if path.absolute then .above path.names else if path.names.isEmpty then .nowhere else o.walk i path.names

/-- With the id among the nodes that `owner` owns, itself included. -/
def owned (owner : Nat) (id : Int32) : Option Nat :=
  if id == 0 then none else
  (List.range o.nodes.size).find? fun i => (o.nodes[i]?).any fun n => (i == owner || n.owner == some owner) && n.id == id

/-- The node to which the ids of its owners lead. -/
def byIds (ids : List Int32) : Reached := if ids.isEmpty then .nowhere else go 0 ids
where
  go (i : Nat) : List Int32 → Reached
    | [] => .node i
    | id :: ids => match o.owned i id with
      | some j => go j ids
      | none => if (o.nodes[i]?).any (·.below.isSome) then .unknown else .nowhere

/-- The nearest root of an instance from `i` upwards, or the root. `n` steps are enough. -/
def home : (n i : Nat) → Nat
  | 0, _ => 0
  | n + 1, i => match o.nodes[i]? with
    | some { inst := false, parent := some j, .. } => home n j
    | _ => i

/-- The values in which the engine looks for paths: the value itself, or what is directly in a container
(scene/resources/packed_scene.cpp:680-725 at 6b1d992). -/
def pathsIn (v : Value) : List String :=
  let direct := match v with
    | .array _ vs => vs
    | .dict _ kvs => kvs.flatMap fun (k, v) => [k, v]
    | v => [v]
  direct.filterMap fun | .nodePath s => some s | _ => none

/-- Every path that stands for a node leads to it, or to nothing. The engine looks once the scene with all that it
inherits is there, and before an outer one puts it anywhere. -/
def settled : Open :=
  let goal (i : Nat) (path : String) : Goal := match o.reach i (.of path) with
    | .node j => .node j
    | .unknown => .unknown
    | _ => .null
  { o with nodes := o.nodes.mapIdx fun i n => { n with given := n.given.map fun g =>
      if !g.prop.toNodes || !g.ends.isEmpty then g else { g with ends := (pathsIn g.prop.value).map fun s => (s, goal i s) } } }

def inOrder : (n : Nat) → (left : List Nat) → Array Nat → Array Nat
  | 0, _, done | _, [], done => done
  | n + 1, i :: left, done =>
    inOrder n ((((o.nodes[i]?).map (·.children.toList)).getD []) ++ left) (done.push i)

/-- What is not known of the scene. That the game loads a part later is none of it. -/
def gaps : List Gap := (o.nodes.toList.flatMap fun n => [n.noNative, n.noScript, n.more, n.below].filterMap id).eraseDups

end Open

/-! ## Another scene in this one -/

def Goal.shift (k : Nat) : Goal → Goal
  | .node i => .node (i + k)
  | g => g

def Live.shift (k : Nat) (n : Live) : Live :=
  { n with
    parent := n.parent.map (· + k), owner := n.owner.map (· + k), children := n.children.map (· + k)
    given := n.given.map fun g => { g with ends := g.ends.map fun (s, x) => (s, x.shift k) } }

def Link.shift (k : Nat) (l : Link) : Link := { l with source := l.source + k, target := l.target.map (· + k) }

/-! ## One file on those that it names -/

/-- What a file is put on. `opened` has the other scenes, but for those that this one is inside of. -/
structure Around where
  files   : Files
  /-- The engine has the class. -/
  isClass : String → Bool
  source  : Source
  opened  : Std.HashMap UInt32 Open

abbrev Making := StateM Open

def add (n : Live) : Making Nat := modifyGet fun o => (o.nodes.size, { o with nodes := o.nodes.push n })
def update (i : Nat) (f : Live → Live) : Making Unit := modify fun o => { o with nodes := o.nodes.modify i f }

/-- Gives the root of the other scene. -/
def bring (inner : Open) : Making Nat := modifyGet fun o =>
  let k := o.nodes.size
  (k, { o with nodes := o.nodes ++ inner.nodes.map (·.shift k), links := o.links ++ inner.links.map (·.shift k) })

/-- The first node that claims a unique name of its owner has it, and any other one loses the mark
(scene/main/node.cpp:2266-2278 at 6b1d992). -/
def claim (i : Nat) : Making Unit := do
  let o ← get
  let some n := o.nodes[i]? | return
  if !n.unique || n.owner.isNone then return
  if (List.range o.nodes.size).any fun j =>
      j != i && (o.nodes[j]?).any fun x => x.unique && x.owner == n.owner && x.name == n.name then
    update i ({ · with unique := false })

namespace Around
variable (e : Around)

/-- Nothing is known of the node but its place. -/
def unknown (name : String) (gap : Gap) : Live :=
  { name, native := "Node", noNative := gap, noScript := gap, more := gap, below := gap
    clsFrom := gap.file, placeFrom := gap.file, headFrom := gap.file }

def made (name native : String) : Live :=
  { name, native, clsFrom := e.source.number, placeFrom := e.source.number, headFrom := e.source.number }

/-- A path as the project has it, for messages. -/
def pathOf (id : String) : String :=
  match e.source.externals.get? id with
  | some (.script d) => e.files.path d.file
  | some (.file n) => e.files.path n
  | _ => ((e.source.layer.externals.find? (·.id == id)).map (·.path)).getD id

def sceneAt (id : String) : Except Why Open :=
  let path := e.pathOf id
  match e.source.externals.getD id .missing with
  | .missing => .error (.missing path)
  | .unseen | .outside => .error (.unseen path)
  | .script _ => .error (.other path)
  | .file n => match e.opened.get? n with
    | some o => .ok o
    | none => .error <| match e.files.other? n with
      | some { held := .layer { own := none, .. }, .. } => .itself path
      | some f => f.whyNot
      | none => .other path

def scriptAt : Value → Except Why DeclId
  | .ext id => of (e.pathOf id) (e.source.externals.getD id .missing)
  | .file path => of path (e.files.find e.source.path path)
  | _ => .error .inside
where
  of (path : String) : Target → Except Why DeclId
    | .script d => .ok d
    | .missing => .error (.missing path)
    | .unseen | .outside => .error (.unseen path)
    | .file n => .error (((e.files.other? n).map (·.whyNot)).getD (.other path))

/-- From `i` on, with a new node for each name that a file gives in a place that nobody knows. -/
def grow : (i : Nat) → List String → Making Reached
  | i, [] => return .node i
  | i, name :: rest => do
    let o ← get
    match o.walk i [name] with
    | .node j => grow j rest
    | .unknown =>
      let some n := o.nodes[i]? | return .unknown
      let some gap := n.below | return .unknown
      if name.startsWith "%" then return .unknown
      let j ← add { unknown name gap with parent := some i, owner := if n.inst then some i else some (n.owner.getD i) }
      update i fun n => { n with children := n.children.push j }
      grow j rest
    | reached => return reached

/-- The node that the file means: by the path from its root, and if that leads nowhere by the ids
(scene/resources/packed_scene.cpp:230-241 at 6b1d992). -/
def locate (path : String) (ids : List Int32) : Making Reached := do
  let path := Path.of path
  let reached ← match (← get).reach 0 path with
    | .unknown => grow 0 path.names
    | reached => pure reached
  match reached with
  | .node _ | .unknown => return reached
  | _ => return (← get).byIds ids

/-- What the file stores for the node. -/
def store (i : Nat) (n : Node) : Making Unit := do
  update i fun l => { l with headFrom := e.source.number, mark := n.mark }
  if ((← get).nodes[i]?).all (·.closed) then return
  let run (script : Option DeclId) (gap : Option Gap) : Making Unit := update i fun l =>
    { l with script, noScript := gap, was := if l.clsFrom == e.source.number then l.was else some l.script, clsFrom := e.source.number }
  match n.script with
  | .kept => pure ()
  | .cleared => run none none
  | .set v => match e.scriptAt v with
    | .ok d => run (some d) none
    | .error why => run none (some ⟨e.source.number, n.mark, why⟩)
  -- Godot stores the record only where it differs from that of the scene inside.
  let before := (((← get).nodes[i]?).map (·.given.toList.map (·.prop))).getD []
  let containers := storedContainers (before ++ n.props)
  for p in n.props do
    if p.name == "unique_name_in_owner" then
      let on := p.value matches .bool true
      let before := ((← get).nodes[i]?).any (·.unique)
      update i ({ · with unique := on })
      -- A node of this file has no owner yet.
      if on && !before then claim i
    update i fun l =>
      let given : Given := { file := e.source.number, prop := p, restore := containers.contains p.name }
      { l with given := match l.given.findIdx? (·.prop.name == p.name) with
        | some k => l.given.setIfInBounds k given
        | none => l.given.push given }

def root (n : Node) : Making Unit := do
  let gap (why : Why) : Gap := ⟨e.source.number, n.mark, why⟩
  let i ← match n.inst, n.type with
    | some id, _ => match e.sceneAt id with
      | .ok inner => bring inner
      | .error why => add (unknown n.name (gap why))
    | none, some type => create type gap
    | none, none => add (unknown n.name (gap (.broken "The root of the scene has no type.")))
  update i ({ · with name := n.name, inst := false, id := n.id })
  e.store i n
where
  create (type : String) (gap : Why → Gap) : Making Nat :=
    add <| if e.isClass type then e.made n.name type
      else { e.made n.name "Node" with noNative := some (gap (.noClass type)) }

/-- A node behind the root: one of this file, or one of an inner scene that it changes. -/
def other (n : Node) : Making Unit := do
  let gap (why : Why) : Gap := ⟨e.source.number, n.mark, why⟩
  let some path := n.parent |
    update 0 ({ · with below := some (gap (.broken s!"The node {n.name} does not say what its parent is.")) })
    return
  let .node parent ← locate path n.parentIds | return
  let made ← match n.placeholder, n.inst, n.type with
    | some _, _, _ => add { e.made n.name "InstancePlaceholder" with closed := true }
    | none, some id, _ => match e.sceneAt id with
      | .ok inner => bring inner.settled
      | .error why => add (unknown n.name (gap why))
    | none, none, some type => root.create e n type gap
    | none, none, none =>
      let o ← get
      let there ← match o.walk parent [n.name] with
        | .unknown => grow parent [n.name]
        | .node i => pure (.node i)
        | reached => pure (((o.owned (o.home o.nodes.size parent) n.id).map .node).getD reached)
      if let .node i := there then e.store i n
      return
  e.store made n
  update made ({ · with name := n.name, parent := some parent, inst := n.inst.isSome, id := n.id, placeFrom := e.source.number })
  update parent fun l =>
    let at_ := n.index.toNatClampNeg
    { l with children := if n.index ≥ 0 && at_ < l.children.size then l.children.insertIdxIfInBounds at_ made else l.children.push made }
  let owner ← match n.owner with
    | none => pure (some 0)
    | some path =>
      let reached ← locate path n.ownerIds
      pure (if let .node i := reached then some i else none)
  update made ({ · with owner })
  claim made

def connect (c : Connection) : Making Unit := do
  -- The engine leaves out one that has no source, too.
  let .node source ← locate c.source c.sourceIds | return
  let target ← match ← locate c.target c.targetIds with
    | .node i => pure (some i)
    -- Somewhere in a part that nobody has read, but where?
    | .unknown => return
    | _ => pure none
  modify fun o => { o with links := o.links.push ⟨e.source.number, source, target, c⟩ }

def scene : Making Unit := do
  let layer := e.source.layer
  let broken : Option Gap := layer.broken.map fun b => ⟨e.source.number, b.mark, .broken b.text⟩
  match layer.nodes with
  | [] => discard <| add (unknown "" (broken.getD ⟨e.source.number, none, .broken "The scene has no nodes."⟩))
  | first :: rest =>
    e.root first
    for n in rest do e.other n
    for c in layer.connections do e.connect c
    -- Whatever comes behind the mistake can be about any node.
    if let some gap := broken then modify fun o => { o with nodes := o.nodes.map fun n =>
      { n with noScript := n.noScript <|> (if n.script.isNone then some gap else none), more := n.more <|> some gap
               below := n.below <|> some gap } }
  modify fun o => { o with order := o.inOrder o.nodes.size [0] #[] }

end Around

/-! ## All of them -/

/-- The scenes that are inside of it. -/
def Source.inner (s : Source) : List UInt32 :=
  s.layer.nodes.filterMap fun n => match n.inst.bind s.externals.get? with
    | some (.file m) => some m
    | _ => none

/-- Opens the scene `n` behind those that are inside of it. `busy`: it is inside of these. `k`: how deep they can be. -/
def opening (files : Files) (isClass : String → Bool) (sources : Std.HashMap UInt32 Source) :
    (k : Nat) → (busy : List UInt32) → (n : UInt32) → Std.HashMap UInt32 Open → Std.HashMap UInt32 Open
  | 0, _, _, done => done
  | k + 1, busy, n, done =>
    if done.contains n then done else
    match sources.get? n with
    | none => done
    | some source =>
      if source.layer.own.isSome then done else
      let busy := n :: busy
      let done := source.inner.foldl (init := done) fun done m =>
        if busy.contains m then done else opening files isClass sources k busy m done
      done.insert n ((Around.scene ⟨files, isClass, source, done⟩).run {}).2

end Front.Scene
