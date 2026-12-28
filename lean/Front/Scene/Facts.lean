module

public import Front.Scene.Stored

public section

/-
What a build answers about scenes, resources, autoloads and scripts of other languages (`Front.Fact`), from
the `World` that it got.

A question about nodes goes to every place where the class runs, that is on each node with its script or with
one that extends it. That needs what each class extends, which the scripts have to be read for. So the scenes
are opened first (`Scenes.of`), and the bases come later (`Scenes.withBases`).
-/

namespace Front.Scene
open Types

/-- A script of this language. -/
structure Script where
  path  : String
  /-- The strings that are written in it. -/
  texts : List String

/-! ## Who uses a file -/

/-- One file can have several of these uses. -/
inductive Use where
  | main
  | autoload (name : String)
  /-- By the scene with this number, and so the next two. -/
  | inherited (file : UInt32)
  | instanced (file : UInt32)
  /-- The game loads it when it wants to. -/
  | placeholder (file : UInt32)
  /-- A scene or resource file refers to it. -/
  | named (file : UInt32)
  /-- A string in a script is its path. Whether the script loads it, the string does not say. -/
  | mentioned (file : UInt32)
  deriving DecidableEq, Repr, Inhabited

mutual

/-- The paths that are written in the value itself. -/
def Value.paths : Value → List String
  | .file path => [path]
  | .array _ vs => pathsOf vs
  | .dict _ kvs => pathsOfEntries kvs
  | .object _ props => pathsOfProps props
  | _ => []

def pathsOf : List Value → List String
  | [] => []
  | v :: vs => v.paths ++ pathsOf vs

def pathsOfEntries : List (Value × Value) → List String
  | [] => []
  | (k, v) :: kvs => k.paths ++ v.paths ++ pathsOfEntries kvs

def pathsOfProps : List (String × Value) → List String
  | [] => []
  | (_, v) :: props => v.paths ++ pathsOfProps props

end

/-- The files that a scene or resource file uses. -/
def Source.uses (s : Source) (paths : Files) : List (UInt32 × Use) :=
  let to (use : Use) : Target → List (UInt32 × Use)
    | .file n => if n == s.number then [] else [(n, use)]
    | _ => []
  let l := s.layer
  let props := l.nodes.flatMap (·.props) ++ l.subs.flatMap (·.props) ++ (l.own.map (·.props)).getD []
  l.nodes.zipIdx.flatMap (fun (n, i) =>
      ((n.inst.bind s.externals.get?).map (to (if i == 0 then .inherited s.number else .instanced s.number))).getD [] ++
      (n.placeholder.map fun path => to (.placeholder s.number) (paths.find s.path path)).getD []) ++
    l.externals.flatMap (fun x => to (.named s.number) (s.externals.getD x.id .missing)) ++
    props.flatMap fun x => x.value.paths.flatMap fun path => to (.named s.number) (paths.find s.path path)

/-- A string in a script that can be the path of a scene or resource. -/
def isPath (s : String) : Bool :=
  s.startsWith "uid://" || [".tscn", ".scn", ".tres", ".res"].any fun ending => s.endsWith ending

/-- `preload` starts from the folder of the script, `load` from the project. -/
def mentions (paths : Files) (n : UInt32) (path : String) (texts : List String) : List (UInt32 × Use) :=
  (texts.filter isPath).flatMap fun text => [path, ""].filterMap fun within => match paths.find within text with
    | .file m => some (m, .mentioned n)
    | _ => none

/-! ## Files -/

def File.isScene (f : File) : Bool :=
  f.type == "PackedScene" || f.path.endsWith ".tscn" || f.path.endsWith ".scn"

namespace Project
variable (p : Project)

/-- The class of the root of a scene, if all of it is known. -/
def rootClass (n : UInt32) : Option ClassRef := do
  let root ← (← p.opened.get? n).nodes[0]?
  if let some d := root.script then return .script d
  if root.noNative.isSome || root.noScript.isSome then none
  return .engine (p.name root.native)

/-- What a file holds. Of one that the engine could be asked about, and was not, it says that nobody has supplied it. -/
def held : Target → Resource
  | .script d => .script (.script d)
  | .missing => .missing
  | .unseen => .unsupplied
  | .outside => .unknown
  | .file n => match p.paths.other? n with
    | none => .unknown
    | some f =>
      if f.isScene then .scene (p.rootClass n) else
      let of (type : String) (script : Option DeclId) : Resource :=
        if p.isClass type then .other (p.name type) (script.map .script) else .unknown
      match f.held, p.sources.get? n with
      | .layer { own := some own, .. }, some source =>
        let type := if p.isClass f.type then f.type else own.type
        match (find? own.props "script").map (·.value) with
        | none | some Value.null => of type none
        | some v => match p.scriptAt source v with
          | .ok d => of type (some d)
          | .error _ => .unknown
      | .unread .notAsked, _ => .unsupplied
      | .unread _, _ | .layer _, _ => .unknown
      -- A file so new that the engine has not said what it is.
      | _, _ => if f.type == "" then .unsupplied else of f.type none

/-! ## Scripts of other languages -/

def foreign? (d : DeclId) : Option Foreign :=
  if d.path != 0 then none else match p.paths.other? d.file with
    | some { held := .script f, .. } => some f
    | _ => none

/-- None where nobody knows it. -/
def baseOf (f : Foreign) : Option ClassRef :=
  match f.base with
  | some (.file path) => match p.paths.find "" path with
    | .script d => (p.foreign? d).map fun _ => .script d
    | _ => none
  | some (.engine c) => if p.isClass c then some (.engine (p.name c)) else none
  | none => none

end Project

/-! ## The scenes with their scripts -/

structure Scenes extends Project where
  world     : World
  main      : Option UInt32
  autoloads : List (Autoload × Target)
  uses      : Std.HashMap UInt32 (List Use)
  /-- What the names outside every class mean here. -/
  names     : Std.HashMap NameId (List Global)
  /-- What a class of this language extends (`Item.base`). -/
  base      : DeclId → Option ClassRef := fun _ => none
  /-- The nodes that run a class: each by its scene and its number there. -/
  mounts    : Std.HashMap DeclId (Array (UInt32 × Nat)) := {}
  /-- There may be other nodes that do. -/
  doubt     : Bool := true

namespace Scenes

/-- `host` answers for the engine, and `absolute` is the rule for paths (`Check.Engine.absolute`). The scripts have
the numbers from 1 on. -/
def of (host : HostFacts) (absolute : (within path : String) → String) (scripts : List Script) (w : World) : Scenes :=
  let paths := Files.of absolute (scripts.map (·.path)) w
  let files := w.files.zipIdx.map fun (f, i) => ((scripts.length + 1 + i).toUInt32, f)
  let sources := files.filterMap fun (n, f) => match f.held with
    | .layer l => some (n, paths.source n f.path l)
    | _ => none
  let closed : Project := { host, paths, sources := .ofList sources, opened := {} }
  let opened := sources.foldl (init := {}) fun done (n, _) =>
    opening paths closed.isClass closed.sources (sources.length + 1) [] n done
  let p := { closed with opened }
  let main := w.main.bind fun path => match paths.find "" path with | .file n => some n | _ => none
  let autoloads := w.autoloads.map fun a => (a, paths.find "" a.path)
  let uses := (main.toList.map (·, Use.main)) ++
    (autoloads.filterMap fun (a, to) => match to with | .file n => some (n, .autoload a.name) | _ => none) ++
    sources.flatMap (fun (_, s) => s.uses paths) ++
    scripts.zipIdx.flatMap (fun (s, i) => mentions paths (i + 1).toUInt32 s.path s.texts) ++
    files.flatMap fun (n, f) => match f.held with | .script s => mentions paths n f.path s.mentions | _ => []
  let names := (autoloads.filter (·.1.global)).map (fun (a, to) => (p.name a.name, Global.autoload (match p.held to with
      | .script c | .scene (some c) => some c
      | _ => none))) ++
    files.filterMap fun (n, f) => match f.held with
      | .script { name := some name, .. } => some (p.name name, .host (.script ⟨n, 0⟩))
      | _ => none
  { p with
    world := w, main, autoloads
    uses := uses.foldr (init := {}) fun (n, use) all => all.insert n (use :: all.getD n [])
    names := names.foldr (init := {}) fun (n, g) all => all.insert n (g :: all.getD n []) }

variable (s : Scenes)

def files : List UInt32 :=
  s.world.files.zipIdx.filterMap fun (f, i) =>
    if f.held matches .layer _ then some (s.paths.scripts.size + 1 + i).toUInt32 else none

def pathOf (file : UInt32) : String := s.paths.path file

def globals (n : NameId) : List Global := s.names.getD n []

/-- What is not known or wrong in a file. -/
def gaps (n : UInt32) : List Gap :=
  match s.sources.get? n, s.opened.get? n with
  | _, some o => o.gaps
  | some source, none => (source.layer.broken.map fun b => (⟨n, b.mark, .broken b.text⟩ : Gap)).toList
  | none, none => match s.paths.other? n with
    | some { path, held := .unread why, .. } => [⟨n, none, .unread path why⟩]
    | _ => []

/-- The project opens it by itself. -/
def isEntry (n : UInt32) : Bool := (s.uses.getD n []).any (· matches .main | .autoload _)

/-- A file that nobody has read can use any other. -/
def role (n : UInt32) : SavedRole :=
  if s.isEntry n then .entry
  else if s.uses.contains n || s.world.files.any (·.held matches .unread _) then .used
  else .alone

/-! ### Which classes run where -/

/-- The classes whose code an object with the script `d` runs, itself first, and the class of the engine under
them if that is known. The first of them that is on a circle has no known base. -/
def chain (d : DeclId) : List DeclId × Option NameId := go (2 ^ 32) [] d
where
  go : Nat → List DeclId → DeclId → List DeclId × Option NameId
    | 0, seen, _ => (seen.reverse, none)
    | k + 1, seen, d =>
      if seen.contains d then ((seen.dropWhile (· != d)).reverse, none) else
      match (match s.foreign? d with | some f => s.baseOf f | none => s.base d) with
      | some (.script b) => go k (d :: seen) b
      | some (.engine c) => ((d :: seen).reverse, some c)
      | none => ((d :: seen).reverse, none)

/-- `base` has what each class of this language extends, where that is known. -/
def withBases (base : DeclId → Option ClassRef) : Scenes := Id.run do
  let s := { s with base }
  let mut chains : Std.HashMap DeclId (List DeclId × Option NameId) := {}
  let mut mounts : Std.HashMap DeclId (Array (UInt32 × Nat)) := {}
  let mut doubt := s.world.files.any fun f => f.isScene && f.held matches .unread _
  for n in s.files do
    let some o := s.opened.get? n | continue
    for i in o.order do
      let some node := o.nodes[i]? | continue
      if node.noScript.isSome || node.below.isSome then doubt := true
      let some d := node.script | continue
      let (classes, native) := (chains.get? d).getD (s.chain d)
      chains := chains.insertIfNew d (classes, native)
      if native.isNone then doubt := true
      for c in classes do mounts := mounts.alter c fun all => some ((all.getD #[]).push (n, i))
  return { s with mounts, doubt }

/-- The class of an object with the script `d`, if nobody knows the one that the engine gives it: the class that the script
extends stands for that. -/
def atLeast (d : DeclId) : Option NodeClass := (s.chain d).2.map fun native => ⟨native, some (.script d)⟩

/-- What the file stores (`Project.stored`). -/
def stored (n : UInt32) : Option Stored :=
  (s.toProject.stored (s.role n) n).map fun x =>
    let objects := x.saved.objects.map fun o => match o.unsure.native, o.cls.script with
      | true, some (.script d) => { o with cls := (s.atLeast d).getD o.cls }
      | _, _ => o
    { x with saved := { x.saved with objects } }

/-! ### Paths to nodes -/

/-- The class of a node, if enough of it is known. -/
def classAt (o : Open) (i : Nat) : Option NodeClass := do
  let n ← o.nodes[i]?
  if n.noNative.isNone then return ⟨s.name n.native, n.script.map .script⟩
  s.atLeast (← n.script)

/-- From the root of the tree: the window, with the autoloads and the main scene in it. The game can put anything else
there. -/
def fromWindow (names : List String) : Option NodeClass :=
  let inScene (n : UInt32) (names : List String) : Option NodeClass := do
    let o ← s.opened.get? n
    match o.walk 0 names with
    | .node i => s.classAt o i
    | _ => none
  match names.dropWhile (· == ".") with
  | [] => some ⟨s.name "Window", none⟩
  | name :: rest => match s.autoloads.find? (·.1.name == name) with
    | some (_, .file n) => inScene n rest
    | some (_, .script d) => if rest.isEmpty then s.atLeast d else none
    | some _ => none
    | none => do
      let n ← s.main
      if (← (← s.opened.get? n).nodes[0]?).name == name then inScene n rest else none

/-- Whether a path leads to a node of a known class (`some (some c)`), certainly nowhere, or nobody knows. It starts at
the node `i` of the scene `n`. -/
def leads (n : UInt32) (i : Nat) (path : Path) : Option (Option NodeClass) := do
  let o ← s.opened.get? n
  let entry := s.isEntry n
  match o.reach i path with
  | .node j => some <$> s.classAt o j
  | .nowhere => some none
  -- A scene that the project opens by itself has no owner.
  | .ofOwner => if entry then some none else none
  | .above rest =>
    if path.absolute then match rest with
      | "root" :: rest => some <$> s.fromWindow rest
      | _ => none
    else if entry then some <$> s.fromWindow rest else none
  | .unknown => none

def nodes (c : ClassRef) (path : String) : Nodes := Id.run do
  let .script d := c | return { hits := [], missing := [], unknown := true }
  let path := Path.of path
  let mut hits : Array NodeClass := #[]
  let mut missing : Array UInt32 := #[]
  -- The engine makes a node for a script that is an autoload.
  let mut unknown := s.doubt || s.autoloads.any fun (_, to) => match to with
    | .script a => let (classes, native) := s.chain a; native.isNone || classes.contains d
    | _ => false
  for (n, i) in s.mounts.getD d #[] do
    match s.leads n i path with
    | some (some c) => if !hits.contains c then hits := hits.push c
    | some none => if !missing.contains n then missing := missing.push n
    | none => unknown := true
  return { hits := hits.toList, missing := missing.toList, unknown }

/-! ### Scripts of other languages -/

def hostClass (d : DeclId) (f : Foreign) : HostClass :=
  let (classes, native) := s.chain d
  let depth (c : NameId) : Nat := ((s.engineClass c).map (·.depth)).getD 0
  { base := some ((classes[1]?.map ClassRef.script).getD (.engine (native.getD Word.Object)))
    depth := (native.map depth).getD 0 + classes.length
    create := none, global := f.name.map s.name }

/-- Nobody has read which members the script has. -/
def hostMember (d : DeclId) (n : NameId) : Option (Option ClassRef × HostMember) :=
  let ofEngine : Option (Option ClassRef × HostMember) := (s.chain d).2.bind fun native => s.host (.hostMember (.cls (.engine native)) n)
  (if n == s.name "new" then none else ofEngine) <|> some (some (.script d), .unknown)

/-- The facts that the world tells. None for one that the scripts of this language or the engine have to answer. -/
def fact : (f : Fact) → Option f.Ans
  | .path file => (s.paths.other? file).map (·.path)
  | .resource within path => some (s.held (s.paths.find ((within.map s.paths.path).getD "") path))
  | .autoloads =>
    -- The list itself is here, and only a list that nobody has supplied may say so of one in it (`Front.Autoload`).
    let known (r : Resource) := if r = .unsupplied then .unknown else r
    some (s.autoloads.map fun (a, to) => { name := a.name, resource := known (s.held to), global := a.global })
  | .nodes c path => some (s.nodes c path)
  | .saved file => some ((s.stored file).map (·.saved))
  | .hostClass (.script d) => (s.foreign? d).map fun f => some (s.hostClass d f)
  | .hostNames (.script d) => (s.foreign? d).map fun _ => []
  | .hostMember (.cls (.script d)) n => (s.foreign? d).map fun _ => s.hostMember d n
  | _ => none

end Scenes

end Front.Scene
