module

public import Front.Check.Program.Input
public import Front.Check.Program.Contract
public import Front.Check.Program.Project.Outline
public import Front.Check.Engine
public import Front.Scene

public section

/-
What the view of a project answers about its files (`Front.Fact`). About its scripts only this
module does, from their trees. About scenes, resources, autoloads and scripts of other languages
`Front.Scene` does, if somebody has supplied them. About the engine the host does, whose numbers the
names have.

Files have the numbers of `Front.Check.Program.Snapshot`, so an answer with an order goes by the paths
and never by these.
-/

namespace Front.Check.Program
open Types Syntax SyntaxKinds

/-! ## A file -/

/-- What could be read of a source. -/
inductive Text where
  | read (words : Array Grammar.Word) (nodes : Array Raw)
  /-- It is no source of the language. Nobody knows what it was meant to declare, but for the name of its class, or that it has
  none, if `headed` (`classIn`). -/
  | refused (why : Grammar.Refusal) (headed : Bool)
  /-- A mistake of the compiler: the source is one of the language, and its tree is none that the checks take. So its
  `class_name` is known, and only what stands in its class is not. -/
  | odd

structure Script where
  id    : UInt32
  path  : String
  bytes : ByteArray
  /-- The byte with which each line begins. -/
  lines : Array Nat
  text  : Text
  /-- Its class first. -/
  made  : List Made
  /-- Every annotation, in the order of the file, as the grammar has read it. -/
  notes : List Annotation := []
  /-- What each of those that the tree has is about (`aboutIn`). -/
  about : List (Raw × Raw) := []

/-- The class of a file without trees for the checks, of which `decl` is known. A member that it seems to lack can be in
there (`Decl.skipped`). -/
def unread (id : UInt32) (decl : Decl := { kind := .cls, parent := none, name := none }) : Made where
  id := ⟨id, 0⟩
  decl := { decl with skipped := true }
  head := {}
  node := 0
  bodies := []
  related := []

/-- The first bracket in front of `place` that nothing in the file closes. None where a closing bracket has another shape than the
last one open: then nobody knows which of them is wrong. -/
def unclosed (words : List Grammar.Word) (place : Nat) : Option Grammar.Word := do
  let pairs : List (Grammar.Token × Grammar.Token) := [(.sign ")", .sign "("), (.sign "]", .sign "["), (.sign "}", .sign "{")]
  let left ← words.foldlM (init := ([] : List Grammar.Word)) fun left word =>
    match pairs.lookup word.token, left with
    | some first, last :: rest => if last.token == first then some rest else none
    | some _, [] => none
    | none, _ => some (if pairs.any (·.2 == word.token) then word :: left else left)
  left.getLast?.filter (·.place < place)

/-- What is known of the class of a source that is none, whose words are `found`. None if it can have a `class_name` that nobody can
read. The grammar itself reads the one that is there, in the file as far as the end of that line. -/
def classIn (number : String → NameId) (id : UInt32) (bytes : ByteArray) (found : Grammar.Words) : Option Decl := do
  let decl : Decl ← match found.words.dropWhile (·.token != .word "class_name") with
    | [] => some { kind := .cls, parent := none, name := none }
    | clause :: behind => do
      guard (behind.all (·.token != .word "class_name"))
      let stop := ((behind.takeWhile (·.start.isNone)).getLast?.getD clause).stop
      let head ← (Grammar.readNamed number (bytes.extract 0 stop)).toOption
      some (declOf (fun _ => []) { id := ⟨id, 0⟩, owner := none, node := head.root.raw.alone })
  -- Where the words end at a mistake, another one can stand behind it.
  guard (decl.name.isSome || found.refusal.isNone)
  return decl

def scriptOf (number : String → NameId) (id : UInt32) (source : Source) : Script :=
  -- No column is that of the byte-order mark (§1.1.1).
  let first := if source.bytes.data.extract 0 3 == #[0xEF, 0xBB, 0xBF] then 3 else 0
  let lines := (source.bytes.data.foldl (init := (#[first], 1)) fun (lines, next) b =>
    (if b == 10 then lines.push next else lines, next + 1)).1
  let of (text : Text) (made : List Made) : Script := { id, path := source.path, bytes := source.bytes, lines, text, made }
  match Grammar.readNamed number source.bytes with
  | .error why =>
    let found := Grammar.wordsOf source.bytes
    -- The grammar refuses the first word that cannot stand there, which can be lines behind the bracket.
    let why : Grammar.Refusal := match found.refusal, unclosed found.words why.place with
      | none, some { token := .sign sign, place, .. } => { place, clause := "1.4", what := s!"`{sign}` is never closed" }
      | _, _ => why
    match classIn number id source.bytes found with
    | some decl => of (.refused why true) [unread id decl]
    | none => of (.refused why false) [unread id]
  | .ok found =>
    let root := found.root.raw.alone
    let nodes := root.nodes.toArray
    let about := aboutIn found.ofHead nodes
    let all := annotationsBy (("warning_ignore" :: Grammar.regions ++ Grammar.exportGroups).map number) about
    let notes (node : UInt32) : List Raw := all.getD node []
    match root.check false 0, (foundIn id root).mapM (madeOf notes) with
    | some _, some made => { of (.read found.words nodes) made with notes := found.notes, about }
    | _, _ => of .odd [unread id (declOf notes { id := ⟨id, 0⟩, owner := none, node := root })]

/-- The declarations of the language itself (§2.6.1). -/
def prelude_ : String :=
  "pub struct ConversionError:\n\tvar message: String\n\npub enum CancelReason { REQUESTED, OWNER_FREED, AWAITED_FREED }\n"

/-- The settings of the project, which have the autoloads. -/
def settings : String := "res://project.godot"

/-! ## All of them -/

structure Scripts where
  host    : HostFacts
  /-- The prelude first, then those of the snapshot in their order. -/
  all     : List Script
  /-- By their numbers. -/
  files   : Std.HashMap UInt32 Script
  numbers : Std.HashMap String UInt32
  made    : Std.HashMap DeclId Made
  members : Std.HashMap DeclId (List DeclId)
  named   : Std.HashMap (DeclId × NameId) (List DeclId)
  /-- What the names outside every class mean in the project. -/
  globals : Std.HashMap NameId (List DeclId)
  counts  : Counts
  /-- The first file, by its path, of which nobody knows the `class_name`. -/
  headless : Option UInt32
  /-- The project beside its scripts, if somebody has supplied it. -/
  scenes  : Option Scene.Scenes

/-- `m` is one more under `k`, in front. -/
def under {κ : Type} [BEq κ] [Hashable κ] (all : Std.HashMap κ (List DeclId)) (k : κ) (m : DeclId) : Std.HashMap κ (List DeclId) :=
  all.insert k (m :: all.getD k [])

/-- Where a name is one of a declaration: around it, and that of a case of an enum without a name also in the class. -/
def scopesOf (made : Std.HashMap DeclId Made) (m : Made) : List DeclId :=
  match m.decl.parent with
  | none => []
  | some p => p :: match made.get? p with
    | some { decl := { kind := .enum_, name := none, parent := some c, .. }, .. } => [c]
    | _ => []

/-- The least power of two above `n` (`Front.Counts`). -/
def above (n : Nat) : Nat := 2 ^ (n.log2 + 1)

/-- The strings in a script, one of which can be the path of a scene. Of a source without a tree it is whatever stands
between two quotes: one too many only keeps a scene from being called unused. -/
def Script.strings (s : Script) : List String :=
  match s.text with
  | .read _ nodes => nodes.toList.filterMap fun r => match r.data with
    | .value (.string t) | .value (.stringName t) | .value (.nodePath t) => some t
    | _ => none
  | _ => ((String.fromUTF8? s.bytes).getD "").splitOn "\"" |>.flatMap (·.splitOn "'")

def scriptsOf (host : HostFacts) (snapshot : Snapshot) : Scripts :=
  let number (s : String) : NameId := host (.name s)
  let all := (({ path := "", bytes := prelude_.toUTF8 } : Source) :: snapshot.scripts).zipIdx.map fun (source, i) =>
    scriptOf number i.toUInt32 source
  -- The path of the prelude is the least.
  let byPath := all.mergeSort fun a b => a.path ≤ b.path
  let made := all.flatMap (·.made)
  let of := made.foldl (init := {}) fun of m => of.insert m.id m
  let globals := byPath.flatMap fun s =>
    if s.id = 0 then s.made.filterMap fun m => if m.decl.parent = some ⟨0, 0⟩ then m.decl.name.map (·, m.id) else none
    else s.made.head?.toList.filterMap fun m => m.decl.name.map (·, m.id)
  let count (is : DeclKind → Bool) := above (made.countP fun m => is m.decl.kind)
  { host, all, made := of
    files := all.foldl (init := {}) fun files s => files.insert s.id s
    numbers := all.foldl (init := {}) fun numbers s => numbers.insert s.path s.id
    members := made.foldr (init := {}) fun m members => match m.decl.parent with
      | some p => under members p m.id
      | none => members
    named := made.foldr (init := {}) fun m named => match m.decl.name with
      | some n => (scopesOf of m).foldl (init := named) fun named d => under named (d, n) m.id
      | none => named
    globals := globals.foldr (init := {}) fun (n, d) globals => under globals n d
    counts := { classes := count (· == .cls), datas := count fun k => k == .struct_ || k == .enum_ }
    headless := (byPath.find? (·.text matches .refused _ false)).map (·.id)
    scenes := snapshot.world.map <| .of host Check.Engine.absolute <| (all.drop 1).map fun s => { path := s.path, texts := s.strings } }

namespace Scripts
variable (s : Scripts)

/-- The script that a path in the file `within`, or in the project, leads to. -/
def at_ (within : Option UInt32) (path : String) : Option UInt32 :=
  s.numbers.get? (Check.Engine.absolute ((within.bind s.files.get?).elim "" (·.path)) path)

/-- What a name means outside every class beside the scripts' own. The host has read of the settings and of other languages only
that a name is taken. -/
def outside (n : NameId) : List Global :=
  let told : List Global := s.host (.global n)
  match s.scenes with
  | none => told
  | some w => w.globals n ++ told.filter fun | .unsupplied _ => false | _ => true

/-- What the scripts and the engine tell, and of all else that nobody has supplied it. -/
def ofScripts : (f : Fact) → f.Ans
  | .path file => (s.files.get? file).elim "" (·.path)
  | .counts => s.counts
  | .decl d => (s.made.get? d).map (·.decl)
  | .members d => s.members.getD d []
  | .named d n => s.named.getD (d, n) []
  | .global n => (s.globals.getD n []).map .decl ++ s.outside n
  | .hostClass (.script _) => none
  | .hostNames (.script _) => []
  | .hostMember (.cls (.script _)) _ => none
  | .resource within path => match s.at_ within path with
    | some file => .script (.script ⟨file, 0⟩)
    | none => .unsupplied
  | .nodes .. => .unsupplied
  | .autoloads => [{ name := "", resource := .unsupplied, global := true }]
  -- Only the check of a scene asks for it.
  | .saved _ => none
  | .headless => s.headless
  | .text n => s.host (.text n)
  | .name t => s.host (.name t)
  | .hostClass (.engine c) => s.host (.hostClass (.engine c))
  | .hostNames (.engine c) => s.host (.hostNames (.engine c))
  | .hostMember (.cls (.engine c)) n => s.host (.hostMember (.cls (.engine c)) n)
  | .hostMember (.builtin b) n => s.host (.hostMember (.builtin b) n)
  | .hostEnum owner n => s.host (.hostEnum owner n)
  | .builtin b => s.host (.builtin b)
  | .operators unary op left => s.host (.operators unary op left)

def fact (f : Fact) : f.Ans := (s.scenes.bind (·.fact f)).getD (s.ofScripts f)

/-! ## Places -/

/-- The node of a file that a spot of a piece is at, and which word of it. -/
def word (nodes : Array Raw) (base : UInt32) (spot : CoreK.Spot) : Option UInt32 :=
  let node (id : UInt32) : Option Raw := nodes[(base + id).toNat]?
  match spot with
  | .node id => (node id).map (·.loc.first)
  | .name id => do
    let r ← node id
    let r := if r.kind = .file then ((linesOf r).find? (·.kind == .classNameClause)).getD r else r
    return match r.data with
      | .name (some n) => n.token
      | _ => r.loc.first
  | .operator id i => do
    match ← node id with
    -- An operator is behind the operand before it.
    | .chain _ first rest => return (← (first :: rest.map (·.2))[i.toNat]?).loc.stop
    | r => match r.kind with
      | .assignStmt => return (← r.part Slot.Assign.target).loc.stop
      | .typeTest => return (← r.part Slot.Typed.operand).loc.stop
      | _ => return r.loc.first

/-- Which of `starts`, from `low` on and before `high`, is the last one up to `place`. `n` halvings are enough. -/
def lastUpTo (starts : Array Nat) (place : Nat) : (n low high : Nat) → Nat
  | 0, low, _ => low
  | n + 1, low, high =>
    if high ≤ low + 1 then low else
    let middle := (low + high) / 2
    if (starts[middle]?).any (· ≤ place) then lastUpTo starts place n middle high else lastUpTo starts place n low middle

/-- The line and the column of a byte. A character is one column, however many bytes it has. -/
def positionOf (script : Script) (place : Nat) : Position :=
  let line := lastUpTo script.lines place (script.lines.size.log2 + 1) 0 script.lines.size
  let before := (script.bytes.extract ((script.lines[line]?).getD 0) place).data
  { line := line.toUInt32 + 1, column := (before.countP (· &&& 0xC0 != 0x80)).toUInt32 + 1 }

def excerpt (file : UInt32) (at_ : Span) : Option String := do
  let script ← s.files.get? file
  let .read words _ := script.text | none
  let first ← words[at_.first.toNat]?
  let last ← words[at_.stop.toNat - 1]?
  String.fromUTF8? (script.bytes.extract first.place last.stop)

/-- `base` is the number of the node from which the ids of the piece count. -/
def positionIn (script : Script) (spot : CoreK.Spot) (base : UInt32) : Option Position :=
  match script.text with
  | .read words nodes => do return positionOf script (← words[(← word nodes base spot).toNat]?).place
  | _ => none

def position (p : Out.Place) : Option Position := do
  let (d, role) := match p.piece with
    | .decl d => (d, none)
    | .body b => (b.owner, some b.role)
  let m ← s.made.get? d
  let base ← match role with
    | none => some m.node
    | some role => (m.bodies.find? (·.role = role)).map (·.node)
  positionIn (← s.files.get? d.file) p.spot base

/-- Where a part of the file `file` is written, which `stored` is of. That can be in another file, as an animation is. -/
def savedPlace (stored : Option Scene.Stored) (file : UInt32) (spot : Out.SavedSpot) :
    String × Option Position :=
  match stored.bind (·.place spot) with
  | some (n, mark) => (s.fact (.path n), mark.map fun m => ⟨m.line, m.column⟩)
  | none => (s.fact (.path file), none)

/-- The file, and where in it. -/
def standing : Out.Stand → String × Option Position
  | .code p => (s.fact (.path p.piece.file), s.position p)
  | .saved file spot => s.savedPlace (s.scenes.bind (·.stored file)) file spot
  | .autoload _ => (settings, none)

end Scripts

end Front.Check.Program
