module

public import Front.Check.Toy

public section

/-
A small reader of scenes, resources and autoloads for the examples of tests/front/decl. It is
no reader of `.tscn`: a file here says what C++ would give of one as it opens (`Front.Saved`).

    === main.tscn
    role entry
    node . Node2D main.pet
    	hp = 5
    node Menu/Start Button
    resource stats Resource stats.pet
    connect Menu/Start pressed . _on_pressed unbinds 1
    property Menu/Start "text"
    method Menu/Start hide

The parent of a node is the one with the shorter path, and its owner the root. In a value,
`node` and `sub` name an object of the file, `file` another one, `typed int [1]` is
`Array[int]([1])`, and `value Color` is any `Color`.

A line that ends in `inner` says what a scene inside this one does, and a node with `instance`
is the root of one. A value takes the place of an `inner` one with its name. A node with
`unread` comes from a scene that nobody has read (`Front.Unsure`).
-/

namespace Check.Toy
open Front Types

inductive Stored where
  | const (v : ConstVal)
  /-- An object of the file by its path or name. -/
  | object (name : String)
  | file (path : String)
  | array (of : Option String) (vs : List Stored)
  | dict (kvs : List (Stored × Stored))
  deriving Inhabited

structure Object where
  line   : Nat
  isNode : Bool
  name   : String
  native : NameId
  script : Option String
  /-- The class or script is of an inner scene, and so is the place. -/
  inner  : Bool := false
  below  : Bool := false
  unread : Bool := false
  given  : List (Nat × String × Stored × Bool) := []
  deriving Inhabited

structure Connection where
  line    : Nat
  source  : String
  signal  : String
  target  : String
  method  : String
  flags   : UInt32 := 0
  unbinds : Nat := 0
  binds   : List Stored := []
  inner   : Bool := false

structure Use where
  line   : Nat
  target : String
  kind   : NameKind
  name   : String
  args   : List Stored := []
  inner  : Bool := false

structure File where
  number      : UInt32
  role        : SavedRole := .alone
  partial_    : Bool := false
  objects     : List Object := []
  connections : List Connection := []
  uses        : List Use := []
  autoloads   : List (Nat × String × String) := []
  deriving Inhabited

/-- `2.5`, digits and a point. -/
def decimal (s : String) : Float :=
  match s.splitOn "." with
  | [a, b] => .ofScientific (a ++ b).toNat! true b.length
  | _ => .ofScientific s.toNat! false 0

/-- A name, which then has a number. -/
def known (s : String) : R String := do
  for part in s.splitOn ":" do
    discard (nameId part)
    for p in part.splitOn "/" do discard (nameId p)
  return s

def fileName : R String := do
  let a ← word
  expect "."
  return s!"{a}.{← word}"

/-- A path of a node: `.`, `Menu/Start`, or `-` for one that leads nowhere. -/
def nodePath : R String := do
  if ← takes (.sign ".") then return "."
  if ← takes (.sign "-") then return "-"
  word

partial def stored : R Stored := do
  let str (f : String → ConstVal) : R Stored := do
    match ← peek with
    | some (.str s) => skip; return .const (f s)
    | t => throw s!"expected a text, found {repr t}"
  match ← peek with
  | some (.num s) =>
    skip
    return .const (if s.contains '.' then .float (decimal s).toBits else .int (.ofNat s.toNat!))
  | some (.sign "-") =>
    skip
    match ← stored with
    | .const (.int n) => return .const (.int (-n))
    | .const (.float x) => return .const (.float (-(Float.ofBits x)).toBits)
    | v => return v
  | some (.str _) => str .string
  | some (.sign "&") => skip; str .stringName
  | some (.sign "^") => skip; str .nodePath
  | some (.word "true") => skip; return .const (.bool true)
  | some (.word "false") => skip; return .const (.bool false)
  | some (.word "null") => skip; return .const .none
  | some (.word "node") => skip; return .object (← nodePath)
  | some (.word "sub") => skip; return .object (← word)
  | some (.word "file") => skip; return .file (← fileName)
  | some (.word "value") =>
    skip
    match languageType (← word) with
    | some (.type (.builtin b)) => return .const (.value b)
    | _ => throw "no value type"
  | some (.word "typed") => skip; let of ← word; expect "["; return .array (some of) (← sepBy "]" stored)
  | some (.sign "[") => skip; return .array none (← sepBy "]" stored)
  | some (.sign "{") =>
    skip
    return .dict (← sepBy "}" do let k ← stored; expect ":"; return (k, ← stored))
  | t => throw s!"expected a value, found {repr t}"

def script : R (Option String) := do
  match ← peek with
  | some (.word s) => if ["inner", "instance", "unread"].contains s then return none else return some (← fileName)
  | _ => return none

def isInner : R Bool := takes (.word "inner")

def fileLine (f : File) (l : Line) : R File := do
  if l.deep > 0 then
    let key ← known (← word)
    expect "="
    let v ← stored
    match f.objects.getLast? with
    | some o =>
      let x := (l.number, key, v, ← isInner)
      let isOver := fun (_, k, _, inner) => inner && k == key
      let given := if o.given.any isOver then o.given.map fun y => if isOver y then x else y else o.given ++ [x]
      return { f with objects := f.objects.dropLast ++ [{ o with given }] }
    | none => throw "a value of nothing"
  match ← word with
  | "role" =>
    let role ← match ← word with
      | "entry" => pure SavedRole.entry | "used" => pure .used | "alone" => pure .alone | s => throw s!"no role {s}"
    return { f with role, partial_ := ← takes (.word "partial") }
  | "node" =>
    let name ← nodePath
    let o : Object := { line := l.number, isNode := true, name, native := ← nameId (← word), script := ← script }
    let o := { o with inner := ← takes (.word "instance") }
    let o := { o with unread := ← takes (.word "unread") }
    let o := if ← isInner then { o with inner := true, below := true } else o
    return { f with objects := f.objects ++ [o] }
  | "resource" =>
    let o : Object := { line := l.number, isNode := false, name := ← word, native := ← nameId (← word), script := ← script }
    let inner ← isInner
    return { f with objects := f.objects ++ [{ o with inner, below := inner }] }
  | "connect" =>
    let mut c : Connection :=
      { line := l.number, source := ← nodePath, signal := ← known (← word), target := ← nodePath, method := ← known (← word) }
    if ← takes (.word "flags") then
      if let .const (.int n) := ← stored then c := { c with flags := n.toUInt64.toUInt32 }
    if ← takes (.word "unbinds") then
      if let .const (.int n) := ← stored then c := { c with unbinds := n.toNatClampNeg }
    if ← takes (.word "binds") then
      if let .array _ vs := ← stored then c := { c with binds := vs }
    return { f with connections := f.connections ++ [{ c with inner := ← isInner }] }
  | "property" =>
    let target ← nodePath
    match ← stored with
    | .const (.string name) => let name ← known name; return { f with uses := f.uses ++ [⟨l.number, target, .property, name, [], ← isInner⟩] }
    | _ => throw "a property is a text"
  | "method" =>
    let target ← nodePath
    let name ← known (← word)
    let args ← if ← takes (.sign "(") then sepBy ")" stored else pure []
    return { f with uses := f.uses ++ [⟨l.number, target, .method, name, args, ← isInner⟩] }
  | "autoload" =>
    return { f with autoloads := f.autoloads ++ [(l.number, ← known (← word), ← fileName)] }
  | s => throw s!"no line begins with {s}"

def readScene (file : UInt32) (ls : List Line) (names : Array String) : Except String (File × Array String) := do
  let mut f : File := { number := file }
  let mut names := names
  for l in ls do
    if l.toks.isEmpty then continue
    let (g, r) ← ((fileLine f l).run { toks := l.toks, names }).mapError fun e => s!"line {l.number}: {e}"
    unless r.toks.isEmpty do throw s!"line {l.number}: {repr r.toks} is left"
    f := g
    names := r.names
  return (f, names)

/-! ## As C++ gives it -/

section
variable (paths : List (UInt32 × String)) (classes : String → Option Types.ClassRef)

def fileOf (path : String) : UInt32 := ((paths.find? (·.2 == path)).map (·.1)).getD 0

mutual

def Stored.val (os : List Object) : Stored → ConstVal
  | .const v => v
  | .object n => match os.findIdx? (·.name == n) with | some i => .object i | none => .nodePath n
  | .file p => .resource (fileOf paths p)
  | .array of vs => .array (of.map fun s => match languageType s with
      | some (.type t) => t.unnamed
      | _ => .cls ((classes s).getD (.engine 0)) []) (vals os vs)
  | .dict kvs => .dict none (pairs os kvs)

def vals (os : List Object) : List Stored → List ConstVal
  | [] => []
  | v :: vs => v.val os :: vals os vs

def pairs (os : List Object) : List (Stored × Stored) → List (ConstVal × ConstVal)
  | [] => []
  | (k, v) :: vs => (k.val os, v.val os) :: pairs os vs

end

/-- The path of the parent. -/
def above (path : String) : String :=
  match (path.splitOn "/").dropLast with | [] => "." | ps => "/".intercalate ps

def File.saved (f : File) : Saved :=
  let index (n : String) : Option Nat := f.objects.findIdx? (·.name == n)
  let val := Stored.val paths classes f.objects
  { objects := f.objects.map fun o =>
      { path := if o.isNode then some o.name else none
        cls := ⟨o.native, o.script.map fun p => .script ⟨fileOf paths p, 0⟩⟩
        parent := if o.isNode && o.name != "." then index (above o.name) else none
        owner := if o.isNode && o.name != "." then some 0 else none
        own := !o.inner, placed := !o.below, unsure := ⟨o.unread, o.unread, o.unread⟩
        given := o.given.map fun (_, k, v, inner) => { name := k, value := val v, own := !inner } }
    connections := f.connections.map fun c =>
      { source := (index c.source).getD 0, signal := c.signal, target := index c.target, method := c.method
        flags := c.flags, unbinds := c.unbinds, binds := c.binds.map val, own := !c.inner }
    uses := f.uses.map fun u => { target := index u.target, kind := u.kind, name := u.name, args := u.args.map val, own := !u.inner }
    partial_ := f.partial_
    role := f.role }

end

/-- The name that stands at a place. -/
def File.nameAt (f : File) : Out.SavedSpot → String
  | .given _ key => key
  | .signal i => match f.connections[i.toNat]? with | some c => c.signal | none => ""
  | .method i => match f.connections[i.toNat]? with | some c => c.method | none => ""
  | .use i => match f.uses[i.toNat]? with | some u => u.name | none => ""
  | .object _ => ""

/-- The line of a place in the file. -/
def File.line (f : File) : Out.SavedSpot → Nat
  | .object i => ((f.objects[i.toNat]?).map (·.line)).getD 0
  | .given i key =>
    (((f.objects[i.toNat]?).bind fun o => o.given.find? (·.2.1 == key)).map (·.1)).getD 0
  | .signal i | .method i => ((f.connections[i.toNat]?).map (·.line)).getD 0
  | .use i => ((f.uses[i.toNat]?).map (·.line)).getD 0

end Check.Toy
