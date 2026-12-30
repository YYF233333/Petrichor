/-
The parts of a program that several files deliver (§8.1.2, §8.2.2).

A part has the entries of one file and the rows that they rest on, each by itself: its types
have numbers of their own, and a call of another file's entry has the name of that entry and
no number. So it is no program that may run, and `check` refuses it (`inv5/no-entry`).

`checkParts` says when parts may stand for a program: the whole program may run, each part
has of it what it says, and together they have all of it, each thing once. Nothing is
compared by its text. A type of a part is looked up in the whole, and with the numbers of
the whole a row or an entry of the part is the same value. The numbers of rows are those
that their names have (`Program.link`), on both sides.

What a loader makes of the parts is the whole again, as long as it takes each name from the
unit that is listed for it, and finds the same rows there.
-/
module

public import CoreK.Check
public import CoreK.Text

public section

namespace CoreK
open Std

/-! ## Other numbers for the types -/

section
variable (f : TyId → TyId)

def TyNode.retype : TyNode → TyNode
  | .named n as => .named n (as.map f)
  | .tuple es => .tuple (es.map f)
  | .record fs => .record (fs.map fun (x, a) => (x, f a))
  | .sum arms role => .sum (arms.map fun (tag, fs) => (tag, fs.map fun (x, a) => (x, f a))) role
  | .func ps o rest res => .func (ps.map f) o (rest.map f) (f res)
  | .borrow a => .borrow (f a)
  | .exist x a => .exist x (f a)

def Pre.retype (p : Pre) : Pre :=
  { p with args := p.args.map fun
      | .read s ts ls => .read s (ts.map f) ls
      | a => a }

def TypeParam.retype (x : TypeParam) : TypeParam := { x with bounds := x.bounds.map f }

def TypeDecl.retype : TypeDecl → TypeDecl
  | .cls n b ps bound baseArgs ifaces => .cls n b ps bound (baseArgs.map f) (ifaces.map f)
  | .iface n ps parents => .iface n ps (parents.map f)
  | .data n ps body => .data n ps (f body)
  | .enum n isOpen cases => .enum n isOpen cases

def PrimDecl.retype (q : PrimDecl) : PrimDecl :=
  { q with targs := q.targs.map f, params := q.params.map f, result := f q.result, pres := q.pres.map (·.retype f) }

def Storage.retype (s : Storage) : Storage :=
  { s with targs := s.targs.map f, locators := s.locators.map f, content := f s.content, pres := s.pres.map (·.retype f)
           wpres := s.wpres.map (·.retype f) }

def Request.retype (r : Request) : Request :=
  { r with targs := r.targs.map f, params := r.params.map f, pres := r.pres.map (·.retype f)
           replies := r.replies.map fun y => { y with payload := y.payload.map f } }

def Contract.retype (c : Contract) : Contract :=
  { c with typeParams := c.typeParams.map (·.retype f), inputs := c.inputs.map f, outputs := c.outputs.map f
           pres := c.pres.map (·.retype f) }

def Inst.retype (i : Inst) : Inst :=
  { i with targs := i.targs.map f, inputs := i.inputs.map f, outputs := i.outputs.map f }

/-- Of the number of its row only whether there is one. Which one, the names say (`Program.link`). -/
def OpRef.retype (o : OpRef) : OpRef := { o with args := o.args.map f, ref := if o.ref == noRef then noRef else 0 }

def Fact.retype (x : Fact) : Fact :=
  { x with args := x.args.map fun
      | .read s ts ls => .read s (ts.map f) ls
      | a => a }

def Stmt.retype : Stmt → Stmt
  | .pure x t o as => .pure x (f t) (o.retype f) as
  | .load x t o as => .load x (f t) (o.retype f) as
  | .swap x t o as n => .swap x (f t) (o.retype f) as n
  | .check x t y => .check x (f t) (y.retype f)

variable (outside : String → Bool)

/-- An entry that stands `outside` has no number. -/
def Edge.retype : Edge → Edge
  | .call (.op o) xs l arms =>
    let o := o.retype f
    .call (.op (if outside o.name then { o with ref := noRef } else o)) xs l arms
  | .call (.slot o) xs l arms => .call (.slot (o.retype f)) xs l arms
  | .ask o xs l arms => .ask (o.retype f) xs l arms
  | e => e

def Block.retype (b : Block) : Block :=
  { b with params := b.params.map fun (x, t) => (x, f t)
           stmts := b.stmts.map (·.retype f), edge := b.edge.retype f outside
           contract := { b.contract with facts := b.contract.facts.map (·.retype f) } }

def Entry.retype (e : Entry) : Entry :=
  { e with typeParams := e.typeParams.map (·.retype f), inputs := e.inputs.map f, outputs := e.outputs.map f
           blocks := e.blocks.map (·.retype f outside) }

end

/-! ## What a program names

A part that lacked a row that it names would have nothing there to compare. -/

/-- Each type that `p` names, and that a declaration there stands on. -/
def Program.typesNamed (p : Program) : List String :=
  p.types.toList.filterMap (fun
    | .named n _ => some n
    | _ => none) ++
  p.typeDecls.toList.flatMap (fun
    | .cls _ base .. => base.toList
    | .iface .. => ["Object"]
    | _ => []) ++ p.impls.toList.map (·.owner)

/-- What a contract may be named by: a key, an entry, or a call. -/
def Program.contractsNamed (p : Program) : List String :=
  p.impls.toList.flatMap (fun i => [i.key, i.entry]) ++ p.requests.toList.filterMap (·.enters) ++
    p.entries.toList.flatMap fun e => e.name :: e.blocks.toList.filterMap fun b => match b.edge with
      | .call (.op o) .. | .call (.slot o) .. => some o.name
      | _ => none

/-- The storage families that preconditions and facts read. -/
def Program.storagesRead (p : Program) : List RowKey :=
  let ofPres (ps : List Pre) : List RowKey := ps.flatMap fun p => p.args.filterMap fun
    | .read s ts _ => some (s, ts)
    | _ => none
  let ofFact (x : Fact) : List RowKey := x.args.toList.filterMap fun
    | .read s ts _ => some (s, ts)
    | _ => none
  ofPres p.callPres ++ p.prims.toList.flatMap (ofPres ·.pres) ++ p.storages.toList.flatMap (ofPres ·.writePres) ++
    p.requests.toList.flatMap (ofPres ·.pres) ++ p.contracts.toList.flatMap (ofPres ·.pres) ++
    p.entries.toList.flatMap fun e => e.blocks.toList.flatMap fun b => b.contract.facts.toList.flatMap ofFact ++
      b.stmts.toList.flatMap fun
        | .check _ _ x => ofFact x
        | _ => []

/-! ## A part in the whole -/

/-- The whole program, by what its rows are looked up with. -/
structure Whole where
  p : Program
  types     : HashMap TyNode TyId
  typeDecls : HashMap String TypeDecl
  decls     : HashMap String DeclInfo
  prims     : HashMap RowKey PrimDecl
  storages  : HashMap RowKey Storage
  requests  : HashMap RowKey Request
  contracts : HashMap String Contract
  insts     : HashMap RowKey Inst
  entries   : HashMap String Entry

def Program.whole (p : Program) : Whole :=
  let by_ {κ α : Type} [BEq κ] [Hashable κ] (key : α → κ) (xs : Array α) : HashMap κ α :=
    xs.foldl (init := {}) fun m a => m.insertIfNew (key a) a
  { p, types := (p.types.foldl (init := (({} : HashMap TyNode TyId), 0)) fun (m, i) n => (m.insertIfNew n (.ofNat i), i + 1)).1
    typeDecls := by_ (·.name) p.typeDecls, decls := by_ (·.name) p.decls
    prims := by_ (fun q => (q.name, q.targs)) p.prims, storages := by_ (fun s => (s.name, s.targs)) p.storages
    requests := by_ (fun r => (r.name, r.targs)) p.requests, contracts := by_ (·.name) p.contracts
    insts := by_ (fun i => (i.name, i.targs)) p.insts, entries := by_ (·.name) p.entries }

/-- The numbers that the types of `part` have in the whole. A type stands behind those that it is made of. -/
def Whole.typesOf (w : Whole) (part : Program) : Except String (Array TyId) :=
  part.types.foldlM (init := #[]) fun map n =>
    match w.types[n.retype fun t => map[t.toNat]?.getD noRef]? with
    | some i => return map.push i
    | none => throw s!"the whole lacks type {map.size} of the part"

/-- Each row and entry of `part` is one of the whole, and `part` has all rows that it names. It takes the entries `outside`
from elsewhere. -/
def Whole.has (w : Whole) (part : Program) (outside : String → Bool) : Except String Unit := do
  (checkKeys part).mapError Violation.show
  let types : HashSet String := .ofList (part.typeDecls.toList.map TypeDecl.name)
  let decls : HashSet String := .ofList (part.decls.toList.map (·.name))
  let contracts : HashSet String := .ofList (part.contracts.toList.map (·.name))
  let storages : HashSet RowKey := .ofList (part.storages.toList.map fun s => (s.name, s.targs))
  for n in part.typesNamed do
    if w.typeDecls.contains n && !types.contains n then throw s!"it names the type {n} and has no row of it"
  for n in types do if w.decls.contains n && !decls.contains n then throw s!"it has the type {n} without its declaration"
  for n in part.contractsNamed do
    if w.contracts.contains n && !contracts.contains n then throw s!"it names {n} and has no contract of it"
  for (n, ts) in part.storagesRead do unless storages.contains (n, ts) do throw s!"it reads {n} and has no row of it"
  let map ← w.typesOf part
  let f (t : TyId) : TyId := map[t.toNat]?.getD noRef
  let same {α : Type} [BEq α] (what : String) (theirs : Option α) (a : α) : Except String Unit :=
    unless theirs == some a do throw s!"the whole has not the same {what}"
  for i in [0:map.size] do
    -- Whether a value carries a holding follows from the rows of a program, and not from its type alone.
    unless part.owns (.ofNat i) == w.p.owns (f (.ofNat i)) do throw s!"type {i} carries a holding in one of the two alone"
  for d in part.typeDecls do same s!"type {d.name}" w.typeDecls[d.name]? (d.retype f)
  for d in part.decls do same s!"declaration of {d.name}" w.decls[d.name]? d
  let signals := part.signals.map fun s => { s with type := f s.type }
  let own (owner : String) := decls.contains owner && !outside owner
  unless signals == w.p.signals.filter (own ·.owner) do throw "its classes have other signals"
  for q in part.prims do
    let q := q.retype f
    same s!"primitive {q.name}" w.prims[(q.name, q.targs)]? q
  for s in part.storages do
    let s := s.retype f
    same s!"storage {s.name}" w.storages[(s.name, s.targs)]? s
  for r in part.requests do
    let r := r.retype f
    same s!"request {r.name}" w.requests[(r.name, r.targs)]? r
  for c in part.contracts do same s!"contract {c.name}" w.contracts[c.name]? (c.retype f)
  for i in part.insts do
    let i := i.retype f
    same s!"inst {i.name}" w.insts[(i.name, i.targs)]? i
  unless part.callPres.map (·.retype f) == w.p.callPres do throw "the whole has another call key"
  for e in part.entries do same s!"entry {e.name}" ((w.entries[e.name]?).map (·.retype id outside)) (e.retype f outside)

/-! ## All parts -/

/-- The names that a part takes from other units, each with its unit. -/
def Program.taken (part : Program) : HashMap String String :=
  part.units.foldl (init := {}) fun m u => u.names.foldl (init := m) fun m n => m.insertIfNew n u.name

/-- The names of the rows that belong to a unit, but for the storage families of a name, which share it. -/
def Program.rowNames (p : Program) : List String :=
  let names := p.typeDecls.map TypeDecl.name ++ p.contracts.map (·.name) ++ p.storages.map (·.name)
  let once := names.foldl (init := (({} : HashSet String), (#[] : Array String))) fun (seen, out) n =>
    if seen.contains n then (seen, out) else (seen.insert n, out.push n)
  once.2.toList

/-- The units that no file is. -/
def outsideUnits : List String := ["engine", "library"]

/-- `parts` are what the files of the program `whole` deliver, and it may run (§8.2.3). -/
def Program.checkParts (whole : Program) (parts : Array Program) : Except String Unit := do
  (check whole).mapError Violation.show
  unless whole.link == whole do throw "a row of the whole has another number than its name"
  let w := whole.whole
  -- The one file that each name belongs to.
  let mut owner : HashMap String String := {}
  for part in parts do
    let some home := part.home | throw "a part belongs to no file"
    let at_ {α : Type} (x : Except String α) : Except String α := x.mapError (s!"{home.path}: " ++ ·)
    let taken := part.taken
    at_ (w.has part taken.contains)
    unless part.link == part do throw s!"{home.path}: a row has another number than its name"
    let rows : HashSet String := .ofList part.rowNames
    for n in rows do
      if !taken.contains n then
        if let some other := owner[n]? then throw s!"{home.path} and {other} both have {n}"
        owner := owner.insert n home.path
    for (n, unit) in taken do unless rows.contains n do throw s!"{home.path}: it takes {n} from {unit} and has no row of it"
    -- What the whole says of a name of this file, the part says, in the same order.
    let own (n : String) : Bool := rows.contains n && !taken.contains n
    unless own home.root && part.decls.any (·.name == home.root) do throw s!"{home.path}: its class {home.root} is not its own"
    unless part.entries.map (·.name) == (whole.entries.filter (own ·.name)).map (·.name) do
      throw s!"{home.path}: it has other entries than those of its own names"
    unless part.impls == whole.impls.filter (own ·.owner) do throw s!"{home.path}: it says otherwise what its classes implement"
    unless part.properties == whole.properties.filter (own ·.owner) do throw s!"{home.path}: its classes have other properties"
    unless part.rpcs == whole.rpcs.filter (own ·.owner) do throw s!"{home.path}: its classes have other RPC configurations"
    for i in part.impls do
      unless part.entries.any (·.name == i.entry) || (taken[i.entry]?).any (!outsideUnits.contains ·) do
        throw s!"{home.path}: {i.key} of {i.owner} is {i.entry}, which is in no file that it lists"
  unless whole.rowNames.all fun n => owner.contains n || outside.contains n do throw "the whole has a name that no file has"
  for part in parts do
    for u in part.units do
      for n in u.names do
        unless outsideUnits.contains u.name || owner[n]? == some u.name do
          throw s!"{(part.home.map (·.path)).getD ""}: {n} is not of {u.name}"
where
  /-- The names that belong to no file, as the parts say. -/
  outside : HashSet String := .ofList <| parts.toList.flatMap fun part =>
    part.units.toList.flatMap fun u => if outsideUnits.contains u.name then u.names.toList else []

end CoreK
