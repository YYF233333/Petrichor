import CoreE.Syntax
import CoreK.Text
import CoreK.Check
import Front.Build.Output
import Front.Build.Digest
import Front.Check.Host
import Front.Text

/-
The types and the rows of Σ that the program of a file is written with.

What the library has stands in `src/ops/library.e` alone, from which the run time makes its own
rows too (`src/library/gen_rows.py`). A row of a program is a line of that file with the types
of the program for its letters, and brings with it the rows that its preconditions name.

What a script declares gives rows by its declaration alone, which `DeclView` has for the whole
project. So a class says the same of itself in its own file and in every other one, and nothing
here asks which of the two is written.

A row is only ever added, and one that is there already has to be the same. So a file can go on
from the tables of others, and brings each row that it uses itself, with the unit whose it is.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types

section
-- Read once, by the first program that is written and not when the module is loaded.
set_option compiler.extract_closed false

def library : Thunk (Except String CoreK.Program) :=
  .mk fun _ => CoreK.parse (include_str "../../../../src/ops/library.e")

/-- The rows of the library that the run time does not have yet. -/
def later : Thunk (List String) := .mk fun _ =>
  let lines := ((include_str "../../../../src/library/rows.txt").splitOn "\n").map fun l => l.trimAscii.copy
  ((lines.dropWhile (· != "LATER:")).drop 1).filter fun l => !l.isEmpty && !l.startsWith "#"

end

#guard library.get.isOk
#guard later.get.contains "rt.print_debug" && !later.get.contains "rt.print"

structure Cx where
  checked : Check.Program.Checked
  library : CoreK.Program
  /-- The declarations of the whole project. -/
  view    : DeclView
  /-- Where the step stands that is written. -/
  at_     : Option Out.Place := none

structure St where
  sigma  : CoreK.Program := CoreK.emptyProgram
  /-- Whose the rows are that this file uses: the name of a type, a contract or a storage family, and
  its unit, which is the path of a script, `engine` or `library` (§8.2.2). -/
  owners : List (String × String) := []
  /-- The names in `owners`. -/
  known  : Std.HashSet String := {}
  /-- The types that this file has brought the release of, where they have one. -/
  settled : Std.HashSet CoreK.TyId := {}
  /-- Of the entry that is written. -/
  vars   : Array String := #[]
  labels : Array String := #[]
  /-- The lines of the places that the program names, some of them more than once. -/
  lines  : List (CoreK.Loc × UInt32) := []

abbrev M := ReaderT Cx (StateT St (Except Stop))

def stop {α : Type} (text : String) : M α := do throw ⟨(← read).at_, text⟩

/-- What `m` writes stands at `p`. -/
def standing {α : Type} (p : Out.Place) (m : M α) : M α := withReader ({ · with at_ := some p }) m

def here : M CoreK.Loc := do
  let cx ← read
  let some p := cx.at_ | return .none
  let loc := cx.checked.loc p
  if let some line := cx.checked.line p then modify fun s => { s with lines := (loc, line) :: s.lines }
  return loc

/-! ## Rows -/

/-- The number of the row `x` in the table `there`. `same` finds a row with its key. -/
def put {α : Type} [BEq α] (name : String) (there : Array α) (same : α → Bool) (x : α)
    (push : CoreK.Program → CoreK.Program) : M UInt32 := do
  match there.findIdx? same with
  | some i =>
    unless there[i]? == some x do stop s!"{name} is described in two ways"
    return .ofNat i
  | none =>
    modify fun s => { s with sigma := push s.sigma }
    return .ofNat there.size

/-- The row `name` belongs to `unit`. Gives whether this file names it for the first time. -/
def claim (name unit : String) : M Bool := do
  if (← get).known.contains name then return false
  modify fun s => { s with known := s.known.insert name, owners := (name, unit) :: s.owners }
  return true

def type (n : CoreK.TyNode) : M CoreK.TyId := do
  put "a type" (← get).sigma.types (· == n) n fun p => { p with types := p.types.push n }

def addDecl (d : CoreK.TypeDecl) : M Unit := do
  discard <| put d.name (← get).sigma.typeDecls (·.name == d.name) d fun p => { p with typeDecls := p.typeDecls.push d }

def addPrim (q : CoreK.PrimDecl) : M UInt32 := do
  put q.name (← get).sigma.prims (fun x => x.name == q.name && x.targs == q.targs) q fun p => { p with prims := p.prims.push q }

def addStorage (st : CoreK.Storage) : M UInt32 := do
  put st.name (← get).sigma.storages (fun x => x.name == st.name && x.targs == st.targs) st
    fun p => { p with storages := p.storages.push st }

def addRequest (r : CoreK.Request) : M UInt32 := do
  put r.name (← get).sigma.requests (fun x => x.name == r.name && x.targs == r.targs) r
    fun p => { p with requests := p.requests.push r }

def addContract (c : CoreK.Contract) : M UInt32 := do
  put c.name (← get).sigma.contracts (·.name == c.name) c fun p => { p with contracts := p.contracts.push c }

/-! ## Rows of the library -/

/-- What the names of a library row stand for in the program. -/
structure Names where
  /-- A letter, or the class `script.C`. -/
  types : List (String × CoreK.TyId) := []
  /-- The storage families that a class has of its own, by the names that they have in the library. -/
  rows  : List (String × String) := []
  /-- The unit of the class. -/
  unit  : String := "library"

/-- The name of the storage family `n`. -/
def Names.family (ν : Names) (n : String) : M String := do
  let (name, unit) := match ν.rows.lookup n with
    | some m => (m, ν.unit)
    | none => (n, "library")
  discard <| claim name unit
  return name

mutual

/-- A type of the library. `fuel` is the depth of the type. -/
def copyTypeWith (library : CoreK.Program) (ν : Names) : (fuel : Nat) → CoreK.TyId → M CoreK.TyId
  | 0, _ => stop "a type of the library has no end"
  | fuel + 1, t => do
    let go := copyTypeWith library ν fuel
    match library.types[t.toNat]? with
    | none => stop "the library names a type that it does not have"
    | some (.named n as) => match if as.isEmpty then ν.types.lookup n else none with
      | some u => return u
      | none => do
        declareWith library fuel n
        type (.named n (← as.mapM go))
    | some (.option a) => type (.option (← go a))
    | some (.tuple as) => type (.tuple (← as.mapM go))
    | some (.record fs) => type (.record (← fs.mapM fun (x, a) => return (x, ← go a)))
    | some (.sum arms) => type (.sum (← arms.mapM fun (tag, fs) => return (tag, ← fs.mapM fun (x, a) => return (x, ← go a))))
    | some (.func as o rest r) => type (.func (← as.mapM go) o (← rest.mapM go) (← go r))
    | some (.emptyPlus a) => type (.emptyPlus (← go a))
    | some (.borrow a) => type (.borrow (← go a))
    | some (.exist x a) => type (.exist x (← go a))

/-- Declares the type `n` as the library does, and what stands above it. A name without a line there is one of the
language's own types. -/
def declareWith (library : CoreK.Program) : (fuel : Nat) → String → M Unit
  | 0, _ => stop "a type of the library has no end"
  | fuel + 1, n => do
    let some d := library.typeDecls.find? (·.name == n) | return
    if n.startsWith "script." then stop "a row of the library does not say which class it is for"
    -- `Task` is the one class there that the engine does not have.
    let engine := match d with
      | .cls m .. => m != "Task"
      | _ => false
    if ← claim n (if engine then "engine" else "library") then
      match d with
      | .cls m base ps bound _ _ => do
        if let some b := base then declareWith library fuel b
        addDecl (.cls m base ps bound #[] #[])
      | .data m ps body => do addDecl (.data m ps (← copyTypeWith library {} fuel body))
      | .iface .. | .enum .. => addDecl d

end

/-- More than any type of the library is deep. -/
def libraryFuel : M Nat := return (← read).library.types.size + (← read).library.typeDecls.size + 1

def copyType (ν : Names) (t : CoreK.TyId) : M CoreK.TyId := do copyTypeWith (← read).library ν (← libraryFuel) t

/-- Declares the type `n`, which the library has. -/
def declare (n : String) : M Unit := do declareWith (← read).library (← libraryFuel) n

/-- The request that raises the program error `kind`. `told`: it takes a text of the program for it, behind the place. -/
def raises (kind : String) (told : Bool := false) : M UInt32 := do
  let row := if told then "rt.fail_with" else "rt.fail"
  let some r := (← read).library.requests.find? (·.name == s!"{row}.K") | stop s!"the library has no {row}.K"
  let params ← r.params.mapM (copyType {})
  let replies ← r.replies.mapM fun y => return { y with payload := ← y.payload.mapM (copyType {}) }
  addRequest { r with name := s!"{row}.{kind}", params, fails := r.fails.map fun _ => kind, replies }

/-- A family that a precondition reads. It has no precondition of its own. -/
def readFamily (ν : Names) (name : String) : M Unit := do
  let some s := (← read).library.storages.find? (·.name == name) | stop s!"the library has no {name}"
  unless s.pres.isEmpty && s.wpres.isEmpty do stop s!"a precondition reads {name}, which has one itself"
  if let some k := s.empty then discard <| raises k
  let targs ← s.targs.mapM (copyType ν)
  let locators ← s.locators.mapM (copyType ν)
  let content ← copyType ν s.content
  discard <| addStorage { s with name := ← ν.family name, targs, locators, content }

def copyPre (ν : Names) (p : CoreK.Pre) : M CoreK.Pre := do
  let args ← p.args.mapM fun
    | .read s ts ls => do
      readFamily ν s
      return CoreK.PLeaf.read (← ν.family s) (← ts.mapM (copyType ν)) ls
    | a => pure a
  discard <| raises p.fault
  return { p with args }

def prim (ν : Names) (q : CoreK.PrimDecl) : M UInt32 := do
  let targs ← q.targs.mapM (copyType ν)
  let params ← q.params.mapM (copyType ν)
  let result ← copyType ν q.result
  let pres ← q.pres.mapM (copyPre ν)
  addPrim { q with targs, params, result, pres }

def storage (ν : Names) (name : String) : M UInt32 := do
  let some s := (← read).library.storages.find? (·.name == name) | stop s!"the library has no {name}"
  if let some k := s.empty then discard <| raises k
  let targs ← s.targs.mapM (copyType ν)
  let locators ← s.locators.mapM (copyType ν)
  let content ← copyType ν s.content
  let pres ← s.pres.mapM (copyPre ν)
  let wpres ← s.wpres.mapM (copyPre ν)
  addStorage { s with name := ← ν.family name, targs, locators, content, pres, wpres }

/-- A copy of a value of the type can fail: it can find an object that takes no more references (`can_refuse` in
src/library/bind.cpp). A container and a `Variant` are held as they are. -/
def canRefuse (p : CoreK.Program) (t : CoreK.TyId) : Bool := go (p.types.size + 1) [t] []
where
  go : Nat → List CoreK.TyId → List CoreK.TyId → Bool
    | 0, _, _ => true
    | n + 1, front, seen =>
      let object (u : CoreK.TyId) : Bool := match p.kindOf u with
        | .cls .task => false
        | .cls _ => p.owns u
        | _ => false
      let next := (front.flatMap fun u => (p.kindOf u).parts).eraseDups.filter (!seen.contains ·)
      front.any object || (!next.isEmpty && go n next (seen ++ next))

/-- Only a parameter whose type carries a holding is taken or lent (`line_of` in src/library/bind.cpp). The row that lets
a holding go says itself that its type carries one (`CoreK.Program.classHolds`). -/
def request (ν : Names) (name : String) : M (UInt32 × CoreK.Request) := do
  if later.get.contains name then stop s!"the run time does not have {name} yet"
  let some r := (← read).library.requests.find? (·.name == name) | stop s!"the library has no {name}"
  let targs ← r.targs.mapM (copyType ν)
  let params ← r.params.mapM (copyType ν)
  let replies ← r.replies.mapM fun y => return { y with payload := ← y.payload.mapM (copyType ν) }
  let pres ← r.pres.mapM (copyPre ν)
  let sigma := (← get).sigma
  let held (at_ : Array UInt32) := if r.releases then at_ else at_.filter fun i => (params[i.toNat]?).any sigma.owns
  let r := { r with
    targs, params, pres, take := held r.take, borrows := held r.borrows
    replies := if name == "value.copy" && !targs.any (canRefuse sigma) then replies.filter (·.kind == .normal) else replies }
  return (← addRequest r, r)

/-- What each call of an entry that counts a layer needs first (§4.1.3 point 2). -/
def callKey : M Unit := do
  let callPres ← (← read).library.callPres.mapM (copyPre {})
  modify fun s => { s with sigma := { s.sigma with callPres } }

/-! ## Declarations -/

def declaration (d : DeclId) : M Decl := do
  let some e := (← read).view.decl? d | stop "a declaration is used that no script has"
  return e

def nameOf (d : DeclId) : M String := do
  let some n := (← declaration d).name | stop "a declaration is used that has no name"
  return (← read).view.text n

/-- The class or interface that declares `d`. -/
def ownerOf (d : DeclId) : M DeclId := do
  let some p := (← declaration d).parent | stop "a member is used that no class declares"
  return p

/-- The unit that a declaration belongs to: its file. -/
def unitOf (d : DeclId) : M String := return (← read).view.fact (.path d.file)

def typeName (d : DeclId) : M TypeName := do
  let some n := (← read).view.typeName? d | stop "a type is used that has no name"
  return n

/-- The name of what belongs to the class or interface `c`. -/
def symbolOf (c : DeclId) (what : Of) : M String := return (Sym.of (← typeName c) what).text

/-- The type of a part of `d`. -/
def typeOfPart (d : DeclId) (p : Part) : M Ty := do
  let some t := (← read).view.item (.type d p) | stop "a declaration is used whose type is not known"
  return t.ty

/-! ## Classes -/

/-- More than any class or type here has above it or in it. -/
def deep : Nat := 1024

/-- `n` is `RefCounted` or a class of the engine below it. -/
def isCounted (v : DeclView) : (fuel : Nat) → NameId → Bool
  | 0, _ => false
  | fuel + 1, n => n == Word.RefCounted || (match (v.fact (.hostClass (.engine n))).bind (·.base) with
    | some (.engine b) => isCounted v fuel b
    | _ => false)

/-- An object of the class can be one that counts references to it. A script that extends `Object` itself can stand on
such a one, and its class cannot tell. -/
def mayCount (v : DeclView) (c : ClassRef) : Bool :=
  let native := nativeBase v.hier c
  native == Word.Object || isCounted v deep native

/-- The request that lets a value of the type go, which carries a holding. -/
def letsGo (t : CoreK.TyId) : M Unit := discard <| request { types := [("T", t)] } "value.drop"

/-- Declares the class `n` of the engine, and those above it. -/
def engineClass : (fuel : Nat) → NameId → M String
  | 0, _ => stop "a class of the engine stands above itself"
  | fuel + 1, n => do
    let cx ← read
    let name := (Sym.engine (cx.view.text n)).text
    if (← get).known.contains name then return name
    -- `PackedScene` has a type parameter there.
    if cx.library.typeDecls.any (·.name == name) then
      declare name
      return name
    let some h := cx.view.fact (.hostClass (.engine n)) | stop s!"{name} is no class of the engine"
    let base ← h.base.mapM fun
      | .engine b => engineClass fuel b
      | .script _ => stop s!"{name} stands below a script"
    discard <| claim name "engine"
    addDecl (.cls name base #[] false #[] #[])
    return name

/-- What the declaration `d` of the type `name` says beside what stands above it. -/
def addInfo (d : DeclId) (name : String) : M Unit := do
  let some c := (← read).checked.classes.find? d | stop s!"{name} is used, whose declaration nobody has read"
  let row : CoreK.DeclInfo := {
    name, form := if c.isIface then .interface else if c.isAbstract then .abstract else .concrete
    outer := ← c.outer.mapM (symbolOf · .self), required := c.required.toArray, print := digest c.surface }
  discard <| put name (← get).sigma.decls (·.name == name) row fun p => { p with decls := p.decls.push row }

/-- Declares the class or interface `d` of a script, and all that stands above it. A class whose objects can count
references brings the request that lets one go, as this says that its values carry a holding (§8.2.1). -/
def scriptClass : (fuel : Nat) → DeclId → M String
  | 0, _ => stop "a class stands above itself"
  | fuel + 1, d => do
    let v := (← read).view
    let e ← declaration d
    if (v.around d).any (v.arity · != 0) then stop "a class with type parameters is not supported yet"
    let name ← symbolOf d .self
    if ← claim name (← unitOf d) then
      addInfo d name
      let interfaces (is : List IfaceApp) : M (Array CoreK.TyId) :=
        is.toArray.mapM fun i => do type (.named (← scriptClass fuel i.iface) #[])
      match e.kind with
      | .cls => do
        let up := (v.item (.cls d)).says
        let base ← match up.base.cls with
          | .engine n => engineClass deep n
          | .script b => do
            if (v.decl? b).isNone then stop "a script that extends one of another language is not supported yet"
            scriptClass fuel b
        addDecl (.cls name (some base) #[] true #[] (← interfaces up.implements))
        if mayCount v (.script d) then letsGo (← type (.named name #[]))
      | .iface => do
        declare "Object"
        addDecl (.iface name #[] (← interfaces (v.item (.iface d)).says.parents))
      | _ => stop s!"{name} is no class and no interface"
    return name

/-! ## Types -/

/-- The run time keeps values of the type in the engine's containers (`is_ready` in src/library/item.cpp). Of an optional
one it does so where `None` is the empty reference. The engine's container names the class of its elements, and there is
none to name for an interface. -/
def isItem : Ty → Bool
  | .builtin _ | .variant | .cls .. | .packedScene _ | .enum_ .. => true
  | .option t => Check.Builtin.Host.isObject t && !(t matches .iface ..)
  | .array t => isItem t
  | .dict k t => isItem k && isItem t
  | _ => false

/-- The engine's own table tells such keys apart as the language does (`is_native_key` there). -/
def isKey : Ty → Bool
  | .variant | .array _ | .dict .. | .builtin .bareArray | .builtin .bareDict => false
  | .builtin b => b.elem?.isNone
  | t => isItem t

/-- The type as Core-E has it, and the types that it is made of. -/
def typeWith : (fuel : Nat) → Ty → M (CoreK.TyId × List CoreK.TyId)
  | 0, _ => stop "a type is made of too many others"
  | fuel + 1, t => do
    let v := (← read).view
    let leaf (name : String) : M (CoreK.TyId × List CoreK.TyId) := do
      let t ← type (.named name #[])
      return (t, [t])
    let made (parts : List Ty) (node : Array CoreK.TyId → CoreK.TyNode) : M (CoreK.TyId × List CoreK.TyId) := do
      -- `()` stands for `void` in a type.
      let ps ← parts.mapM fun p => if p = .void then return (← type (.tuple #[]), []) else typeWith fuel p
      let t ← type (node (ps.map (·.1)).toArray)
      return (t, t :: ps.flatMap (·.2))
    match t with
    | .void => stop "nothing has the type void"
    | .variant => leaf "Variant"
    | .builtin b => leaf (DeclView.builtinText b)
    | .cls (.engine n) _ => leaf (← engineClass deep n)
    | .cls (.script d) [] => do
      if (v.decl? d).isNone then stop "a class of another language is not supported yet"
      leaf (← scriptClass deep d)
    | .iface d [] => leaf (← scriptClass deep d)
    -- It is its number (`Check.Form.number`).
    | .enum_ (.engine ..) _ => leaf "int"
    | .enum_ (.script d) [] | .struct_ d [] => match v.typeSym? d with
      | some (.library n) => do
        declare n
        leaf n
      | _ => stop "values of a struct or an enum of a script are not supported yet"
    | .option a => made [a] fun ts => .option (ts[0]?.getD CoreK.noRef)
    | .result a e => do
      declare "Result"
      made [a, e] (.named "Result")
    | .packedScene a => do
      declare "PackedScene"
      made [a] (.named "PackedScene")
    | .array a => do
      unless isItem a do stop "an array of values of this type is not supported yet"
      made [a] (.named "Array")
    | .dict k a => do
      unless isKey k && isItem a do stop "a dictionary with keys or values of this type is not supported yet"
      made [k, a] (.named "Dictionary")
    | _ => stop "values of this type are not supported yet"

/-- The type as Core-E has it. One that carries a holding brings the request that lets it go, and so does each type
that it is made of, which a `case` can take out. -/
def coreType (t : Ty) : M CoreK.TyId := do
  let (t, parts) ← typeWith deep t
  -- What carries a holding is known once all the classes are declared.
  for p in parts do
    unless (← get).settled.contains p do
      modify fun s => { s with settled := s.settled.insert p }
      if (← get).sigma.owns p then letsGo p
  return t

/-- As what an entry or an operation gives: `void` is nothing. -/
def coreResult (t : Ty) : M (List CoreK.TyId) := if t = .void then return [] else return [← coreType t]

/-- A value of the type carries a holding (§8.2.1). -/
def owns (t : Ty) : M Bool := do
  if t = .void then return false
  let t ← coreType t
  return (← get).sigma.owns t

/-- A reference to an object of the class or interface `c`. -/
def referTo (c : DeclId) : M CoreK.TyId := do
  coreType (if (← declaration c).kind == .iface then .iface c [] else .cls (.script c) [])

/-- The receiver of a method of `c`, and what finds the slots of its objects: it keeps no object alive that counts
references to it (§8.2.2). -/
def receiverOf (c : DeclId) : M CoreK.TyId := do
  let t ← referTo c
  if (← get).sigma.owns t then type (.named "Unowned" #[t]) else return t

/-! ## Storage -/

/-- The names of a library row for the class or interface `c`. -/
def namesOf (c : DeclId) : M Names := return {
  types := [("script.C", ← referTo c)]
  rows := [("rt.binding_live.script.C", s!"rt.binding_live.{← symbolOf c .self}")]
  unit := ← unitOf c }

/-- Whether the binding holds that a reference of `c` was formed with (§4.2.2 point 2). -/
def liveOf (c : DeclId) : M UInt32 := do storage (← namesOf c) "rt.binding_live.script.C"

/-- The storage of the variable `d`, which the class `c` declares. An object finds that of its own, and nothing that of a
static one. -/
def slotOf (c d : DeclId) : M UInt32 := do
  let ν ← namesOf c
  let x ← nameOf d
  let (row, what) := if (← declaration d).static then ("static.script.C.s", Of.static x) else ("member.script.C.s", Of.member x)
  let content ← coreType (← typeOfPart d .value)
  storage { ν with types := ("T", content) :: ν.types, rows := (row, ← symbolOf c what) :: ν.rows } row

/-- That of the variables that the class `c` itself declares, those of its objects or the static ones, in the order of the
source. The run time lays the ones out in it, and lets go of the others from its end. -/
def slotsOf (c : DeclId) (static : Bool := false) : M Unit := do
  let v := (← read).view
  for d in v.fact (.members c) do
    if (v.decl? d).any fun e => e.kind == .var && e.static == static && e.name.isSome then discard <| slotOf c d

/-- That of the variable `d`. It comes with all others of its kind in the class, whose order says where each is. -/
def storageOf (d : DeclId) : M UInt32 := do
  let c ← ownerOf d
  slotsOf c (← declaration d).static
  slotOf c d

/-! ## Entries and slots -/

inductive Via where
  | call | get | set

def Via.of (name : String) : Via → SlotName
  | .call => .call name
  | .get => .get name
  | .set => .set name

/-- What a call or the host enters, by the declaration that it is for. -/
inductive Callee where
  /-- The function `d` itself, `C.func.m`. A static one has no receiver. -/
  | func (d : DeclId)
  /-- The initial value of the variable `d`. -/
  | init (d : DeclId)
  /-- What reads the variable `d`, or writes it, where an accessor does that (§2.2 point 4). No class below declares the variable
  again, so it has no slot. That of `get = g` only calls `g`, by the slot which that has. -/
  | getter (d : DeclId)
  | setter (d : DeclId)
  /-- Gives the variables that the class itself declares their first values, and those of its `@onready` ones. -/
  | fields (c : DeclId)
  | readyFields (c : DeclId)
  /-- Its signature tells the host which arguments it may give the nearest `_init`, including which it may leave
  out (§5.1.2 point 2). -/
  | attach (c : DeclId)
  /-- Gives all `@onready` variables of an object of the class their first values. The host enters it once (§5.1.1 point 2). -/
  | ready (c : DeclId)
  /-- Makes an object of the class. It takes what the nearest `_init` does. -/
  | new (c : DeclId)
  /-- Gives the static variables that the class itself declares their first values, and runs its `_static_init`. The host
  enters it once, behind that of the class above (§5.2.2 point 1). -/
  | start (c : DeclId)
  /-- What each class below the one that declares `d` has for it. -/
  | slot (d : DeclId) (via : Via)
  /-- What the class `c` puts into the slot of `d`, where the function that does it has another signature. -/
  | impl (c d : DeclId) (via : Via)
  | host (d : DeclId) (via : Via)

/-- The declaration whose file has it. -/
def Callee.home : Callee → DeclId
  | .func d | .init d | .getter d | .setter d | .fields d | .readyFields d | .attach d | .ready d | .new d | .start d | .slot d _ | .impl d _ _
  | .host d _ => d

/-- It takes an object of the class behind the context. A slot does so for a static function too, which it chooses by it. -/
def Callee.onObject : Callee → M Bool
  | .func d | .init d | .getter d | .setter d => return !(← declaration d).static
  | .new _ | .start _ => return false
  | _ => return true

/-- The parameters of the function `d`, how many of them a call has to give, and its result. -/
def signature (d : DeclId) : M (List Ty × Nat × Ty) := do
  let some s := ((← read).view.sigView? d).map (·.sig) | stop "a function is used whose signature is not known"
  if s.async then stop "calling an async function is not supported yet"
  if s.rest.isSome then stop "a function with any number of parameters is not supported yet"
  return (s.req ++ s.opt, s.req.length, s.ret)

/-- `Args[G]` of the function `d` (§8.2.1 point 3): the tag `Aj` has the first `j` arguments. None where a call has to
give all of them, which then stand one by one. -/
def argsOf (d : DeclId) : M (Option CoreK.TyId) := do
  let (params, least, _) ← signature d
  if least == params.length then return none
  let ts ← params.mapM coreType
  let arms := ((List.range (params.length + 1)).drop least).map fun j => (s!"A{j}", ((ts.take j).map ("", ·)).toArray)
  let t ← type (.sum arms.toArray)
  if (← get).sigma.owns t then letsGo t
  return some t

/-- What a call of `d` takes behind the receiver, and what it gives. -/
def passes (d : DeclId) : Via → M (List CoreK.TyId × List CoreK.TyId)
  | .call => do
    let (params, _, result) ← signature d
    let given ← match ← argsOf d with
      | some t => pure [t]
      | none => params.mapM coreType
    return (given, ← coreResult result)
  | .get => return ([], [← coreType (← typeOfPart d .value)])
  | .set => return ([← coreType (← typeOfPart d .value)], [])

/-- The nearest `_init` from the class `c` up. -/
def initOf : (fuel : Nat) → DeclId → M (Option DeclId)
  | 0, _ => return none
  | fuel + 1, c => do
    let v := (← read).view
    if let some d := v.firstOf .func (v.fact (.named c Word._init)) then return some d
    match (v.item (.cls c)).says.base.cls with
    | .script b => if (v.decl? b).isSome then initOf fuel b else return none
    | .engine _ => return none

/-- An entry of the class or interface `c`. Nothing runs in a task yet. So each takes the context `sync` alone, has no
`stop` exit and needs no check for a planned one (§8.2.3 point 5). `delta`: whether it counts as a layer of calls (§4.1.3
point 2). Only the host enters one that says nothing of it. -/
def entryOf (c : DeclId) (what : Of) (self : Bool) (delta : Option Bool) (params outputs : List CoreK.TyId) : M CoreK.Contract := do
  let ctx ← type (.named "Ctx" #[])
  let self ← if self then pure [← receiverOf c] else pure []
  return {
    name := ← symbolOf c what, typeParams := #[], outputs := outputs.toArray, ctxs := [.sync]
    inputs := (ctx :: self ++ params).toArray
    final := delta.isNone, delta, version := none, exits := #[{ kind := .ok }, { kind := .fault }] }

/-- Both ways of building an object pass the same arguments to its constructor. -/
private def constructorParams (c : DeclId) : M (List CoreK.TyId) := do
  let some d ← initOf deep c | return []
  return (← passes d .call).1

def Callee.contract : Callee → M CoreK.Contract
  | .func d => do
    let (params, outputs) ← passes d .call
    entryOf (← ownerOf d) (.code (.func (← nameOf d))) (← (Callee.func d).onObject) (some true) params outputs
  | .init d => do
    entryOf (← ownerOf d) (.code (.init (← nameOf d))) (← (Callee.init d).onObject) (some true) [] [← coreType (← typeOfPart d .value)]
  | c@(.getter d) => do
    let (params, outputs) ← passes d .get
    entryOf (← ownerOf d) (.code (.get (← nameOf d))) (← c.onObject) (some ((← declaration d).getter == some .inline)) params outputs
  | c@(.setter d) => do
    let (params, outputs) ← passes d .set
    entryOf (← ownerOf d) (.code (.set (← nameOf d))) (← c.onObject) (some ((← declaration d).setter == some .inline)) params outputs
  | .fields c => entryOf c .fields true (some false) [] []
  | .readyFields c => entryOf c .readyFields true (some false) [] []
  | .attach c => do entryOf c .attach true none (← constructorParams c) []
  | .ready c => entryOf c .ready true none [] []
  | .new c => do entryOf c .new false (some false) (← constructorParams c) [← referTo c]
  | .start c => entryOf c .start false none [] []
  | .slot d via => slotContract d via
  | .impl c d via => do
    let g ← slotContract d via
    let what := Of.impl (← typeName (← ownerOf d)) (via.of (← nameOf d))
    return { g with name := ← symbolOf c what, inputs := g.inputs.setIfInBounds 1 (← receiverOf c), slot := false, pres := [], delta := some false }
  | .host d via => do
    let (params, outputs) ← passes d via
    entryOf (← ownerOf d) (.host (via.of (← nameOf d))) true none params outputs
where
  /-- The binding of the receiver has to hold (§8.2.2). A static function is chosen by an object as a method is, and then has
  nothing to do with it (§2.6.3): the entry in the slot sets its class up and calls it. That call counts the layer, as it
  comes behind the class. To read or write a property is no call by itself (§4.1.3 point 2). -/
  slotContract (d : DeclId) (via : Via) : M CoreK.Contract := do
    let layer := via matches .call && !(← declaration d).static
    let some line := (← read).library.contracts.find? (·.name == "script.C.self.m") | stop "the library has no slot"
    let c ← ownerOf d
    let (params, outputs) ← passes d via
    let pres ← line.pres.mapM (copyPre (← namesOf c))
    return { ← entryOf c (.slot (via.of (← nameOf d))) true (some layer) params outputs with slot := true, pres }

/-- The contract of `c`, and its number. -/
def contractOf (c : Callee) : M (UInt32 × CoreK.Contract) := do
  let k ← c.contract
  discard <| claim k.name (← unitOf c.home)
  return (← addContract k, k)

/-- The call of `c`. Where that is no slot, the entry takes the place of its contract once all entries stand together
(`CoreE.linkDirect`). -/
def called (c : Callee) : M CoreE.Op := return .via (← contractOf c).1

/-! ## Requests about a class -/

/-- Sets the class up before the first use of it (§5.2). It takes the context and the description of the class. -/
def ensureClass (c : DeclId) : M UInt32 := do return (← request (← namesOf c) "rt.ensure_class").1

/-- Makes an object of the class, whose variables have no values yet. -/
def newObject (c : DeclId) : M UInt32 := do return (← request (← namesOf c) "object.new").1

/-- Gives a new object out, or says what it lacks (§5.1.2). -/
def deliver (c : DeclId) : M UInt32 := do return (← request (← namesOf c) "object.deliver").1

/-- A reference that keeps the object alive, from one that does not. It can fail. None where the class counts none, and
the receiver is such a reference itself. -/
def holdOf (c : DeclId) : M (Option UInt32) := do
  if (← get).sigma.owns (← referTo c) then return some (← request (← namesOf c) "object.hold").1 else return none

/-- The description of a type, which some requests take. -/
def describe (t : CoreK.TyId) : M CoreE.Expr := return .op (.rep t) [] (← here)

end Front.Build.Emit
