import CoreE.Syntax
import CoreK.Text
import CoreK.Check
import Front.Build.Contract
import Front.Text

/-
The types and the rows of Σ that the program of a file is written with.

What the library has stands in `src/ops/library.e` alone, from which the run time makes its own
rows too (`src/library/gen_rows.py`). A row of a program is a line of that file with the types
of the program for its letters, and brings with it the rows that its preconditions name.
-/

namespace Front.Build.Emit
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
  checked : Checked
  library : CoreK.Program
  /-- Where the step stands that is written. -/
  at_     : Option Out.Place := none

structure St where
  sigma  : CoreK.Program := CoreK.emptyProgram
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

def type (n : CoreK.TyNode) : M CoreK.TyId := do
  let s ← get
  match s.sigma.types.findIdx? (· == n) with
  | some i => return .ofNat i
  | none =>
    set { s with sigma := { s.sigma with types := s.sigma.types.push n } }
    return .ofNat s.sigma.types.size

def addPrim (q : CoreK.PrimDecl) : M UInt32 := do
  let s ← get
  match s.sigma.prims.findIdx? fun x => x.name == q.name && x.targs == q.targs with
  | some i => return .ofNat i
  | none =>
    set { s with sigma := { s.sigma with prims := s.sigma.prims.push q } }
    return .ofNat s.sigma.prims.size

def addStorage (st : CoreK.Storage) : M UInt32 := do
  let s ← get
  match s.sigma.storageId? st.name st.targs with
  | some i => return .ofNat i
  | none =>
    set { s with sigma := { s.sigma with storages := s.sigma.storages.push st } }
    return .ofNat s.sigma.storages.size

def addRequest (r : CoreK.Request) : M UInt32 := do
  let s ← get
  match s.sigma.requests.findIdx? fun x => x.name == r.name && x.targs == r.targs with
  | some i => return .ofNat i
  | none =>
    set { s with sigma := { s.sigma with requests := s.sigma.requests.push r } }
    return .ofNat s.sigma.requests.size

def addContract (c : CoreK.Contract) : M Unit :=
  modify fun s => { s with sigma := { s.sigma with contracts := s.sigma.contracts.push c } }

/-- What the names of a library row stand for in the program. -/
structure Names where
  /-- A letter, or the class `script.C`. -/
  types : List (String × CoreK.TyId) := []
  rows  : List (String × String) := []

def Names.row (ν : Names) (n : String) : String := (ν.rows.lookup n).getD n

/-- A type of the library. `fuel` is the depth of the type. -/
def copyTypeWith (types : Array CoreK.TyNode) (ν : Names) : (fuel : Nat) → CoreK.TyId → M CoreK.TyId
  | 0, _ => stop "a type of the library has no end"
  | fuel + 1, t => do
    let go := copyTypeWith types ν fuel
    match types[t.toNat]? with
    | none => stop "the library names a type that it does not have"
    | some (.named n as) => match if as.isEmpty then ν.types.lookup n else none with
      | some u => return u
      | none => type (.named n (← as.mapM go))
    | some (.option a) => type (.option (← go a))
    | some (.tuple as) => type (.tuple (← as.mapM go))
    | some (.record fs) => type (.record (← fs.mapM fun (x, a) => return (x, ← go a)))
    | some (.sum arms) => type (.sum (← arms.mapM fun (tag, fs) => return (tag, ← fs.mapM fun (x, a) => return (x, ← go a))))
    | some (.func as o rest r) => type (.func (← as.mapM go) o (← rest.mapM go) (← go r))
    | some (.emptyPlus a) => type (.emptyPlus (← go a))
    | some (.borrow a) => type (.borrow (← go a))
    | some (.exist x a) => type (.exist x (← go a))

def copyType (ν : Names) (t : CoreK.TyId) : M CoreK.TyId := do
  let types := (← read).library.types
  copyTypeWith types ν types.size t

/-- The request that raises the program error `kind`. -/
def raises (kind : String) : M UInt32 := do
  let some r := (← read).library.requests.find? (·.name == "rt.fail.K") | stop "the library has no rt.fail.K"
  let params ← r.params.mapM (copyType {})
  let replies ← r.replies.mapM fun y => return { y with payload := ← y.payload.mapM (copyType {}) }
  addRequest { r with name := s!"rt.fail.{kind}", params, fails := some kind, replies }

/-- A family that a precondition reads. It has no precondition of its own. -/
def readFamily (ν : Names) (name : String) : M Unit := do
  let some s := (← read).library.storages.find? (·.name == name) | stop s!"the library has no {name}"
  unless s.pres.isEmpty && s.wpres.isEmpty do stop s!"a precondition reads {name}, which has one itself"
  if let some k := s.empty then discard <| raises k
  let targs ← s.targs.mapM (copyType ν)
  let locators ← s.locators.mapM (copyType ν)
  let content ← copyType ν s.content
  discard <| addStorage { s with name := ν.row name, targs, locators, content }

def copyPre (ν : Names) (p : CoreK.Pre) : M CoreK.Pre := do
  let args ← p.args.mapM fun
    | .read s ts ls => do
      readFamily ν s
      return CoreK.PLeaf.read (ν.row s) (← ts.mapM (copyType ν)) ls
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
  addStorage { s with name := ν.row name, targs, locators, content, pres, wpres }

/-- Only a parameter whose type carries a holding is taken or lent, and only the copy of an object
can be refused (`line_of` and `can_refuse` in src/library/bind.cpp). No type here is that of an
object yet (`coreType`). -/
def request (ν : Names) (name : String) : M (UInt32 × CoreK.Request) := do
  if later.get.contains name then stop s!"the run time does not have {name} yet"
  let some r := (← read).library.requests.find? (·.name == name) | stop s!"the library has no {name}"
  let targs ← r.targs.mapM (copyType ν)
  let params ← r.params.mapM (copyType ν)
  let replies ← r.replies.mapM fun y => return { y with payload := ← y.payload.mapM (copyType ν) }
  let pres ← r.pres.mapM (copyPre ν)
  let sigma := (← get).sigma
  let held (at_ : Array UInt32) := at_.filter fun i => (params[i.toNat]?).any sigma.owns
  let r := { r with
    targs, params, pres, take := held r.take, borrows := held r.borrows
    replies := if name == "value.copy" then replies.filter (·.kind == .normal) else replies }
  return (← addRequest r, r)

/-! ## Types -/

/-- A value of the type carries a holding (§8.2.1). -/
def holds : Ty → Bool
  | .builtin b => match CoreK.builtinKind (DeclView.builtinText b) with
    | some (.text _) | some .handle => true
    | _ => false
  | _ => false

/-- The type as Core-E has it. One that carries a holding brings the request that lets it go. -/
def coreType : Ty → M CoreK.TyId
  | .builtin b => do
    let t ← type (.named (DeclView.builtinText b) #[])
    if holds (.builtin b) then discard <| request { types := [("T", t)] } "value.drop"
    return t
  | _ => stop "values of this type are not supported yet"

/-- As what an entry or an operation gives: `void` is nothing. -/
def coreResult (t : Ty) : M (List CoreK.TyId) := if t = .void then return [] else return [← coreType t]

/-! ## The class -/

/-- The name of what belongs to the class. -/
def symbol (what : Of) : M String := return (Sym.of (← read).checked.cls.name what).text

def classType : M CoreK.TyId := do type (.named (← symbol .self) #[])

/-- The receiver of a method: it keeps no object alive that others count references to (§8.2.2). -/
def selfType : M CoreK.TyId := do
  let c ← classType
  if (← read).checked.cls.bases.contains "RefCounted" then type (.named "Unowned" #[c]) else return c

def classNames : M Names := return {
  types := [("script.C", ← classType)]
  rows := [("rt.binding_live.script.C", s!"rt.binding_live.{← symbol .self}")] }

/-- Whether the binding holds that a reference of the class was formed with (§4.2.2 point 2). -/
def liveStorage : M UInt32 := do storage (← classNames) "rt.binding_live.script.C"

/-- The storage of a variable of the class. -/
def memberStorage (m : Member) : M UInt32 := do
  let ν ← classNames
  storage { types := ("T", ← coreType m.type) :: ν.types, rows := ("member.script.C.s", ← symbol (.member m.name)) :: ν.rows }
    "member.script.C.s"

/-- That of the variable `d`. -/
def storageOf (d : DeclId) : M UInt32 := do
  let some m := (← read).checked.cls.members.find? (·.decl == d)
    | stop "a variable that is not of this class is not supported yet"
  memberStorage m

end Front.Build.Emit
