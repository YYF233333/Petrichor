module

public import CoreE.Syntax
public import CoreK.Text
public import CoreK.Check
public import Front.Build.Output
public import Front.Build.Digest
public import Front.BuiltinNames
meta import CoreK.Text

public section

/-
The types and the rows of Σ that the program of a file is written with.

What the library has stands in `src/ops/library.e` alone, from which the run time makes its own
rows too (`src/library/gen_rows.py`). A row of a program is a line of that file with the types
of the program for its letters, and brings with it the rows that its preconditions name.

Each script uses the checked declarations of the whole project. A class has the
same signature in its file and in every file that refers to it.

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
#guard later.get.contains "rt.print_stack" && !later.get.contains "rt.print"

structure Cx where
  checked : Check.Program.Checked
  library : CoreK.Program
  externals : Externals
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

def placeless (cx : Cx) : Cx := { cx with checked := { cx.checked with loc := fun _ => .none, line := fun _ => none } }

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
    | some (.tuple as) => type (.tuple (← as.mapM go))
    | some (.record fs) => type (.record (← fs.mapM fun (x, a) => return (x, ← go a)))
    | some (.sum arms st) => type (.sum (← arms.mapM fun (tag, fs) => return (tag, ← fs.mapM fun (x, a) => return (x, ← go a))) st)
    | some (.func as o rest r) => do
      let args ← as.mapM go
      -- A signal payload P is one type. In func(P) its tuple stands for the parameter list.
      let types := (← get).sigma.types
      let args := match args with
        | #[a] => match types[a.toNat]? with
          | some (.tuple ps) => if ν.types.lookup "P" == some a then ps else args
          | _ => args
        | _ => args
      type (.func args o (← rest.mapM go) (← go r))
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

/-- Types held by value, stopping at handles. A cycle reaches its starting type again. -/
def contained (p : CoreK.Program) (t : CoreK.TyId) : List CoreK.TyId := go (p.types.size + 1) [t] []
where
  go : Nat → List CoreK.TyId → List CoreK.TyId → List CoreK.TyId
    | 0, _, seen => seen
    | n + 1, front, seen =>
      let next := (front.flatMap fun u => (p.kindOf u).parts).eraseDups.filter (!seen.contains ·)
      if next.isEmpty then seen else go n next (seen ++ next)

/-- A copy of a value of the type can fail: it can find an object that takes no more references (`can_refuse` in
src/library/bind.cpp). A container and a `Variant` are held as they are. -/
def canRefuse (p : CoreK.Program) (t : CoreK.TyId) : Bool :=
  (t :: contained p t).any fun u => match p.kindOf u with
    | .cls .task => false
    | .cls _ => p.owns u
    | _ => false

/-- Only a parameter whose type carries a holding is taken or lent (`line_of` in src/library/bind.cpp). The row that lets
a holding go says itself that its type carries one (`CoreK.Program.classHolds`). -/
def copyRequest (ν : Names) (r : CoreK.Request) (key : String) : M (UInt32 × CoreK.Request) := do
  if later.get.contains r.name then stop s!"the run time does not have {r.name} yet"
  let targs ← r.targs.mapM (copyType ν)
  let params ← r.params.mapM (copyType ν)
  let replies ← r.replies.mapM fun y => return { y with payload := ← y.payload.mapM (copyType ν) }
  let pres ← r.pres.mapM (copyPre ν)
  let sigma := (← get).sigma
  let held (at_ : Array UInt32) := if r.releases then at_ else at_.filter fun i => (params[i.toNat]?).any sigma.owns
  let r := { r with
    name := key, targs, params, pres, take := held r.take, borrows := held r.borrows
    replies := if r.name == "value.copy" && !targs.any (canRefuse sigma) then replies.filter (·.kind == .normal) else replies }
  return (← addRequest r, r)

def request (ν : Names) (name : String) (key : String := name) : M (UInt32 × CoreK.Request) := do
  let some r := (← read).library.requests.find? (·.name == name) | stop s!"the library has no {name}"
  copyRequest ν r key

/-- What each call of an entry that counts a layer needs first (§4.1.3 point 2). -/
def callKey : M Unit := do
  let callPres ← (← read).library.callPres.mapM (copyPre {})
  modify fun s => { s with sigma := { s.sigma with callPres } }

/-! ## Declarations -/

def classFor (d : DeclId) : M Class := do
  let some c := (← read).checked.classes.find? d | stop "a script class is missing from the checked project"
  return c

def itemFor (d : DeclId) : M ClassItem := do
  let some (_, item) := (← read).checked.classes.items.get? d | stop "a member is missing from the checked project"
  return item

def fieldFor (d : DeclId) : M Check.Program.Member := do
  let .field m _ ← itemFor d | stop "a storage reference does not name a field"
  return m

def fieldType (d : DeclId) : M Ty := do
  match ← itemFor d with
  | .field m _ => return m.type
  | .part f => return f.type
  | .property p => return p.type
  | .func _ => stop "a property reference names a function"

def nameOf (d : DeclId) : M String := return (← itemFor d).name

def ownerOf (d : DeclId) : M DeclId := do
  let some (owner, _) := (← read).checked.classes.items.get? d | stop "a member has no checked owner"
  return owner

def unitOf (d : DeclId) : M String := do
  let cs := (← read).checked.classes
  let owner := ((cs.items.get? d).map (·.1)).getD d
  return (← classFor (((cs.values.get? owner).map (·.1)).getD owner)).path

def typeName (d : DeclId) : M TypeName := do
  if let some (_, v) := (← read).checked.classes.values.get? d then return v.name
  return (← classFor d).name

def symbolOf (c : DeclId) (what : Of) : M String := return (Sym.of (← typeName c) what).text

/-! ## Classes -/

/-- More than any class or type here has above it or in it. -/
def deep : Nat := 1024

/-- The release request for a class is shared by all its type arguments (CoreE.EProgram.releaseOf). -/
def letsGo (t : CoreK.TyId) : M Unit := do
  let t ← match (← get).sigma.className t with
    | some name => type (.named name #[])
    | none => pure t
  discard <| request { types := [("T", t)] } "value.drop"

/-- Declares the class `n` of the engine, and those above it. -/
def engineClass : (fuel : Nat) → NameId → M String
  | 0, _ => stop "a class of the engine stands above itself"
  | fuel + 1, n => do
    let cx ← read
    let name := (Sym.engine (cx.externals.text n)).text
    if (← get).known.contains name then return name
    -- `PackedScene` has a type parameter there.
    if cx.library.typeDecls.any (·.name == name) then
      declare name
      return name
    let some parent := cx.externals.engineBase n | stop s!"{name} is no class of the engine"
    let base ← parent.mapM (engineClass fuel)
    discard <| claim name "engine"
    addDecl (.cls name base #[] false #[] #[])
    return name

/-- The checked class information included in the artifact. -/
def addInfo (c : Class) (name : String) : M Unit := do
  let row : CoreK.DeclInfo := {
    name, form := if c.isIface then .interface else if c.isAbstract then .abstract else .concrete
    outer := ← c.outer.mapM (symbolOf · .self), required := c.required.toArray, print := digest c.surface }
  discard <| put name (← get).sigma.decls (·.name == name) row fun p => { p with decls := p.decls.push row }

/-- Declares the class or interface `d` of a script, and all that stands above it. A class whose objects can count
references brings the request that lets one go, as this says that its values carry a holding (§8.2.1). -/
def scriptClass : (fuel : Nat) → DeclId → M String
  | 0, _ => stop "a class stands above itself"
  | fuel + 1, d => do
    let c ← classFor d
    let name := (Sym.of c.name .self).text
    if ← claim name c.path then
      addInfo c name
      for e in c.enums do
        if ← claim e.name c.path then addDecl (.enum e.name false e.cases.toArray)
      let interfaces : M (Array CoreK.TyId) :=
        c.implements.toArray.mapM fun i => do type (.named (← scriptClass fuel i) #[])
      match c.parent with
      | some parent =>
        let base ← match parent with
          | .engine n => engineClass deep n
          | .script b => scriptClass fuel b
        addDecl (.cls name (some base) #[] true #[] (← interfaces))
        if c.counts then letsGo (← type (.named name #[]))
      | none =>
        declare "Object"
        addDecl (.iface name #[] (← interfaces))
    return name

/-! ## Types -/

/-- The run time keeps values of the type in the engine's containers (`is_ready` in src/library/item.cpp). Of an optional
one it does so where `None` is the empty reference. The engine's container names the class of its elements, and there is
none to name for an interface. -/
def isItem (external : Externals) : Ty → Bool
  | .builtin _ | .variant | .cls .. | .packedScene _ => true
  | .enum_ e [] => external.plainEnum e
  | .option t => Check.Builtin.Host.isObject t && !(t matches .iface ..)
  | .array t => isItem external t
  | .dict k t => isItem external k && isItem external t
  | _ => false

/-- Structs and sums keep their slots in a private handle. Containers of them
still hold the inner container itself. -/
def canStore (external : Externals) : Ty → Bool
  | .struct_ _ [] | .enum_ _ [] | .result .. => true
  | .option t => !(t matches .iface ..)
  | .array t => canStore external t
  | .dict k t => canStore external k && canStore external t
  | t => isItem external t

/-- The engine's own table tells such keys apart as the language does (`is_native_key` there). -/
def isKey (external : Externals) : Ty → Bool
  | .variant | .array _ | .dict .. | .builtin .bareArray | .builtin .bareDict => false
  | .builtin b => b.elem?.isNone
  | t => isItem external t

/-- The type as Core-E has it, and the types that it is made of. -/
def typeWith : (fuel : Nat) → Ty → M (CoreK.TyId × List CoreK.TyId)
  | 0, _ => stop "a type is made of too many others"
  | fuel + 1, t => do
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
    | .builtin b => leaf (builtinText b)
    | .cls (.engine n) _ => leaf (← engineClass deep n)
    | .cls (.script d) [] | .iface d [] => leaf (← scriptClass deep d)
    -- It is its number (`Check.Form.number`).
    | .enum_ (.engine ..) _ => leaf "int"
    | .enum_ (.script d) [] | .struct_ d [] => match (← read).externals.libraryType d with
      | some n => do
        declare n
        leaf n
      | none => do
        let cs := (← read).checked.classes
        if let some (owner, e) := cs.enums.get? d then
          discard <| scriptClass deep owner
          return ← leaf e.name
        let some (owner, v) := cs.values.get? d | stop "a value type is missing from the checked project"
        discard <| scriptClass deep owner
        let name := (Sym.of v.name .self).text
        unless ← claim name (← classFor owner).path do return ← leaf name
        let fields (fs : Fields) := fs.mapM fun f => do return (f.name, ← typeWith fuel f.type)
        let (node, parts) ← match v.layout with
          | .record fs => do
            let xs ← fields fs
            pure (CoreK.TyNode.record (xs.map fun (x, t, _) => (x, t)).toArray, xs.flatMap (·.2.2))
          | .sum cases => do
            let arms ← cases.mapM fun (tag, fs) => do return (tag, ← fields fs)
            let tags := arms.map fun (tag, xs) => (tag, (xs.map fun (x, t, _) => (x, t)).toArray)
            pure (CoreK.TyNode.sum tags.toArray .value, arms.flatMap fun (_, xs) => xs.flatMap (·.2.2))
        addDecl (.data name #[] (← type node))
        let t ← type (.named name #[])
        return (t, t :: parts)
    | .option a => do
      declare "Option"
      made [a] (.named "Option")
    | .signal _ ps => made [Check.payload ps] (.named "Signal")
    | .record [] parts => made parts .tuple
    | .func false ps [] none r => do
      let (res, values) ← if r == .void then pure (← type (.tuple #[]), []) else typeWith fuel r
      let (t, args) ← made ps (fun args => .func args 0 none res)
      return (t, args ++ values)
    | .func .. => stop "function values with optional, variadic or async signatures are not supported yet"
    | .result a e => do
      declare "Result"
      made [a, e] (.named "Result")
    | .packedScene a => do
      declare "PackedScene"
      made [a] (.named "PackedScene")
    | .array a => do
      unless canStore (← read).externals a do stop "an array of values of this type is not supported yet"
      made [a] (.named "Array")
    | .dict k a => do
      let ext := (← read).externals
      let shared := isItem ext a
      unless isKey ext k && (shared || (canStore ext a && !Check.Builtin.Host.isObject k.peel.2)) do stop "a dictionary with keys or values of this type is not supported yet"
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
  coreType (if (← classFor c).isIface then .iface c [] else .cls (.script c) [])

/-- The receiver of a method of `c`, and what finds the slots of its objects: it keeps no object alive that counts
references to it (§8.2.2). -/
def receiverOf (c : DeclId) : M CoreK.TyId := do
  if let some (_, v) := (← read).checked.classes.values.get? c then
    let t ← coreType v.type
    if (← get).sigma.owns t then return ← type (.borrow t)
    return t
  let t ← referTo c
  if (← get).sigma.owns t then type (.named "Unowned" #[t]) else return t

def signalOf (owner : DeclId) (name : String) (t : Ty) : M UInt32 := do
  let id ← coreType t
  let some (.named "Signal" #[p]) := (← get).sigma.types[id.toNat]? | stop "a signal needs its parameter types"
  let ν : Names := { types := [("script.C", ← receiverOf owner), ("P", p)] }
  return (← request ν "signal.of.script.C.signal.s" s!"signal.of.{← symbolOf owner (.signal name)}").1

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
def slotOf (c : DeclId) (m : Check.Program.Member) (static : Bool) : M UInt32 := do
  let ν ← namesOf c
  let (row, what) := if static then ("static.script.C.s", Of.static m.name) else ("member.script.C.s", Of.member m.name)
  let content ← coreType m.type
  storage { ν with types := ("T", content) :: ν.types, rows := (row, ← symbolOf c what) :: ν.rows } row

/-- The checked order determines layout and destruction order. -/
def slotsOf (c : Class) (static : Bool := false) : M Unit := do
  for m in (if static then c.statics else c.members) do discard <| slotOf c.decl m static

/-- Storage is laid out together with the other fields of the same class. -/
def storageOf (d : DeclId) : M UInt32 := do
  let c ← ownerOf d
  let .field m static ← itemFor d | stop "a storage reference does not name a field"
  slotsOf (← classFor c) static
  slotOf c m static

/-! ## Entries and slots -/

inductive Via where
  | call | get | set

def Via.of (name : String) : Via → SlotName
  | .call => .call name
  | .get => .get name
  | .set => .set name

/-- What a call or the host enters, by the declaration that it is for. -/
inductive Callee where
  | closure (head : ClosureHead)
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
  | .closure h => h.cls
  | .func d | .init d | .getter d | .setter d | .fields d | .readyFields d | .attach d | .ready d | .new d | .start d | .slot d _ | .impl d _ _
  | .host d _ => d

/-- It takes an object of the class behind the context. A slot does so for a static function too, which it chooses by it. -/
def Callee.onObject : Callee → M Bool
  | .func d | .init d | .getter d | .setter d => return !(← itemFor d).static
  | .new _ | .start _ | .closure _ => return false
  | _ => return true

/-- The parameters of the function `d`, how many of them a call has to give, and its result. -/
def signature (d : DeclId) : M Sig := do
  let .func f ← itemFor d | stop "a call does not name a checked function"
  return f.toSig

/-- `Args[G]` of the function `d` (§8.2.1 point 3): the tag `Aj` has the first `j` arguments. None where a call has to
give all of them, which then stand one by one. -/
def argsOf (d : DeclId) : M (Option CoreK.TyId) := do
  let { params, least, .. } ← signature d
  if least == params.length then return none
  let ts ← params.mapM coreType
  let arms := ((List.range (params.length + 1)).drop least).map fun j => (s!"A{j}", ((ts.take j).map ("", ·)).toArray)
  let t ← type (.sum arms.toArray .value)
  if (← get).sigma.owns t then letsGo t
  return some t

/-- What a call of `d` takes behind the receiver, and what it gives. -/
def passes (d : DeclId) : Via → M (List CoreK.TyId × List CoreK.TyId)
  | .call => do
    let { params, result, .. } ← signature d
    let given ← match ← argsOf d with
      | some t => pure [t]
      | none => params.mapM coreType
    return (given, ← coreResult result)
  | .get => return ([], [← coreType (← fieldType d)])
  | .set => return ([← coreType (← fieldType d)], [])

/-- An entry of the class or interface `c`. Nothing runs in a task yet. So each takes the context `sync` alone, has no
`stop` exit and needs no check for a planned one (§8.2.3 point 5). `delta`: whether it counts as a layer of calls (§4.1.3
point 2). Only the host enters one that says nothing of it. -/
def entryOf (c : DeclId) (what : Of) (self : Bool) (delta : Option Bool) (params outputs : List CoreK.TyId) : M CoreK.Contract := do
  declare "Task"
  let ctx ← CoreK.internContext type
  let self ← if self then pure [← receiverOf c] else pure []
  return {
    name := ← symbolOf c what, typeParams := #[], outputs := outputs.toArray, ctxs := [.sync]
    inputs := (ctx :: self ++ params).toArray
    final := delta.isNone, delta, version := none, exits := #[{ kind := .ok }, { kind := .fault }] }

/-- Both ways of building an object pass the same arguments to its constructor. -/
private def constructorParams (c : DeclId) : M (List CoreK.TyId) := do
  let some d := (← classFor c).initializer | return []
  return (← passes d .call).1

def Callee.contract : Callee → M CoreK.Contract
  | .closure h => do
    let .func false ps [] none r := h.type.ty | stop "the closure needs a fixed synchronous signature"
    let kept ← h.captures.mapM fun cap => do
      let t ← coreType cap.type
      if (← get).sigma.owns t then type (.borrow t) else pure t
    entryOf h.cls h.name false (some (h.name matches .lambda ..)) (kept ++ (← ps.mapM coreType)) (← coreResult r)
  | .func d => do
    let (params, outputs) ← passes d .call
    entryOf (← ownerOf d) (.code (.func (← nameOf d))) (← (Callee.func d).onObject) (some true) params outputs
  | .init d => do
    entryOf (← ownerOf d) (.code (.init (← nameOf d))) (← (Callee.init d).onObject) (some true) [] [← coreType (← fieldType d)]
  | c@(.getter d) => do
    let (params, outputs) ← passes d .get
    entryOf (← ownerOf d) (.code (.get (← nameOf d))) (← c.onObject) (some ((← fieldFor d).getter == some .code)) params outputs
  | c@(.setter d) => do
    let (params, outputs) ← passes d .set
    entryOf (← ownerOf d) (.code (.set (← nameOf d))) (← c.onObject) (some ((← fieldFor d).setter == some .code)) params outputs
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
    let outputs ← match ← itemFor d with
      | .func { hostResult := some op, .. } => coreResult op.gives
      | _ => pure outputs
    entryOf (← ownerOf d) (.host (via.of (← nameOf d))) true none params outputs
where
  /-- The binding of the receiver has to hold (§8.2.2). A static function is chosen by an object as a method is, and then has
  nothing to do with it (§2.6.3): the entry in the slot sets its class up and calls it. That call counts the layer, as it
  comes behind the class. To read or write a property is no call by itself (§4.1.3 point 2). -/
  slotContract (d : DeclId) (via : Via) : M CoreK.Contract := do
    let layer := via matches .call && !(← itemFor d).static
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

def makeFunction (kind : String) (entry : CoreK.Contract) (t : Ty) : M UInt32 := do
  let f ← coreType t
  let some r := (← get).sigma.functionRequest s!"func.{kind}.{entry.name}" entry f
    | stop s!"the function type does not match {entry.name}"
  addRequest r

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
