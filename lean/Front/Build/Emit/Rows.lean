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

The run time and the compiler share the rows in `src/ops/library.e` and those generated
by `src/library/builtin_rows.py` for the chosen API. A program takes only the rows it uses,
with its types for their letters, and the rows their preconditions name.

Each script uses the checked declarations of the whole project. A class has the
same signature in its file and in every file that refers to it.

A row is only ever added, and one that is there already has to be the same. So a file can go on
from the tables of others, and brings each row that it uses itself, with the unit whose it is.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types

structure Library extends CoreK.Program where
  requestsByName : Std.HashMap String CoreK.Request
  primsByName : Std.HashMap String CoreK.PrimDecl

section
-- Read once, by the first program that is written and not when the module is loaded.
set_option compiler.extract_closed false

def library : Thunk (Except String Library) := .mk fun _ => do
  let p ← CoreK.parse ((include_str "../../../../src/ops/library.e") ++ "\n" ++ (include_str "../../../../build/gen/lean/builtins.e"))
  return { p with requestsByName := p.requests.foldl (fun m r => m.insert r.name r) {}
                  primsByName := p.prims.foldl (fun m q => m.insert q.name q) {} }

/-- The rows of the library that the run time does not have yet. -/
def later : Thunk (List String) := .mk fun _ =>
  let lines := ((include_str "../../../../src/library/rows.txt").splitOn "\n").map fun l => l.trimAscii.copy
  ((lines.dropWhile (· != "LATER:")).drop 1).filter fun l => !l.isEmpty && !l.startsWith "#"

end

#guard library.get.toOption.any fun l =>
  l.requestsByName.size == l.requests.size && l.primsByName.size == l.prims.size
#guard later.get.contains "rt.print_stack" && !later.get.contains "rt.print"

structure Cx where
  checked : Check.Program.Checked
  library : Library
  externals : Externals
  /-- `Generic.Expanded.lacks`. -/
  lacks     : DeclId → List Ty → Option String
  tasks     : Bool := false
  /-- A field default can run either in a constant or in regular code (§3.6.3). -/
  inConst   : Option CoreK.Atom := none
  /-- Contexts accepted by the entry currently being emitted. -/
  ctxs      : List CoreK.ExecCtx := [.sync]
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
  /-- The number of the next name. -/
  free   : Nat := 0
  /-- Above all numbers that names have had since `closing` began. -/
  top    : Nat := 0
  labels : Array String := #[]
  /-- The lines of the places that the program names, some of them more than once. -/
  lines  : List (CoreK.Loc × UInt32) := []

abbrev M := ReaderT Cx (StateT St (Except Stop))

def stop {α : Type} (text : String) : M α := do throw ⟨(← read).at_, text⟩

/-- Stops where nothing stands for `d` at the type arguments `args`: with the reason if it is known, or else with `text`. -/
def lacking {α : Type} (d : DeclId) (args : List Ty) (text : String) : M α := do stop (((← read).lacks d args).getD text)

/-- `m`, which looks `d` up by its number alone, where the use has the type arguments `args`. -/
def about {α : Type} (d : DeclId) (args : List Ty) (m : M α) : M α :=
  if args.isEmpty then m else fun cx s =>
    ((m.run cx).run s).mapError fun why => { why with text := (cx.lacks d args).getD why.text }

/-- What `m` writes stands at `p`. -/
def standing {α : Type} (p : Out.Place) (m : M α) : M α := withReader ({ · with at_ := some p }) m

/-- What is written stands nowhere, so an error of it is at the call that has led there. -/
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
    | some (.func as o rest r) => type (.func (← as.mapM go) o (← rest.mapM go) (← go r))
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

def copyType (ν : Names) (t : CoreK.TyId) : M CoreK.TyId := do copyTypeWith (← read).library.toProgram ν (← libraryFuel) t

/-- Declares the type `n`, which the library has. -/
def declare (n : String) : M Unit := do declareWith (← read).library.toProgram (← libraryFuel) n

/-- The request that raises the program error `kind`. `told`: it takes a text of the program for it, behind the place. -/
def raises (kind : String) (told : Bool := false) : M UInt32 := do
  let row := if told then "rt.fail_with" else "rt.fail"
  let some r := (← read).library.requestsByName[s!"{row}.K"]? | stop s!"the library has no {row}.K"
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

def copyPrim (ν : Names) (q : CoreK.PrimDecl) : M (UInt32 × CoreK.PrimDecl) := do
  if q.pres.any fun p => !p.check.isEmpty && (CoreK.Fn.byName p.check).isNone then
    stop s!"the operation {q.name} is not supported yet"
  let targs ← q.targs.mapM (copyType ν)
  let params ← q.params.mapM (copyType ν)
  let result ← copyType ν q.result
  let pres ← q.pres.mapM (copyPre ν)
  let row := { q with targs, params, result, pres }
  return (← addPrim row, row)

def storage (ν : Names) (name : String) : M UInt32 := do
  let some s := (← read).library.storages.find? (·.name == name) | stop s!"the library has no {name}"
  if let some k := s.empty then discard <| raises k
  let targs ← s.targs.mapM (copyType ν)
  let locators ← s.locators.mapM (copyType ν)
  let content ← copyType ν s.content
  let pres ← s.pres.mapM (copyPre ν)
  let wpres ← s.wpres.mapM (copyPre ν)
  addStorage { s with name := ← ν.family name, targs, locators, content, pres, wpres }

/-- Types held by value. A cycle reaches its starting type again. -/
def contained (p : CoreK.Program) (t : CoreK.TyId) : List CoreK.TyId := go (p.types.size + 1) [t] []
where
  go : Nat → List CoreK.TyId → List CoreK.TyId → List CoreK.TyId
    | 0, _, seen => seen
    | n + 1, front, seen =>
      let next := (front.flatMap fun u => (p.kindOf u).parts).eraseDups.filter (!seen.contains ·)
      if next.isEmpty then seen else go n next (seen ++ next)

/-- After specialization only a Variant or a packed array in a value field
can need its own copy on a read (§4.4.4). Containers protect their own reads. -/
def mayPack (p : CoreK.Program) (t : CoreK.TyId) : Bool :=
  (t :: contained p t).any fun u => match p.nameOf u with
    | some "Variant" => true
    | some n => builtinNames.any fun (s, b) => n == s && b.elem?.isSome
    | none => false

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
  let some r := (← read).library.requestsByName[name]? | stop s!"the library has no {name}"
  copyRequest ν r key

/-- What each call of an entry that counts a layer needs first (§4.1.3 point 2). -/
def callKey : M Unit := do
  let callPres ← (← read).library.callPres.mapM (copyPre {})
  modify fun s => { s with sigma := { s.sigma with callPres } }

/-! ## Declarations -/

def classFor (d : DeclId) : M Class := do
  let some c := (← read).checked.classes.find? d | lacking d [] "a script class is missing from the checked project"
  return c

def itemFor (d : DeclId) : M ClassItem := do
  let some (_, item) := (← read).checked.classes.items.get? d | lacking d [] "a member is missing from the checked project"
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

def ownerOf (d : DeclId) (args : List Ty := []) : M DeclId := do
  let some (owner, _) := (← read).checked.classes.items.get? d | lacking d args "a member has no checked owner"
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
  let required ← c.required.mapM fun d => do
    let name ← symbolOf (← ownerOf d) (.member (← nameOf d))
    return { name, loc := ← standing ⟨.decl d, .name 0⟩ here : CoreK.Required }
  let row : CoreK.DeclInfo := {
    name, form := if c.isIface then .interface else if c.isAbstract then .abstract else .concrete
    outer := ← c.outer.mapM (symbolOf · .self), required := required.toArray, print := digest c.surface }
  discard <| put name (← get).sigma.decls (·.name == name) row fun p => { p with decls := p.decls.push row }

/-- Declares the class or interface `d` of a script, and all that stands above it. A class whose objects can count
references brings the request that lets one go, as this says that its values carry a holding (§8.2.1). -/
def scriptClass : (fuel : Nat) → DeclId → M String
  | 0, _ => stop "a class stands above itself"
  | fuel + 1, d => do
    let c ← classFor d
    unless c.parentArgs.isEmpty do lacking d [] "a base class with these type arguments is not supported yet"
    let name := (Sym.of c.name .self).text
    if ← claim name c.path then
      addInfo c name
      for e in c.enums do
        if ← claim e.name c.path then addDecl (.enum e.name false e.cases.toArray)
      let interfaces : M (Array CoreK.TyId) :=
        c.implements.toArray.mapM fun (i, args) => do
          unless args.isEmpty do lacking d [] "an interface with these type arguments is not supported yet"
          type (.named (← scriptClass fuel i) #[])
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

/-- Where a value meets the host: by itself, or in a container that the two share (§6.1.1, §6.1.2). -/
inductive Place where
  | value
  | item
  | key
  deriving BEq

mutual

/-- Whether the values of the type have a form of the host's own at the place. The run time asks `crosses` in
src/library/item.cpp, which has to say the same.

A function is a `Callable` in a shared container. As a key it is none, since the host knows two functions with one
connection target as one (§6.3.3 point 1). -/
def crosses (external : Externals) (at_ : Place) : Ty → Bool
  | .cls .. | .iface .. | .packedScene _ | .enum_ (.engine ..) _ => true
  | .enum_ e [] => external.plainEnum e
  | .builtin b => at_ != .key || b.hostKey
  | .variant => at_ != .key
  | .option t => Check.Builtin.Host.isObject t || (at_ == .value && !(t matches .option _ | .variant) && crosses external .value t)
  | .array t => at_ != .key && crosses external .item t
  | .dict k t => at_ != .key && crosses external .key k && crosses external .item t
  | .func false req opt rest ret =>
    at_ == .item && allCross external req && allCross external opt && restCrosses external rest &&
      (ret matches .void || crosses external .value ret)
  | _ => false

/-- Each of them by itself. -/
def allCross (external : Externals) : List Ty → Bool
  | [] => true
  | t :: ts => crosses external .value t && allCross external ts

def restCrosses (external : Externals) : Option Ty → Bool
  | none => true
  | some t => crosses external .value t

end

/-- The type and all that its data is made of (§6.4.1). -/
def dataOf (t : Ty) : M (List Ty) := do
  let cs := (← read).checked.classes
  let parts : Ty → List Ty
    | .option t | .array t => [t]
    | .dict k t | .result k t => [k, t]
    | .struct_ d args | .enum_ (.script d) args =>
      ((cs.values.get? ((cs.at_? d args).getD d)).elim [] (·.2.fields)).map (·.type)
    | _ => []
  let rec go : Nat → List Ty → List Ty → List Ty
    | 0, _, seen => seen
    | n + 1, front, seen =>
      let next := (front.flatMap parts).eraseDups.filter (!seen.contains ·)
      if next.isEmpty then seen else go n next (seen ++ next)
  return go deep [t] [t]

/-- The item of an internal dictionary snapshot after specialization.
Only a direct reference to a script's class or an interface would lose a binding in an ordinary array. -/
structure ColumnItem where
  type : Ty
  snapshot : Lean.Name
  bound : Bool

def columnItem? (external : Externals) : Ty → Option ColumnItem
  | .record [side] [d@(.dict k v)] => do
    let (t, plain, refs) ← match side with
      | Word.keys => some (k, `dict.keys, `dict.key_refs)
      | Word.values => some (v, `dict.values, `dict.value_refs)
      | _ => none
    let bound := (t matches .cls (.script _) _ | .iface .. | .option (.cls (.script _) _) | .option (.iface ..)) && !crosses external .item d
    return ⟨t, if bound then refs else plain, bound⟩
  | _ => none

/-- `Args[G]`: `Aj` holds the first `j` arguments, of which `least` have to be given, and the last
carries `Seg[W]` when the signature is variadic (§8.2.1). -/
def argsNode (least : Nat) (ts : List CoreK.TyId) (seg : Option CoreK.TyId := none) : CoreK.TyNode :=
  let last := ts.length
  .sum (((List.range (last + 1)).drop least).map fun j =>
    let tail := if j == last then seg.toList.map ("", ·) else []
    (s!"A{j}", ((ts.take j).map ("", ·) ++ tail).toArray)).toArray .value

/-- The type as Core-E has it, and the types that it is made of. -/
def typeWith : (fuel : Nat) → Ty → M (CoreK.TyId × List CoreK.TyId)
  | 0, _ => stop "a type is made of too many others"
  | fuel + 1, t => do
    let leaf (name : String) : M (CoreK.TyId × List CoreK.TyId) := do
      let t ← type (.named name #[])
      return (t, [t])
    -- `()` stands for `void` in a type.
    let part (p : Ty) : M (CoreK.TyId × List CoreK.TyId) := do
      if p = .void then return (← type (.tuple #[]), []) else typeWith fuel p
    let made (parts : List Ty) (node : Array CoreK.TyId → CoreK.TyNode) : M (CoreK.TyId × List CoreK.TyId) := do
      let ps ← parts.mapM part
      let t ← type (node (ps.map (·.1)).toArray)
      return (t, t :: ps.flatMap (·.2))
    match t with
    | .void => stop "nothing has the type void"
    | .variant => leaf "Variant"
    | .builtin b => leaf (builtinText b)
    | .cls (.engine n) _ => leaf (← engineClass deep n)
    | .cls (.script d) [] | .iface d [] => leaf (← scriptClass deep d)
    | .cls (.script d) args | .iface d args => do
      let some c := (← read).checked.classes.at_? d args
        | lacking d args "a class or interface with these type arguments is not supported yet"
      leaf (← scriptClass deep c)
    | .struct_ d (a :: as) => do
      let some s := (← read).checked.classes.at_? d (a :: as)
        | lacking d (a :: as) "a struct with these type arguments is not supported yet"
      typeWith fuel (.struct_ s [])
    | .enum_ (.script d) (a :: as) => do
      let some e := (← read).checked.classes.at_? d (a :: as)
        | lacking d (a :: as) "an enum with these type arguments is not supported yet"
      typeWith fuel (.enum_ (.script e) [])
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
        let some (owner, v) := cs.values.get? d | lacking d [] "a value type is missing from the checked project"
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
    | .task (.record [] []) => leaf "Task"
    | .task t => do
      declare "Task"
      made [t] (.named "Task")
    | .settled t => do
      declare "Settled"
      made [t] (.named "Settled")
    | .signal _ ps => made [Check.payload ps] (.named "Signal")
    | .record [] parts => made parts .tuple
    | .record names parts => do
      if let some item := columnItem? (← read).externals t then
        if item.bound then return ← made [item.type] fun ts => .record (#["binding"].zip ts)
        return ← typeWith fuel item.type
      let fields := names.map (← read).externals.text
      made parts fun ts => .record (fields.toArray.zip ts)
    | .func async req opt rest ret => do
      let (res, values) ← part (callResult async ret)
      let ps ← (req ++ opt).mapM part
      let ts := ps.map (·.1)
      let (seg, segParts) ← match rest with
        | none => pure (none, [])
        | some w => do
          let (elem, ws) ← part w
          let s ← type (.named "Seg" #[elem])
          pure (some s, s :: ws)
      let args ← if opt.isEmpty && rest.isNone then pure ts else pure [← type (argsNode req.length ts seg)]
      let t ← type (.func args.toArray 0 none res)
      return (t, t :: args ++ segParts ++ ps.flatMap (·.2) ++ values)
    | .result a e => do
      declare "Result"
      made [a, e] (.named "Result")
    | .packedScene a => do
      declare "PackedScene"
      made [a] (.named "PackedScene")
    | .array a => made [a] (.named "Array")
    | .dict k a => made [k, a] (.named "Dictionary")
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

/-- `Seg[W]`, carrying its own release request. -/
def segType (w : Ty) : M CoreK.TyId := do
  let elem ← coreType w
  let seg ← type (.named "Seg" #[elem])
  unless (← get).settled.contains seg do
    modify fun s => { s with settled := s.settled.insert seg }
    letsGo seg
  return seg

/-- What an entry of the signature takes together, if a call can leave arguments out or pass a tail. -/
def argsOf (s : FuncSig) : M (Option CoreK.TyId) := do
  if s.opt.isEmpty && s.rest.isNone then return none
  let seg ← s.rest.mapM segType
  let t ← type (argsNode s.req.length (← s.params.mapM coreType) seg)
  if (← get).sigma.owns t then letsGo t
  return some t

def inputsOf (s : FuncSig) : M (List CoreK.TyId) := do
  match ← argsOf s with
  | some t => return [t]
  | none => s.params.mapM coreType

/-- The Core-K function type matching an entry with the unnormalized signature `s`. -/
def funcTypeOf (s : FuncSig) : M CoreK.TyId := do
  let resTy := callResult s.async s.ret
  let res ← if resTy = .void then type (.tuple #[]) else coreType resTy
  let args ← inputsOf s
  let t ← type (.func args.toArray 0 none res)
  unless (← get).settled.contains t do
    modify fun st => { st with settled := st.settled.insert t }
    letsGo t
  return t

/-- Builds a fresh array from `Seg[w]`, converting to bare `Array` when the parameter is untyped. -/
def arrayOfSeg (w paramTy : Ty) (seg : CoreE.Expr) : M CoreE.Expr := do
  let elem ← coreType w
  let arrTy ← coreType (.array w)
  let _ ← segType w
  let (req, _) ← request { types := [("T", elem)] } "array.of"
  let made := CoreE.Expr.op (.ask req) [seg] .none
  if paramTy == .builtin .bareArray then
    let bare ← coreType (.builtin .bareArray)
    let (toBare, _) ← request { types := [("T", arrTy), ("B", bare)] } "container.bare"
    return .op (.ask toBare) [made] .none
  return made

def segJoinExpr (w : Ty) (a b : CoreE.Expr) : M CoreE.Expr := do
  let elem ← coreType w
  let _ ← segType w
  let (req, _) ← request { types := [("T", elem)] } "seg.join"
  return .op (.ask req) [a, b] .none

def segPopExpr (w : Ty) (seg : CoreE.Expr) : M CoreE.Expr := do
  let elem ← coreType w
  let s ← segType w
  declare "Option"
  let pair ← type (.tuple #[elem, s])
  let opt ← type (.named "Option" #[pair])
  for p in [pair, opt] do
    unless (← get).settled.contains p do
      modify fun st => { st with settled := st.settled.insert p }
      letsGo p
  let (req, _) ← request { types := [("T", elem)] } "seg.pop"
  return .op (.ask req) [seg] .none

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

/-- A reference like a `t` that keeps no object alive which counts references to it (§8.2.2). -/
def unheld (t : CoreK.TyId) : M CoreK.TyId := do
  if (← get).sigma.owns t then type (.named "Unowned" #[t]) else return t

/-- The receiver of a method of `c`, and what finds the slots of its objects. -/
def receiverOf (c : DeclId) : M CoreK.TyId := do
  if let some (_, v) := (← read).checked.classes.values.get? c then
    let t ← coreType v.type
    if (← get).sigma.owns t then return ← type (.borrow t)
    return t
  unheld (← referTo c)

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

/-! ## Requests about a class -/

def constantRequest (row : String) (d : DeclId) : M UInt32 := do
  let c ← ownerOf d
  let m ← fieldFor d
  let ν ← namesOf c
  return (← request { ν with types := ("T", ← coreType m.type) :: ν.types } s!"constant.{row}.static.script.C.s"
    s!"constant.{row}.{← symbolOf c (.static m.name)}").1

/-- Sets the class up before the first use of it (§5.2). It takes the context and the description of the class. -/
def ensureClass (c : DeclId) : M UInt32 := do return (← request (← namesOf c) "rt.ensure_class").1

/-- Makes an object of the class, whose variables have no values yet. -/
def newObject (c : DeclId) : M UInt32 := do return (← request (← namesOf c) "object.new").1

/-- The resource that is the class (§2.3 point 5). -/
def scriptOf (c : DeclId) : M UInt32 := do return (← request (← namesOf c) "class.script").1

/-- Gives a new object out, or says what it lacks (§5.1.2). -/
def deliver (c : DeclId) : M UInt32 := do return (← request (← namesOf c) "object.deliver").1

/-- A `t`, which keeps the object alive, from what `unheld` gives. It can fail. None where the class counts none, and
the receiver is such a reference itself. -/
def holdOf (t : CoreK.TyId) : M (Option UInt32) := do
  if (← get).sigma.owns t then return some (← request { types := [("script.C", t)] } "object.hold").1 else return none

/-- The description of a type, which some requests take. -/
def describe (t : CoreK.TyId) : M CoreE.Expr := return .op (.rep t) [] (← here)

end Front.Build.Emit
