import Front.Build.Emit.Rows
import Front.Check.Scenes

/-
What the operations that the checker has chosen are in Core-E, and the rows that they need.

`Check.Row` names an operation and has the types of its operands and of its result. Most names are those of
`src/ops/library.e`. The others are of the engine, and their rows follow from its API: the functions of its value types,
by the rule of `src/library/builtin_rows.py`, and the methods of its classes, by that of `src/ops/ops.txt`
(`engine-call`). The run time makes each row again from its own tables and refuses a program that has another one, so a
difference to those rules is an error as the program is loaded, and never another meaning.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types
open Check.Builtin.Host (isObject)

/-- What stands at one place among the operands of a row. -/
inductive Operand where
  | ctx
  /-- The place of the step, which errors name. -/
  | site
  /-- The description of the type. -/
  | type (t : CoreK.TyId)
  | lit (l : CoreK.Lit)
  /-- The operand `i` of the source. -/
  | arg (i : Nat)

/-- What comes out. -/
inductive Result where
  | own
  /-- It is only lent, up to the next step that lets others run. -/
  | lent
  /-- What was there before, which nobody has asked for: it goes, and the operation gives nothing. -/
  | old

structure Operation where
  op       : CoreE.Op
  operands : List Operand
  /-- The operands of the source that a value has to be made for: the operation keeps them. -/
  takes    : List Nat := []
  result   : Result := .own

/-! ## Rows of the library -/

/-- `n` stands for a type in the lines of the library. -/
def isLetter (library : CoreK.Program) (n : String) : Bool :=
  n.startsWith "script." || !(CoreK.builtinTyNames.contains n || library.typeDecls.any (·.name == n))

/-- What the letters in the type `want` of the library stand for, where the program has the type `given`. -/
def lettersIn (library program : CoreK.Program) : (fuel : Nat) → (want given : CoreK.TyId) → List (String × CoreK.TyId)
  | 0, _, _ => []
  | fuel + 1, w, t =>
    let all (ws ts : List CoreK.TyId) := (ws.zip ts).flatMap fun (w, t) => lettersIn library program fuel w t
    match library.types[w.toNat]?, program.types[t.toNat]? with
    | some (.named n ws), node =>
      if ws.isEmpty && isLetter library n then [(n, t)] else match node with
        | some (.named m ts) => if m == n then all ws.toList ts.toList else []
        | _ => []
    | some w, some t => all w.parts t.parts
    | _, _ => []

/-- The types of the program for the letters of a row, whose types are `wants` where the program has `given`. -/
def lettersOf (wants given : List CoreK.TyId) : M Names := do
  let library := (← read).library
  let program := (← get).sigma
  let fuel ← libraryFuel
  return { types := (wants.zip given).flatMap fun (w, t) => lettersIn library program fuel w t }

/-- The operands of a row of the library with the types `params`: those of the source in their order, and between them
what no source writes (`src/library/gen_library.py`). `of` gives the type of the program. -/
def operandsOf (of : CoreK.TyId → M CoreK.TyId) (params : List CoreK.TyId) : M (List Operand × List CoreK.TyId) := do
  let library := (← read).library
  let mut all := #[]
  let mut wants := #[]
  for p in params do
    match library.types[p.toNat]? with
    | some (.named "Ctx" _) => all := all.push .ctx
    | some (.named "Site" _) => all := all.push .site
    | some (.named "Type" args) => match (args : Array CoreK.TyId)[0]? with
      | some t => all := all.push (.type (← of t))
      | none => stop "a row takes the description of no type"
    | _ =>
      all := all.push (.arg wants.size)
      wants := wants.push p
  return (all.toList, wants.toList)

/-- Those of the operands `ps` whose types carry a holding. -/
def heldAmong (ps : List CoreK.TyId) : M (List Nat) := do
  let sigma := (← get).sigma
  return (ps.zipIdx.filter (sigma.owns ·.1)).map (·.2)

/-- The operation of the library with this name, on operands of the types `given`, which gives `result`. None where the
library has none. -/
def ofLibrary (name : String) (given result : List CoreK.TyId) : M (Option Operation) := do
  let library := (← read).library
  if let some r := library.requests.find? (·.name == name) then
    let gives := (r.replies.toList.filter (·.kind == .normal)).flatMap (·.payload.toList)
    -- The letters first: a description needs them.
    let (_, wants) ← operandsOf pure r.params.toList
    unless wants.length == given.length && gives.length == result.length do stop s!"the operation {name} has other operands"
    let ν ← lettersOf (wants ++ gives) (given ++ result)
    let (operands, _) ← operandsOf (copyType ν) r.params.toList
    let (i, row) ← request ν name
    let takes := operands.zipIdx.filterMap fun
      | (.arg j, at_) => if row.take.contains (.ofNat at_) then some j else none
      | _ => none
    same name (operands.zip row.params.toList) given
    return some { op := .ask i, operands, takes }
  if let some q := library.prims.find? (·.name == name) then
    unless q.params.size == given.length do stop s!"the operation {name} has other operands"
    let i ← prim (← lettersOf (q.params.toList ++ [q.result]) (given ++ result)) q
    return some { op := .row i, operands := (List.range given.length).map .arg }
  let (family, writes) := match name.dropSuffix? ".write" with
    | some s => (s.toString, true)
    | none => (name, false)
  if let some s := library.storages.find? (·.name == family) then
    let wants := s.locators.toList ++ [s.content]
    let types := given ++ result
    unless types.length == wants.length do stop s!"the operation {name} has other operands"
    let i ← storage (← lettersOf wants types) family
    let content := types.getLast?.getD CoreK.noRef
    let held := (← get).sigma.owns content
    let operands := (List.range given.length).map .arg
    return some <| if writes then
        { op := .swapIn i, operands, takes := if held then [s.locators.size] else [], result := .old }
      else { op := .load i, operands, result := if held then .lent else .own }
  if library.contracts.any (·.name == name) then stop s!"the operation {name} is not supported yet"
  return none
where
  /-- The checker has written each conversion, so that a value has the very type that the row takes. -/
  same (name : String) (row : List (Operand × CoreK.TyId)) (given : List CoreK.TyId) : M Unit := do
    unless row.all fun | (.arg j, t) => given[j]? == some t | _ => true do stop s!"the operation {name} takes other types"

/-! ## Rows of the engine's value types -/

/-- Functions that read or change a state of the engine, so that the same operands can give another value. As in
`src/library/builtin_rows.py`, whose rule this follows. -/
def stateful : List String :=
  ["randomize", "randi", "randf", "randi_range", "randf_range", "randfn", "seed", "rid_allocate_id", "is_instance_id_valid"]

/-- Those that run code of others. -/
def yielding : List String := ["Callable.call", "Callable.callv", "Callable.rpc", "Callable.rpc_id", "Signal.emit"]

/-- What `T.word...` needs first (§4.4.1). -/
def valuePres (t : Builtin) (word : List String) : M (List CoreK.Pre) := do
  let onArg (check fault : String) (more : List CoreK.PLeaf) : M (List CoreK.Pre) := do
    discard <| raises fault
    return [{ check, args := .val (.arg 1) :: more, fault }]
  let whole := [Builtin.vector2i, .vector3i, .vector4i].contains t
  match word with
  | [op, "int"] => if whole && (op == "div" || op == "mod") then onArg "divisorOk" "IntDivByZero" [] else return []
  | [op, right] =>
    if whole && (op == "div" || op == "mod") && right != "float" then stop s!"\"{op}\" of two vectors of int is not supported yet"
    return []
  | ["axis"] | ["with_axis"] => match Check.Builtin.Host.items t with
    | some n => onArg "inRange" "IndexOutOfRange" [.val (.lit (.int (.ofNat n)))]
    | none => stop "an item of a value that has none"
  | _ => return []

/-- `T.word...` of the value type `T` of the engine, and its functions `util.f`. -/
def ofValue (name : String) (given result : List CoreK.TyId) : M (Option Operation) := do
  let first :: word := name.splitOn "." | return none
  -- A container without type arguments is none of `languageType.builtins`.
  let owner := (("Array", .bareArray) :: ("Dictionary", .bareDict) :: languageType.builtins).lookup first
  if owner.isNone && first != "util" then return none
  -- Of a container the API knows no item types.
  let types := (← get).sigma.types
  let itemized (t : CoreK.TyId) : Bool := match types[t.toNat]? with
    | some (.named n args) => (n == "Array" || n == "Dictionary") && !args.isEmpty
    | _ => false
  if (given ++ result).any itemized then stop s!"the operation {name} on a container with item types is not supported yet"
  let pres ← match owner with
    | some t => valuePres t word
    | none => pure []
  let held ← heldAmong given
  let operands := (List.range given.length).map Operand.arg
  match result, held.isEmpty && (← heldAmong result).isEmpty && !(first == "util" && word.any stateful.contains) with
  | [r], true => return some { op := .row (← addPrim { name, params := given.toArray, result := r, pres }), operands }
  | _, _ =>
    let i ← addRequest {
      name, params := given.toArray, take := #[], borrows := (held.map UInt32.ofNat).toArray, yields := yielding.contains name, pres
      replies := #[{ tag := "done", payload := result.toArray }] }
    return some { op := .ask i, operands }

/-! ## Rows of the engine's classes -/

/-- The least and the greatest number that a type of the engine holds which is narrower than `int` (§6.2). The API says so of
a parameter. A result has the type itself, and comes as an `int64_t` that was made of it (src/adapter/crossing.h). -/
def bounds : IntRange → Int64 × Int64
  | .int8 => (-128, 127)
  | .int16 => (-32768, 32767)
  | .int32 => (-2147483648, 2147483647)
  | .uint8 => (0, 255)
  | .uint16 => (0, 65535)
  | .uint32 | .char32 => (0, 4294967295)

/-- That the engine's object at the place `i` is still there. -/
def alive (i : Nat) : M CoreK.Pre := do
  copyPre {} { check := "", args := [.read "rt.object_alive" #[] [.arg i]], fault := "ObjectFreed" }

/-- That the number at the place `i` fits the type of the parameter. -/
def fits (i : Nat) (range : IntRange) : M CoreK.Pre := do
  discard <| raises "NarrowInt"
  let (least, most) := bounds range
  return { check := "fitsInt", args := [.val (.arg i), .val (.lit (.int least)), .val (.lit (.int most))], fault := "NarrowInt" }

/-- The method `m` of the class `c` of the engine. -/
def methodOf (c m : NameId) : M HostFunc := do
  let v := (← read).view
  let some (_, .method f) := v.fact (.hostMember (.cls (.engine c)) m)
    | stop s!"{v.text c} has no method {v.text m} that the compiler can call"
  return f

def fault : M CoreK.TyId := type (.named "Fault" #[])

/-- The request for a method of the engine on operands of the types `ps`, the receiver first unless it is static, which
gives a `t`. An object must be there before the call, as the engine does not look, and one that is not `T?` must come out.
`tried`: it gives a `Result`, with what the class says of the error. -/
def callsMethod (c m : NameId) (ps : List Ty) (t : Ty) (tried : Bool := false) : M UInt32 := do
  let v := (← read).view
  let f ← methodOf c m
  let self := if f.static then 0 else 1
  unless ps.length == self + f.params.length + (if f.rest.isSome then 1 else 0) do
    stop s!"{v.text c}.{v.text m} is called with other operands than it has"
  let params ← ps.mapM coreType
  let pres ← ps.zipIdx.filterMapM fun (p, i) => do
    if isObject p then return some (← alive i)
    match if i < self then none else (f.params[i - self]?).bind (·.range) with
    | some range => return some (← fits i range)
    | none => return none
  let payload := (← coreResult t).toArray
  let failure (tag : String) : M CoreK.Reply := return { tag, payload := #[← fault], kind := .fault }
  let replies ← if tried then pure #[{ tag := "ok", payload }, ← failure "failed"]
    else if isObject t then pure #[{ tag := "ok", payload }, ← failure "null"]
    else pure #[{ tag := "ok", payload }]
  addRequest {
    name := s!"engine.{if tried then "try" else "call"}.{v.text c}.{v.text m}", params := params.toArray, take := #[]
    borrows := ((← heldAmong params).map UInt32.ofNat).toArray, yields := true, pres, replies }

/-- A request that takes nothing and gives a `t` under `tag`, or the error under `failure`. -/
def gets (name tag failure : String) (yields : Bool) (t : Ty) : M UInt32 := do
  addRequest {
    name, params := #[], take := #[], borrows := #[], yields
    replies := #[{ tag, payload := #[← coreType t] }, { tag := failure, payload := #[← fault], kind := .fault }] }

/-- `C.new()` of a class of the engine. -/
def newEngine (c : NameId) : M UInt32 := do
  gets s!"engine.new.{(← read).view.text c}" "made" "failed" true (.cls (.engine c) [])

/-- The object that the engine has by the name of its class, as `Input`. -/
def singleton (c : NameId) : M UInt32 := do
  gets s!"engine.singleton.{(← read).view.text c}" "ok" "null" false (.cls (.engine c) [])

/-- The object that the autoload `x` is now, as a `t` (§6.6.2). -/
def autoload (x : NameId) (t : Ty) : M UInt32 := do gets s!"autoload.{(← read).view.text x}" "ok" "failed" false t

/-- Reads the property from its object, or writes it: a call of its method. One that the engine reaches by a number gets that
behind the object. -/
def property (p : HostProp) (write : Bool) : M Operation := do
  let v := (← read).view
  let without {α : Type} : M α := stop s!"the property {v.text p.name}, whose accessor the engine does not offer, is not supported yet"
  let some m := if write then p.set else p.get | without
  if (v.text m).startsWith "_" then without
  let index : List Operand := p.index.toList.map fun i => .lit (.int i.toInt64)
  let on : List Ty := .cls (.engine p.owner) [] :: p.index.toList.map fun _ => .builtin .int
  if write then
    let some t := p.write | stop s!"the property {v.text p.name} cannot be written"
    return { op := .ask (← callsMethod p.owner m (on ++ [t]) .void), operands := .arg 0 :: index ++ [.arg 1] }
  return { op := .ask (← callsMethod p.owner m on p.read), operands := .arg 0 :: index }

/-! ## Any operation -/

/-- The operation `name` of a `Check.Row` on operands of the types `ps`, which gives a `t`. -/
def operation (name : Lean.Name) (ps : List Ty) (t : Ty) : M Operation := do
  let operands := (List.range ps.length).map Operand.arg
  match name with
  | .num (.num way c) m =>
    if way == `engine.call then return { op := .ask (← callsMethod (.ofNat c) (.ofNat m) ps t), operands }
    if way == `engine.try then return { op := .ask (← callsMethod (.ofNat c) (.ofNat m) ps t (tried := true)), operands }
  | .num `engine.new c => return { op := .ask (← newEngine (.ofNat c)), operands }
  | _ => pure ()
  let given ← ps.mapM coreType
  let result ← coreResult t
  let name := name.toString (escape := false)
  let toKeep ← heldAmong given
  match name, result with
  -- The holding goes over to the value as it is seen from here on.
  | "view", [to] => return { op := .view to, operands, takes := toKeep }
  | "Some", [to] | "None", [to] | "Ok", [to] | "Err", [to] => return { op := .make to name, operands, takes := toKeep }
  | _, _ => pure ()
  if let some q := CoreK.Prim.byName name then
    if let some p := q.pre then discard <| raises p.fault
    return { op := .prim q, operands }
  if let some o := (← ofLibrary name given result) then return o
  if let some o := (← ofValue name given result) then return o
  stop s!"the operation {name} is not supported yet"

end Front.Build.Emit
