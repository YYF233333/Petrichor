module

public import Front.Build.Emit.Rows
public import CoreK.Invoke

public section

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
def lettersIn (library program : CoreK.Program) : (fuel : Nat) → (want «given» : CoreK.TyId) → List (String × CoreK.TyId)
  | 0, _, _ => []
  | fuel + 1, w, t =>
    let all (ws ts : List CoreK.TyId) := (ws.zip ts).flatMap fun (w, t) => lettersIn library program fuel w t
    match library.types[w.toNat]?, program.types[t.toNat]? with
    | some (.named n ws), node =>
      if ws.isEmpty && isLetter library n then [(n, t)] else match node with
        | some (.named m ts) => if m == n then all ws.toList ts.toList else []
        | _ => []
    | some (.func ws _ rest r), some (.func ts _ more u) =>
      -- The result still matches R when P in func(P) stands for no arguments.
      lettersIn library program fuel r u ++ all ws.toList ts.toList ++ all rest.toList more.toList
    | some w, some t => all w.parts t.parts
    | _, _ => []

/-- The types of the program for the letters of a row, whose types are `wants` where the program has `given`. -/
def lettersOf (wants «given» : List CoreK.TyId) : M Names := do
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
    | some (.sum _ .context) => all := all.push .ctx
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

private def observation (r : CoreK.Request) (args results : List CoreK.TyId) : M Operation := do
  let ([a], [t]) := (args, results) | stop "a task observation needs one input and one result"
  let types := (← get).sigma.types
  let some (.named "Task" #[res]) := types[t.toNat]? | stop "an observation must give a task"
  let targs ← match types[a.toNat]? with
    | some (.named "Signal" ps) => pure (if ps.size == 1 && ps[0]? != some res then ps.push res else ps)
    | some (.named "Array" #[item]) => do
      let some (.named "Task" ps) := types[item.toNat]? | stop "a task group expects tasks"
      pure ps
    | _ => stop "an observation needs a signal or an array of tasks"
  let params := #[← CoreK.internContext type, a]
  let replies ← r.replies.mapM fun y => do
    let payload ← if y.kind == .normal then pure #[t] else y.payload.mapM (copyType {})
    return { y with payload }
  return { op := .ask (← addRequest { r with targs, params, replies }), operands := [.ctx, .arg 0] }

/-- The operation of the library with this name, on operands of the types `given`, which gives `result`. A request
for a particular engine member has its concrete `key` in the program. -/
def ofLibrary (name : String) («given» result : List CoreK.TyId) (key : String := name) : M (Option Operation) := do
  let library := (← read).library
  if let some r := library.requests.find? (·.name == name) then
    if ["task.of", "task.all", "task.any"].contains name then return some (← observation r given result)
    let r := if name == "signal.emit" && given.length == 1 then { r with params := r.params.pop } else r
    let gives := (r.replies.toList.filter (·.kind == .normal)).flatMap (·.payload.toList)
    -- The letters first: a description needs them.
    let (_, wants) ← operandsOf pure r.params.toList
    unless wants.length == given.length && gives.length == result.length do stop s!"the operation {name} has other operands"
    let ν ← lettersOf (wants ++ gives) (given ++ result)
    let (operands, _) ← operandsOf (copyType ν) r.params.toList
    let (i, row) ← copyRequest ν r key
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

/-- What `T.word...` needs first (§4.4.1). -/
def valuePres (t : Builtin) (word : List String) : M (List CoreK.Pre) := do
  let onArg (check fault : String) (more : List CoreK.PLeaf) : M (List CoreK.Pre) := do
    discard <| raises fault
    return [{ check, args := .val (.arg 1) :: more, fault }]
  match word with
  | [op, right] =>
    if !Check.Builtin.ints.contains t || !Check.Builtin.Host.needsDivisor op || right == "float" then return []
    if right == "int" then onArg "divisorOk" "IntDivByZero" []
    else stop s!"\"{op}\" of two vectors of int is not supported yet"
  | ["axis"] | ["with_axis"] => match Check.Builtin.Host.items t with
    | some n => onArg "inRange" "IndexOutOfRange" [.val (.lit (.int (.ofNat n)))]
    | none => stop "an item of a value that has none"
  | _ => return []

/-- `T.word...` of the value type `T` of the engine, and its functions `util.f`. -/
def ofValue (name : String) («given» result : List CoreK.TyId) : M (Option Operation) := do
  let first :: word := name.splitOn "." | return none
  -- A container without type arguments is none of `builtinNames`.
  let owner := (("Array", .bareArray) :: ("Dictionary", .bareDict) :: builtinNames).lookup first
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
  match result, held.isEmpty && (← heldAmong result).isEmpty && !(first == "util" && word.any Check.Builtin.Host.stateful.contains) with
  | [r], true => return some { op := .row (← addPrim { name, params := given.toArray, result := r, pres }), operands }
  | _, _ =>
    let i ← addRequest {
      name, params := given.toArray, take := #[], borrows := (held.map UInt32.ofNat).toArray, yields := Check.Builtin.Host.yielding.contains name, pres
      replies := #[{ tag := "done", payload := result.toArray }] }
    return some { op := .ask i, operands }

/-! ## Rows of the engine's classes -/

/-- That the engine's object at the place `i` is still there. -/
def alive (i : Nat) : M CoreK.Pre := do
  copyPre {} { check := "", args := [.read "rt.object_alive" #[] [.arg i]], fault := "ObjectFreed" }

/-- That the number at the place `i` fits the type of the parameter. -/
def fits (i : Nat) (bounds : Int64 × Int64) : M CoreK.Pre := do
  discard <| raises "NarrowInt"
  let (least, most) := bounds
  return { check := "fitsInt", args := [.val (.arg i), .val (.lit (.int least)), .val (.lit (.int most))], fault := "NarrowInt" }

def fault : M CoreK.TyId := type (.named "Fault" #[])

/-- Materialize the checked preconditions in order and lend every held argument. -/
def callsMethod (c m : NameId) (ps : List Ty) (t : Ty) (tried : Bool := false) : M UInt32 := do
  let call ← match (← read).externals.methodCall c m ps t tried with
    | .ok call => pure call
    | .error reason => stop reason
  let params ← ps.mapM coreType
  let pres ← call.checks.mapM fun (i, check) => match check with
    | .alive => alive i
    | .fits r => fits i r
  let ok : CoreK.Reply := { tag := "ok", payload := (← coreResult t).toArray }
  let replies ← match call.failure with
    | none => pure #[ok]
    | some tag => pure #[ok, { tag, payload := #[← fault], kind := .fault }]
  addRequest {
    name := call.name, params := params.toArray, take := #[]
    borrows := ((← heldAmong params).map UInt32.ofNat).toArray, yields := true, pres, replies }

/-- A request that takes nothing and gives a `t` under `tag`, or the error under `failure`. -/
def gets (name tag failure : String) (yields : Bool) (t : Ty) : M UInt32 := do
  addRequest {
    name, params := #[], take := #[], borrows := #[], yields
    replies := #[{ tag, payload := #[← coreType t] }, { tag := failure, payload := #[← fault], kind := .fault }] }

/-- `C.new()` of a class of the engine. -/
def newEngine (c : NameId) : M UInt32 := do
  gets s!"engine.new.{(← read).externals.text c}" "made" "failed" true (.cls (.engine c) [])

/-- The object that the engine has by the name of its class, as `Input`. -/
def singleton (c : NameId) : M UInt32 := do
  gets s!"engine.singleton.{(← read).externals.text c}" "ok" "null" false (.cls (.engine c) [])

/-- The object that the autoload `x` is now, as a `t` (§6.6.2). -/
def autoload (x : NameId) (t : Ty) : M UInt32 := do gets s!"autoload.{(← read).externals.text x}" "ok" "failed" false t

def invoke (f : CoreK.TyId) (stops : Bool := false) : M Operation := do
  for (name, content) in [("rt.callable", "bool"), ("rt.call_depth", "int")] do
    discard <| claim name "library"
    discard <| addStorage (CoreK.Invoke.storage f name (← type (.named content #[])))
  discard <| raises "BindingTerminated"
  if stops then discard <| type (.named "Reason" #[])
  let .ok r := CoreK.Invoke.row (← get).sigma f stops | stop "the call needs a fixed-arity synchronous function"
  let operands := Operand.ctx :: (List.range (r.params.size - 1)).map Operand.arg
  return { op := .ask (← addRequest r), operands, takes := r.take.toList.map (·.toNat - 1) }

/-! ## Any operation -/

def needsWrapper (t : Ty) : Bool := t.peel.2 matches .func .. | .signal ..

/-- The operation `name` of a `Check.Row` on operands of the types `ps`, which gives a `t`. -/
def operation (name : Lean.Name) (ps : List Ty) (t : Ty) : M Operation := do
  if name == `value.deep_copy_resources then
    if let t :: _ := ps then
      unless isItem (← read).externals t do stop "duplicating resources in a non-native container is not supported yet"
  if name == `variant.as && needsWrapper t then
    stop "recovering a typed function or signal from a Variant is not supported yet"
  if let [.func _ args _ _ result] := ps then
    let crossing := if name == `func.to_callable then result :: args else if name == `func.to_delivery then args else []
    if crossing.any needsWrapper then
      stop "a Callable taking or returning a typed function or signal is not supported yet"
  let operands := (List.range ps.length).map Operand.arg
  match name with
  | .num (.num way c) m =>
    if way == `engine.call then return { op := .ask (← callsMethod (.ofNat c) (.ofNat m) ps t), operands }
    if way == `engine.try then return { op := .ask (← callsMethod (.ofNat c) (.ofNat m) ps t (tried := true)), operands }
    if way == `signal.engine then
      if let .signal _ (_ :: _ :: _) := t then stop "engine signals with several parameters are not supported yet"
  | .num `engine.new c => return { op := .ask (← newEngine (.ofNat c)), operands }
  | _ => pure ()
  let given ← ps.mapM coreType
  let result ← coreResult t
  match name, given, result with
  | .str `make tag, _, [to] => return { op := .make to tag, operands, takes := ← heldAmong given }
  | .str `field x, [from_], [_] => return { op := .field from_ x, operands, result := .lent }
  | _, _, _ => pure ()
  if name == `func.call then
    let f :: _ := given | stop "a call has no function"
    return ← invoke f ((← read).ctxs == [.run])
  let text := (← read).externals.text
  let (name, key) := match name with
    | .num (.num `signal.engine c) s =>
      ("signal.engine.Class.s", s!"signal.engine.{text (.ofNat c)}.{text (.ofNat s)}")
    | n => let key := n.toString (escape := false); (key, key)
  let toKeep ← heldAmong given
  match name, result with
  -- The holding goes over to the value as it is seen from here on.
  | "view", [to] => return { op := .view to, operands, takes := toKeep }
  | "make", [to] => return { op := .make to "", operands, takes := toKeep }
  | "Some", [to] | "None", [to] | "Ok", [to] | "Err", [to] => return { op := .make to name, operands, takes := toKeep }
  | _, _ => pure ()
  if let some q := CoreK.Prim.byName name then
    if let some p := q.pre then discard <| raises p.fault
    return { op := .prim q, operands }
  if let some o := (← ofLibrary name given result key) then return o
  if let some o := (← ofValue name given result) then return o
  stop s!"the operation {name} is not supported yet"

end Front.Build.Emit
