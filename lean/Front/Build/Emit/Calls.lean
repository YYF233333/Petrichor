module

public import Front.Build.Emit.Rows

public section

namespace Front.Build.Emit
open Front.Check.Program
open Types

inductive Via where
  | call (fn : FuncUse)
  | get (field : DeclId)
  | set (field : DeclId)

def Via.decl : Via → DeclId
  | .call f => f.decl
  | .get d | .set d => d

def Via.of (name : String) : Via → SlotName
  | .call _ => .call name
  | .get _ => .get name
  | .set _ => .set name

inductive Callee where
  | closure (head : ClosureHead)
  | closureTask (head : ClosureHead)
  | func (fn : FuncUse)
  | task (fn : FuncUse)
  | completion (cls : DeclId) (asked runs : FuncUse)
  | init (d : DeclId)
  | given (cls : DeclId) (name : String) (i : Nat) (type : Ty)
  | getter (d : DeclId)
  | setter (d : DeclId)
  | fields (c : DeclId)
  | readyFields (c : DeclId)
  | attach (c : DeclId)
  | ready (c : DeclId)
  | new (c : DeclId)
  | start (c : DeclId)
  | slot (via : Via)
  | impl (c : DeclId) (via : Via)
  | host (c : DeclId) (via : Via) (layer : Bool)

def Callee.home : Callee → DeclId
  | .closure h | .closureTask h => h.cls
  | .completion d .. | .given d .. => d
  | .func f | .task f => f.decl
  | .slot via => via.decl
  | .host d _ _ => d
  | .init d | .getter d | .setter d | .fields d | .readyFields d | .attach d | .ready d | .new d | .start d | .impl d _ => d

/-- It takes an object of the class behind the context. A slot does so for a static function too, which it chooses by it. -/
def Callee.onObject : Callee → M Bool
  | .func f | .task f => return !(← itemFor f.decl).static
  | .init d | .getter d | .setter d => return !(← itemFor d).static
  | .new _ | .start _ | .closure _ | .closureTask _ | .completion .. | .given .. => return false
  | _ => return true

def declared (d : DeclId) : M FuncUse := do
  let .func f ← itemFor d | stop "a call does not name a checked function"
  return f.declared

/-- What the names of `d` at type arguments of its own have behind those of the declaration (`Func.mark`). -/
def markAt (d : DeclId) (args : List Ty) : M String := do
  if args.isEmpty then return ""
  let there := (← read).checked.classes.instances.getD d []
  let some i := there.find? (·.args == args)
    | lacking d args s!"\"{← nameOf d}\" with these type arguments is not supported yet"
  return i.mark

def markOf (fn : FuncUse) : M String := markAt fn.decl fn.typeArgs

def Via.mark : Via → M String
  | .call f => markOf f
  | .get _ | .set _ => return ""

def passes : Via → M (List CoreK.TyId × List CoreK.TyId)
  | .call f => do return (← inputsOf f.sig, ← coreResult f.sig.gives)
  | .get d => do return ([], [← coreType (← fieldType d)])
  | .set d => do return ([← coreType (← fieldType d)], [])

inductive EntryRole where
  | call (layer : Bool)
  | host (layer : Bool)

def entryOf (c : DeclId) (what : Of) (self : Bool) (role : EntryRole) (params outputs : List CoreK.TyId) : M CoreK.Contract := do
  let delta := match role with
    | .call layer => some layer
    | .host true => some true
    | .host false => none
  declare "Task"
  let ctx ← CoreK.internContext type
  let self ← if self then pure [← receiverOf c] else pure []
  let host := role matches .host _
  let run := !host && (← read).tasks
  let exits : Array CoreK.ExitSpec := #[{ kind := .ok }, { kind := .fault }]
  return {
    name := ← symbolOf c what, typeParams := #[], outputs := outputs.toArray, ctxs := if run then [.sync, .run] else [.sync]
    inputs := (ctx :: self ++ params).toArray
    final := host, delta, version := none, exits := if run then exits.push { kind := .stop } else exits }

/-- Both ways of building an object pass the same arguments to its constructor. -/
private def constructorParams (c : DeclId) : M (List CoreK.TyId) := do
  let some d := (← classFor c).initializer | return []
  inputsOf (← declared d).sig

def Callee.contract : Callee → M CoreK.Contract
  | c@(.closure h) | c@(.closureTask h) => do
    let sig := h.sig
    let task := c matches .closureTask _
    let selfTy ← if h.self.isSome then do
      let t ← funcTypeOf sig
      let a ← if !task then type (.borrow t) else pure t
      pure [a]
    else pure []
    let kept ← h.captures.mapM fun cap => do
      let t ← coreType cap.type
      if h.identity matches some (.method ..) then unheld t
      else if !task && (← get).sigma.owns t then type (.borrow t) else pure t
    let layer := task || (!sig.async && h.name matches .lambda ..)
    let outputs ← coreResult (callResult (sig.async && !task) sig.ret)
    let k ← entryOf h.cls h.name false (.call layer) (selfTy ++ kept ++ (← inputsOf sig)) outputs
    let some (code, role) := h.name.nested? | stop "a closure has the name of something else"
    let k := { k with name := (← symbolOf h.cls (.code code)) ++ (← markAt h.decl h.typeArgs) ++ "." ++ ".".intercalate role }
    unless task do return k
    return { k with name := CoreK.taskBodyName k.name false, ctxs := [.run], final := true }
  | .completion cls asked runs => do
    let what := Of.impl (← typeName (← ownerOf asked.decl)) (.call (← nameOf asked.decl))
    let k ← entryOf cls what false (.call false) [← coreType runs.sig.ret] [← coreType asked.sig.ret]
    return { k with name := k.name ++ (← markOf asked) ++ ".complete" }
  | c@(.func f) | c@(.task f) => do
    let task := c matches .task _
    let (params, outputs) ← passes (.call f)
    let cls ← ownerOf f.decl f.typeArgs
    let self ← c.onObject
    let classes := (← read).checked.classes
    let value := if task && self then classes.values.get? cls else none
    let params ← match value with
      | some (_, v) => do pure ((← coreType v.type) :: params)
      | none => pure params
    let receiver := self && value.isNone
    let k ← entryOf cls (.code (.func (← nameOf f.decl))) receiver (.call (!f.sig.async || task)) params outputs
    let k := { k with name := k.name ++ (← markOf f) }
    unless task do return k
    return { k with name := CoreK.taskBodyName k.name receiver, ctxs := [.run], final := true
                    outputs := (← coreResult f.sig.ret).toArray }
  | .init d => do
    let params ← if (← itemFor d) matches .part _ then do pure [← coreType (.builtin .bool)] else pure []
    entryOf (← ownerOf d) (.code (.init (← nameOf d))) (← (Callee.init d).onObject) (.call true) params [← coreType (← fieldType d)]
  | .given cls name i t => do
    entryOf cls (.code (.given name i)) false (.call false) [] [← coreType t]
  | c@(.getter d) => do
    let (params, outputs) ← passes (.get d)
    entryOf (← ownerOf d) (.code (.get (← nameOf d))) (← c.onObject) (.call ((← fieldFor d).getter == some .code)) params outputs
  | c@(.setter d) => do
    let (params, outputs) ← passes (.set d)
    entryOf (← ownerOf d) (.code (.set (← nameOf d))) (← c.onObject) (.call ((← fieldFor d).setter == some .code)) params outputs
  | .fields c => entryOf c .fields true (.call false) [] []
  | .readyFields c => entryOf c .readyFields true (.call false) [] []
  | .attach c => do entryOf c .attach true (.host false) (← constructorParams c) []
  | .ready c => entryOf c .ready true (.host false) [] []
  | .new c => do entryOf c .new false (.call false) (← constructorParams c) [← referTo c]
  | .start c => entryOf c .start false (.host false) [] []
  | .slot via => slotContract via
  | .impl c via => do
    let d := via.decl
    let g ← slotContract via
    let what := Of.impl (← typeName (← ownerOf d)) (via.of (← nameOf d))
    return { g with name := (← symbolOf c what) ++ (← via.mark), inputs := g.inputs.setIfInBounds 1 (← receiverOf c), slot := false, pres := [], delta := some false }
  | .host c via layer => do
    let d := via.decl
    let (params, outputs) ← passes via
    let outputs ← match ← itemFor d with
      | .func f => f.hostResult.elim (pure outputs) (coreResult ·.gives)
      | _ => pure outputs
    entryOf c (.host (via.of (← nameOf d))) true (.host layer) params outputs
where
  /-- The binding of the receiver has to hold (§8.2.2). A static function is chosen by an object as a method is, and then has
  nothing to do with it (§2.6.3): the entry in the slot sets its class up and calls it. That call counts the layer, as it
  comes behind the class. To read or write a property is no call by itself (§4.1.3 point 2). -/
  slotContract (via : Via) : M CoreK.Contract := do
    let d := via.decl
    let layer := (via matches .call { sig := { async := false, .. }, .. }) && !(← itemFor d).static
    let some line := (← read).library.contracts.find? (·.name == "script.C.self.m") | stop "the library has no slot"
    let c ← ownerOf d
    let (params, outputs) ← passes via
    let pres ← line.pres.mapM (copyPre (← namesOf c))
    let k ← entryOf c (.slot (via.of (← nameOf d))) true (.call layer) params outputs
    return { k with name := k.name ++ (← via.mark), slot := true, pres }

/-- The contract of `c`, and its number. -/
def contractOf (c : Callee) : M (UInt32 × CoreK.Contract) := do
  let k ← c.contract
  discard <| claim k.name (← unitOf c.home)
  return (← addContract k, k)

def makeFunctionWith (kind : String) (entry : CoreK.Contract) (f : CoreK.TyId) : M UInt32 := do
  let some r := (← get).sigma.functionRequest s!"func.{kind}.{entry.name}" entry f
    | stop s!"the function type does not match {entry.name}"
  addRequest r

def makeFunction (kind : String) (entry : CoreK.Contract) (t : Ty) : M UInt32 := do
  makeFunctionWith kind entry (← coreType t)

/-- The call of `c`. Where that is no slot, the entry takes the place of its contract once all entries stand together
(`CoreE.linkDirect`). -/
def called (c : Callee) : M CoreE.Op := return .via (← contractOf c).1

end Front.Build.Emit
