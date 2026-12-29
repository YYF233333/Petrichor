module

public import Front.Build.Emit.Value
public import Front.Build.Emit.Calls

public section

/-
Objects in the code of a body: what a step is about, and how a call gets into an entry.

A call names a contract (`called`). That of a slot, `C.self.m`, leaves it to the class of the object which entry
runs (§2.6.3). That of an entry, `C.func.m`, is the entry itself. The code is the same whatever stands beside it.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types
open CoreE (EVar)

/-- Whose code it is, and what it has of the run. -/
structure Scope where
  /-- The class that declares it. -/
  cls  : DeclId
  ctx  : EVar
  /-- A struct task keeps its own value. Other receivers use `receiverOf cls`. -/
  self : Option EVar

def Scope.object (at_ : Scope) : M Val := do
  let some x := at_.self | stop "there is no \"self\" here"
  return .named (.var x)

/-- Enters `c` with `args` behind the context. -/
def enter (at_ : Scope) (c : Callee) (args : List CoreE.Expr) : M CoreE.Expr :=
  return .op (← called c) (.atom (.var at_.ctx) :: args) (← here)

/-- The very receiver of this code. -/
def Scope.isSelf (at_ : Scope) : CoreK.Atom → Bool
  | .var x => at_.self == some x
  | _ => false

/-- The object `v` as what `owner` declares takes it, and what comes before the step with it. The object is only lent to
the step, and whoever has made it still holds it. -/
def received (at_ : Scope) (owner : DeclId) (v : Val) : M (CoreE.Expr × Steps) := do
  let to ← receiverOf owner
  let (x, steps) ← v.name
  if at_.isSelf x && owner == at_.cls then return (.atom x, steps)
  let y ← fresh "on"
  return (.atom (.var y), steps ++ { codes := [([y], .op (.view to) [.atom x] .none)] })

/-- `self` as a value like any other. Where the class counts references it is one more of them, which the object can
refuse (§4.2.2 point 2, §4.3.1 point 3). -/
def selfHeld (at_ : Scope) : M Val := do
  match ← holdOf (← referTo at_.cls) with
  | none => at_.object
  | some hold => return { code := .op (.ask hold) [(← at_.object).code] (← here) }

/-- The step `run` with the object `v`, an `is`, as one of the engine's class `c`, which is only lent to it. Without `is` it is
one of the class of this code. What the engine has of it does not ask for the binding (§4.2.2 point 2). -/
def native (at_ : Scope) (c : NameId) (v : Val) (is : Option Ty) (run : Val → M Val) : M Val := do
  let t : Ty := .cls (.engine c) []
  let (x, steps) ← v.name
  if is = some t then return (← run (.named x)).behind steps
  let is := is.getD (.cls (.script at_.cls) [])
  let counts ← owns is
  let to ← coreType t
  let to ← if !counts && (← owns t) then type (.borrow to) else pure to
  -- Where the class counts references, the engine is given one of its own, which goes with the step. The receiver can be
  -- nobody's, and is held no longer for it (§4.3.1 point 3).
  let on ← viewed to (← owned is (← if at_.isSelf x then selfHeld at_ else pure (.named x)))
  let y ← fresh "on"
  let v := (← run (.named (.var y))).behind { codes := [([y], on)] }
  if counts then return { steps, code := enclosed (v.steps v.code), lent := v.lent }
  return v.behind steps

def noAccessor {α : Type} (p : HostProp) : M α := do
  stop s!"the property {(← read).externals.text p.name}, whose accessor the engine does not offer, is not supported yet"

/-- The value of the property `p` of the object `on`, an `is` (`native`). -/
def propertyOf (at_ : Scope) (on : Val) (p : HostProp) (is : Option Ty := none) : M Val := do
  let some get := p.getter (Γ := [.cls (.engine p.owner) []]) (.arg 0) | noAccessor p
  native at_ p.owner on is fun on => form at_.ctx get #[on]

/-- `code`, if the binding of `on`, an object of `owner`, still holds (§4.2.2 point 2). -/
def boundOn (owner : DeclId) (on code : CoreE.Expr) : M CoreE.Expr :=
  return branch (.op (.load (← liveOf owner)) [on] (← here)) code (← failed "BindingTerminated")

/-- The value of `x` of the object `on`, a `t`. `is` is the type of the object, if it is not of the class of this code. -/
def fetch (at_ : Scope) (on : Val) (x : Slot) (t : Ty) (is : Option Ty := none) : M Val := do
  -- What a slot lends ends with the next step that lets others run.
  let stored (owner d : DeclId) : M Val := do
    let (on, steps) ← received at_ owner on
    return { steps, code := ← owned t { code := .op (.load (← storageOf d)) [on] (← here), lent := true } }
  match x with
  | .member f =>
    let (owner, d) := (f.owner, f.decl)
    if !f.callsGet then return ← stored owner d
    let (on, steps) ← received at_ owner on
    return { steps, code := ← boundOn owner on (← enter at_ (.getter d) [on]) }
  | .asked owner d =>
    let (on, steps) ← received at_ owner on
    return { steps, code := ← enter at_ (.slot (.get d)) [on] }
  | .prop p => propertyOf at_ on p is

/-- `x` of the object `on` gets the value `v`, a `t`. The old one goes then. `is` as for `fetch`. -/
def store (at_ : Scope) (on : Val) (x : Slot) (t : Ty) (v : Val) (is : Option Ty := none) : M CoreE.Expr := do
  let stored (owner d : DeclId) : M CoreE.Expr := do
    let (on, view) ← received at_ owner on
    return .scope "s" (view (.seq (.op (.swapIn (← storageOf d)) [on, ← owned t v] (← here)) (.values [])))
  match x with
  | .member f =>
    let (owner, d) := (f.owner, f.decl)
    if !f.callsSet then return ← stored owner d
    let (on, view) ← received at_ owner on
    return .scope "s" (view (← boundOn owner on (← enter at_ (.setter d) [on, ← owned t v])))
  | .asked owner d =>
    let (on, view) ← received at_ owner on
    return .scope "s" (view (← enter at_ (.slot (.set d)) [on, ← owned t v]))
  | .prop p =>
    let some put := p.setter (Γ := [.cls (.engine p.owner) [], t]) (.arg 0) (.arg 1) | noAccessor p
    let set ← native at_ p.owner on is fun on => form at_.ctx put #[on, v]
    return .scope "s" (set.steps set.code)

def given (fn : FuncUse) (args : List Val) : M (List CoreE.Expr × Steps) := do
  let params := fn.sig.params
  unless fn.sig.req.length ≤ args.length && (fn.sig.rest.isSome || args.length ≤ params.length) do
    stop s!"{← nameOf fn.decl} is called with another number of arguments"
  let argTys := (List.range args.length).filterMap fun i => params[i]? <|> fn.sig.rest
  let (args, steps) ← toldAll argTys args
  let xs ← (argTys.zip args).mapM fun (t, v) => owned t v
  match ← argsOf fn.sig with
  | none => return (xs, steps)
  | some all => match fn.sig.rest with
    | some w =>
      if xs.length < params.length then
        return ([.op (.make all s!"A{xs.length}") xs .none], steps)
      else
        let seg ← segType w
        let tail := CoreE.Expr.op (.make seg "") (xs.drop params.length) .none
        return ([.op (.make all s!"A{params.length}") (xs.take params.length ++ [tail]) .none], steps)
    | none => return ([.op (.make all s!"A{xs.length}") xs .none], steps)

/-- Sets the class `c` up if nobody has done so yet (§5.2.1). -/
def ready (at_ : Scope) (c : DeclId) : M CoreE.Expr :=
  return .op (.ask (← ensureClass c)) [.atom (.var at_.ctx), ← describe (← referTo c)] (← here)

/-- `code`, if the binding of `self` still holds. -/
def bound (at_ : Scope) (code : CoreE.Expr) : M CoreE.Expr := do boundOn at_.cls (← at_.object).code code

/-- Reading a static field uses the declaring class (§5.2.1 point 2). -/
def fetchStatic (at_ : Scope) (f : ScriptField) (t : Ty) : M Val := do
  let value ← if f.callsGet then enter at_ (.getter f.decl) []
    else owned t { code := .op (.load (← storageOf f.decl)) [] (← here), lent := true }
  return { code := .seq (← ready at_ f.owner) value }

/-- Reads a constant that its first reader makes. Another thread can publish it meanwhile, so all of them read the storage. -/
def fetchShared (at_ : Scope) (f : ScriptField) (t : Ty) (make : CoreE.Expr) : M Val := do
  let loc ← here
  let known := CoreE.Expr.op (.ask (← constantRequest "known" f.decl)) [] loc
  let publish := CoreE.Expr.op (.ask (← constantRequest "publish" f.decl)) [make] loc
  let value ← owned t { code := .op (.load (← storageOf f.decl)) [] loc, lent := true }
  return { code := .seq (← ready at_ f.owner) (.seq (branch known (.values []) publish) value) }

/-- The storage of the static variable `d` gets the value of `code`, which is its own. The old one goes then. -/
def fillStatic (d : DeclId) (code : CoreE.Expr) : M CoreE.Expr :=
  return .scope "s" (.seq (.op (.swapIn (← storageOf d)) [code] (← here)) (.values []))

/-- Write through the setter or to storage, as selected at the use. -/
def storeStatic (at_ : Scope) (f : ScriptField) (t : Ty) (v : Val) : M CoreE.Expr := do
  let write ← if f.callsSet then pure (.scope "s" (← enter at_ (.setter f.decl) [← owned t v]))
    else fillStatic f.decl (← owned t v)
  return .seq (← ready at_ f.owner) write

end Front.Build.Emit
