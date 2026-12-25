import Front.Build.Emit.Value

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
  /-- The receiver, whose type is `receiverOf cls`. -/
  self : Option EVar

def Scope.object (at_ : Scope) : M Val := do
  let some x := at_.self | stop "there is no \"self\" here"
  return .named (.var x)

/-- Enters `c` with `args` behind the context. -/
def enter (at_ : Scope) (c : Callee) (args : List CoreE.Expr) : M CoreE.Expr :=
  return .op (← called c) (.atom (.var at_.ctx) :: args) (← here)

/-- The very receiver of this code, which holds nothing. -/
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
  match ← holdOf at_.cls with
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
  native at_ p.owner on is fun on => form get [on]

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
  | .member owner d =>
    if (← fieldFor d).getter.isNone then return ← stored owner d
    let (on, steps) ← received at_ owner on
    return { steps, code := ← boundOn owner on (← enter at_ (.getter d) [on]) }
  | .backing owner d => stored owner d
  | .asked owner d =>
    let (on, steps) ← received at_ owner on
    return { steps, code := ← enter at_ (.slot d .get) [on] }
  | .prop p => propertyOf at_ on p is

/-- `x` of the object `on` gets the value `v`, a `t`. The old one goes then. `is` as for `fetch`. -/
def store (at_ : Scope) (on : Val) (x : Slot) (t : Ty) (v : Val) (is : Option Ty := none) : M CoreE.Expr := do
  let stored (owner d : DeclId) : M CoreE.Expr := do
    let (on, view) ← received at_ owner on
    return .scope "s" (view (.seq (.op (.swapIn (← storageOf d)) [on, ← owned t v] (← here)) (.values [])))
  match x with
  | .member owner d =>
    if (← fieldFor d).setter.isNone then return ← stored owner d
    let (on, view) ← received at_ owner on
    return .scope "s" (view (← boundOn owner on (← enter at_ (.setter d) [on, ← owned t v])))
  | .backing owner d => stored owner d
  | .asked owner d =>
    let (on, view) ← received at_ owner on
    return .scope "s" (view (← enter at_ (.slot d .set) [on, ← owned t v]))
  | .prop p =>
    let some put := p.setter (Γ := [.cls (.engine p.owner) [], t]) (.arg 0) (.arg 1) | noAccessor p
    let set ← native at_ p.owner on is fun on => form put [on, v]
    return .scope "s" (set.steps set.code)

/-- The values `xs` for the parameters of `d`, as its entry takes them. Those that a call can leave out go together, with how
many there are (§8.2.1 point 3). -/
def together (d : DeclId) (xs : List CoreE.Expr) : M (List CoreE.Expr) := do
  match ← argsOf d with
  | none => return xs
  | some all => return [.op (.make all s!"A{xs.length}") xs .none]

/-- The arguments `args` of a call that sees the signature of `d`, for its entry, and what comes before the call. The
parameters go as the call ends, and `args` with the statement (§4.3.1). -/
def given (d : DeclId) (args : List Val) : M (List CoreE.Expr × Steps) := do
  let { params, least, .. } ← signature d
  unless least ≤ args.length && args.length ≤ params.length do stop s!"{← nameOf d} is called with another number of arguments"
  let (args, steps) ← toldAll params args
  return (← together d (← (params.zip args).mapM fun (t, v) => owned t v), steps)

/-- Sets the class `c` up if nobody has done so yet (§5.2.1). -/
def ready (at_ : Scope) (c : DeclId) : M CoreE.Expr :=
  return .op (.ask (← ensureClass c)) [.atom (.var at_.ctx), ← describe (← referTo c)] (← here)

/-- `code`, if the binding of `self` still holds. -/
def bound (at_ : Scope) (code : CoreE.Expr) : M CoreE.Expr := do boundOn at_.cls (← at_.object).code code

/-- The value of the static variable `d` of the class `owner`, a `t`, or with `direct` what is in its storage. To read it uses the
class (§5.2.1 point 2). -/
def fetchStatic (at_ : Scope) (owner d : DeclId) (direct : Bool) (t : Ty) : M Val := do
  let value ← if direct || (← fieldFor d).getter.isNone then owned t { code := .op (.load (← storageOf d)) [] (← here), lent := true }
    else enter at_ (.getter d) []
  return { code := .seq (← ready at_ owner) value }

/-- The storage of the static variable `d` gets the value of `code`, which is its own. The old one goes then. -/
def fillStatic (d : DeclId) (code : CoreE.Expr) : M CoreE.Expr :=
  return .scope "s" (.seq (.op (.swapIn (← storageOf d)) [code] (← here)) (.values []))

/-- The static variable `d` gets the value `v`, a `t`, or with `direct` its storage does. -/
def storeStatic (at_ : Scope) (owner d : DeclId) (direct : Bool) (t : Ty) (v : Val) : M CoreE.Expr := do
  let write ← if direct || (← fieldFor d).setter.isNone then fillStatic d (← owned t v)
    else pure (.scope "s" (← enter at_ (.setter d) [← owned t v]))
  return .seq (← ready at_ owner) write

end Front.Build.Emit
