module

public import Front.Build.Emit.Property
public import Front.Build.Emit.Closure
public import Front.Build.Generic.Subst

public section

/-
The entries of the classes of a file.

A class has its functions, the initial values of its variables, `C.class.var`, which gives these to an object, and one
entry for each thing that the host may enter: `C.extends.m` for a function, `C.extends.x.get` and `C.extends.x.set` for
a variable. What the source keeps from the host has none. One that has objects has two more: `C.class.attach` makes an
object of the host one of the class, and `C.class.new` makes a new one. Rows of the class (`CoreK.Impl`) say which entry
is in each slot of its objects, and which ones the host enters.

The code of a class above stands in the file of that class alone. Here it is only entered.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types

/-- `σ` is what an instance has for the type parameters (`Func.given`). -/
def bodyAt (σ : Subst Unit) (b : Body) : M Body := do
  if σ.isEmpty then return b
  return Generic.body (← read).checked.classes σ b

def bodyOf (d : DeclId) (role : CoreK.Role) (σ : Subst Unit := []) : M (Option Body) := do
  let some b := (← read).checked.bodies.find? fun b => b.id.owner == d && b.id.role == role | return none
  return some (← bodyAt σ b)

/-- The closures in `b`, for each instance of a function with type parameters. -/
def closuresOf (b : Body) : M (List Closure) := do
  let cs := (← read).checked.classes
  let some (_, .func f) := cs.items.get? b.id.owner | return b.closures
  if b.closures.isEmpty then return []
  return (← (cs.forms f).mapM fun g => bodyAt g.given b).flatMap (·.closures)

/-! ## Functions -/

/-- Binds the parameters of `f` for the code `rest` of its body. Where a call can leave some out, they come together, and
the function works out what is missing: in the order of the parameters, each in the sight of those before it, in the very
layer of calls that the body has (§4.1.1 point 1, §4.1.3 point 2). -/
def parameters (f : Func) (vars : List Var) (env : Locals) (rest : Locals → M CoreE.Expr) : M CoreE.Expr := do
  if f.opt.isEmpty && f.rest.isNone then return ← rest env
  let types := f.params
  let least := f.req.length
  let allCount := types.length + (if f.rest.isSome then 1 else 0)
  let all ← env.atom 0
  let names := (vars.take allCount).map (·.name)
  let restTy := (vars[types.length]?.map (·.type)).getD (f.rest.elim .void TyN.array)
  let arms ← ((List.range (types.length + 1)).drop least).mapM fun j => do
    let there ← (names.take j).mapM fresh
    let start := there.zipIdx.foldl (fun (env : Locals) (x, i) => env.set i (.var x)) { env with vars := [] }
    if j < types.length then
      let (env, k) ← (List.range' j (types.length - j)).foldlM (init := (start, id)) fun (env, k) i => do
        let some { code := .value e, .. } ← bodyOf f.decl (.default i) f.given | stop "a parameter that a call leaves out has no default"
        let x ← fresh (names.getD i "")
        let code ← kept env e
        return (env.set i (.var x), fun rest => k (.let_ [x] (looked code) rest))
      match f.rest with
      | some w =>
        let rx ← fresh (names.getD types.length "rest")
        let segTy ← segType w
        let makeArr ← arrayOfSeg w restTy (.op (.make segTy "") [] .none)
        let env := env.set types.length (.var rx)
        return (s!"A{j}", there, k (.let_ [rx] makeArr (.values (← env.exprs (List.range allCount)))))
      | none =>
        return (s!"A{j}", there, k (.values (← env.exprs (List.range allCount))))
    else
      match f.rest with
      | some w =>
        let seg ← fresh "rest"
        let rx ← fresh (names.getD types.length "rest")
        let makeArr ← arrayOfSeg w restTy (.atom (.var seg))
        let env := start.set types.length (.var rx)
        return (s!"A{j}", there ++ [seg], .let_ [rx] makeArr (.values (← env.exprs (List.range allCount))))
      | none =>
        return (s!"A{j}", there, .values (← start.exprs (List.range allCount)))
  let xs ← names.mapM fresh
  let env := xs.zipIdx.foldl (fun (env : Locals) (x, i) => env.set i (.var x)) { env with vars := [] }
  return .let_ xs (.case (.atom all) arms) (← rest env)

def functionBody (f : Func) : M (List Var × (Locals → M CoreE.Expr)) := do
  let some { vars, code := .block result body, .. } ← bodyOf f.decl .func f.given | stop s!"{f.name} has no body"
  let allCount := f.params.length + (if f.rest.isSome then 1 else 0)
  unless result == f.ret && allCount ≤ vars.length do stop s!"the body of {f.name} is for another function"
  return (vars, fun env => parameters f vars env fun env => do
    (← stms vars body env).ending fun _ => return .values [])

def function (cls : DeclId) (f : Func) : M (List CoreE.EEntry) := standing ⟨.decl f.decl, .name 0⟩ do
  let (vars, run) ← functionBody f
  let names := if !f.opt.isEmpty || f.rest.isSome then ["args"] else (vars.take f.params.length).map (·.name)
  let caller := Callee.func f.declared
  unless f.async do
    let e ← entry cls caller names run
    -- The host checks the arguments before entering any code. Keep the declaration with the
    -- entry it calls, even for an empty body or an attachment from another file.
    if f.kind == .init then
      if let some line := (← read).checked.line ⟨.decl f.decl, .name 0⟩ then
        modify fun s => { s with lines := (.code e.name none (.name 0), line) :: s.lines }
    return [e]
  let task ← entry cls (.task f.declared) names run
  let start ← entry cls caller names fun env => do
    let on ← env.self.toList.mapM fun x => do
      let some (_, v) := (← read).checked.classes.values.get? cls | return CoreE.Expr.atom (.var x)
      owned v.type (.named (.var x))
    launch (.task f.declared) f.gives env.ctx (on ++ (← env.exprs (List.range names.length)))
  return [task, start]

/-- The accessors of the variable `m` (§2.2 point 4). One that is written out with it has its own code. That of `get = g` or
`set = s` only calls the function, and no source has that step. So it has no place, and an error of it is at the read or write
that came here. -/
def accessors (cls : DeclId) (m : Check.Program.Member) : M (List CoreE.EEntry) := do
  let one (a : Option Through) (role : CoreK.Role) (c : Callee) (params : Nat) : M (List CoreE.EEntry) := do
    let some a := a | return []
    let make : M CoreE.EEntry := standing ⟨.decl m.decl, .name 0⟩ do
      let some { vars, code := .block _ body, .. } ← bodyOf m.decl role | stop s!"an accessor of {m.name} has no code"
      entry cls c ((vars.take params).map (·.name)) fun env => do (← stms vars body env).ending fun _ => return .values []
    if a matches .code then return [← make]
    try return [← withReader placeless make]
    catch why => throw { why with at_ := some ⟨.decl m.decl, .name 0⟩ }
  return (← one m.getter .getter (.getter m.decl) 0) ++ (← one m.setter .setter (.setter m.decl) 1)

/-! ## Functions with another signature than their slot -/

/-- Converts arguments from `asked`'s signature to `runs`'s, packing and regrouping `Args` / `Seg` directly without bouncing through a shared array. -/
def passed (env : Locals) (asked runs : FuncSig) (adapt : Option Adapt) : M (List CoreE.Expr) := do
  let types := asked.params
  let least := asked.req.length
  let params := (adapt.map (·.params)).getD []
  let restConv := adapt.bind (·.rest)
  let wants := runs.params
  let more ← argsOf runs
  let together ← argsOf asked
  let count := if together.isSome then 1 else types.length
  let to (j : Nat) (xs : List CoreE.EVar) : M (List CoreE.Expr) :=
    ((params.take j).zip xs).mapM fun (o, x) => adapted env.ctx o { code := .atom (.var x) }
  let varsOf (es : List CoreE.Expr) : List CoreE.EVar := es.filterMap fun | .atom (.var x) => some x | _ => none
  unless runs.rest.isSome || wants.length ≥ types.length do stop "a function takes less than its slot"
  let packFixed (all : CoreK.TyId) (j : Nat) (xs : List CoreE.EVar) : M CoreE.Expr := do
    let es ← to j xs
    match runs.rest with
    | some wF =>
      if j < wants.length then pure (.op (.make all s!"A{j}") es .none)
      else do
        let seg ← segType wF
        let tail := CoreE.Expr.op (.make seg "") (es.drop wants.length) .none
        pure (.op (.make all s!"A{wants.length}") (es.take wants.length ++ [tail]) .none)
    | none => pure (.op (.make all s!"A{j}") es .none)
  let mapSeg (wG wF : Ty) (conv : Op) (cur : CoreE.EVar) : M CoreE.Expr := do
    let segG ← segType wG
    let segF ← segType wF
    let inSeg ← fresh "in"
    let acc ← fresh "acc"
    let pair ← fresh "pair"
    let item ← fresh "item"
    let more ← fresh "more"
    let loop ← label "map"
    let popped ← segPopExpr wG (.atom (.var inSeg))
    let converted ← adapted env.ctx (some conv) { code := .atom (.var item) }
    let mapped ← fresh "mapped"
    let one := CoreE.Expr.op (.make segF "") [.atom (.var mapped)] .none
    let joined ← segJoinExpr wF (.atom (.var acc)) one
    let next ← fresh "next"
    let step := CoreE.Expr.let_ [mapped] converted
      (.let_ [next] joined (.jump loop [.atom (.var more), .atom (.var next)]))
    let body := CoreE.Expr.case popped [
      ("None", [], .op (.view segF) [.atom (.var acc)] .none),
      ("Some", [pair], .case (.atom (.var pair)) [("fields", [item, more], step)])]
    let cur' ← fresh "cur"
    let tail0 ← segJoinExpr wG (.atom (.var cur)) (.op (.make segG "") [] .none)
    return .let_ [cur'] tail0
      (.join [(loop, [(inSeg, segG, .at cur'), (acc, segF, .append)], body)]
        (.jump loop [.atom (.var cur'), .op (.make segF "") [] .none]))
  match adapt, together, more with
  | none, _, _ => env.exprs (List.range count)
  | _, none, none => to types.length (varsOf (← env.exprs (List.range types.length)))
  | _, none, some all => do
    pure [← packFixed all types.length (varsOf (← env.exprs (List.range types.length)))]
  | _, some _, some all => do
    let mG := types.length
    let mF := wants.length
    let arms ← ((List.range (mG + 1)).drop least).mapM fun j => do
      let xs ← (List.range j).mapM fun i => fresh s!"a{i}"
      if j < mG || asked.rest.isNone then
        return (s!"A{j}", xs, ← packFixed all j xs)
      else
        let some wG := asked.rest | stop "asked signature has no rest"
        let some wF := runs.rest | stop "a function takes less than its slot"
        let seg ← fresh "rest"
        if mG == mF && restConv.isNone then
          let es ← to mG xs
          return (s!"A{mG}", xs ++ [seg], CoreE.Expr.op (.make all s!"A{mF}") (es ++ [.atom (.var seg)]) .none)
        else if mF < mG then
          let es ← to mG xs
          let (fixedAtoms, fixedSteps) ← named (es.map ({ code := · }))
          let segF ← segType wF
          let pre ← fresh "pre"
          let preSeg := CoreE.Expr.op (.make segF "") ((fixedAtoms.drop mF).map CoreE.Expr.atom) .none
          let tail ← fresh "tail"
          let tailSeg ← match restConv with
            | none => pure (.atom (.var seg))
            | some conv => mapSeg wG wF conv seg
          let outSeg ← segJoinExpr wF (.atom (.var pre)) (.atom (.var tail))
          let makeArgs := CoreE.Expr.op (.make all s!"A{mF}") ((fixedAtoms.take mF).map CoreE.Expr.atom ++ [outSeg]) .none
          return (s!"A{mG}", xs ++ [seg], fixedSteps (.let_ [pre] preSeg (.let_ [tail] tailSeg makeArgs)))
        else
          let d := mF - mG
          let es ← to mG xs
          let (fixedAtoms, fixedSteps) ← named (es.map ({ code := · }))
          let fixedExprs := fixedAtoms.map CoreE.Expr.atom
          let rec peel (left : Nat) (k : Nat) (got : List CoreE.Expr) (cur : CoreE.EVar) : M CoreE.Expr := do
            match left with
            | 0 =>
              match restConv with
              | none => return .op (.make all s!"A{mF}") (fixedExprs ++ got ++ [.atom (.var cur)]) .none
              | some conv => do
                let tail ← fresh "tail"
                let tailSeg ← mapSeg wG wF conv cur
                return .let_ [tail] tailSeg (.op (.make all s!"A{mF}") (fixedExprs ++ got ++ [.atom (.var tail)]) .none)
            | left + 1 =>
              let popped ← segPopExpr wG (.atom (.var cur))
              let pair ← fresh "pair"
              let head ← fresh s!"p{mG + k}"
              let next ← fresh "rest"
              let headExpr ← adapted env.ctx (params.getD (mG + k) none) { code := .atom (.var head) }
              let (headAtom, headSteps) ← Val.name { code := headExpr }
              let deeper ← peel left (k + 1) (got ++ [.atom headAtom]) next
              let onNone := CoreE.Expr.op (.make all s!"A{mG + k}") (fixedExprs ++ got) .none
              return .case popped [
                ("None", [], onNone),
                ("Some", [pair], .case (.atom (.var pair)) [("fields", [head, next], headSteps deeper)])]
          return (s!"A{mG}", xs ++ [seg], fixedSteps (← peel d 0 [] seg))
    pure [.case (.atom (← env.atom 0)) arms]
  | _, some _, none => stop "a function has to be given what its slot lets a call leave out"

/-- What the class `cls` puts into the slot of `asked`, for which `runs` has another signature (§2.6.3 point 2). It takes
the arguments as `runs` wants them, calls that once and gives its result as the slot does. It has no code of the source, so
its steps have no place, and it counts no layer. The arguments that a call leaves out stay left out: `runs` has the
defaults.

A static function always has such an entry, as it takes no object: that has done its part once the function is chosen. The
class that declares the function is set up before (§5.2.1). Where the signatures are the same, one entry of that class is in
all these slots, so that it says which function it is. -/
def adapter (cls : DeclId) (asked runs : FuncUse) (adapt : Option Adapt) : M (List CoreE.EEntry) := do
  let result := adapt.bind (·.result)
  let (extra, convert) ← match runs.sig.async, result with
    | true, some o => do
      let callee := Callee.completion cls asked runs
      let body ← entry cls callee ["result"] fun env => do
        adapted env.ctx (some o) { code := .atom (← env.atom 0) }
      let t := Ty.mkFunc false [runs.sig.ret] [] none asked.sig.ret
      let make ← makeFunction "static" (← contractOf callee).2 t
      pure ([body], some (← coreType t, make))
    | _, _ => pure ([], none)
  let together ← argsOf asked.sig
  let names := if together.isSome then ["args"] else (List.range asked.sig.params.length).map fun i => s!"a{i}"
  let wrapper ← entry cls (.impl cls (.call asked)) names fun env => do
    let (args, k) ← named ((← passed env asked.sig runs.sig adapt).map ({ code := · }))
    let owner ← ownerOf runs.decl
    let args := args.map CoreE.Expr.atom
    let call (args : List CoreE.Expr) := if convert.isSome then launch (.task runs) asked.sig.gives env.ctx args convert
      else enter env.toScope (.func runs) args
    let run ← if (← itemFor runs.decl).static then
        pure (CoreE.Expr.seq (← ready env.toScope owner) (← call args))
      else do
        let (on, view) ← received env.toScope owner (← env.toScope.object)
        pure (view (← call (on :: args)))
    if runs.sig.async then return k run
    match result with
    | none => return k run
    | some o => do
      let r ← fresh "r"
      return k (.let_ [r] run (← adapted env.ctx (some o) { code := .atom (.var r) }))
  return wrapper :: extra

/-! ## Objects -/

def initialValue (d : DeclId) : M Exp := do
  let some { code := .value e, .. } ← bodyOf d .init | stop s!"{← nameOf d} has no initial value"
  unless e.type == (← fieldType d) do stop s!"the initial value of {← nameOf d} has another type"
  return e

/-- An explicit initializer counts as a layer of calls (§4.1.3 point 2). -/
def initial (cls d : DeclId) : M CoreE.EEntry := standing ⟨.decl d, .name 0⟩ do
  let e ← initialValue d
  if (← itemFor d) matches .part _ then
    entry cls (.init d) ["inConst"] fun env => do
      let flag ← env.atom 0
      withReader ({ · with inConst := some flag }) (kept env e)
  else entry cls (.init d) [] fun env => kept env e

/-- Gives variables that the class itself declares their first values, in the order of the source: those that get one as an
object is made, or with `atReady` the `@onready` ones. The slot of any other keeps what is in it (§5.1.1). No expression of
the source stands for these steps, so they are at the declaration of the variable (§4.1.3 point 1). An error there is at the
`C.new(...)` that led to it, if one did (`Place.declares`, src/exec/exec.h). -/
def fields (c : Class) (atReady : Bool) : M CoreE.EEntry := do
  entry c.decl (if atReady then .readyFields c.decl else .fields c.decl) [] fun env => do
    let self ← env.toScope.object
    let codes ← c.members.mapM fun m => let at_ : Out.Place := ⟨.decl m.decl, .name 0⟩; standing at_ do
      let first (code : CoreE.Expr) : M CoreE.Expr := store env.toScope self (.member { owner := c.decl, decl := m.decl }) m.type { code }
      match m.first, atReady with
      | .written, false | .ready, true => first (← enter env.toScope (.init m.decl) [self.code])
      | .default, false => first (← valued env (← initialValue m.decl))
      | .empty, false =>
        unless m.assemble do return .values []
        let ν : Names := { types := [("script.C", ← receiverOf c.decl), ("T", ← coreType m.type)] }
        discard <| coreType (.option m.type)
        let key := s!"export.begin.{← symbolOf c.decl (.member m.name)}"
        let (row, _) ← request ν "export.begin.member.script.C.s" key
        let start := CoreE.Expr.op (.ask row) [self.code] (← here)
        let x ← fresh "whole"
        let write ← store env.toScope self (m.slot c.decl) m.type { code := .atom (.var x) }
        return .case start [("None", [], .values []), ("Some", [x], write)]
      | _, _ => return .values []
    return codes.foldr .seq (.values [])

def hasReady (c : Class) : Bool := c.members.any (·.first matches .ready)

/-- Enters `part` of the class `c` and of those above it on the object `on`, which is one of `c`. The class that stands
highest comes first (§5.1.1). A class for which there is none has nothing to do. -/
def layers (at_ : Scope) (c : Class) (on : Val) (part : Class → Option Callee) : M CoreE.Expr := do
  let steps ← ((← read).checked.classes.line c).reverse.filterMapM fun k => do
    let some callee := part k | return none
    let (on, view) ← received at_ k.decl on
    return some (view (← enter at_ callee [on]))
  return steps.foldr .seq (.values [])

/-- The object `on`, a new one of the class `c`, gets its first values. -/
def filled (at_ : Scope) (c : Class) (on : Val) : M CoreE.Expr := layers at_ c on fun k => some (.fields k.decl)

/-- Gives the `@onready` variables of the object their first values, as the node is ready. The host enters it at most once
for a binding, before any code of `_ready` (§5.1.1 point 2). A class without such variables of its own has none, and that of
the nearest class above it does. -/
def readied (c : Class) : M CoreE.EEntry := standing ⟨.decl c.decl, .name 0⟩ do
  implement c.decl CoreK.readyKey (.ready c.decl)
  entry c.decl (.ready c.decl) [] fun env => do
    layers env.toScope c (← env.toScope.object) fun k => if hasReady k then some (.readyFields k.decl) else none

/-- Runs the nearest `_init` on the object `on`, a new one of the class `c`, if there is one. `args` are the values that its
entry takes. -/
def initialized (at_ : Scope) (c : Class) (on : Val) (args : List CoreE.Expr) : M CoreE.Expr := do
  let some d := c.initializer | return .values []
  let (on, view) ← received at_ (← ownerOf d) on
  return view (← enter at_ (.func (← declared d)) (on :: args))

/-- The host gives the object a binding and empty slots. The nearest `_init` gets just the arguments the host supplied,
so the method evaluates its own defaults. -/
def attach (c : Class) : M CoreE.EEntry := standing ⟨.decl c.decl, .name 0⟩ do
  implement c.decl CoreK.attachKey (.attach c.decl)
  let (_, k) ← contractOf (.attach c.decl)
  let names := (List.range (k.inputs.size - 2)).map fun i => s!"a{i}"
  entry c.decl (.attach c.decl) names fun env => do
    let on ← env.toScope.object
    let args ← env.exprs (List.range names.length)
    let values ← filled env.toScope c on
    return .seq (← ready env.toScope c.decl) (.seq values (← initialized env.toScope c on args))

/-- Makes a new object of the class, with the arguments for the nearest `_init`. Whoever calls it gives the object the
other values that stand there, and then hands it over (§5.1.2 point 2). -/
def new (c : Class) : M CoreE.EEntry := standing ⟨.decl c.decl, .name 0⟩ do
  let (_, k) ← contractOf (.new c.decl)
  let names := (List.range (k.inputs.size - 1)).map fun i => s!"a{i}"
  entry c.decl (.new c.decl) names fun env => do
    let made ← fresh "made"
    let on : Val := .named (.var made)
    let values ← filled env.toScope c on
    let init ← initialized env.toScope c on (← env.exprs (List.range names.length))
    let object := CoreE.Expr.op (.ask (← newObject c.decl)) [← describe (← referTo c.decl)] (← here)
    return .seq (← ready env.toScope c.decl) (.let_ [made] object (.seq values (.seq init (.atom (.var made)))))

/-! ## The class by itself -/

/-- Raises an error if the static variable `m` of the class `c` has no value. To look, it takes the value out for a moment. Nobody
can see that: nothing else runs in between, and other threads wait until the class is set up. The error says which variable it is,
as it stands at the use of the class. -/
def filledStatic (c : Class) (m : Check.Program.Member) : M CoreE.Expr := do
  let v ← fresh "v"
  let loc ← here
  let old := CoreE.Expr.op (.swapOut (← storageOf m.decl)) [] loc
  let text := s!"{c.display} has no value for {m.name}"
  let lacks ← failed "RequiredMissing" (some (.atom (.lit (.str text))))
  return .scope "s" (.case old [("Empty", [], lacks), ("Full", [v], ← fillStatic m.decl (.atom (.var v)))])

/-- Gives the static variables that the class itself declares their first values, in the order of the source, and then runs its
own `_static_init`. The run time enters it once, when the class above is set up (§5.2.2 point 1). A variable without a first
value keeps what code that ran meanwhile has given it, and has to have one in the end.

These steps are part of the use that sets the class up, and an error of theirs is there. So they have no place of their own.
None for a class with nothing to do. -/
def started (c : Class) : M (Option CoreE.EEntry) := do
  let own := c.startup
  if c.statics.isEmpty && own.isNone then return none
  some <$> entry c.decl (.start c.decl) [] fun env => do
    let firsts ← c.statics.mapM fun m => do
      match m.first with
      | .written => standing ⟨.decl m.decl, .name 0⟩ do fillStatic m.decl (← enter env.toScope (.init m.decl) [])
      | .constant e => standing ⟨.decl m.decl, .name 0⟩ do fillStatic m.decl (← valued env e)
      | .default => standing ⟨.decl m.decl, .name 0⟩ do fillStatic m.decl (← valued env (← initialValue m.decl))
      | .empty | .ready | .loaded => return .values []
    let run ← match own with
      | some d => enter env.toScope (.func (← declared d)) []
      | none => pure (.values [])
    let checks ← (c.statics.filter (·.required)).mapM (filledStatic c)
    return (firsts ++ run :: checks).foldr .seq (.values [])

/-! ## The host -/

/-- What the host enters for `d`, by its name. -/
def hosted (cls : DeclId) (via : Via) (params : List String) (layer : Bool) (code : Locals → M CoreE.Expr) : M CoreE.EEntry := do
  let s := via.of (← nameOf via.decl)
  let segs ← match via with
    | .get d => do
      let m ← fieldFor d
      pure (if m.computed && (← ownerOf d) == cls then [m.name, "computed"] else s.segs)
    | _ => pure s.segs
  implement cls (".".intercalate ("extends" :: segs)) (.host cls via layer)
  entry cls (.host cls via layer) params code

/-- Fails with `CallDepth` if entering this `delta 1` host entry exceeded the 1024-layer limit (§4.1.3). -/
def checkDepth : M CoreE.Expr := do
  let depth ← storage {} "rt.depth"
  let ok := CoreE.Expr.op (.prim .depthOk)
    [.op (.prim .subInt) [.op (.load depth) [] .none, .atom (.lit (.int 1))] .none] .none
  return branch ok (.values []) (← failed "CallDepth")

/-- The host entry for `runs` under `asked`'s published signature and result conversion. Concrete synchronous methods
run in the final entry directly so top-frame holdings stay until `Runtime::finish`; abstract ones forward to the slot. -/
def hostedFunction (cls : DeclId) (asked runs : Func) (adapt : Option Adapt) : M CoreE.EEntry :=
  standing ⟨.decl runs.decl, .name 0⟩ do
    let result := asked.hostResult.elim asked.gives (·.gives)
    unless allCross (← read).externals (asked.params ++ asked.rest.toList ++ if result = .void then [] else [result]) do
      stop "a function that takes a value of this type from the host or gives it one is not supported yet"
    let params := List.range (← inputsOf asked.declared.sig).length
    if !runs.body || runs.async then
      return ← hosted cls (.call asked.declared) (params.map fun i => s!"a{i}") false fun env => do
        let to : Callee := if asked.layered then .func asked.declared else .slot (.call asked.declared)
        let run ← enter env.toScope to ((← env.toScope.object).code :: (← env.exprs params))
        adapted env.ctx asked.hostResult { code := run }
    let (vars, run) ← functionBody runs
    let names := if !asked.opt.isEmpty || asked.rest.isSome then ["args"]
      else if adapt.isNone then (vars.take asked.params.length).map (·.name)
      else params.map fun i => s!"a{i}"
    let returns := (adapt.bind (·.result)).toList ++ asked.hostResult.toList
    hosted cls (.call asked.declared) names true fun env => do
      let env := { env with returns }
      let (as, k) ← named ((← passed env asked.toFuncSig runs.toFuncSig adapt).map ({ code := · }))
      let body ←
        if runs.opt.isEmpty && runs.rest.isNone && as.length ≥ 2 && (adapt.any fun a => a.params.any (·.isSome)) then do
          -- Re-establish holdings in parameter order after request-based conversions; Core-K text has no 1-tuple.
          let tup ← coreType (.record [] runs.params)
          let pack ← fresh "args"
          let ys ← ((vars.take runs.params.length).map (·.name)).mapM fresh
          let env := ys.zipIdx.foldl (fun (env : Locals) (y, i) => env.set i (.var y)) { env with vars := [] }
          pure (k (.let_ [pack] (.op (.make tup "") (as.map CoreE.Expr.atom) .none)
            (.case (.atom (.var pack)) [("fields", ys, ← run env)])))
        else do
          let env := as.zipIdx.foldl (fun (env : Locals) (a, i) => env.set i a) { env with vars := [] }
          pure (k (← run env))
      let pre ← if asked.layered then checkDepth else do
        pure (.seq (← bound env.toScope (.values [])) (← checkDepth))
      return .seq pre body

/-- Only the optional positions of the published signature get rows. The expression and its type
belong to the implementation (§6.3.2 point 2). -/
def methodDefaults (cls : DeclId) (asked runs : Func) : M (List CoreE.EEntry) := do
  unless runs.body do return []
  let mut entries := []
  for i in List.range' asked.req.length asked.opt.length do
    let some { code := .value e, constantDefault := true, .. } ← bodyOf runs.decl (.default i) runs.given | continue
    let callee := Callee.given cls runs.name i e.type
    implement cls s!"default.{runs.name}.{index i}" callee
    let made ← entry cls callee [] fun env => kept env e
    entries := made :: entries
  return entries.reverse

/-- The host reads and writes the variable, by its accessors where it has them. -/
def hostedMember (cls : DeclId) (m : Check.Program.Member) : M (List CoreE.EEntry) := standing ⟨.decl m.decl, .name 0⟩ do
  unless (m.type matches .struct_ ..) || crosses (← read).externals .value m.type do stop "a reflected property of this type is not supported yet"
  let slot := m.slot (← ownerOf m.decl)
  let get ← hosted cls (.get m.decl) [] false fun env => do
    return enclosed (← owned m.type (← fetch env.toScope (← env.toScope.object) slot m.type))
  let set ← hosted cls (.set m.decl) ["to"] false fun env => do
    let [to] ← env.exprs [0] | stop "a value to write is missing"
    store env.toScope (← env.toScope.object) slot m.type { code := to }
  return [get, set]

/-! ## A file -/

/-- What the class or interface says of itself, whether anything here uses it or not: others rest on it. -/
def described (c : Class) : M Unit := do
  discard <| referTo c.decl
  discard <| liveOf c.decl
  for (d, v) in c.values do
    standing ⟨.decl d, .name 0⟩ do
      discard <| coreType v.type
  -- What an interface asks for has no storage: only the class that serves says where it is.
  if c.isIface then c.asks.forM slotsAsked
  else
    slotsOf c
    slotsOf c (static := true)
  -- In the order that the host shows them in, where a group can have the name of another one.
  modify fun s => { s with sigma := { s.sigma with
    properties := s.sigma.properties ++ c.properties.toArray.map (·.toHostProperty), rpcs := s.sigma.rpcs ++ c.rpcs.toArray } }
  for s in c.signals do
    standing ⟨.decl s.decl, .name 0⟩ do
      if let .signal _ ps := s.type then
        unless allCross (← read).externals ps do
          stop "passing a value of this type in a reflected signal is not supported yet"
      let row : CoreK.HostSignal := {
        owner := ← symbolOf c.decl .self, name := s.name, names := s.names.toArray, type := ← coreType s.type, loc := ← here }
      modify fun st => { st with sigma := { st.sigma with signals := st.sigma.signals.push row } }
  for f in c.funcs.flatMap (← read).checked.classes.forms do
    if f.slotted then discard <| standing ⟨.decl f.decl, .name 0⟩ (contractOf (.slot (.call f.declared)))

def ofClass (c : Class) : M (List CoreE.EEntry) := do
  described c
  if c.isIface then return []
  let cs := (← read).checked.classes
  let functions ← ((c.funcs.filter (·.body)).flatMap cs.forms).mapM (function c.decl)
  let initials ← ((c.members ++ c.statics).filter fun m => m.first matches .written | .ready | .loaded).mapM (initial c.decl ·.decl)
  let methods ← c.values.mapM fun (d, v) => (v.funcs.flatMap cs.forms).mapM (function d)
  let defaults ← c.values.mapM fun (d, v) => v.initials.mapM fun f => do
    implement d s!"default.{f.name}" (.init f.decl)
    initial d f.decl
  let ofVariables ← (c.members ++ c.statics).mapM (accessors c.decl)
  let start := (← started c).toList
  let adapters ← c.fills.mapM fun f => do
    let .func whole ← itemFor f.asked | stop "a slot does not name a checked function"
    let .func answer ← itemFor f.runs | stop "a slot has no checked function"
    (cs.forms whole).flatMapM fun g => do
      -- The row rests on the slot, whether any code here calls it or not.
      let asked := g.declared
      let some runs := ((cs.forms answer).find? (·.typeArgs == g.typeArgs)).map (·.declared)
        | lacking answer.decl g.typeArgs s!"{answer.name} has no code for the type arguments of its slot"
      let key := (← contractOf (.slot (.call asked))).2.name
      if f.adapt.isNone && !(← itemFor f.runs).static then
        implement c.decl key (.func runs)
        return []
      if f.adapt.isNone && asked.decl != runs.decl then
        implement c.decl key (.impl (← ownerOf runs.decl) (.call runs))
        return []
      implement c.decl key (.impl c.decl (.call asked))
      let adapt := f.adapt.map (Generic.adapt cs g.given)
      adapter c.decl asked runs adapt
  let properties := (← c.serves.mapM (serving c)).flatten
  let whenReady ← if hasReady c then pure [← fields c true, ← readied c] else pure []
  let objects ← if c.isAbstract then pure [] else pure [← attach c, ← new c]
  let known := (← read).externals
  -- An item can be of a type that the host has no form for (§2.6.3 point 2). Then only code here goes over the object.
  let hosted := (cs.hostsOf c).filter fun (asked, _, _) =>
    asked.name != "_iter_get" || crosses known .value (asked.hostResult.elim asked.gives (·.gives))
  let functionsOfHost ← hosted.flatMapM fun (asked, runs, adapt) => do
    return (← hostedFunction c.decl asked runs adapt) :: (← methodDefaults c.decl asked runs)
  let inherited := c.inheritedReads.filterMap fun name => do
    let (_, m) ← cs.variable? c name
    guard m.computed
    return m
  let members ← ((c.members.filter (·.reflect)) ++ inherited).mapM (hostedMember c.decl)
  return functions.flatten ++ methods.flatten.flatten ++ defaults.flatten ++ initials ++ ofVariables.flatten ++ start ++ (← fields c false) :: whenReady ++ adapters.flatten ++ properties ++ objects ++ functionsOfHost ++ members.flatten

/-- The entries of the file, on the tables that are there. Calls name contracts (`called`). -/
def file : M (Array CoreE.EEntry) := do
  let cx ← read
  callKey
  if cx.tasks then readFamily {} "rt.task_plan"
  let entries ← (cx.checked.cls :: cx.checked.inner).mapM ofClass
  let nested ← (← cx.checked.bodies.mapM closuresOf).flatten.mapM closure
  return (entries.flatten ++ nested.flatten).toArray

end Front.Build.Emit
