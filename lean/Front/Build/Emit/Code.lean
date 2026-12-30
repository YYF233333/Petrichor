module

public import Front.Build.Emit.Object

public section

/-
The code of a body in Core-E.

- What a statement makes and nobody keeps goes at its end (§4.3.1), so each has a `scope`.
- A local is a name for a value that never changes. Assigning it gives another name, and where
  ways of the program meet, what they have assigned comes as results or parameters.
- A local whose value has a holding keeps its place among the others (§4.3.1 point 2): `replace`
  puts the new value there, and a parameter `at` it where ways meet.
- Code is written only where the program gets, by what the check has found of the conditions
  (`Part`). So Core-E never asks for a value behind a `return`.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types
open CoreE (EVar Label)

/-! ## Expressions -/

structure Loop where
  again : Label
  out   : Label
  /-- The locals that the loop assigns. Each way to its labels hands them over. -/
  carries : List VarId

/-- What the names of the source stand for at one point of the code. -/
structure Locals extends Scope where
  vars : List (VarId × CoreK.Atom) := []
  /-- The innermost loop around. -/
  loop : Option Loop := none
  /-- Return conversions applied before leaving a host entry, in order. -/
  returns : List Op := []

def Locals.set (env : Locals) (x : VarId) (a : CoreK.Atom) : Locals :=
  { env with vars := (x, a) :: env.vars.filter (·.1 != x) }

def Locals.sets (env : Locals) (xs : List VarId) (ys : List EVar) : Locals :=
  (xs.zip ys).foldl (fun env (x, y) => env.set x (.var y)) env

def Locals.atom (env : Locals) (x : VarId) : M CoreK.Atom := do
  let some a := env.vars.lookup x | stop "a local is read where it is not known"
  return a

def Locals.exprs (env : Locals) (xs : List VarId) : M (List CoreE.Expr) := xs.mapM fun x => return .atom (← env.atom x)

def constant : ConstVal → M CoreK.Lit
  | .int n => return .int n
  | .bool b => return .bool b
  | .float x => return .float x
  | .string s => return .str s
  | .stringName s => return .name s
  | .nodePath s => return .path s
  | _ => stop "a constant of this type is not supported yet"

/-- What is inside of `v`, a `t`, under `layers` of `Option`. A test has shown that it is there, but a `case` has an arm
for each tag: the one for `None` raises what `unwrap` does. -/
def inside (t : Ty) : (layers : Nat) → Val → M Val
  | 0, v => return v
  | n + 1, v => do
    let .option u := t | stop "a value is looked into that has no such layer"
    let (x, steps) ← v.name
    let y ← fresh "x"
    let lent := v.lent && (← owns t)
    let some_ ← owned u { code := .atom (.var y), lent }
    let on := if lent then CoreE.Expr.op .borrow [.atom x] .none else .atom x
    inside u n { steps, source := v.source, code := .case on [("None", [], ← failed "UnwrapFailed"), ("Some", [y], enclosed some_)] }

/-- The type of the object, if it is not that of the class whose code this is. -/
def typeOf : Recv → Option Ty
  | .self => none
  | .on e => some e.type

/-- Finishes a return value `code`, applying any host or adapter return conversions. -/
def returnCode (env : Locals) (code : CoreE.Expr) : M CoreE.Expr := do
  let code ← env.returns.foldlM (init := code) fun code o => do
    let r ← fresh "r"
    return enclosed (.let_ [r] (looked code) (← adapted env.ctx (some o) { code := .atom (.var r) }))
  return .ret [code]

/-- Makes a function value of `entry` at its unnormalized signature `sig`, viewing it to `viewTy` when
normalization drops trailing optional parameters matching the rest. -/
def madeFunction (kind : String) (entry : CoreK.Contract) (sig : FuncSig) (viewTy : Ty) (args : List CoreE.Expr) : M CoreE.Expr := do
  let own ← funcTypeOf sig
  let want ← coreType viewTy
  let row ← makeFunctionWith kind entry own
  let made := CoreE.Expr.op (.ask row) args (← here)
  if own == want then return made
  viewed want made

mutual

/-- The object that a step is about, before the step gets to it. It is held to the end of the statement. -/
def object (env : Locals) : Recv → M Val
  | .self => env.toScope.object
  | .on e => do told e.type (← exp env e)

def exp (env : Locals) : Exp → M Val
  | .const t v => do
    discard <| coreType t
    return .lit (← constant v)
  | .var x _ p => return { Val.named (← env.atom x) with source := p }
  | .self _ (.struct_ ..) => env.toScope.object
  | .self at_ _ => standing at_ (selfHeld env.toScope)
  | .read at_ (.of on x) t => do
    let found ← object env on
    standing at_ (fetch env.toScope found x t (typeOf on))
  | .read at_ (.static f) t => standing at_ (about f.decl f.ownerArgs (fetchStatic env.toScope f t))
  | .read at_ (.autoload x) t => standing at_ do return { code := .op (.ask (← autoload x t)) [] (← here) }
  | .read at_ (.singleton c) _ => standing at_ do return { code := .op (.ask (← singleton c)) [] (← here) }
  | .closure at_ h values => do
    let vs ← exps env values
    standing at_ do
      let text := (← read).externals.text
      let held := h.identity matches some (.method ..)
      let kind ← match h.identity with
        | some (.method k m) => do
          discard <| alive 0
          pure s!"method.engine.{← engineClass deep k}.{text m}"
        | some (.static k m) => do pure s!"static.engine.{← engineClass deep k}.{text m}"
        | some (.ofBuiltin b m) => pure s!"static.engine.{builtinText b}.{text m}"
        | some (.new (.engine k) _) => do pure s!"static.engine.{← engineClass deep k}.new"
        | some (.new (.script d) args) => do
          unless args.isEmpty do lacking d args "the constructor of a class with these type arguments is not supported yet"
          pure s!"static.new.{← symbolOf d .self}"
        | none => pure (if h.binds then "bind" else if h.self.isSome then "self" else "new")
      let (xs, steps) ← operands ((h.captures.zip vs).map fun (cap, v) => (cap.type, !held, v))
      return { steps, code := ← madeFunction kind (← contractOf (.closure h)).2 h.sig h.type.ty xs }
  | .function at_ none owner f => standing at_ do
    -- The entry in the slot sets the class up when it is called (§5.2.1). It is there once for each function, which so has
    -- one identity (§4.2.3 point 3).
    let callee : Callee := if (← read).checked.classes.values.contains owner then .func f else .impl owner (.call f)
    return { code := ← madeFunction "static" (← contractOf callee).2 f.sig f.sig.ty [] }
  | .function at_ (some on) owner f => do
    let on ← object env on
    standing at_ do
      let (on, steps) ← received env.toScope owner on
      let kind := if (← itemFor f.decl).static then "static" else "method"
      return { steps, code := ← madeFunction kind (← contractOf (.slot (.call f))).2 f.sig f.sig.ty [on] }
  | .signal at_ on owner name t ownerArgs => do
    let found ← object env on
    standing at_ do
      unless ownerArgs.isEmpty do lacking owner ownerArgs "a signal of a class with these type arguments is not supported yet"
      let (on, steps) ← received env.toScope owner found
      let row ← signalOf owner name t
      return { steps, code := ← boundOn owner on (.op (.ask row) [on] (← here)) }
  | .op at_ o args => do
    match ← exps env args, wraps o.form with
    | [v], true => standing at_ (form env.ctx o.form #[v])
    | vs, _ => do
      if o.handsOver then
        let (xs, steps) ← handedOver vs
        let call := standing at_ (form env.ctx o.form xs.toArray)
        let v ← if o.inConst then withReader ({ · with inConst := some (.lit (.bool true)) }) call else call
        return v.behind steps
      let (xs, steps) ← toldAll o.wants vs
      let v := (← standing at_ (form env.ctx o.form (xs.toArray.map fun x => { x with lent := true }))).behind steps
      if v.steps.temps.isEmpty || o.method || !(← allQuietly args) || !(← quiet o.gives) then return v
      -- Nobody can tell when what it has made of these goes.
      return { v with steps := { v.steps with temps := vs.flatMap (·.steps.temps) } }
  | .filled at_ how values => do standing at_ (container env.ctx how (each env values))
  | .call at_ (.dispatch on owner fn) args | .call at_ (.chosen on owner fn) args => do
    let on ← object env on
    let args ← exps env args
    standing at_ do
      let (on, first) ← received env.toScope owner on
      let (args, steps) ← given fn args
      return { steps := first ++ steps, code := ← enter env.toScope (.slot (.call fn)) (on :: args) }
  | .call at_ (.super owner fn) args => do
    let args ← exps env args
    standing at_ do
      let (args, steps) ← given fn args
      let (on, view) ← received env.toScope owner (← env.toScope.object)
      -- What an argument ran can have taken the script off the object.
      return { steps, code := ← bound env.toScope (view (← enter env.toScope (.func fn) (on :: args))) }
  | .call at_ (.structMethod fn on) args => do
    let (before, first) ← match on with
      | none => pure ([], ({} : Steps))
      | some on => do
        let v ← object env on
        let type ← receiverOf (← ownerOf fn.decl)
        let x := if (← get).sigma.isBorrow type then CoreE.Expr.op .borrow [v.code] .none else v.code
        pure ([x], v.steps)
    let args ← exps env args
    standing at_ do
      let (args, steps) ← given fn args
      return { steps := first ++ steps, code := ← enter env.toScope (.func fn) (before ++ args) }
  | .call at_ (.static owner fn) args => do
    let args ← exps env args
    standing at_ do
      let (args, steps) ← given fn args
      let start ← about owner fn.typeArgs (ready env.toScope owner)
      return { steps, code := .seq start (← enter env.toScope (.func fn) args) }
  | .new at_ c args sets t => do
    -- `c` is the class itself only if the type has it.
    if let .cls _ (_ :: _) := t then discard <| standing at_ (coreType t)
    let args ← exps env args
    let (values, more) ← settings env sets
    standing at_ do
      let (args, steps) ← match (← classFor c).initializer with
        | some d => given (← declared d) args
        | none => do
          unless args.isEmpty do stop "a class without \"_init\" is made with arguments"
          pure ([], {})
      let o ← fresh "new"
      let made ← enter env.toScope (.new c) args
      let stores ← (sets.zip values).mapM fun (.mk at_ x e, v) =>
        return ([], ← standing at_ (store env.toScope (.named (.var o)) x e.type v (some (.cls (.script c) []))))
      return { steps := steps ++ more ++ { codes := ([o], made) :: stores }
               code := .op (.ask (← deliver c)) [.atom (.var o)] (← here) }
  | .pick c yes no t source => do
    let c ← exp env c
    let yes ← exp env yes
    let no ← exp env no
    return { (← chosen c t yes no) with source }
  | .shown t e => do
    discard <| coreType e.type
    discard <| coreType t
    inside e.type (e.type.peel.1 - t.peel.1) (← exp env e)
  | .after first last => do
    let steps ← (← exp env first).aside first.type
    return (← exp env last).behind steps
  | .started at_ owner ownerArgs e => do
    let start ← standing at_ do
      unless ownerArgs.isEmpty do lacking owner ownerArgs "a constant of a class with these type arguments is not supported yet"
      ready env.toScope owner
    let start := match (← read).inConst with
      | some flag => branch (.atom flag) (.values []) start
      | none => start
    return (← exp env e).behind { codes := [([], start)] }
  | .shared at_ f e => do
    let make ← owned e.type (← exp env e)
    standing at_ (about f.decl f.ownerArgs (fetchShared f e.type (enclosed make)))
  | .try_ at_ e t exit always => do
    discard <| coreType e.type
    discard <| coreType t
    let v ← exp env e
    let (x, steps) ← v.name
    let lent := v.lent && (← owns e.type)
    let on := if lent then CoreE.Expr.op .borrow [.atom x] .none else .atom x
    let y ← fresh "ok"
    let good ← if always then standing at_ (failed "UnwrapFailed")
      else enclosed <$> owned t { code := .atom (.var y), lent }
    match e.type with
    | .option _ =>
      let leaveVal ← standing at_ (form env.ctx exit.form #[])
      let leave ← returnCode env (enclosed (← owned exit.gives leaveVal))
      return { steps, code := .case on [("None", [], leave), ("Some", [y], good)] }
    | .result _ err =>
      let u ← fresh "err"
      let uVal : Val := { code := ← owned err { code := .atom (.var u), lent } }
      let leaveVal ← standing at_ (form env.ctx exit.form #[uVal])
      let leave ← returnCode env (enclosed (← owned exit.gives leaveVal))
      return { steps, code := .case on [("Ok", [y], good), ("Err", [u], leave)] }
    | _ => stop "a value without Option or Result cannot use `?`"

def argument (env : Locals) (e : Exp) : M Val := do
  let v ← exp env e
  match e with
  | .self p _ | .read p .. | .op p .. | .call p .. | .new p .. | .try_ p .. => return { v with source := some p }
  | _ => return v

def exps (env : Locals) : List Exp → M (List Val)
  | [] => return []
  | e :: es => do
    let v ← argument env e
    return v :: (← exps env es)

/-- What gives the value of each. -/
def each (env : Locals) : List Exp → List (Exp × M Val)
  | [] => []
  | e :: es => (e, argument env e) :: each env es

/-- The values that a new object gets beside its arguments. The object is made behind them. -/
def settings (env : Locals) : List Given → M (List Val × Steps)
  | [] => return ([], {})
  | .mk _ _ e :: more => do
    let v ← told e.type (← exp env e)
    let (vs, steps) ← settings env more
    return ({ v with steps := {} } :: vs, v.steps ++ steps)

end

/-- The value of `e` for a place that keeps it. What else `e` has made ends where this stands. -/
def valued (env : Locals) (e : Exp) : M CoreE.Expr := do owned e.type (← exp env e)

/-- The same where nothing else of the statement comes behind it. -/
def kept (env : Locals) (e : Exp) : M CoreE.Expr := return enclosed (← valued env e)

/-! ## Statements -/

/-- What statements do. -/
inductive Part where
  /-- Nothing gets behind them. -/
  | ends (code : CoreE.Expr)
  /-- Their code, once what stands behind them is put in, and the locals there. `temps` are values that do not end with these
  statements, as they are only parts of one (§4.3.1 point 1). -/
  | goes (code : CoreE.Expr → CoreE.Expr) (env : Locals) (temps : Temps := [])

/-- `p`, and behind it `rest` if the program gets there. -/
def Part.before (p : Part) (rest : Locals → M Part) : M Part := do
  match p with
  | .ends e => return .ends e
  | .goes k env temps => match ← rest env with
    | .ends e => return .ends (k e)
    | .goes l env more => return .goes (k ∘ l) env (temps ++ more)

/-- `p` behind `steps`. -/
def Part.behind (p : Part) (steps : Steps) : Part :=
  match p with
  | .ends e => .ends (steps e)
  | .goes k env temps => .goes (fun rest => steps (k rest)) env (steps.temps ++ temps)

/-- The code of `p`, with `last` at its end if the program gets there. -/
def Part.ending (p : Part) (last : Locals → M CoreE.Expr) : M CoreE.Expr := do
  match p with
  | .ends e => return e
  | .goes k env _ => return k (← last env)

/-- A local that statements assign. It is there before them. -/
abbrev Changed := VarId × Var

def assignedIn (types : List Var) (xs : List VarId) : M (List Changed) :=
  xs.mapM fun x => do
    let some v := types[x]? | stop "a local is assigned that is not declared"
    return (x, v)

def changedBy (types : List Var) (env : Locals) (ss : List Stm) : M (List Changed) :=
  assignedIn types ((setsIn ss).eraseDups.filter fun x => env.vars.any (·.1 == x))

/-- These locals by other names. -/
def renamed (env : Locals) (changed : List Changed) : M (Locals × List EVar) := do
  let ys ← changed.mapM fun (_, v) => fresh v.name
  return (env.sets (changed.map (·.1)) ys, ys)

/-- The locals, for parameters with the names `ys`. Each holding stays at its place. -/
def takes (env : Locals) (changed : List Changed) (ys : List EVar) : M (List CoreE.JParam) :=
  (changed.zip ys).mapM fun ((x, v), y) => do
    let t ← coreType v.type
    if !(← owns v.type) then return (y, t, .none)
    let .var old ← env.atom x | stop "a local with such a value has no name"
    return (y, t, .at old)

/-- `code`, whose ways jump to `l` with the locals `changed` and then `temps`, and to `defs`. What stands behind it goes on
from `l`. -/
def meeting (env : Locals) (changed : List Changed) (l : Label) (defs : List (Label × List CoreE.JParam × CoreE.Expr))
    (code : CoreE.Expr) (temps : Temps := []) : M Part := do
  let (_, xs) ← renamed env changed
  let more ← temps.mapM fun (_, t) => return (← fresh "t", ← coreType t, CoreE.Hold.append)
  let last := (l, (← takes env changed xs) ++ more, CoreE.Expr.values ((xs ++ more.map (·.1)).map (.atom <| .var ·)))
  let (env, ys) ← renamed env changed
  return .goes (giving (ys ++ temps.map (·.1)) (.join (defs ++ [last]) code)) env temps

/-- `yes` or `no`, which both begin at `env`, as the `bool` `cond` says. What they have changed and what they hand on is
the same behind both. -/
def forked (env : Locals) (changed : List Changed) (cond : CoreE.Expr) (yes no : Part) : M Part := do
  let left : Part → Temps
    | .ends _ => []
    | .goes _ _ temps => temps
  let (onYes, onNo, temps) ← handing (left yes) (left no)
  let way (p : Part) (h : Handing) (last : List CoreE.Expr → CoreE.Expr) : M CoreE.Expr := do
    match p with
    | .ends e => return enclosed e
    | .goes k env _ =>
      return enclosed (h.places (k (h.moves (last ((← env.exprs (changed.map (·.1))) ++ h.out)))))
  let ways (last : List CoreE.Expr → CoreE.Expr) : M CoreE.Expr :=
    return branch (looked cond) (← way yes onYes last) (← way no onNo last)
  if yes matches .ends _ && no matches .ends _ then return .ends (← ways .values)
  -- Only a parameter takes a holding over that was there before the ways part.
  if ← changed.anyM fun (_, v) => owns v.type then
    let after ← label "after"
    return ← meeting env changed after [] (← ways (.jump after)) temps
  let (env, ys) ← renamed env changed
  return .goes (giving (ys ++ temps.map (·.1)) (← ways .values)) env temps

/-- `p`, which begins at `env`, as a block of its own: what it binds and what it has made ends with it. -/
def Part.block (p : Part) (env : Locals) (changed : List Changed) : M Part := do
  match p with
  | .ends e => return .ends (enclosed e)
  | .goes k inner _ => do
    let last ← inner.exprs (changed.map (·.1))
    let (env, ys) ← renamed env changed
    return .goes (giving ys (enclosed (k (.values (last.map looked))))) env

/-- Another name for the local `x`. -/
def freshLocal (types : List Var) (x : VarId) : M EVar := do
  let some v := types[x]? | stop "a local is assigned that is not declared"
  fresh v.name

/-- `x` stands for the value of `code` from here on. A literal or another local needs no name. -/
def bindLocal (types : List Var) (x : VarId) (code : CoreE.Expr) (env : Locals) : M Part := do
  if let .atom a := code then return .goes id (env.set x a)
  let y ← freshLocal types x
  return .goes (.let_ [y] (looked code)) (env.set x (.var y))

/-- `x` stands for the value of `e` from here on. What was made on the way to it is still there. -/
def bindPart (types : List Var) (x : VarId) (e : Exp) (env : Locals) : M Part := do
  let v ← exp env e
  if e.leaves then return .ends (v.steps v.code)
  return (← bindLocal types x (← owned e.type { v with steps := {} }) env).behind v.steps

def bindAll (types : List Var) : List (VarId × Exp) → Locals → M Part
  | [], env => return .goes id env
  | (x, e) :: more, env => do (← bindPart types x e env).before fun env => bindAll types more env

/-- `x` gets the value of `code`, a `t` for good. One with a holding takes the place of the old one among the holdings, and the
old one goes then. With `enclosed` as `around`, what else `code` has made goes behind that. -/
def setLocal (types : List Var) (x : VarId) (t : Ty) (code : CoreE.Expr) (env : Locals)
    (around : CoreE.Expr → CoreE.Expr := id) : M Part := do
  if !(← owns t) then return ← bindLocal types x (around code) env
  let .var old ← env.atom x | stop "a local with such a value has no name"
  let y ← freshLocal types x
  return .goes (.let_ [y] (around (.replace old code))) (env.set x (.var y))

/-- `to` gets the value `v`, a `t`. That is evaluated before the object of `to` (§4.3.2 point 1), and before the class of a static
variable is set up for it (§5.2.1 point 2). The old value goes at once, and what the statement has made at its end. -/
def write (env : Locals) (to : Cell) (t : Ty) (v : Val) : M Steps := do
  let v ← told t v
  let value := { v with steps := {} }
  match to with
  | .of on x =>
    let found ← object env on
    let set ← store env.toScope { found with steps := {} } x t value (typeOf on)
    return v.steps ++ found.steps ++ { codes := [([], set)] }
  | .static f => return v.steps ++ { codes := [([], ← about f.decl f.ownerArgs (storeStatic env.toScope f t value))] }
  | .autoload _ | .singleton _ => stop "nothing can be written there"

def leave (env : Locals) (to : Loop → Label) : M CoreE.Expr := do
  let some loop := env.loop | stop "a jump out of no loop"
  return .jump (to loop) (← env.exprs loop.carries)

abbrev Defn := Label × List CoreE.JParam × CoreE.Expr

def receiving (types : List Var) (env : Locals) (xs : List VarId) : M (Locals × List CoreE.JParam) := do
  let ps ← xs.mapM fun x => do
    let some v := types[x]? | stop "no type for a pattern binding"
    return (← fresh v.name, ← coreType v.type, if ← owns v.type then CoreE.Hold.append else .none)
  return (env.sets xs (ps.map (·.1)), ps)

def trial (env : Locals) (hit : Label) (xs : List VarId) (miss : CoreE.Expr) : Trial → M CoreE.Expr
  | [] => do return .jump hit (← env.exprs xs)
  | .test e :: ts => do
    let v ← exp env e
    return v.steps (branch (looked v.code) (← trial env hit xs miss ts) miss)
  | .split e tag parts :: ts => do
    let t ← coreType e.type
    let some cases := (← get).sigma.armsOf t | stop "a pattern has no constructors"
    let v ← told e.type (← exp env e)
    let on := if ← owns e.type then CoreE.Expr.op .borrow [v.code] .none else v.code
    let arms ← cases.mapM fun (name, fs) => do
      let ys ← fs.mapM fun _ => fresh "field"
      let branch ← if name == tag then trial (env.sets parts ys) hit xs miss ts else pure miss
      return (name, ys, branch)
    return v.steps (.case on arms)
  | .bind x e _ :: ts => do
    let y ← fresh "item"
    let code ← valued env e
    return .let_ [y] (looked code) (← trial (env.set x (.var y)) hit xs miss ts)

def attempts (env : Locals) (hits : List (List VarId × Label)) (miss : CoreE.Expr) : List Trial → M CoreE.Expr
  | [] => pure miss
  | ts :: more => do
    let xs := candidates ts
    let some hit := hits.lookup xs | stop "no destination for a pattern"
    if more.isEmpty then return enclosed (← trial env hit xs miss ts)
    let next ← label "retry"
    let rest ← attempts env hits miss more
    return .join [(next, [], rest)] (enclosed (← trial env hit xs (.jump next []) ts))

mutual

def stm (types : List Var) : Stm → Locals → M Part
  | .run e, env => do
    let steps ← (← exp env e).aside e.type
    let code := enclosed (steps (.values []))
    if e.leaves then return .ends code
    return .goes (.seq code) env
  | .bind x e, env => do
    let code ← kept env e
    if e.leaves then return .ends code
    bindLocal types x code env
  | .set x e, env => do
    let code ← valued env e
    if e.leaves then return .ends (enclosed code)
    setLocal types x e.type code env (around := enclosed)
  | .store at_ to e, env => do
    let v ← exp env e
    let steps ← standing at_ (write env to e.type v)
    let code := enclosed (steps (.values []))
    if e.leaves || to.leaves then return .ends code
    return .goes (.seq code) env
  | .scope head body, env => do
    let first ← (← bindAll types head env).block env (← assignedIn types (head.map (·.1)))
    (← first.before (stms types body)).block env (← changedBy types env body)
  | .block body, env => do (← parts types body env).block env (← changedBy types env body)
  | .if_ c known yes no, env => do
    let cond ← kept env c
    if c.leaves then return .ends cond
    if let some b := known then
      let changed ← changedBy types env (if b then yes else no)
      let way ← if b then stms types yes env else stms types no env
      return ← (Part.goes (.seq cond) env).before (way.block · changed)
    forked env (← changedBy types env (yes ++ no)) cond (← stms types yes env) (← stms types no env)
  | s@(.match_ x e arms), env => do
    if e.leaves then return .ends (← kept env e)
    let changed ← changedBy types env [s]
    let after ← label "after"
    let y ← fresh "subject"
    let (defs, code) ← matchArms types env (env.set x (.var y)) after (changed.map (·.1)) arms
    let start := enclosed (.let_ [y] (looked (← kept env e)) code)
    let run := if defs.isEmpty then start else enclosed (.join defs start)
    if s.leaves then return .ends run
    meeting env changed after [] run
  | s@(.while_ c known body), env => do
    if c.leaves then return .ends (← kept env c)
    if known = some false then return .goes (.seq (← kept env c)) env
    let changed ← changedBy types env body
    let (head, ys) ← renamed env changed
    let loop : Loop := { again := ← label "again", out := ← label "out", carries := changed.map (·.1) }
    let head := { head with loop := some loop }
    let cond ← kept head c
    let round ← (← stms types body head).ending (leave · Loop.again)
    let round ← if known.isSome then pure (.seq cond (enclosed round))
      else pure (branch (looked cond) (enclosed round) (← leave head Loop.out))
    let defs := [(loop.again, ← takes env changed ys, round)]
    let start := CoreE.Expr.jump loop.again (← env.exprs loop.carries)
    if s.leaves then return .ends (.join defs start)
    meeting env changed loop.out defs start
  | .break_, env => return .ends (← leave env Loop.out)
  | .continue_, env => return .ends (← leave env Loop.again)
  | .return_ none, _ => return .ends (.ret [])
  | .return_ (some e), env => do
    return .ends (← returnCode env (← kept env e))

/-- Jumping to the guard releases trial temporaries. Jumping to the body
also releases the subject (§4.5.3). Each binding order needs its own
destination because a jump preserves the order of holdings. -/
def matchArms (types : List Var) (env subject : Locals) (after : Label) (carry : List VarId) :
    List (MatchArm Stm) → M (List Defn × CoreE.Expr)
  | [] => do return ([], .jump after (← env.exprs carry))
  | a :: as => do
    let next ← label "miss"
    let (rest, later) ← if a.full then pure ([], ← failed "NoMatch") else matchArms types env subject after carry as
    let miss := CoreE.Expr.jump next []
    let mut bodies := rest
    let mut guards := []
    let mut hits := []
    for xs in (a.trials.map candidates).eraseDups do
      let enter ← label "body"
      let args := xs ++ a.views
      if !a.off && !a.guardLeaves then
        let (inside, ps) ← receiving types env args
        let code ← (← stms types a.body inside).ending fun out => do return .jump after (← out.exprs carry)
        bodies := (enter, ps, enclosed code) :: bodies
      match a.guard with
      | none => hits := (xs, enter) :: hits
      | some (g, known) =>
        let guard ← label "guard"
        let (inside, ps) ← receiving types subject xs
        let code ← (← stms types a.setup inside).ending fun out => do
          let cond ← kept out g
          if g.leaves then return cond
          if a.off then return .seq cond miss
          let yes := CoreE.Expr.jump enter (← out.exprs args)
          return if known == some true then .seq cond yes else branch (looked cond) yes miss
        guards := (guard, ps, enclosed code) :: guards
        hits := (xs, guard) :: hits
    let tries ← attempts subject hits miss a.trials
    let run := if guards.isEmpty then tries else enclosed (.join guards tries)
    return (bodies, .join [(next, [], later)] run)

def stms (types : List Var) : List Stm → Locals → M Part
  | [], env => return .goes id env
  | s :: ss, env => do (← stm types s env).before fun env => stms types ss env

/-- The parts of one statement, or of one condition. What they make on their way stays to the end of all of them (§4.3.1
point 1), also where it is made on one of two ways only. -/
def parts (types : List Var) : List Stm → Locals → M Part
  | [], env => return .goes id env
  | .run e :: ss, env => do
    let steps ← (← exp env e).aside e.type
    if e.leaves then return .ends (steps (.values []))
    ((Part.goes id env).behind steps).before fun env => parts types ss env
  | .bind x e :: ss, env => do (← bindPart types x e env).before fun env => parts types ss env
  | .set x e :: ss, env => do
    let v ← exp env e
    if e.leaves then return .ends (v.steps v.code)
    let now ← setLocal types x e.type (← owned e.type { v with steps := {} }) env
    (now.behind v.steps).before fun env => parts types ss env
  | .store at_ to e :: ss, env => do
    let v ← exp env e
    let steps ← standing at_ (write env to e.type v)
    if e.leaves || to.leaves then return .ends (steps (.values []))
    ((Part.goes id env).behind steps).before fun env => parts types ss env
  | .if_ c _ yes no :: ss, env => do
    let v ← exp env c
    let now ← forked env (← changedBy types env (yes ++ no)) v.code (← parts types yes env) (← parts types no env)
    (now.behind v.steps).before fun env => parts types ss env
  | s :: ss, env => do (← stm types s env).before fun env => parts types ss env

end

end Front.Build.Emit
