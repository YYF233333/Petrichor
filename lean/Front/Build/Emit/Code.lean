import Front.Build.Emit.Rows

/-
The code of a body in Core-E.

- A value with a holding is either made by its code, or only lent: a literal, a local, the content
  of a slot. A place that keeps it takes a copy of a lent one (§8.2.1).
- What a statement makes and nobody keeps goes at its end (§4.3.1), so each has a `scope`.
- A local is a name for a value that never changes. Assigning it gives another name, and where
  ways of the program meet, what they have assigned comes as results or parameters.
- A local whose value has a holding keeps its place among the others (§4.3.1 point 2): `replace`
  puts the new value there, and a parameter `at` it where ways meet.
- Code is written only where the program gets, by what the check has found of the conditions
  (`Part`). So Core-E never asks for a value behind a `return`.
-/

namespace Front.Build.Emit
open Types
open CoreE (EVar Label)

def fresh (name : String) : M EVar := do
  let s ← get
  set { s with vars := s.vars.push name }
  return .ofNat s.vars.size

def label (name : String) : M Label := do
  let s ← get
  set { s with labels := s.labels.push name }
  return .ofNat s.labels.size

/-! ## Values -/

structure Val where
  code : CoreE.Expr
  lent : Bool := false

def Val.lit (l : CoreK.Lit) : Val := { code := .atom (.lit l), lent := true }

/-- What stands in `e` goes at its end, but for its value. -/
def enclosed : CoreE.Expr → CoreE.Expr
  | .atom a => .atom a
  | e => .scope "s" e

/-- The value of `v`, a `t`, for a place that keeps it. -/
def owned (t : Ty) (v : Val) : M CoreE.Expr := do
  if holds t && v.lent then
    let (copy, _) ← request { types := [("T", ← coreType t)] } "value.copy"
    return .op (.ask copy) [v.code] (← here)
  else return v.code

def branch (cond yes no : CoreE.Expr) : CoreE.Expr := .case cond [("false", [], no), ("true", [], yes)]

/-- A `case` looks at a variable, also by another name. So where `e` ends with a `bool` that is a literal, that is
made one. -/
def looked (e : CoreE.Expr) : CoreE.Expr :=
  if ends e then .op (.prim .eqBool) [e, .atom (.lit (.bool true))] .none else e
where
  ends : CoreE.Expr → Bool
    | .atom (.lit (.bool _)) => true
    | .seq _ e | .let_ _ _ e | .scope _ e => ends e
    | _ => false

/-- Works `vs` out, one after the other, before the code that has their names. -/
def named : List Val → M (List CoreK.Atom × (CoreE.Expr → CoreE.Expr))
  | [] => return ([], id)
  | v :: vs => do
    match v.code with
    | .atom a => do
      let (as, k) ← named vs
      return (a :: as, k)
    | code => do
      let x ← fresh "t"
      let (as, k) ← named vs
      return (.var x :: as, fun e => .let_ [x] (looked code) (k e))

/-! ## Operations -/

/-- The letters of a library row, from the types `given` where it has the types `wants`. -/
def letters (targs : Array CoreK.TyId) (wants : List CoreK.TyId) (given : List Ty) : M Names := do
  let types := (← read).library.types
  let letter (t : CoreK.TyId) : Option String := match types[t.toNat]? with
    | some (.named n args) => if args.isEmpty then some n else none
    | _ => none
  let found ← targs.toList.mapM fun a => do
    let some n := letter a | stop "a row for a type that is made of others is not supported yet"
    let some (_, t) := (wants.zip given).find? fun (w, _) => letter w == some n
      | stop "a row whose types its operands do not tell is not supported yet"
    return (n, ← coreType t)
  return { types := found }

/-- The row `name` on operands of the types `ps`, which gives a `t`. -/
def row (name : String) (ps : List Ty) (t : Ty) (vs : List Val) : M Val := do
  let result ← coreResult t
  for p in ps do discard <| coreType p
  let loc ← here
  let codes := vs.map (·.code)
  if let some q := CoreK.Prim.byName name then
    if let some p := q.pre then discard <| raises p.fault
    return { code := .op (.prim q) codes loc }
  let lib := (← read).library
  if let some q := lib.prims.find? (·.name == name) then
    let ν ← letters q.targs (q.params.toList ++ [q.result]) (ps ++ [t])
    return { code := .op (.row (← prim ν q)) codes loc }
  let some r := lib.requests.find? (·.name == name) | stop s!"the operation {name} is not supported yet"
  -- The place and the descriptions of types are no operands of the source (gen_library.py).
  let inner (w : CoreK.TyId) : Bool := match lib.types[w.toNat]? with
    | some (.named n _) => n == "Site" || n == "Type" || n == "Ctx"
    | _ => false
  if r.params.any inner then stop s!"the operation {name} is not supported yet"
  let gives := (r.replies.toList.filter (·.kind == .normal)).flatMap (·.payload.toList)
  unless gives.length == result.length && r.params.size == ps.length do stop s!"the operation {name} has other operands"
  let ν ← letters r.targs (r.params.toList ++ gives) (ps ++ if t = .void then [] else [t])
  let (i, r) ← request ν name
  let codes ← ((ps.zip vs).zipIdx).mapM fun ((p, v), j) => if r.take.contains (.ofNat j) then owned p v else return v.code
  return { code := .op (.ask i) codes loc }

mutual

/-- What the form gives, where `env` stands for the types `Γ`. -/
def form {Γ : List Ty} {t : Ty} : Check.Form Γ t → List CoreK.Atom → M Val
  | .arg i _, env => match env[i]? with
    | some a => return { code := .atom a, lent := true }
    | none => stop "an operation has too few operands"
  | .int n, _ => return .lit (.int n)
  | .bool b, _ => return .lit (.bool b)
  | .float x, _ => return .lit (.float x)
  | .text s k, _ => return .lit (match k with | .string => .str s | .name => .name s | .path => .path s)
  | .row (ps := ps) r es, env => do row (r.name.toString (escape := false)) ps t (← forms es env)
  | .call .., _ => stop "calling a function value is not supported yet"
  | .case (s := s) e _ arms, env => do
    if s ≠ .builtin .bool then stop "taking a value of this type apart is not supported yet"
    let cond ← form e env
    return { code := .case (looked cond.code) (← formArms arms env) }
  | .seq a b, env => do
    let a ← form a env
    let b ← form b env
    return { b with code := .seq a.code b.code }
  | .keep a b, env => do
    let (xs, k) ← named [← form a env]
    let b ← form b (env ++ xs)
    return { b with code := k b.code }
  | .on es f, env => do
    let (xs, k) ← named (← forms es env)
    let v ← form f xs
    return { v with code := k v.code }
  | .number e, env | .openEnum e, env => form e env
  | .unit, _ => return { code := .values [] }

def forms {Γ ts : List Ty} : Check.Forms Γ ts → List CoreK.Atom → M (List Val)
  | .nil, _ => return []
  | .cons e es, env => do
    let v ← form e env
    return v :: (← forms es env)

/-- The arms of a `case` on a `bool`. Each gives a value of its own. -/
def formArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : Check.FormArms Γ tags t → List CoreK.Atom →
    M (List (String × List EVar × CoreE.Expr))
  | .nil, _ => return []
  | .cons (tag := tag) e more, env => do
    let e ← owned t (← form e env)
    return (tag, [], enclosed e) :: (← formArms more env)
  | .raise (tag := tag) kind more, env => do
    let loc ← here
    let e : CoreE.Expr := .op (.ask (← raises kind)) [.atom (.lit (.loc loc))] loc
    return (tag, [], e) :: (← formArms more env)
  | .raiseWith kind .., _ => stop s!"the program error {kind} with a text is not supported yet"

end

/-! ## Expressions -/

structure Loop where
  again : Label
  out   : Label
  /-- The locals that the loop assigns. Each way to its labels hands them over. -/
  carries : List VarId

/-- What the names of the source stand for at one point of the code. -/
structure Locals where
  ctx  : EVar
  self : EVar
  vars : List (VarId × CoreK.Atom) := []
  /-- The innermost loop around. -/
  loop : Option Loop := none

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

/-- The function `d` of the class, and the number of its entry. -/
def funcAt (d : DeclId) : M (Func × UInt32) := do
  let some (f, i) := (← read).checked.cls.funcs.zipIdx.find? (·.1.decl == d)
    | stop "calling a function that is not of this class is not supported yet"
  return (f, .ofNat i)

mutual

def exp (env : Locals) : Exp → M Val
  | .const t v => do
    discard <| coreType t
    return .lit (← constant v)
  | .var x _ => return { code := .atom (← env.atom x), lent := true }
  | .member at_ d t => standing at_ do
    let s ← storageOf d
    -- What a slot lends ends with the next step that lets others run.
    return { code := ← owned t { code := .op (.load s) [.atom (.var env.self)] (← here), lent := true } }
  | .op at_ o args => do
    let (xs, k) ← named (← exps env args)
    let v ← standing at_ (form o.form xs)
    return { v with code := k v.code }
  | .call at_ d args t => do
    let vs ← exps env args
    standing at_ do
      let (f, i) ← funcAt d
      unless vs.length == f.params.length && t == f.result do stop s!"{f.name} is called with other types than it has"
      let (args, k) ← named (← (f.params.zip vs).mapM fun (p, v) => return { code := ← owned p v })
      -- What an argument ran can have taken the script off the object.
      let loc ← here
      let live := CoreE.Expr.op (.load (← liveStorage)) [.atom (.var env.self)] loc
      let ended := CoreE.Expr.op (.ask (← raises "BindingTerminated")) [.atom (.lit (.loc loc))] loc
      let args := (CoreK.Atom.var env.ctx :: .var env.self :: args).map CoreE.Expr.atom
      return { code := k (branch live (.op (.direct i) args loc) ended) }
  | .pick c yes no t => do
    let c ← exp env c
    let yes ← owned t (← exp env yes)
    let no ← owned t (← exp env no)
    return { code := branch (looked c.code) (enclosed yes) (enclosed no) }
  | .shown t e => do
    discard <| coreType e.type
    discard <| coreType t
    stop "a value that a test has shown to have another type is not supported yet"

def exps (env : Locals) : List Exp → M (List Val)
  | [] => return []
  | e :: es => do
    let v ← exp env e
    return v :: (← exps env es)

end

/-- The value of `e` for a place that keeps it. What else `e` makes goes then. -/
def kept (env : Locals) (e : Exp) : M CoreE.Expr := return enclosed (← owned e.type (← exp env e))

/-! ## Statements -/

mutual

def assigned : Stm → List VarId
  | .set x _ => [x]
  | .block body | .while_ _ _ body => assignedAll body
  | .if_ _ _ yes no => assignedAll yes ++ assignedAll no
  | _ => []

def assignedAll : List Stm → List VarId
  | [] => []
  | s :: ss => assigned s ++ assignedAll ss

end

/-- What statements do. -/
inductive Part where
  /-- Nothing gets behind them. -/
  | ends (code : CoreE.Expr)
  /-- Their code, once what stands behind them is put in, and the locals there. -/
  | goes (code : CoreE.Expr → CoreE.Expr) (env : Locals)

/-- `p`, and behind it `rest` if the program gets there. -/
def Part.before (p : Part) (rest : Locals → M Part) : M Part := do
  match p with
  | .ends e => return .ends e
  | .goes k env => match ← rest env with
    | .ends e => return .ends (k e)
    | .goes l env => return .goes (k ∘ l) env

/-- The code of `p`, with `last` at its end if the program gets there. -/
def Part.ending (p : Part) (last : Locals → M CoreE.Expr) : M CoreE.Expr := do
  match p with
  | .ends e => return e
  | .goes k env => return k (← last env)

/-- A local that statements assign. It is there before them. -/
abbrev Changed := VarId × Var

def changedBy (types : List Var) (env : Locals) (ss : List Stm) : M (List Changed) :=
  ((assignedAll ss).eraseDups.filter fun x => env.vars.any (·.1 == x)).mapM fun x => do
    let some v := types[x]? | stop "a local is assigned that is not declared"
    return (x, v)

/-- These locals by other names. -/
def renamed (env : Locals) (changed : List Changed) : M (Locals × List EVar) := do
  let ys ← changed.mapM fun (_, v) => fresh v.name
  return (env.sets (changed.map (·.1)) ys, ys)

/-- `rest` behind `code`, whose values have the names `ys` there. -/
def giving (ys : List EVar) (code rest : CoreE.Expr) : CoreE.Expr :=
  if ys.isEmpty then .seq code rest else .let_ ys code rest

/-- The locals, for parameters with the names `ys`. Each holding stays at its place. -/
def takes (env : Locals) (changed : List Changed) (ys : List EVar) : M (List CoreE.JParam) :=
  (changed.zip ys).mapM fun ((x, v), y) => do
    let t ← coreType v.type
    if !holds v.type then return (y, t, .none)
    let .var old ← env.atom x | stop "a local with such a value has no name"
    return (y, t, .at old)

/-- `code`, whose ways jump to `l` with the locals `changed`, and to `defs`. What stands behind it goes on from `l`. -/
def meeting (env : Locals) (changed : List Changed) (l : Label) (defs : List (Label × List CoreE.JParam × CoreE.Expr))
    (code : CoreE.Expr) : M Part := do
  let (_, xs) ← renamed env changed
  let last := (l, ← takes env changed xs, CoreE.Expr.values (xs.map (.atom <| .var ·)))
  let (env, ys) ← renamed env changed
  return .goes (giving ys (.join (defs ++ [last]) code)) env

/-- `p`, which begins at `env`, as a block of its own: what it binds ends with it. -/
def Part.block (p : Part) (env : Locals) (changed : List Changed) : M Part := do
  match p with
  | .ends e => return .ends (enclosed e)
  | .goes k inner => do
    let last ← inner.exprs (changed.map (·.1))
    let (env, ys) ← renamed env changed
    return .goes (giving ys (enclosed (k (.values (last.map looked))))) env

/-- Another name for the local `x`. -/
def freshLocal (types : List Var) (x : VarId) : M EVar := do
  let some v := types[x]? | stop "a local is assigned that is not declared"
  fresh v.name

/-- `x` stands for the value of `e` from here on. A literal or another local needs no name. -/
def bindLocal (types : List Var) (x : VarId) (e : Exp) (env : Locals) : M Part := do
  let code ← kept env e
  if let .atom a := code then return .goes id (env.set x a)
  let y ← freshLocal types x
  return .goes (.let_ [y] (looked code)) (env.set x (.var y))

/-- `x` gets another value, which takes the place of the old one among the holdings. The old one goes, and then what
else `e` has made. -/
def replaceLocal (types : List Var) (x : VarId) (e : Exp) (env : Locals) : M Part := do
  let .var old ← env.atom x | stop "a local with such a value has no name"
  let y ← freshLocal types x
  let code ← owned e.type (← exp env e)
  return .goes (.let_ [y] (enclosed (.replace old code))) (env.set x (.var y))

/-- The slot `s` of `self` gets the value of `code`, which is its own. The old one goes then. -/
def assign (env : Locals) (s : UInt32) (code : CoreE.Expr) : M CoreE.Expr := do
  return .scope "s" (.seq (.op (.swapIn s) [.atom (.var env.self), code] (← here)) (.values []))

def leave (env : Locals) (to : Loop → Label) : M CoreE.Expr := do
  let some loop := env.loop | stop "a jump out of no loop"
  return .jump (to loop) (← env.exprs loop.carries)

mutual

def stm (types : List Var) : Stm → Locals → M Part
  | .run e, env => do
    let v ← exp env e
    let code := if e.type = .void then v.code else .seq v.code (.values [])
    return .goes (.seq (enclosed code)) env
  | .bind x e, env => bindLocal types x e env
  | .set x e, env => if holds e.type then replaceLocal types x e env else bindLocal types x e env
  | .store at_ d e, env => do
    let code ← owned e.type (← exp env e)
    let code ← standing at_ do assign env (← storageOf d) code
    return .goes (.seq code) env
  | .block body, env => do (← stms types body env).block env (← changedBy types env body)
  | .if_ c known yes no, env => do
    let cond ← kept env c
    if let some b := known then
      let changed ← changedBy types env (if b then yes else no)
      let way ← if b then stms types yes env else stms types no env
      return ← (Part.goes (.seq cond) env).before (way.block · changed)
    let changed ← changedBy types env (yes ++ no)
    let yes ← stms types yes env
    let no ← stms types no env
    let ways (last : List CoreE.Expr → CoreE.Expr) : M CoreE.Expr := do
      let last (env : Locals) : M CoreE.Expr := return last (← env.exprs (changed.map (·.1)))
      return branch (looked cond) (enclosed (← yes.ending last)) (enclosed (← no.ending last))
    if yes matches .ends _ && no matches .ends _ then return .ends (← ways .values)
    -- Only a parameter takes a holding over that was there before the ways part.
    if changed.any (holds ·.2.type) then
      let after ← label "after"
      return ← meeting env changed after [] (← ways (.jump after))
    let (env, ys) ← renamed env changed
    return .goes (giving ys (← ways .values)) env
  | s@(.while_ c known body), env => do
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
  | .return_ (some e), env => return .ends (.ret [← kept env e])

def stms (types : List Var) : List Stm → Locals → M Part
  | [], env => return .goes id env
  | s :: ss, env => do (← stm types s env).before fun env => stms types ss env

end

end Front.Build.Emit
