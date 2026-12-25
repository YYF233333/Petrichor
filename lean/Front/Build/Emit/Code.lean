import Front.Build.Emit.Rows

/-
The code of a body in Core-E.

- A value with a holding is either made by its code, or only lent: a literal, a local, the content
  of a slot. A place that keeps it takes a copy of a lent one (§8.2.1).
- What a statement makes and nobody keeps goes at its end (§4.3.1), so each has a `scope`.
- A local is a name for a value that never changes. Assigning it gives another name, and where
  ways of the program meet, what they have assigned comes as results or parameters.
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
      return (.var x :: as, fun e => .let_ [x] code (k e))

def branch (cond yes no : CoreE.Expr) : CoreE.Expr := .case cond [("false", [], no), ("true", [], yes)]

/-- A `case` looks at a variable. So where `e`, a `bool`, ends with a literal, it is made one. -/
def looked (e : CoreE.Expr) : CoreE.Expr :=
  if ends e then .op (.prim .eqBool) [e, .atom (.lit (.bool true))] .none else e
where
  ends : CoreE.Expr → Bool
    | .atom (.lit _) => true
    | .seq _ e | .let_ _ _ e | .scope _ e => ends e
    | _ => false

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
  | .if_ _ yes no => assignedAll yes ++ assignedAll no
  | .while_ _ body => assignedAll body
  | _ => []

def assignedAll : List Stm → List VarId
  | [] => []
  | s :: ss => assigned s ++ assignedAll ss

end

mutual

/-- A `break` in the statement leaves the loop around it. -/
def breaks : Stm → Bool
  | .break_ => true
  | .if_ _ yes no => anyBreaks yes || anyBreaks no
  | _ => false

def anyBreaks : List Stm → Bool
  | [] => false
  | s :: ss => breaks s || anyBreaks ss

end

/-- The locals that are there before `ss` and that `ss` assign. One whose value carries a holding
has its place among the other holdings, which only a parameter `at` it takes over. -/
def changedBy (types : List Var) (env : Locals) (ss : List Stm) : M (List (VarId × Var)) :=
  ((assignedAll ss).eraseDups.filter fun x => env.vars.any (·.1 == x)).mapM fun x => do
    let some v := types[x]? | stop "a local is assigned that is not declared"
    if holds v.type then stop "assigning a value of this type to a local inside of `if` or a loop is not supported yet"
    return (x, v)

/-- Another name for the local `x`. -/
def freshLocal (types : List Var) (x : VarId) : M EVar := do
  let some v := types[x]? | stop "a local is assigned that is not declared"
  fresh v.name

/-- `x` stands for the value of `e` from here on. A literal or another local needs no name. -/
def bindLocal (types : List Var) (x : VarId) (e : Exp) (env : Locals) (rest : Locals → M CoreE.Expr) : M CoreE.Expr := do
  let code ← kept env e
  if let .atom a := code then return ← rest (env.set x a)
  let y ← freshLocal types x
  return .let_ [y] (if e.type = .builtin .bool then looked code else code) (← rest (env.set x (.var y)))

/-- `x` gets another value, which takes the place of the old one among the holdings. -/
def replaceLocal (types : List Var) (x : VarId) (e : Exp) (env : Locals) (rest : Locals → M CoreE.Expr) : M CoreE.Expr := do
  let .var old ← env.atom x | stop "a local with such a value has no name"
  let y ← freshLocal types x
  let code ← kept env e
  return .let_ [y] (.replace old code) (← rest (env.set x (.var y)))

/-- The slot `s` of `self` gets the value of `code`, which is its own. The old one goes then. -/
def assign (env : Locals) (s : UInt32) (code : CoreE.Expr) : M CoreE.Expr := do
  return .scope "s" (.seq (.op (.swapIn s) [.atom (.var env.self), code] (← here)) (.values []))

def leave (env : Locals) (to : Loop → Label) : M CoreE.Expr := do
  let some loop := env.loop | stop "a jump out of no loop"
  return .jump (to loop) (← env.exprs loop.carries)

mutual

/-- The code of the statement, with `rest` behind it. -/
def stm (types : List Var) : Stm → Locals → (rest : Locals → M CoreE.Expr) → M CoreE.Expr
  | .run e, env, rest => do
    let v ← exp env e
    let code := if e.type = .void then v.code else .seq v.code (.values [])
    return .seq (enclosed code) (← rest env)
  | .bind x e, env, rest => bindLocal types x e env rest
  | .set x e, env, rest => if holds e.type then replaceLocal types x e env rest else bindLocal types x e env rest
  | .store at_ d e, env, rest => do
    let code ← owned e.type (← exp env e)
    let code ← standing at_ do assign env (← storageOf d) code
    return .seq code (← rest env)
  | .if_ c yes no, env, rest => do
    let changed ← changedBy types env (yes ++ no)
    let xs := changed.map (·.1)
    let cond ← kept env c
    -- A way that is never taken is not written: the code behind it can lack a value.
    if let .atom (.lit (.bool b)) := cond then
      let taken (inner : Locals) := rest { env with vars := env.vars.map fun (x, a) => (x, (inner.vars.lookup x).getD a) }
      return ← if b then stms types yes env taken else stms types no env taken
    let yes ← stms types yes env fun inner => return .values (← inner.exprs xs)
    let no ← stms types no env fun inner => return .values (← inner.exprs xs)
    let code := branch (looked cond) (enclosed yes) (enclosed no)
    if xs.isEmpty then return .seq code (← rest env)
    let ys ← changed.mapM fun (_, v) => fresh v.name
    return .let_ ys code (← rest (env.sets xs ys))
  | .while_ c body, env, rest => do
    let changed ← changedBy types env body
    let xs := changed.map (·.1)
    let loop : Loop := { again := ← label "again", out := ← label "out", carries := xs }
    let ys ← changed.mapM fun (_, v) => fresh v.name
    let inner := { env.sets xs ys with loop := some loop }
    let cond ← kept inner c
    let round ← stms types body inner (leave · Loop.again)
    let always := cond matches .atom (.lit (.bool true))
    let round ← if always then pure (enclosed round)
      else return branch (looked cond) (enclosed round) (← leave inner Loop.out)
    let params (ys : List EVar) : M (List CoreE.JParam) :=
      (changed.zip ys).mapM fun ((_, v), y) => return (y, ← coreType v.type, .none)
    -- Without a way out, no code runs behind the loop.
    let out ← if always && !anyBreaks body then pure [] else do
      let zs ← changed.mapM fun (_, v) => fresh v.name
      pure [(loop.out, ← params zs, CoreE.Expr.values (zs.map (.atom <| .var ·)))]
    let code := CoreE.Expr.join ((loop.again, ← params ys, round) :: out) (.jump loop.again (← env.exprs xs))
    if xs.isEmpty then return .seq code (← rest env)
    let now ← changed.mapM fun (_, v) => fresh v.name
    return .let_ now code (← rest (env.sets xs now))
  | .break_, env, _ => leave env Loop.out
  | .continue_, env, _ => leave env Loop.again
  | .return_ none, _, _ => return .ret []
  | .return_ (some e), env, _ => return .ret [← kept env e]

def stms (types : List Var) : List Stm → Locals → (rest : Locals → M CoreE.Expr) → M CoreE.Expr
  | [], env, rest => rest env
  | s :: ss, env, rest => stm types s env fun env => stms types ss env rest

end

end Front.Build.Emit
