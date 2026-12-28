module

public import Front.Build.Emit.Calls
public import Front.Build.Emit.Operation

public section

/-
The values that the code of a body works with, and the operations that the checker has chosen on them.

A value with a holding is either made by its code, or only lent: a literal, a local, the content
of a slot. A place that keeps it takes a copy of a lent one (§8.2.1).

What an expression makes on its way stays to the end of the statement (§4.3.1 point 1). So a value that somebody
takes, a parameter or a member, is not handed over: it stays here by a name (`told`), and who takes it gets a copy. Only
where nothing can tell when it goes, as with a text, the value itself goes there.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types
open CoreE (EVar Label)

def fresh (name : String) : M EVar := do
  let s ← get
  set { s with vars := if s.free < s.vars.size then s.vars else s.vars.push name, free := s.free + 1, top := max s.top (s.free + 1) }
  return .ofNat s.free

def label (name : String) : M Label := do
  let s ← get
  set { s with labels := s.labels.push name }
  return .ofNat s.labels.size

/-- Names that hold something up to the end of the statement, with their types, in the order in which they came. A way that
ends before the statement does has to hand them on (`Handing`). -/
abbrev Temps := List (EVar × Ty)

/-- What is done before a value is there, in this order. -/
structure Steps where
  /-- Each with the names of what it gives. -/
  codes : List (List EVar × CoreE.Expr) := []
  temps : Temps := []

instance : Append Steps := ⟨fun a b => { codes := a.codes ++ b.codes, temps := a.temps ++ b.temps }⟩

def Steps.all (ss : List Steps) : Steps := { codes := ss.flatMap (·.codes), temps := ss.flatMap (·.temps) }

/-- `rest` behind `code`, whose values have the names `ys` there. -/
def giving (ys : List EVar) (code rest : CoreE.Expr) : CoreE.Expr :=
  if ys.isEmpty then .seq code rest else .let_ ys code rest

/-- The code of the steps, and behind them the rest. -/
instance : CoeFun Steps fun _ => CoreE.Expr → CoreE.Expr :=
  ⟨fun s rest => s.codes.foldr (fun (ys, code) rest => giving ys code rest) rest⟩

structure Val where
  steps : Steps := {}
  code  : CoreE.Expr
  lent  : Bool := false

def Val.lit (l : CoreK.Lit) : Val := { code := .atom (.lit l), lent := true }

/-- What the name `a` stands for, which keeps it. -/
def Val.named (a : CoreK.Atom) : Val := { code := .atom a, lent := true }

def Val.behind (v : Val) (steps : Steps) : Val := { v with steps := steps ++ v.steps }

/-- What stands in `e` goes at its end, but for its value. -/
def enclosed : CoreE.Expr → CoreE.Expr
  | .atom a => .atom a
  | e => .scope "s" e

/-- The whole code of `v`, a `t`, for a place that keeps the value. -/
def owned (t : Ty) (v : Val) : M CoreE.Expr := do
  if v.lent && (← owns t) then
    let (copy, _) ← request { types := [("T", ← coreType t)] } "value.copy"
    return v.steps (.op (.ask copy) [v.code] (← here))
  else return v.steps v.code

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

/-! ## Names -/

/-- A name for `v`, once what comes before it is done. What `v` holds goes with the name. -/
def Val.name (v : Val) : M (CoreK.Atom × Steps) := do
  if let .atom a := v.code then return (a, v.steps)
  let x ← fresh "t"
  return (.var x, v.steps ++ { codes := [([x], looked v.code)] })

/-- Works `vs` out, one after the other, before the code that has their names. What they hold goes with these. -/
def named : List Val → M (List CoreK.Atom × Steps)
  | [] => return ([], {})
  | v :: vs => do
    let (a, steps) ← v.name
    let (as, more) ← named vs
    return (a :: as, steps ++ more)

/-- Letting a `t` go runs no code of the program, as it ends no object. So nobody can tell when it goes. -/
def quiet : Ty → M Bool
  | .option t | .array t => quiet t
  | .result t e | .dict t e => return (← quiet t) && (← quiet e)
  | .builtin b => return !(b matches .bareArray | .bareDict | .bareCallable | .bareSignal)
  | t => return !(← owns t)

/-- `v`, a `t`, by a name. Where nobody else holds it, it stays to the end of the statement, and is only lent from here
on. One that is `quiet` is not: that can be handed over, once. -/
def told (t : Ty) (v : Val) : M Val := do
  let (a, steps) ← v.name
  let own := !v.lent && (← owns t)
  match a, own && !(← quiet t) with
  | .var x, true => return { steps := steps ++ { temps := [(x, t)] }, code := .atom a, lent := true }
  | _, _ => return { steps, code := .atom a, lent := !own }

/-- The same of each of `vs`, one after the other. What comes before them stands apart. -/
def toldAll (ts : List Ty) (vs : List Val) : M (List Val × Steps) := do
  let vs ← (ts.zip vs).mapM fun (t, v) => told t v
  return (vs.map fun v => { v with steps := {} }, .all (vs.map (·.steps)))

/-- Each of `vs` by a name, one after the other, for an operation that takes them over (`Op.handsOver`): what nobody else holds
goes with the name to where that is used, once. What comes before them stands apart. -/
def handedOver (vs : List Val) : M (List Val × Steps) := do
  let vs ← vs.mapM fun v => do
    let (a, steps) ← v.name
    return (({ code := .atom a, lent := v.lent } : Val), steps)
  return (vs.map (·.1), .all (vs.map (·.2)))

/-- What `v` does, a `t` that nobody wants. -/
def Val.aside (v : Val) (t : Ty) : M Steps := do
  if !v.lent && !(← quiet t) then return (← told t v).steps
  match v.code with
  | .atom _ => return v.steps
  | code => return v.steps ++ { codes := [([], code)] }

/-! ## Two ways

What a way has made does not end with it, but with the statement (§4.3.1 point 1). The code behind two ways has to find the
same there, whichever was taken. So each hands on what it has made, and `None` in the places of the other one. -/

/-- How one of two ways hands on what both have made for the rest of the statement. -/
structure Handing where
  /-- First, a place for each value, in the same order on both ways. -/
  places : Steps := {}
  /-- Last, each value of this way goes to its place. -/
  moves  : Steps := {}
  /-- What stands in the places then. -/
  out    : List CoreE.Expr := []

/-- The type of the place for a `t`, which can be empty. -/
def placeOf (t : Ty) : Ty := if t matches .option _ then t else .option t

/-- Both ways of `yes` and `no`, and what comes out behind them. -/
def handing (yes no : Temps) : M (Handing × Handing × Temps) := do
  let way (side : Bool) : M Handing := do
    let mut h : Handing := {}
    for ((a, t), mine) in yes.map (·, true) ++ no.map (·, false) do
      let to ← coreType (placeOf t)
      let x ← fresh "none"
      h := { h with places := h.places ++ { codes := [([x], .op (.make to "None") [] .none)] } }
      if mine == side then
        let there := CoreE.Expr.atom (.var a)
        let there := if t matches .option _ then there else .op (.make to "Some") [there] .none
        let y ← fresh "t"
        h := { h with moves := h.moves ++ { codes := [([y], .replace x there)] }, out := h.out ++ [.atom (.var y)] }
      else h := { h with out := h.out ++ [.atom (.var x)] }
    return h
  return (← way true, ← way false, ← (yes ++ no).mapM fun (_, t) => return (← fresh "t", placeOf t))

/-- `yes` or `no`, both a `t`, as the `bool` `c` says. -/
def chosen (c : Val) (t : Ty) (yes no : Val) : M Val := do
  let (onYes, onNo, temps) ← handing yes.steps.temps no.steps.temps
  if temps.isEmpty then
    return { steps := c.steps, code := branch (looked c.code) (enclosed (← owned t yes)) (enclosed (← owned t no)) }
  let way (v : Val) (h : Handing) : M CoreE.Expr := do
    let code ← owned t { v with steps := {} }
    if t = .void then return enclosed ((h.places ++ v.steps ++ { codes := [([], code)] } ++ h.moves) (.values h.out))
    let (r, value) ← Val.name { steps := v.steps, code }
    return enclosed ((h.places ++ value ++ h.moves) (.values (h.out ++ [.atom r])))
  let code := branch (looked c.code) (← way yes onYes) (← way no onNo)
  let names := temps.map (·.1)
  if t = .void then return { steps := c.steps ++ { codes := [(names, code)], temps }, code := .values [] }
  let r ← fresh "t"
  return { steps := c.steps ++ { codes := [(names ++ [r], code)], temps }, code := .atom (.var r) }

/-- `code` as a value of the type `t`, which is above its own: the same value (§2.6.2 point 3). -/
def viewed (t : CoreK.TyId) (code : CoreE.Expr) : M CoreE.Expr := do
  match code with
  | .atom (.var _) => return .op (.view t) [code] .none
  | _ => do
    let x ← fresh "t"
    return .let_ [x] code (.op (.view t) [.atom (.var x)] .none)

/-- Raises the program error `kind`. Nothing gets behind it. -/
def failed (kind : String) (message : Option CoreE.Expr := none) : M CoreE.Expr := do
  let loc ← here
  return .op (.ask (← raises kind message.isSome)) (.atom (.lit (.loc loc)) :: message.toList) loc

/-! ## Operations -/

/-- The operands of one operation, each with its type and whether the operation keeps it, and what comes before them.
Each stands where it is used, unless it stays to the end of the statement, or something comes before one behind it. -/
def operands : List (Ty × Bool × Val) → M (List CoreE.Expr × Steps)
  | [] => return ([], {})
  | (t, keeps, v) :: more => do
    let v ← if keeps then pure { v with code := ← owned t { v with steps := {} } }
      else if !v.lent && !(← quiet t) then told t v
      else pure v
    let (es, later) ← operands more
    if later.codes.isEmpty then return (v.code :: es, v.steps)
    let (a, steps) ← v.name
    return (.atom a :: es, steps ++ later)

/-- The code of the operation `o` on `vs`, which have the types `ps` and are evaluated in this order. It gives a `t`. -/
def perform (ctx : EVar) (o : Operation) (ps : List Ty) (t : Ty) (vs : List Val) : M Val := do
  let loc ← here
  let (es, steps) ← operands ((ps.zip vs).zipIdx.map fun ((p, v), i) => (p, o.takes.contains i, v))
  let code ← match o.op, es with
    | .view to, [e] => viewed to e
    | _, _ => do
      let all ← o.operands.mapM fun
        | .ctx => pure (.atom (.var ctx))
        | .site => pure (CoreE.Expr.atom (.lit (.loc loc)))
        | .type u => describe u
        | .lit l => pure (.atom (.lit l))
        | .arg i => match es[i]? with
          | some e => pure e
          | none => stop "an operation has too few operands"
      pure (.op o.op all loc)
  match o.result with
  | .own => return { steps, code }
  -- It can be used behind a step that lets others run.
  | .lent => return { steps, code := ← owned t { code, lent := true } }
  | .old => return { steps, code := .seq code (.values []) }

/-- The arguments behind the function `vs[0]` as its `Args[G]`, if it has one. No type of the source stands for that. -/
def together (tfn : Ty) (ps : List Ty) (vs : List Val) : M (List Ty × List Val) := do
  let .func async req opt rest ret := tfn | return (ps, vs)
  let some all ← argsOf ⟨async, req, opt, rest, ret⟩ | return (ps, vs)
  let (es, steps) ← operands ((ps.zip (vs.drop 1)).map fun (p, v) => (p, true, v))
  return ([.void], vs.take 1 ++ [{ steps, code := .op (.make all s!"A{ps.length}") es .none }])

/-- Calls a function value `vs[0]` of type `tfn` on arguments `vs.tail` of types `ps`.
Pure-sync entries emit `func.call`, task bodies (`[.run]`) emit `func.call.run`, and
mixed `[.sync, .run]` entries bind operands once and branch on `ctx`. -/
def callValue (ctx : EVar) (tfn : Ty) (ps : List Ty) (t : Ty) (vs : List Val) : M Val := do
  let f ← coreType tfn
  let (ps, vs) ← together tfn ps vs
  let ctxs := (← read).ctxs
  if ctxs == [.sync] then
    return ← perform ctx (← invoke f false) (tfn :: ps) t vs
  if ctxs == [.run] then
    return ← perform ctx (← invoke f true) (tfn :: ps) t vs
  let syncOp ← invoke f false
  let runOp ← invoke f true
  let (es, steps) ← operands (((tfn :: ps).zip vs).zipIdx.map fun ((p, v), i) => (p, syncOp.takes.contains i, v))
  let mut pre : Steps := steps
  let mut atoms : List CoreE.Expr := []
  for e in es do
    match e with
    | .atom a => atoms := atoms ++ [.atom a]
    | _ =>
      let x ← fresh "a"
      pre := pre ++ { codes := [([x], e)] }
      atoms := atoms ++ [.atom (.var x)]
  discard <| type (.named "int" #[])
  let taskTy ← type (.named "Task" #[])
  discard <| type (.borrow taskTy)
  let loc ← here
  let i ← fresh "sync"
  let task ← fresh "run"
  let call (o : Operation) : CoreE.Expr := .op o.op (.atom (.var ctx) :: atoms) loc
  let code := CoreE.Expr.case (.atom (.var ctx)) [
    (CoreK.ExecCtx.sync.tag, [i], call syncOp),
    (CoreK.ExecCtx.run.tag, [task], call runOp)]
  return { steps := pre, code }

/-- The form only puts its one operand under another type, or into an `Option` or a `Result`. What holds the operand goes
on doing so in the new value (§4.3.1 point 1). -/
def wraps {Γ : List Ty} {t : Ty} : Check.Form Γ t → Bool
  | .arg .. => true
  | .number e | .openEnum e => wraps e
  | .row r (.cons e .nil) => [`view, `Some, `Ok, `Err].contains r.name && wraps e
  | _ => false

section
variable (ctx : EVar)

mutual

/-- What the form gives, where `env` stands for the types `Γ`. A form that uses an operand once can be given it for good. -/
def form {Γ : List Ty} {t : Ty} : Check.Form Γ t → Array Val → M Val
  | .arg i _, env => match env[i]? with
    | some v => return v
    | none => stop "an operation has too few operands"
  | .initial d args, _ => do
    let field ← if args.isEmpty then pure d else do
      let some f := (← read).checked.classes.at_? d args
        | lacking d args "a struct with these type arguments is not supported yet"
      pure f
    return { code := .op (← called (.init field)) [.atom (.var ctx)] (← here) }
  | .closedEnum _ n, _ => do
    let ty ← coreType t
    let p := (← get).sigma
    let some name := p.nameOf ty | stop "a closed enum has no name"
    let some (.enum _ _ cases) := p.typeDecls.find? (·.name == name) | stop s!"{name} has no enum declaration"
    let some (tag, _) := cases.find? (·.2 == n) | stop s!"{name} has no case numbered {n}"
    return { code := .op (.make ty tag) [] .none }
  | .int n, _ => return .lit (.int n)
  | .bool b, _ => return .lit (.bool b)
  | .float x, _ => return .lit (.float x)
  | .text s k, _ => return .lit (match k with | .string => .str s | .name => .name s | .path => .path s)
  | .row (ps := ps) r es, env => do
    let vs ← forms es env
    if r.name == `task.wait || r.name == `signal.wait || r.name == `signal.wait_raw then
      let [v] := vs | stop "a wait needs one operand"
      let delivered := match ps with
        | [.signal _ args] => Check.payload args
        | _ => t
      let result ← if delivered == .void then type (.tuple #[]) else coreType delivered
      let (i, _) ← request { types := [("P", result), ("R", result)] } r.name.toString
      let answer ← type (.named "Answer" #[result])
      if (← get).sigma.owns answer then letsGo answer
      let loc ← here
      let x ← fresh "result"
      let e ← fresh "error"
      let ok ← if delivered == t then pure (if t == .void then CoreE.Expr.values [] else .atom (.var x))
        else do
          let .record _ parts := t | stop "a signal gives no record"
          let ys ← parts.mapM fun _ => fresh "field"
          let make := CoreE.Expr.op (.make (← coreType t) "") (ys.map fun y => .atom (.var y)) loc
          pure (.case (.atom (.var x)) [("fields", ys, make)])
      let wait := CoreE.Expr.await (.op (.ask i) [v.code] loc) loc
      return { steps := v.steps, code := .case wait [("ok", [x], ok), ("fault", [e], .fail loc (.atom (.var e)))] }
    if r.name == `func.call then
      let f :: rest := ps | stop "a call has no function"
      return ← callValue ctx f rest t vs
    perform ctx (← operation r.name ps t) ps t vs
  | .call (ps := ps) f es, env => do
    let tfn := Ty.mkFunc false ps [] none t
    let fn ← form f env
    let args ← forms es env
    callValue ctx tfn ps t (fn :: args)
  | .case (s := s) e _ arms, env => do
    let v ← form e env
    if s = .builtin .bool then return { steps := v.steps, code := .case (looked v.code) (← formArms arms env) }
    -- The arms are lent what they take out, so `e` is only lent to the `case` too.
    let v ← told s v
    let on := if ← owns s then CoreE.Expr.op .borrow [v.code] .none else v.code
    return { steps := v.steps, code := .case on (← formArms arms env) }
  | .seq (s := s) a b, env => do
    let first ← (← form a env).aside s
    return (← form b env).behind first
  | .scope body, env => do
    return { code := .scope "s" (← owned t (← form body env)) }
  | .loop (state := ts) start more next result, env => do
    let again ← label "again"
    let params : List CoreE.JParam ← ts.mapM fun u => do
      if ← owns u then stop "a holding carried by a library loop is not supported yet"
      return (← fresh "state", ← coreType u, .none)
    let inside := env ++ params.toArray.map fun p => Val.named (.var p.1)
    let jump (vs : List Val) : M CoreE.Expr := do
      let args ← (ts.zip vs).mapM fun (u, v) => return enclosed (← owned u v)
      return .jump again args
    let test ← owned (.builtin .bool) (← form more inside)
    let step ← jump (← forms next inside)
    let done ← owned t (← form result inside)
    let body := branch (looked (enclosed test)) (enclosed step) (enclosed done)
    return { code := .join [(again, params, body)] (← jump (← forms start env)) }
  | .keep (s := s) a b, env => do
    let v ← form a env
    let (x, steps) ← v.name
    let result ← form b (env.push (.named x))
    -- A new container is lent to each insertion. When it is the result of
    -- the whole form, its owner passes to the caller as well.
    if let .atom y := result.code then
      if x == y then return ({ result with lent := v.lent } : Val).behind steps
    let saved ← told s { v with code := .atom x, steps }
    return result.behind saved.steps
  | .on (Δ := Δ) es f, env => do
    let (xs, steps) ← toldAll Δ (← forms es env)
    return (← form f (xs.toArray.map fun x => { x with lent := true })).behind steps
  | .number e, env | .openEnum e, env => form e env
  | .unit, _ => return { code := .values [] }

def forms {Γ ts : List Ty} : Check.Forms Γ ts → Array Val → M (List Val)
  | .nil, _ => return []
  | .cons e es, env => do
    let v ← form e env
    return v :: (← forms es env)

/-- The arms of a `case`, which have what they take out behind `env`. Each gives a value of its own. -/
def formArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : Check.FormArms Γ tags t → Array Val →
    M (List (String × List EVar × CoreE.Expr))
  | .nil, _ => return []
  | .cons (tag := tag) (ps := ps) e more, env => do
    let xs ← ps.mapM fun _ => fresh "x"
    let e ← owned t (← form e (env ++ xs.toArray.map fun x => .named (.var x)))
    return (tag, xs, enclosed e) :: (← formArms more env)
  | .raise (tag := tag) (ps := ps) kind more, env => do
    let xs ← ps.mapM fun _ => fresh "x"
    return (tag, xs, ← failed kind) :: (← formArms more env)
  | .raiseWith (tag := tag) (ps := ps) kind text more, env => do
    let xs ← ps.mapM fun _ => fresh "x"
    let v ← form text (env ++ xs.toArray.map fun x => .named (.var x))
    return (tag, xs, enclosed (v.steps (← failed kind (some v.code)))) :: (← formArms more env)

end

end

/-! ## Containers that are written out

All the parts are evaluated before the container takes any of them over, and where one fails, those before it go one after the
other, the last one first (§4.1.1 point 1, §4.3.1 point 1). Each step has to say what it would let go, so parts that wait side
by side would take code by the cube of their number.

- Where nobody can tell when a part goes or gets into the container, it does so at once.
- Of the others, every `abreast` wait in one tuple, and so do these again. A tuple lets its fields go in the same order
  (§4.3.1 point 4). -/

/-- `e` before a conversion to a type that hides what is in it. -/
def bared : Exp → Exp
  | .op _ { gives := .variant, handsOver := true, .. } [e] | .op _ { gives := .builtin _, handsOver := true, .. } [e] => bared e
  | e => e

mutual

/-- `quiet` of the value of `e`, whose type can hide what is in it. -/
def quietly : Exp → M Bool
  | .filled _ _ es => allQuietly es
  | .op _ { gives := .variant, handsOver := true, .. } [e] | .op _ { gives := .builtin _, handsOver := true, .. } [e] => quietly e
  | e => quiet e.type

def allQuietly : List Exp → M Bool
  | [] => return true
  | e :: es => return (← quietly e) && (← allQuietly es)

end

/-- The value of `e` is a number, a text or the like: a dictionary can always take it for a key, and it is the same then. -/
def fixed (e : Exp) : M Bool := do
  match (bared e).type with
  | .builtin b => return !(b matches .bareArray | .bareDict | .bareCallable | .bareSignal) && b.elem?.isNone
  | .enum_ e args => return !(← owns (.enum_ e args))
  | _ => return false

/-- Nobody can tell whether a container takes over the values `es` of a part before what comes behind them. A reference to an
object that nobody counts can still lose the object. -/
def plain (es : List Exp) : M Bool := do
  if es.any fun e => Check.Builtin.Host.isObject (bared e).type.peel.2 then return false
  return (← allQuietly es) && (← es.dropLast.allM fixed)

/-- `xs` in turn, `n` in each group. -/
def groups {α : Type} (n : Nat) (xs : List α) : List (List α) := go xs (n - 1) []
where
  go : List α → Nat → List α → List (List α)
    | [], _, now => if now.isEmpty then [] else [now.reverse]
    | x :: xs, 0, now => (x :: now).reverse :: go xs (n - 1) []
    | x :: xs, room + 1, now => go xs room (x :: now)

/-- `v`, a `t`, which lets go of what else it has made as soon as it is there, if nobody can tell. -/
def apart (t : Ty) (v : Val) : M Val := do
  if v.steps.codes.isEmpty && v.code matches .atom _ || !v.steps.temps.isEmpty then return v
  return { code := enclosed (← owned t v) }

/-- What `make` says, given the steps of `act` to put them into a scope. Then what comes next in the same container can have
their names. If something of them has to stay to the end of the statement, they come before it instead. -/
def closing {α β : Type} (act : M (α × Steps)) (make : α → Steps → M (β × Steps)) : M (β × Steps) := do
  let { free, top, .. } ← getModify ({ · with top := 0 })
  let (x, steps) ← act
  modify fun s => { s with top := max s.top top }
  if steps.temps.isEmpty then
    modify ({ · with free })
    make x steps
  else
    let (y, more) ← make x {}
    return (y, steps ++ more)

/-- `e` behind the steps, whose names nothing else has. -/
def Steps.around (s : Steps) (e : CoreE.Expr) : CoreE.Expr := if s.codes.isEmpty then e else .scope "s" (s e)

def abreast : Nat := 8

/-- Values that wait for their container. -/
structure Waiting where
  /-- What has got a name for this, with the types. -/
  fields : List (CoreK.TyId × EVar)
  /-- Puts them into the container, where the fields have these names. -/
  put    : CoreK.Atom → List EVar → M Steps

section
variable (ctx : EVar) {part : List Ty} {t : Ty} (f : Check.Filling part t)

/-- Puts the values of one part into `box`. -/
def putPart (box : CoreK.Atom) (vs : List Val) : M Steps := do
  let steps ← (← form ctx f.put (Val.named box :: vs).toArray).aside f.last
  return { codes := [([], enclosed (steps (.values [])))] }

/-- The values of one part, by names. -/
def values (es : List (Exp × M Val)) : M (List (Ty × Val) × Steps) := do
  let (vs, steps) ← handedOver (← es.mapM fun (e, v) => do apart e.type (← v))
  return ((es.map (·.1.type)).zip vs, steps)

def waiting (es : List (Exp × M Val)) : M (Waiting × Steps) := do
  let (vs, steps) ← values es
  let fields ← vs.filterMapM fun
    | (t, { code := .atom (.var x), lent := false, .. }) => return some (← coreType t, x)
    | _ => return none
  let put box ys := putPart ctx f box ((vs.foldl (init := (#[], ys)) fun (all, ys) (_, v) =>
    match v, ys with
    | { code := .atom (.var _), lent := false, .. }, y :: ys => (all.push { v with code := .atom (.var y) }, ys)
    | _, _ => (all.push v, ys)).1.toList)
  return ({ fields, put }, steps)

def putAll (ws : List Waiting) (box : CoreK.Atom) (names : List EVar) : M Steps := do
  let mut steps := #[]
  let mut left := names
  for w in ws do
    steps := steps.push (← w.put box (left.take w.fields.length))
    left := left.drop w.fields.length
  return .all steps.toList

/-- What `ws` give, as one value: a tuple if it is several. -/
def bundled (ws : List (M (Waiting × Steps))) : M (Waiting × Steps) :=
  let act : M (List Waiting × Steps) := do
    let ws ← ws.mapM id
    return (ws.map (·.1), .all (ws.map (·.2)))
  closing act fun ws steps => do
    let fields := ws.flatMap (·.fields)
    let rest : Waiting := { fields, put := putAll ws }
    match fields with
    | [] => return (rest, if steps.codes.isEmpty then {} else { codes := [([], steps.around (.values []))] })
    | [(t, y)] =>
      if steps.codes.isEmpty then return (rest, {})
      let x ← fresh "part"
      return ({ rest with fields := [(t, x)] }, { codes := [([x], steps.around (.atom (.var y)))] })
    | _ =>
      let all ← type (.tuple (fields.map (·.1)).toArray)
      if (← get).sigma.owns all then letsGo all
      let x ← fresh "parts"
      let make := CoreE.Expr.op (.make all "") (fields.map fun (_, y) => .atom (.var y)) .none
      let put box (names : List EVar) := do
        let act : M (List EVar × Steps) := do
          let ys ← fields.mapM fun _ => fresh "part"
          return (ys, ← putAll ws box ys)
        let on := CoreE.Expr.atom (.var (names.headD x))
        return (← closing act fun ys steps => return ((), { codes := [([], .case on [("fields", ys, steps (.values []))])] })).2
      return ({ fields := [(all, x)], put }, { codes := [([x], steps.around make)] })

/-- No more than `abreast` of them. -/
def gathered : (fuel : Nat) → List (M (Waiting × Steps)) → List (M (Waiting × Steps))
  | 0, ws => ws
  | fuel + 1, ws => if ws.length ≤ abreast then ws else gathered fuel ((groups abreast ws).map bundled)

/-- The container with the values `es`. -/
def container (es : List (Exp × M Val)) : M Val := do
  let parts := groups part.length es
  let new := do return (← (← form ctx f.new #[]).name : CoreK.Atom × Steps)
  let done (box : CoreK.Atom) (steps : Steps) := do
    -- A name that is given from here on can stand around the container.
    modify fun s => { s with free := max s.free s.top }
    return (← form ctx f.done #[{ code := .atom box }]).behind steps
  if ← parts.allM (plain <| ·.map (·.1)) then
    let (box, made) ← new
    let steps ← parts.mapM fun p => do
      let act : M (Unit × Steps) := do
        let (vs, steps) ← values p
        return ((), steps ++ (← putPart ctx f box (vs.map (·.2))))
      return (← closing act fun _ steps => return ((), { codes := [([], steps.around (.values []))] })).2
    done box (made ++ .all steps)
  else
    let ws ← (gathered parts.length (parts.map (waiting ctx f))).mapM id
    let (box, made) ← new
    let puts ← ws.mapM fun (w, _) => w.put box (w.fields.map (·.2))
    done box (.all (ws.map (·.2)) ++ made ++ .all puts)

end

/-- `v` by the operation that the check has chosen, or as it is. It is there for good and goes into the result. -/
def adapted (ctx : CoreE.EVar) (o : Option Op) (v : Val) : M CoreE.Expr := do
  match o with
  | none => return v.code
  | some o => owned o.gives (← form ctx o.form #[v])

end Front.Build.Emit
