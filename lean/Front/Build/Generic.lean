module

public import Front.Build.Emit.Rows
public import Front.Check.Program.Contract

public section

/-
Generic classes and functions (§2.7.3).

The check looks at a generic body once, by the constraints of its type parameters. What it has chosen there holds for all
type arguments: here they only take the places of the parameters, all at once. So no operation, member or conversion is
chosen again. An operation whose types do not fit together then is an error of the compiler, and gives `none`.

- `body` is the code of an instance.
- `expanded` lists the instances that a project needs, those that one brings with it included. A class with type arguments is
  then a class like any other, in the script of the generic one. So each has its own static variables (§2.7.3 point 3).
-/

namespace Front.Build.Generic
open Front.Check.Program
open Types

/-! ## Type arguments in the code -/

private def cast? {Γ : List Ty} {t : Ty} (e : Check.Form Γ t) (u : Ty) : Option (Check.Form Γ u) :=
  if h : t = u then some (h ▸ e) else none

private def splits? : (t : Ty) → Option ((tags : List (String × List Ty)) × PLift (Check.Splits t tags))
  | .builtin .bool => some ⟨_, ⟨.bool⟩⟩
  | .option _ => some ⟨_, ⟨.option⟩⟩
  | .result _ _ => some ⟨_, ⟨.result⟩⟩
  | _ => none

section
variable (σ : Subst Unit)

private def tys (ts : List Ty) : List Ty := ts.map (Ty.subst σ)

mutual

/-- The same operation on operands of the types `Δ`, which gives a `u`: what those of `e` are with the type arguments. -/
def form {Γ : List Ty} {t : Ty} : Check.Form Γ t → (Δ : List Ty) → (u : Ty) → Option (Check.Form Δ u)
  | .arg i _, Δ, u => if h : Δ[i]? = some u then some (.arg i h) else none
  | .int n, _, u => cast? (.int n) u
  | .bool b, _, u => cast? (.bool b) u
  | .float x, _, u => cast? (.float x) u
  | .text s k, _, u => cast? (.text s k) u
  | .row (ps := ps) r es, Δ, u => do
    let es ← forms es Δ (tys σ ps)
    return .row ⟨r.name⟩ es
  | .call (ps := ps) f es, Δ, u => do
    let f ← form f Δ (Ty.mkFunc false (tys σ ps) [] none u)
    let es ← forms es Δ (tys σ ps)
    return .call f es
  | .case (s := s) e _ arms, Δ, u => do
    let ⟨tags, ⟨h⟩⟩ ← splits? (Ty.subst σ s)
    let e ← form e Δ (Ty.subst σ s)
    let arms ← formArms arms Δ tags u
    return .case e h arms
  | .seq (s := s) a b, Δ, u => do
    let a ← form a Δ (Ty.subst σ s)
    let b ← form b Δ u
    return .seq a b
  | .scope a, Δ, u => do
    let a ← form a Δ u
    return .scope a
  | .loop (state := ts) start more next result, Δ, u => do
    let start ← forms start Δ (tys σ ts)
    let more ← form more (Δ ++ tys σ ts) (.builtin .bool)
    let next ← forms next (Δ ++ tys σ ts) (tys σ ts)
    let result ← form result (Δ ++ tys σ ts) u
    return .loop start more next result
  | .keep (s := s) a b, Δ, u => do
    let a ← form a Δ (Ty.subst σ s)
    let b ← form b (Δ ++ [Ty.subst σ s]) u
    return .keep a b
  | .on (Δ := ts) es f, Δ, u => do
    let es ← forms es Δ (tys σ ts)
    let f ← form f (tys σ ts) u
    return .on es f
  | .closedEnum d n, _, u => cast? (.closedEnum d n) u
  | .number (o := o) (n := n) e, Δ, u => do
    let e ← form e Δ (.enum_ (.engine o n) [])
    cast? (.number e) u
  | .openEnum (o := o) (n := n) e, Δ, u => do
    let e ← form e Δ (.builtin .int)
    cast? (.openEnum (o := o) (n := n) e) u
  | .unit, _, u => cast? .unit u

def forms {Γ ts : List Ty} : Check.Forms Γ ts → (Δ us : List Ty) → Option (Check.Forms Δ us)
  | .nil, _, [] => some .nil
  | .cons e es, Δ, u :: us => do
    let e ← form e Δ u
    let es ← forms es Δ us
    return .cons e es
  | _, _, _ => none

def formArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : Check.FormArms Γ tags t →
    (Δ : List Ty) → (tags : List (String × List Ty)) → (u : Ty) → Option (Check.FormArms Δ tags u)
  | .nil, _, [], _ => some .nil
  | .cons e more, Δ, (_, ps) :: rest, u => do
    let e ← form e (Δ ++ ps) u
    let more ← formArms more Δ rest u
    return .cons e more
  | .raise kind more, Δ, (_, _) :: rest, u => do
    let more ← formArms more Δ rest u
    return .raise kind more
  | .raiseWith kind text more, Δ, (_, ps) :: rest, u => do
    let text ← form text (Δ ++ ps) (.builtin .string)
    let more ← formArms more Δ rest u
    return .raiseWith kind text more
  | _, _, _, _ => none

end

def op (o : Op) : Option Op := do
  if σ.isEmpty then return o
  let form ← form σ o.form (tys σ o.wants) (Ty.subst σ o.gives)
  return { form, method := o.method, handsOver := o.handsOver }

end

section
variable (cs : Classes) (σ : Subst Unit)

/-- What `d` is where its class has type arguments, of which `args` are the first. The others are left. -/
private def part (d : DeclId) (args : List Ty) : DeclId × List Ty :=
  match (cs.atArgs.getD d []).find? fun (as, _) => as.isPrefixOf args with
  | some (as, e) => (e, args.drop as.length)
  | none => (d, args)

def use (f : FuncUse) : FuncUse :=
  let (decl, typeArgs) := part cs f.decl (tys σ f.typeArgs)
  ⟨decl, typeArgs, f.sig.subst σ⟩

/-- The class `d` that declares `f`. -/
private def ownerOf (d : DeclId) (f : FuncUse) : DeclId := (part cs d (tys σ f.typeArgs)).1

private def field (f : ScriptField) : ScriptField :=
  let args := tys σ f.ownerArgs
  let (decl, ownerArgs) := part cs f.decl args
  { f with owner := (part cs f.owner args).1, decl, ownerArgs }

private def slot : Slot → Slot
  | .member f => .member (field cs σ f)
  | x => x

/-- The same for the closure in its function and for the entry that it becomes. -/
private def head (h : ClosureHead) : ClosureHead :=
  let args := tys σ h.typeArgs
  let (decl, typeArgs) := part cs h.decl args
  { h with
    cls := (part cs h.cls args).1, decl, typeArgs
    captures := h.captures.map fun c => { c with type := Ty.subst σ c.type }
    type := View.subst (σ.map fun (p, t) => (p, Ty.unnamed t)) h.type }

mutual

def exp : Exp → Option Exp
  | .const t v => some (.const (Ty.subst σ t) v)
  | .var x t => some (.var x (Ty.subst σ t))
  | .self at_ t => some (.self at_ (Ty.subst σ t))
  | .read at_ x t => return .read at_ (← cell x) (Ty.subst σ t)
  | .function at_ none owner f => some (.function at_ none (ownerOf cs σ owner f) (use cs σ f))
  | .function at_ (some on) owner f => return .function at_ (some (← recv on)) (ownerOf cs σ owner f) (use cs σ f)
  | .signal at_ on owner x t args =>
    let (owner, args) := part cs owner (tys σ args)
    return .signal at_ (← recv on) owner x (Ty.subst σ t) args
  | .closure at_ h es => return .closure at_ (head cs σ h) (← exps es)
  | .op at_ o es => return .op at_ (← op σ o) (← exps es)
  | .call at_ to es => return .call at_ (← target to) (← exps es)
  | .new at_ c es xs t =>
    let t := Ty.subst σ t
    let c := match t with | .cls _ args => (part cs c args).1 | _ => c
    return .new at_ c (← exps es) (← givens xs) t
  | .pick c a b t => return .pick (← exp c) (← exp a) (← exp b) (Ty.subst σ t)
  | .shown t e => return .shown (Ty.subst σ t) (← exp e)
  | .after a b => return .after (← exp a) (← exp b)

def recv : Recv → Option Recv
  | .self => some .self
  | .on e => return .on (← exp e)

def target : Target → Option Target
  | .dispatch on owner f => return .dispatch (← recv on) (ownerOf cs σ owner f) (use cs σ f)
  | .super owner f => some (.super (ownerOf cs σ owner f) (use cs σ f))
  | .static owner f => some (.static (ownerOf cs σ owner f) (use cs σ f))
  | .initial d t args =>
    let (d, args) := part cs d (tys σ args)
    some (.initial d (Ty.subst σ t) args)
  | .structMethod f none => some (.structMethod (use cs σ f) none)
  | .structMethod f (some on) => return .structMethod (use cs σ f) (some (← recv on))
  | .chosen on owner f => return .chosen (← recv on) (ownerOf cs σ owner f) (use cs σ f)

def cell : Cell → Option Cell
  | .of on x => return .of (← recv on) (slot cs σ x)
  | .static f => some (.static (field cs σ f))
  | .autoload x => some (.autoload x)
  | .singleton c => some (.singleton c)

def exps : List Exp → Option (List Exp)
  | [] => some []
  | e :: es => return (← exp e) :: (← exps es)

def givens : List Given → Option (List Given)
  | [] => some []
  | .mk at_ x e :: xs => return .mk at_ (slot cs σ x) (← exp e) :: (← givens xs)

end

private def trialStep : TrialStep → Option TrialStep
  | .test e => return .test (← exp cs σ e)
  | .split e tag parts => return .split (← exp cs σ e) tag parts
  | .bind x e candidate => return .bind x (← exp cs σ e) candidate

mutual

def stm : Stm → Option Stm
  | .run e => return .run (← exp cs σ e)
  | .bind x e => return .bind x (← exp cs σ e)
  | .set x e => return .set x (← exp cs σ e)
  | .store at_ to e => return .store at_ (← cell cs σ to) (← exp cs σ e)
  | .block ss => return .block (← stms ss)
  | .scope ss => return .scope (← stms ss)
  | .if_ c known yes no => return .if_ (← exp cs σ c) known (← stms yes) (← stms no)
  | .match_ x e as => return .match_ x (← exp cs σ e) (← arms as)
  | .while_ c known ss => return .while_ (← exp cs σ c) known (← stms ss)
  | .break_ => some .break_
  | .continue_ => some .continue_
  | .return_ none => some (.return_ none)
  | .return_ (some e) => return .return_ (some (← exp cs σ e))

def stms : List Stm → Option (List Stm)
  | [] => some []
  | s :: ss => return (← stm s) :: (← stms ss)

def arms : List (MatchArm Stm) → Option (List (MatchArm Stm))
  | [] => some []
  | a :: more => do
    let trials ← a.trials.mapM fun (t : List TrialStep) => t.mapM (trialStep cs σ)
    let guard ← match a.guard with
      | none => pure none
      | some (e, known) => pure (some (← exp cs σ e, known))
    let setup ← stms a.setup
    let body ← stms a.body
    let more ← arms more
    return { trials, full := a.full, setup, guard, views := a.views, body } :: more

end

private def vars (xs : List Var) : List Var := xs.map fun x => { x with type := Ty.subst σ x.type }

def body (b : Body) : Option Body := do
  let code ← match b.code with
    | .value e => pure (Code.value (← exp cs σ e))
    | .block t ss => pure (Code.block (Ty.subst σ t) (← stms cs σ ss))
  let closures ← b.closures.mapM fun k => do
    let body ← stms cs σ k.body
    return ({ head := head cs σ k.head, vars := vars σ k.vars, body } : Closure)
  return { b with vars := vars σ b.vars, code, closures }

def adapt (a : Adapt) : Option Adapt := do
  let params ← a.params.mapM turned
  let result ← turned a.result
  return { params, result }
where
  turned : Option Op → Option (Option Op)
    | none => some none
    | some o => some <$> op σ o

end

/-! ## What code needs of generic declarations -/

/-- A generic class, interface, struct or function and all its type arguments. -/
abbrev Need := DeclId × List Ty

mutual

/-- What a type names with type arguments. -/
private def classesIn : Ty → List Need
  | .cls (.script d) ts | .iface d ts | .struct_ d ts => (if ts.isEmpty then [] else [(d, ts)]) ++ classesInAll ts
  | .cls (.engine _) ts | .enum_ _ ts | .signal _ ts | .record _ ts => classesInAll ts
  | .param _ | .void | .variant | .builtin _ => []
  | .packedScene t | .option t | .task t | .settled t | .array t => classesIn t
  | .result a b | .dict a b => classesIn a ++ classesIn b
  | .func _ ps qs none r => classesInAll ps ++ classesInAll qs ++ classesIn r
  | .func _ ps qs (some t) r => classesInAll ps ++ classesInAll qs ++ classesIn t ++ classesIn r

private def classesInAll : List Ty → List Need
  | [] => []
  | t :: ts => classesIn t ++ classesInAll ts

end

section
variable (cs : Classes)

/-- The type parameters of the class or struct `d`. -/
private def scopeOf (d : DeclId) : List TypeParamId :=
  match cs.find? d, cs.values.get? d with
  | some c, _ => c.typeParams
  | none, some (_, v) => v.typeParams
  | none, none => []

/-- How many type parameters the class or struct around the function or variable `d` has. -/
private def outerCount (d : DeclId) : Nat := ((cs.items.get? d).map fun (o, _) => (scopeOf cs o).length).getD 0

/-- A class or struct with type arguments brings the code of all its functions but those with type parameters of their own. -/
private def needsOfUse (f : FuncUse) : List Need :=
  let n := outerCount cs f.decl
  let owner := if n == 0 then [] else ((cs.items.get? f.decl).map fun (o, _) => (o, f.typeArgs.take n)).toList
  let own := if f.typeArgs.length > n then [(f.decl, f.typeArgs)] else []
  owner ++ own ++ classesInAll (f.sig.ret :: f.sig.params ++ f.typeArgs)

private def needsOfOwner (owner : DeclId) (args : List Ty) : List Need :=
  if args.isEmpty then [] else (owner, args) :: classesInAll args

mutual

private def needsOf : Exp → List Need
  | .const t _ | .var _ t | .self _ t => classesIn t
  | .read _ x t => needsOfCell x ++ classesIn t
  | .function _ none _ f => needsOfUse cs f
  | .function _ (some on) _ f => needsOfUse cs f ++ needsOfRecv on
  | .signal _ on owner _ t args => needsOfOwner owner args ++ needsOfRecv on ++ classesIn t
  | .closure _ h es => classesIn h.type.ty ++ needsOfAll es
  | .op _ o es => classesIn o.gives ++ needsOfAll es
  | .call _ to es => needsOfTarget to ++ needsOfAll es
  | .new _ _ es xs t => classesIn t ++ needsOfAll es ++ needsOfGiven xs
  | .pick c a b t => classesIn t ++ needsOf c ++ needsOf a ++ needsOf b
  | .shown t e => classesIn t ++ needsOf e
  | .after a b => needsOf a ++ needsOf b

private def needsOfRecv : Recv → List Need
  | .self => []
  | .on e => needsOf e

private def needsOfTarget : Target → List Need
  | .dispatch on _ f | .chosen on _ f | .structMethod f (some on) => needsOfUse cs f ++ needsOfRecv on
  | .super _ f | .static _ f | .structMethod f none => needsOfUse cs f
  | .initial _ t _ => classesIn t

private def needsOfCell : Cell → List Need
  | .of on (.member f) => needsOfOwner f.owner f.ownerArgs ++ needsOfRecv on
  | .of on _ => needsOfRecv on
  | .static f => needsOfOwner f.owner f.ownerArgs
  | .autoload _ | .singleton _ => []

private def needsOfAll : List Exp → List Need
  | [] => []
  | e :: es => needsOf e ++ needsOfAll es

private def needsOfGiven : List Given → List Need
  | [] => []
  | .mk _ _ e :: xs => needsOf e ++ needsOfGiven xs

end

private def needsOfStep : TrialStep → List Need
  | .test e | .bind _ e _ | .split e .. => needsOf cs e

mutual

private def needsOfStm : Stm → List Need
  | .run e | .bind _ e | .set _ e | .return_ (some e) => needsOf cs e
  | .store _ to e => needsOf cs e ++ needsOfCell cs to
  | .block ss | .scope ss => needsOfStms ss
  | .while_ c _ ss => needsOf cs c ++ needsOfStms ss
  | .if_ c _ yes no => needsOf cs c ++ needsOfStms yes ++ needsOfStms no
  | .match_ _ e as => needsOf cs e ++ needsOfArms as
  | .break_ | .continue_ | .return_ none => []

private def needsOfStms : List Stm → List Need
  | [] => []
  | s :: ss => needsOfStm s ++ needsOfStms ss

private def needsOfArms : List (MatchArm Stm) → List Need
  | [] => []
  | a :: more =>
    a.trials.flatMap (·.flatMap (needsOfStep cs)) ++ needsOfStms a.setup ++ a.guard.toList.flatMap (needsOf cs ·.1) ++
      needsOfStms a.body ++ needsOfArms more

end

private def needsOfBody (b : Body) : List Need :=
  classesInAll (b.vars.map (·.type)) ++ (match b.code with | .value e => needsOf cs e | .block _ ss => needsOfStms cs ss) ++
    b.closures.flatMap fun k => classesInAll (k.vars.map (·.type)) ++ needsOfStms cs k.body

/-- `f` has type parameters of its own beside those of its class or struct. -/
private def isGeneric (f : Func) : Bool := f.typeParams.length > outerCount cs f.decl

/-- What those of the functions take and give that come with their class or struct. -/
private def signatures (fs : List Func) : List Ty := (fs.filter fun f => !isGeneric cs f).flatMap fun f => f.ret :: f.params

/-- The type arguments of the class around `c`, in the type parameters of `c`. -/
private def outerArgs (c : Class) : List Ty := (c.outer.elim [] (scopeOf cs)).map .param

/-- What the class says of itself, and what its functions take and give. -/
private def needsOfClass (c : Class) : List Need :=
  let around := c.outer.toList.map (·, outerArgs cs c) ++ c.base.toList.map (·, c.parentArgs) ++ c.implements
  let values := (c.values.map (·.2)).filter (·.typeParams.isEmpty)
  around.flatMap (fun (d, args) => needsOfOwner d args) ++
    classesInAll ((c.members ++ c.statics).map (·.type) ++ c.asks.map (·.type) ++ c.signals.map (·.type) ++
      values.flatMap (fun v => v.fields.map (·.type)) ++ signatures cs (c.funcs ++ values.flatMap (·.funcs))) ++
    (c.members ++ c.statics).flatMap fun m => match m.first with | .constant e => needsOf cs e | _ => []

/-- The same of the struct `v` in the class `c`. -/
private def needsOfValue (c : Class) (v : DataType) : List Need :=
  needsOfOwner c.decl (c.typeParams.map .param) ++ classesInAll (v.fields.map (·.type) ++ signatures cs v.funcs)

end

/-! ## The names of instances

A name has the whole identity of each type argument, also where Core-E has one type for two of them, as for an `int` and an
enum of the engine. -/

section
variable (x : Externals) (cs : Classes)

private def declText (d : DeclId) : Option String :=
  match x.libraryType d, cs.all.get? d, cs.enums.get? d, cs.values.get? d with
  | some n, _, _, _ => some n
  | _, some c, _, _ => some (Sym.of c.name .self).text
  | _, _, some (_, e), _ => some e.name
  | _, _, _, some (_, v) => some (Sym.of v.name .self).text
  | _, _, _, _ => none

mutual

/-- Different types have different texts: the names in it are those of `Sym.text`, and none has a bracket. -/
private def typeText : Ty → Option String
  | .void => some "void"
  | .variant => some "Variant"
  | .builtin b => some (builtinText b)
  | .cls (.engine n) ts => return (Sym.engine (x.text n)).text ++ (← argsText ts)
  | .cls (.script d) ts | .iface d ts | .struct_ d ts | .enum_ (.script d) ts => return (← declText x cs d) ++ (← argsText ts)
  | .enum_ (.engine o n) ts => return (Sym.engineEnum (o.map x.text) (x.text n)).text ++ (← argsText ts)
  | .packedScene t => return "PackedScene[" ++ (← typeText t) ++ "]"
  | .option t => return "Option[" ++ (← typeText t) ++ "]"
  | .result a e => return "Result[" ++ (← typeText a) ++ "," ++ (← typeText e) ++ "]"
  | .task t => return "Task[" ++ (← typeText t) ++ "]"
  | .settled t => return "Settled[" ++ (← typeText t) ++ "]"
  | .array t => return "Array[" ++ (← typeText t) ++ "]"
  | .dict k t => return "Dictionary[" ++ (← typeText k) ++ "," ++ (← typeText t) ++ "]"
  | .func async ps qs none r =>
    return (if async then "async" else "func") ++ "[" ++ (← argsText ps) ++ ";" ++ (← argsText qs) ++ ";;" ++ (← typeText r) ++ "]"
  | .func async ps qs (some t) r =>
    return (if async then "async" else "func") ++ "[" ++ (← argsText ps) ++ ";" ++ (← argsText qs) ++ ";" ++ (← typeText t) ++ ";" ++
      (← typeText r) ++ "]"
  | .signal _ ts => return "Signal[" ++ (← argsText ts) ++ "]"
  | .record ns ts => return "record[" ++ ",".intercalate (ns.map x.text) ++ ";" ++ (← argsText ts) ++ "]"
  | .param _ => none

private def argsText : List Ty → Option String
  | [] => some ""
  | t :: ts => return "[" ++ (← typeText t) ++ "]" ++ (← argsText ts)

end

/-- The segment of a name that stands for type arguments, behind `is`. No name of a declaration goes on with a hard keyword
(`Front.Naming`), so the two cannot be taken for a part of one. -/
private def segment (args : List Ty) : Option String :=
  return String.ofList (escape (← argsText x cs args).toList)

end

/-! ## The instances of a project -/

mutual

/-- The type parameters that stand in a type. -/
private def paramsIn : Ty → List TypeParamId
  | .param p => [p]
  | .void | .variant | .builtin _ => []
  | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => paramsInAll ts
  | .packedScene t | .option t | .task t | .settled t | .array t => paramsIn t
  | .result a b | .dict a b => paramsIn a ++ paramsIn b
  | .func _ ps qs none r => paramsInAll ps ++ paramsInAll qs ++ paramsIn r
  | .func _ ps qs (some t) r => paramsInAll ps ++ paramsInAll qs ++ paramsIn t ++ paramsIn r

private def paramsInAll : List Ty → List TypeParamId
  | [] => []
  | t :: ts => paramsIn t ++ paramsInAll ts

end

/-- What code gives for the type parameter `to_` has `from_` in it. `grows`: it is more than just that. -/
structure Flow where
  from_ : TypeParamId
  to_   : TypeParamId
  grows : Bool

/-- `seen`, and what the flows lead to from `todo`, which is in it. Each type parameter comes into `todo` once. -/
private def reach (flows : List Flow) : Nat → List TypeParamId → List TypeParamId → List TypeParamId
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, p :: todo, seen =>
    let next := ((flows.filter (·.from_ == p)).map (·.to_)).eraseDups.filter fun q => !seen.contains q
    reach flows n (next ++ todo) (next ++ seen)

/-- The type parameters for which one instance brings others without end. By way of some uses a type argument then comes back
to where it was, inside of a larger one. Where no such way is, types get larger only from one declaration to others that never
lead back, and so the instances have an end. -/
def endless (flows : List Flow) : List TypeParamId :=
  let from_ (p : TypeParamId) := reach flows (flows.length + 1) [p] [p]
  ((flows.filter (·.grows)).flatMap fun f =>
    let on := from_ f.to_
    if on.contains f.from_ then on.filter fun p => (from_ p).contains f.from_ else []).eraseDups

/-- The type arguments that each generic class and function has somewhere. -/
private abbrev Found := Std.HashMap DeclId (List (List Ty))

/-- All that comes with the needs, by what is there before each. What is left where the fuel ends is not listed. -/
private def close (brings : Found → Need → List Need) : (fuel : Nat) → List Need → Found → Found
  | 0, _, found => found
  | _, [], found => found
  | n + 1, need :: rest, found =>
    let there := found.getD need.1 []
    if there.contains need.2 then close brings n rest found
    else close brings n (brings found need ++ rest) (found.insert need.1 (need.2 :: there))

section
variable (cs : Classes)

/-- The type parameters of the class or struct `d`, or of the function `d` behind those around it. -/
private def paramsOf (d : DeclId) : List TypeParamId :=
  match cs.items.get? d with
  | some (_, .func f) => f.typeParams
  | _ => scopeOf cs d

/-- With which instances the code of the function or variable `d` comes: its own where it has type parameters of its own, or
those of its class. None if there is just one such code. -/
private def unitOf (d : DeclId) : Option DeclId :=
  match cs.items.get? d with
  | some (o, item) =>
    let n := outerCount cs d
    let own : Bool := match item with
      | .func f => decide (f.typeParams.length > n)
      | _ => false
    if own then some d else if n > 0 then some o else none
  | none => none

/-- What the objects of `cls` have in the slot of a method with type parameters of its own. -/
private structure Answer where
  cls  : Class
  fill : Fill
  /-- These type parameters. -/
  own  : List TypeParamId

private def answersOf (c : Class) : List Answer := c.fills.filterMap fun f =>
  let own := (paramsOf cs f.asked).drop f.askedArgs.length
  if own.isEmpty then none else some { cls := c, fill := f, own }

/-- What runs for the method at the type arguments `asked` in the objects of the class at `args`. None if the slot in these
has other type arguments of its class. -/
private def runsFor (a : Answer) (args asked : List Ty) : Option Need :=
  let σ : Subst Unit := a.cls.typeParams.zip args
  let outer := tys σ a.fill.askedArgs
  if outer.isPrefixOf asked then some (a.fill.runs, tys σ a.fill.runsArgs ++ asked.drop outer.length) else none

/-- What the instance `need` of a class or a method brings into slots, together with those of the other kind in `found`. So
each pair of the two comes with the later one. -/
private def brought (answers : List Answer) (found : Found) (need : Need) : List Need :=
  answers.flatMap fun a =>
    if a.cls.decl == need.1 then (found.getD a.fill.asked []).filterMap fun asked => runsFor a need.2 asked
    else if a.fill.asked == need.1 then
      (if a.cls.typeParams.isEmpty then [[]] else found.getD a.cls.decl []).filterMap fun args => runsFor a args need.2
    else []

/-- The type arguments with which the scripts use each generic class and function. What is not listed has no code, and the use
that needs it says so. -/
private def listed (scripts : List Class) (bodies : List Body) : Found :=
  let all := cs.all.values
  let start := (scripts.filter (·.typeParams.isEmpty)).flatMap (needsOfClass cs) ++
    (bodies.filter fun b => (unitOf cs b.id.owner).isNone).flatMap (needsOfBody cs)
  let units : List (DeclId × List Need) :=
    ((all.filter fun c => !c.typeParams.isEmpty).map fun c => (c.decl, needsOfClass cs c)) ++
    (all.flatMap fun c => (c.values.filter (!·.2.typeParams.isEmpty)).map fun (d, v) => (d, needsOfValue cs c v)) ++
    (all.flatMap fun c => ((c.funcs ++ c.values.flatMap (·.2.funcs)).filter (isGeneric cs)).map fun f =>
      (f.decl, classesInAll (f.ret :: f.params))) ++
    bodies.filterMap fun b => (unitOf cs b.id.owner).map (·, needsOfBody cs b)
  let inside : Std.HashMap DeclId (List Need) := units.foldl (init := {}) fun m (d, needs) => m.insert d (needs ++ m.getD d [])
  let answers := all.flatMap (answersOf cs)
  let uses := units.flatMap (·.2) ++ answers.map fun a => (a.fill.runs, a.fill.runsArgs ++ (a.own.map .param : List Ty))
  let left := endless <| uses.flatMap fun (d, ts) => ((paramsOf cs d).zip ts).flatMap fun (q, t) =>
    (paramsIn t).map fun p => { from_ := p, to_ := q, grows := t != TyN.param p }
  -- Also a class in one of these, which has their type parameters too.
  let ends (n : Need) : Bool := !(paramsOf cs n.1).any left.contains
  let brings (found : Found) (need : Need) : List Need :=
    let σ : Subst Unit := (paramsOf cs need.1).zip need.2
    let own : List Need := (inside.getD need.1 []).map fun (n : Need) => (n.1, tys σ n.2)
    (own ++ brought answers found need).filter ends
  -- By the depth that `Emit` has for types too, for each use in the source.
  close brings (Emit.deep * (start.length + uses.length + 1)) (start.filter ends) {}

/-- `f` where its class or struct has the type arguments `args`. -/
private def funcAt (σ : Subst Unit) (args : List Ty) (f : Func) : Option Func := do
  let hostResult ← match f.hostResult with
    | some o => pure (some (← op σ o))
    | none => pure none
  let decl ← if args.isEmpty then some f.decl else cs.at_? f.decl args
  return { f with decl, toFuncSig := f.toFuncSig.subst σ, typeParams := f.typeParams.drop args.length, hostResult }

/-- The struct `v` with these type arguments and this name, which is the declaration `own`. -/
private def valueAt (v : DataType) (own : DeclId) (args : List Ty) (name : TypeName) : Option DataType := do
  let .record fs := v.layout | none
  let σ : Subst Unit := v.typeParams.zip args
  let fields ← fs.mapM fun (f : ValueField) => do
    let decl ← cs.at_? f.decl args
    return { f with decl, type := Ty.subst σ f.type }
  let funcs ← v.funcs.mapM (funcAt cs σ args)
  return { type := .struct_ own [], name, layout := .record fields, funcs }

/-- `c` with these type arguments and this name, by the declarations in `Classes.atArgs`. None if something of it is not
listed. -/
private def classAt (c : Class) (args : List Ty) (name : TypeName) : Option Class := do
  let σ : Subst Unit := c.typeParams.zip args
  let there (d : DeclId) (ts : List Ty) : Option DeclId := if ts.isEmpty then some d else cs.at_? d (tys σ ts)
  let here (d : DeclId) : Option DeclId := if args.isEmpty then some d else cs.at_? d args
  let field (m : Check.Program.Member) : Option Check.Program.Member := do
    let first ← match m.first with
      | .constant e => pure (Initial.constant (← exp cs σ e))
      | x => pure x
    let decl ← here m.decl
    return { m with decl, type := Ty.subst σ m.type, first }
  let fill (f : Fill) : Option Fill := do
    let adapt ← match f.adapt with
      | some a => pure (some (← adapt σ a))
      | none => pure none
    let asked ← there f.asked f.askedArgs
    let runs ← there f.runs f.runsArgs
    return { asked, runs, adapt }
  let decl ← here c.decl
  let outer ← match c.outer with
    | some o => pure (some (← there o (outerArgs cs c)))
    | none => pure none
  let parent ← match c.parent with
    | some (.script b) => pure (some (ClassRef.script (← there b c.parentArgs)))
    | p => pure p
  let implements : List (DeclId × List Ty) ← c.implements.mapM fun (d, ts) => return (← there d ts, [])
  let initializer ← match c.initializer with
    | some d => pure (some (← there d c.initArgs))
    | none => pure none
  let startup ← match c.startup with
    | some d => pure (some (← here d))
    | none => pure none
  let members ← c.members.mapM field
  let statics ← c.statics.mapM field
  let funcs ← c.funcs.mapM (funcAt cs σ args)
  let fills ← c.fills.mapM fill
  return { c with decl, name, outer, parent, implements, initializer, startup, members, statics, funcs, fills, typeParams := [], parentArgs := [], initArgs := [] }

/-- What stays of a generic class that is the class of its file. The program of a file has to have a class of that name. -/
private def shell (c : Class) : Class :=
  { c with
    parent := (cs.line c).getLast?.bind (·.parent), isAbstract := true, initializer := none, startup := none, implements := []
    members := [], statics := [], enums := [], values := [], signals := [], needs := [], funcs := [], fills := [], serves := []
    properties := [], typeParams := [], parentArgs := [], initArgs := [] }

end

/-- The scripts with an own class for each class with type arguments, in place of the generic one. -/
structure Expanded where
  scripts : List Checked
  /-- The declaration in the source for each one of such a class. -/
  source  : Std.HashMap DeclId DeclId

def Expanded.place (e : Expanded) (p : Out.Place) : Out.Place :=
  { p with piece := match p.piece with
    | .decl d => .decl (e.source.getD d d)
    | .body b => .body { b with owner := e.source.getD b.owner b.owner } }

/-- A class or struct at type arguments, and its name. -/
private structure Placed where
  decl  : DeclId
  args  : List Ty
  name  : TypeName
  /-- The declarations in it. -/
  parts : List DeclId

def expanded (x : Externals) (ready : List Checked) : Expanded :=
  match ready with
  | [] => { scripts := [], source := {} }
  | first :: _ =>
    let cs := first.classes
    let found : List Need := (listed cs (ready.flatMap fun c => c.cls :: c.inner) (ready.flatMap (·.bodies))).toList.flatMap
      fun (d, all) => all.map (d, ·)
    let plain (c : Class) : Bool := c.typeParams.isEmpty && c.values.all (·.2.typeParams.isEmpty)
    if found.isEmpty && cs.all.values.all plain then { scripts := ready, source := {} } else
    let placed : List Placed := found.filterMap fun (d, args) => do
      let is ← segment x cs args
      match cs.find? d, cs.values.get? d with
      | some c, _ =>
        let parts := (c.members ++ c.statics).map (·.decl) ++ c.funcs.map (·.decl)
        return { decl := d, args, name := { c.name with inner := c.name.inner ++ ["is", is] }, parts }
      | none, some (_, v) =>
        -- The last part of the name is what the run time shows of a struct.
        let inner := v.name.inner.dropLast ++ ["is", is] ++ v.name.inner.getLast?.toList
        return { decl := d, args, name := { v.name with inner }, parts := v.fields.map (·.decl) ++ v.funcs.map (·.decl) }
      | none, none => none
    -- The order of the uses is no part of an artifact.
    let text (p : Placed) : String := (Sym.of p.name .self).text
    let placed := placed.mergeSort fun a b => decide (text a ≤ text b)
    let parts : List ((DeclId × List Ty) × DeclId) := (placed.flatMap fun p => (p.decl :: p.parts).map (·, p.args)).zipIdx.map
      fun (part, i) => (part, { part.1 with path := 0xFFFFFFFF - UInt32.ofNat i })
    let atArgs : Std.HashMap DeclId (List (List Ty × DeclId)) := parts.foldl (init := {}) fun m ((d, args), own) =>
      m.insert d ((args, own) :: m.getD d [])
    let source : Std.HashMap DeclId DeclId := parts.foldl (init := {}) fun m ((d, _), own) => m.insert own d
    let cs := { cs with atArgs }
    let functions : List (DeclId × Instance) := found.filterMap fun (d, args) => do
      let some (_, .func _) := cs.items.get? d | none
      let n := outerCount cs d
      let decl ← if n == 0 then some d else cs.at_? d (args.take n)
      let is ← segment x cs (args.drop n)
      return (decl, { args := args.drop n, mark := ".is." ++ is })
    let instances : Std.HashMap DeclId (List Instance) :=
      (functions.mergeSort fun a b => decide (a.2.mark ≤ b.2.mark)).foldr (init := {}) fun (d, i) m => m.insert d (i :: m.getD d [])
    let structs : List (DeclId × List Ty × DeclId × DataType) := placed.filterMap fun p => do
      let (home, v) ← cs.values.get? p.decl
      let own ← cs.at_? p.decl p.args
      return (home, p.args, own, ← valueAt cs v own p.args p.name)
    -- A class declares those structs whose type arguments begin with its own.
    let withStructs (c : Class) (args : List Ty) : Class :=
      let own := structs.filterMap fun (home, as, v) => if home == c.decl && args.isPrefixOf as then some v else none
      { c with values := c.values.filter (·.2.typeParams.isEmpty) ++ own }
    let closed (c : Class) : Class :=
      if c.typeParams.isEmpty then let c := withStructs c []; (classAt cs c [] c.name).getD c else shell cs c
    let made : List Class := placed.filterMap fun p => do classAt cs (withStructs (← cs.find? p.decl) p.args) p.args p.name
    let kept := cs.all.values.filter fun c => c.typeParams.isEmpty || c.outer.isNone
    let classes : Classes := { Classes.of (kept.map closed ++ made) with instances, atArgs }
    let scripts := ready.map fun c =>
      let own := made.filter (·.decl.file == c.cls.decl.file)
      let bodies := (c.bodies.filter fun b => outerCount cs b.id.owner == 0).map fun b => (body classes [] b).getD b
      let more := (placed.filter (·.decl.file == c.cls.decl.file)).flatMap fun p => c.bodies.filterMap fun b => do
        let (o, _) ← cs.items.get? b.id.owner
        if o != p.decl then none
        let owner ← cs.at_? b.id.owner p.args
        let b ← body classes ((scopeOf cs p.decl).zip p.args) b
        return { b with id := { b.id with owner } }
      let e : Expanded := { scripts := [], source }
      { c with
        cls := closed c.cls, inner := (c.inner.filter (·.typeParams.isEmpty)).map closed ++ own, classes
        bodies := bodies ++ more, uses := c.uses.filter fun d => (classes.find? d).isSome
        loc := fun p => c.loc (e.place p), line := fun p => c.line (e.place p) }
    { scripts, source }

end Front.Build.Generic
