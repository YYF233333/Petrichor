module

public import Front.Check.Program.Contract

public section

/-
Generic functions (§2.7.3).

The check looks at a generic body once, by the constraints of its type parameters. What it has chosen there holds for all
type arguments: here they only take the places of the parameters, all at once. So no operation, member or conversion is
chosen again. An operation whose types do not fit together then is an error of the compiler, and gives `none`.

- `body` is the code of an instance.
- `complete` lists the instances that a project needs, those that one brings with it included.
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
  let form ← form σ o.form (tys σ o.wants) (Ty.subst σ o.gives)
  return { form, method := o.method, handsOver := o.handsOver }

def use (f : FuncUse) : FuncUse := ⟨f.decl, tys σ f.typeArgs, f.sig.subst σ⟩

mutual

def exp : Exp → Option Exp
  | .const t v => some (.const (Ty.subst σ t) v)
  | .var x t => some (.var x (Ty.subst σ t))
  | .self at_ t => some (.self at_ (Ty.subst σ t))
  | .read at_ x t => return .read at_ (← cell x) (Ty.subst σ t)
  | .function at_ none owner f => some (.function at_ none owner (use σ f))
  | .function at_ (some on) owner f => return .function at_ (some (← recv on)) owner (use σ f)
  | .signal at_ on owner x t => return .signal at_ (← recv on) owner x (Ty.subst σ t)
  -- The check admits none in generic code yet.
  | .closure .. => none
  | .op at_ o es => return .op at_ (← op σ o) (← exps es)
  | .call at_ to es => return .call at_ (← target to) (← exps es)
  | .new at_ c es xs t => return .new at_ c (← exps es) (← givens xs) (Ty.subst σ t)
  | .pick c a b t => return .pick (← exp c) (← exp a) (← exp b) (Ty.subst σ t)
  | .shown t e => return .shown (Ty.subst σ t) (← exp e)
  | .after a b => return .after (← exp a) (← exp b)

def recv : Recv → Option Recv
  | .self => some .self
  | .on e => return .on (← exp e)

def target : Target → Option Target
  | .dispatch on owner f => return .dispatch (← recv on) owner (use σ f)
  | .super owner f => some (.super owner (use σ f))
  | .static owner f => some (.static owner (use σ f))
  | .initial d t => some (.initial d (Ty.subst σ t))
  | .structMethod f none => some (.structMethod (use σ f) none)
  | .structMethod f (some on) => return .structMethod (use σ f) (some (← recv on))
  | .chosen on owner f => return .chosen (← recv on) owner (use σ f)

def cell : Cell → Option Cell
  | .of on x => return .of (← recv on) x
  | .static f => some (.static f)
  | .autoload x => some (.autoload x)
  | .singleton c => some (.singleton c)

def exps : List Exp → Option (List Exp)
  | [] => some []
  | e :: es => return (← exp e) :: (← exps es)

def givens : List Given → Option (List Given)
  | [] => some []
  | .mk at_ x e :: xs => return .mk at_ x (← exp e) :: (← givens xs)

end

private def trialStep : TrialStep → Option TrialStep
  | .test e => return .test (← exp σ e)
  | .split e tag parts => return .split (← exp σ e) tag parts
  | .bind x e candidate => return .bind x (← exp σ e) candidate

mutual

def stm : Stm → Option Stm
  | .run e => return .run (← exp σ e)
  | .bind x e => return .bind x (← exp σ e)
  | .set x e => return .set x (← exp σ e)
  | .store at_ to e => return .store at_ (← cell σ to) (← exp σ e)
  | .block ss => return .block (← stms ss)
  | .scope ss => return .scope (← stms ss)
  | .if_ c known yes no => return .if_ (← exp σ c) known (← stms yes) (← stms no)
  | .match_ x e as => return .match_ x (← exp σ e) (← arms as)
  | .while_ c known ss => return .while_ (← exp σ c) known (← stms ss)
  | .break_ => some .break_
  | .continue_ => some .continue_
  | .return_ none => some (.return_ none)
  | .return_ (some e) => return .return_ (some (← exp σ e))

def stms : List Stm → Option (List Stm)
  | [] => some []
  | s :: ss => return (← stm s) :: (← stms ss)

def arms : List (MatchArm Stm) → Option (List (MatchArm Stm))
  | [] => some []
  | a :: more => do
    let trials ← a.trials.mapM fun (t : List TrialStep) => t.mapM (trialStep σ)
    let guard ← match a.guard with
      | none => pure none
      | some (e, known) => pure (some (← exp σ e, known))
    let setup ← stms a.setup
    let body ← stms a.body
    let more ← arms more
    return { trials, full := a.full, setup, guard, views := a.views, body } :: more

end

def body (b : Body) : Option Body := do
  if !b.closures.isEmpty then none
  let code ← match b.code with
    | .value e => pure (Code.value (← exp σ e))
    | .block t ss => pure (Code.block (Ty.subst σ t) (← stms σ ss))
  return { b with vars := b.vars.map fun x => { x with type := Ty.subst σ x.type }, code }

def adapt (a : Adapt) : Option Adapt := do
  let params ← a.params.mapM turned
  let result ← turned a.result
  return { params, result }
where
  turned : Option Op → Option (Option Op)
    | none => some none
    | some o => some <$> op σ o

end

/-! ## The functions that code uses -/

mutual

def usesOf : Exp → List FuncUse
  | .const .. | .var .. | .self .. => []
  | .read _ x _ => usesOfCell x
  | .function _ none _ f => [f]
  | .function _ (some on) _ f => f :: usesOfRecv on
  | .signal _ on .. => usesOfRecv on
  | .closure _ _ es | .op _ _ es => usesOfAll es
  | .call _ to es => usesOfTarget to ++ usesOfAll es
  | .new _ _ es xs _ => usesOfAll es ++ usesOfGiven xs
  | .pick c a b _ => usesOf c ++ usesOf a ++ usesOf b
  | .shown _ e => usesOf e
  | .after a b => usesOf a ++ usesOf b

def usesOfRecv : Recv → List FuncUse
  | .self => []
  | .on e => usesOf e

def usesOfTarget : Target → List FuncUse
  | .dispatch on _ f | .chosen on _ f | .structMethod f (some on) => f :: usesOfRecv on
  | .super _ f | .static _ f | .structMethod f none => [f]
  | .initial .. => []

def usesOfCell : Cell → List FuncUse
  | .of on _ => usesOfRecv on
  | .static _ | .autoload _ | .singleton _ => []

def usesOfAll : List Exp → List FuncUse
  | [] => []
  | e :: es => usesOf e ++ usesOfAll es

def usesOfGiven : List Given → List FuncUse
  | [] => []
  | .mk _ _ e :: xs => usesOf e ++ usesOfGiven xs

end

private def usesOfStep : TrialStep → List FuncUse
  | .test e | .bind _ e _ | .split e .. => usesOf e

mutual

def usesOfStm : Stm → List FuncUse
  | .run e | .bind _ e | .set _ e | .return_ (some e) => usesOf e
  | .store _ to e => usesOf e ++ usesOfCell to
  | .block ss | .scope ss => usesOfStms ss
  | .while_ c _ ss => usesOf c ++ usesOfStms ss
  | .if_ c _ yes no => usesOf c ++ usesOfStms yes ++ usesOfStms no
  | .match_ _ e as => usesOf e ++ usesOfArms as
  | .break_ | .continue_ | .return_ none => []

def usesOfStms : List Stm → List FuncUse
  | [] => []
  | s :: ss => usesOfStm s ++ usesOfStms ss

def usesOfArms : List (MatchArm Stm) → List FuncUse
  | [] => []
  | a :: more =>
    a.trials.flatMap (·.flatMap usesOfStep) ++ usesOfStms a.setup ++ a.guard.toList.flatMap (usesOf ·.1) ++
      usesOfStms a.body ++ usesOfArms more

end

def usesOfBody (b : Body) : List FuncUse :=
  (match b.code with | .value e => usesOf e | .block _ ss => usesOfStms ss) ++ b.closures.flatMap (usesOfStms ·.body)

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

/-- No name of a declaration goes on with a hard keyword (`Front.Naming`), so `is` cannot be taken for a part of one. -/
private def markOf (args : List Ty) : Option String :=
  return ".is." ++ String.ofList (escape (← argsText x cs args).toList)

end

/-! ## The instances of a project -/

section
variable (cs : Classes)

def paramsOf (d : DeclId) : List TypeParamId :=
  match cs.items.get? d with
  | some (_, .func f) => f.typeParams
  | _ => []

abbrev Need := DeclId × List Ty

/-- More instances of one function come only from one that calls itself with ever larger type arguments. -/
private def most : Nat := 1024

/-- With an instance come those that its own code uses (`inside`), and of a method those that answer for it below (`runs`).
An error is the function whose instances have no end. -/
private def close (inside : DeclId → List Need) (runs : DeclId → List DeclId) :
    (fuel : Nat) → List Need → Std.HashMap DeclId (List (List Ty)) → Except DeclId (Std.HashMap DeclId (List (List Ty)))
  | _, [], found => .ok found
  | 0, (d, _) :: _, _ => .error d
  | fuel + 1, (d, args) :: rest, found =>
    let there := found.getD d []
    if there.contains args then close inside runs fuel rest found
    else if there.length ≥ most then .error d
    else
      let σ : Subst Unit := (paramsOf cs d).zip args
      let more := (runs d).map (·, args) ++ (inside d).map fun (e, ts) => (e, ts.map (Ty.subst σ))
      close inside runs fuel (more ++ rest) (found.insert d (args :: there))

/-- `cs` with the instances that the code of all files needs. -/
def complete (x : Externals) (bodies : List Body) : Except String Classes := do
  let generic (d : DeclId) : Bool := !(paramsOf cs d).isEmpty
  let needs (b : Body) : List Need := ((usesOfBody b).filter fun f => generic f.decl).map fun f => (f.decl, f.typeArgs)
  let (open_, closed) := bodies.partition fun b => generic b.id.owner
  let start := closed.flatMap needs
  if start.isEmpty then return cs
  let inside : Std.HashMap DeclId (List Need) := open_.foldl (init := {}) fun m b =>
    m.insert b.id.owner (needs b ++ m.getD b.id.owner [])
  let runs : Std.HashMap DeclId (List DeclId) := cs.all.fold (init := {}) fun m _ c => c.fills.foldl (init := m) fun m f =>
    if generic f.asked && f.runs != f.asked then m.insert f.asked (f.runs :: m.getD f.asked []) else m
  match close cs (inside.getD · []) (runs.getD · []) 16777216 start {} with
  | .error d =>
    let name := ((cs.items.get? d).map (·.2.name)).getD ""
    throw s!"\"{name}\" needs itself with ever larger type arguments, which is not supported yet"
  | .ok found =>
    -- The order of the calls is no part of an artifact. What has no name here, the call says.
    let instances := found.fold (init := {}) fun (m : Std.HashMap DeclId (List Instance)) d all =>
      let named := all.filterMap fun args => (markOf x cs args).map fun mark => { args, mark : Instance }
      m.insert d (named.mergeSort fun a b => decide (a.mark ≤ b.mark))
    return { cs with instances }

end

end Front.Build.Generic
