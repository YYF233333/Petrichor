module

public import Front.Check.Program.Contract
import Types.Proof.Subst

public section

/-
Type arguments in checked code (§2.7.3 point 2).

The check looks at a generic body once, by the constraints of its type parameters. What it has chosen there holds for all
type arguments: here they only take the places of the parameters, all at once. So no operation, member or conversion is
chosen again, and nothing here can fail. Which steps an open type takes to a `Variant`, and what its default is, hangs on the
type put in, so `Check.Row.settled` writes that out here. The type of `form` ensures that the operands, results and arms still
fit together.
A declaration that has no instance in `Classes.atArgs` keeps its type arguments, and emission says that they are not supported.
-/

namespace Front.Build.Generic
open Front.Check.Program
open Types

section
variable (cs : Classes) (σ : Subst Unit)

private def tys (ts : List Ty) : List Ty := ts.map (Ty.subst σ)

private theorem splits {s : Ty} {tags : List (String × List Ty)} (h : Check.Splits s tags) :
    Check.Splits (Ty.subst σ s) (tags.map fun x => (x.1, x.2.map (Ty.subst σ))) := by
  cases h with
  | bool => rw [subst_builtin]; exact .bool
  | option => rw [subst_option]; exact .option
  | result => rw [subst_result]; exact .result
  | settled => simp only [subst_settled, List.map_cons, List.map_nil, subst_enum]; exact .settled

mutual

def form {Γ : List Ty} {t : Ty} {Δ : List Ty} (env : Δ = Γ.map (Ty.subst σ)) : Check.Form Γ t → Check.Form Δ (Ty.subst σ t)
  | .arg i h => .arg i (by simp only [env, List.getElem?_map, h, Option.map_some])
  | .int n => by rw [subst_builtin]; exact .int n
  | .bool b => by rw [subst_builtin]; exact .bool b
  | .float x => by rw [subst_builtin]; exact .float x
  | .text s k => by
    have same : Ty.subst σ k.ty = k.ty := by cases k <;> apply subst_builtin
    rw [same]
    exact .text s k
  | .initial d args => .initial d (tys σ args)
  | .row r es => Check.Row.settled cs.default? ⟨r.name⟩ (forms env es)
  | .call f es => .call (by simpa only [subst_mkFunc, List.map_nil, Option.map_none] using form env f) (forms env es)
  | .case e h arms => .case (form env e) (splits σ h) (formArms env arms)
  | .seq a b => .seq (form env a) (form env b)
  | .scope a => .scope (form env a)
  | .loop start more next result =>
    .loop (forms env start) (by simpa only [List.map_append, subst_builtin, env] using form rfl more)
      (by simpa only [List.map_append, env] using forms rfl next) (by simpa only [List.map_append, env] using form rfl result)
  | .keep a b => .keep (form env a) (by simpa only [List.map_append, List.map_cons, List.map_nil, env] using form rfl b)
  | .on es f => .on (forms env es) (form rfl f)
  | .closedEnum d n => by rw [subst_enum, List.map_nil]; exact .closedEnum d n
  | .number e => by rw [subst_builtin]; exact .number (by simpa only [subst_enum, List.map_nil] using form env e)
  | .openEnum e => by rw [subst_enum, List.map_nil]; exact .openEnum (by simpa only [subst_builtin] using form env e)
  | .unit => by rw [subst_void]; exact .unit

def forms {Γ ts : List Ty} {Δ : List Ty} (env : Δ = Γ.map (Ty.subst σ)) : Check.Forms Γ ts → Check.Forms Δ (ts.map (Ty.subst σ))
  | .nil => .nil
  | .cons e es => .cons (form env e) (forms env es)

def formArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} {Δ : List Ty} (env : Δ = Γ.map (Ty.subst σ)) :
    Check.FormArms Γ tags t → Check.FormArms Δ (tags.map fun x => (x.1, x.2.map (Ty.subst σ))) (Ty.subst σ t)
  | .nil => .nil
  | .cons e more => .cons (by simpa only [List.map_append, env] using form rfl e) (formArms env more)
  | .raise kind more => .raise kind (formArms env more)
  | .raiseWith kind text more =>
    .raiseWith kind (by simpa only [List.map_append, subst_builtin, env] using form rfl text) (formArms env more)

end

def op (o : Op) : Op :=
  if σ.isEmpty then o else { form := form cs σ rfl o.form, method := o.method, handsOver := o.handsOver, inConst := o.inConst }

def filling {part : List Ty} {t : Ty} (f : Check.Filling part t) : Check.Filling (part.map (Ty.subst σ)) (Ty.subst σ t) :=
  { new := form cs σ rfl f.new, put := form cs σ rfl f.put, done := form cs σ rfl f.done }

def adapt (a : Adapt) : Adapt :=
  { params := a.params.map (·.map (op cs σ)), rest := a.rest.map (op cs σ), result := a.result.map (op cs σ) }

private def vars (xs : List Var) : List Var := xs.map fun x => { x with type := Ty.subst σ x.type }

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
  let identity := h.identity.map fun
    | .new (.script d) args => let (d, args) := part cs d (tys σ args); .new (.script d) args
    | x => x
  { h with
    cls := (part cs h.cls args).1, decl, typeArgs, identity
    captures := h.captures.map fun c => { c with type := Ty.subst σ c.type }
    sig := h.sig.subst σ
    type := View.subst (σ.map fun (p, t) => (p, Ty.unnamed t)) h.type }

mutual

def exp : Exp → Exp
  | .const t v => .const (Ty.subst σ t) v
  | .var x t p => .var x (Ty.subst σ t) p
  | .self at_ t => .self at_ (Ty.subst σ t)
  | .read at_ x t => .read at_ (cell x) (Ty.subst σ t)
  | .function at_ none owner f => .function at_ none (ownerOf cs σ owner f) (use cs σ f)
  | .function at_ (some on) owner f => .function at_ (some (recv on)) (ownerOf cs σ owner f) (use cs σ f)
  | .signal at_ on owner x t args =>
    let there := part cs owner (tys σ args)
    .signal at_ (recv on) there.1 x (Ty.subst σ t) there.2
  | .closure at_ h es => .closure at_ (head cs σ h) (exps es)
  | .op at_ o es => .op at_ (op cs σ o) (exps es)
  | .filled at_ f es => .filled at_ (filling cs σ f) (exps es)
  | .call at_ to es => .call at_ (target to) (exps es)
  | .new at_ c es xs t =>
    let t := Ty.subst σ t
    let c := match t with | .cls _ args => (part cs c args).1 | _ => c
    .new at_ c (exps es) (givens xs) t
  | .pick c a b t p => .pick (exp c) (exp a) (exp b) (Ty.subst σ t) p
  | .shown t e => .shown (Ty.subst σ t) (exp e)
  | .after a b => .after (exp a) (exp b)
  | .started at_ owner args e =>
    let there := part cs owner (tys σ args)
    .started at_ there.1 there.2 (exp e)
  | .shared at_ f e => .shared at_ (field cs σ f) (exp e)
  | .try_ at_ e t exit always => .try_ at_ (exp e) (Ty.subst σ t) (op cs σ exit) always

def recv : Recv → Recv
  | .self => .self
  | .on e => .on (exp e)

def target : Target → Target
  | .dispatch on owner f => .dispatch (recv on) (ownerOf cs σ owner f) (use cs σ f)
  | .super owner f => .super (ownerOf cs σ owner f) (use cs σ f)
  | .static owner f => .static (ownerOf cs σ owner f) (use cs σ f)
  | .structMethod f none => .structMethod (use cs σ f) none
  | .structMethod f (some on) => .structMethod (use cs σ f) (some (recv on))
  | .chosen on owner f => .chosen (recv on) (ownerOf cs σ owner f) (use cs σ f)

def cell : Cell → Cell
  | .of on x => .of (recv on) (slot cs σ x)
  | .static f => .static (field cs σ f)
  | .autoload x => .autoload x
  | .singleton c => .singleton c

def exps : List Exp → List Exp
  | [] => []
  | e :: es => exp e :: exps es

def givens : List Given → List Given
  | [] => []
  | .mk at_ x e :: xs => .mk at_ (slot cs σ x) (exp e) :: givens xs

end

private def trialStep : TrialStep → TrialStep
  | .test e => .test (exp cs σ e)
  | .split e tag parts => .split (exp cs σ e) tag parts
  | .bind x e candidate => .bind x (exp cs σ e) candidate

mutual

def stm : Stm → Stm
  | .run e => .run (exp cs σ e)
  | .bind x e => .bind x (exp cs σ e)
  | .set x e => .set x (exp cs σ e)
  | .store at_ to e => .store at_ (cell cs σ to) (exp cs σ e)
  | .block ss => .block (stms ss)
  | .scope head body => .scope (head.map fun (x, e) => (x, exp cs σ e)) (stms body)
  | .if_ c known yes no => .if_ (exp cs σ c) known (stms yes) (stms no)
  | .match_ x e as => .match_ x (exp cs σ e) (arms as)
  | .while_ c known ss => .while_ (exp cs σ c) known (stms ss)
  | .break_ => .break_
  | .continue_ => .continue_
  | .return_ none => .return_ none
  | .return_ (some e) => .return_ (some (exp cs σ e))

def stms : List Stm → List Stm
  | [] => []
  | s :: ss => stm s :: stms ss

def arms : List (MatchArm Stm) → List (MatchArm Stm)
  | [] => []
  | a :: more =>
    { trials := a.trials.map fun (t : List TrialStep) => t.map (trialStep cs σ)
      full := a.full
      setup := stms a.setup
      guard := a.guard.map fun (e, known) => (exp cs σ e, known)
      views := a.views
      body := stms a.body } :: arms more

end

def body (b : Body) : Body :=
  let code : Code := match b.code with
    | .value e => .value (exp cs σ e)
    | .block t ss => .block (Ty.subst σ t) (stms cs σ ss)
  let closures := b.closures.map fun k =>
    ({ head := head cs σ k.head, vars := vars σ k.vars, bodies := k.bodies.map (stms cs σ) } : Closure)
  { b with vars := vars σ b.vars, code, closures }

end

end Front.Build.Generic
