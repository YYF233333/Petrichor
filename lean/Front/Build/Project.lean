import Front.Build.Project.Solve
import Front.Message

/-
From the sources of a project to what its bodies are checked by, and its programs written from: a
view of all declarations, and of each file its class and the code in it, or why there is neither.
-/

namespace Front.Build
open Types Out Syntax SyntaxKinds

def problemOf (v : DeclView) (position : Place → Option Position) (d : Diag) : Problem where
  unsupported := d.issue matches .internal _
  at_ := match d.at_ with
    | .code at_ => position at_
    | _ => none
  text := match d.issue with
    | .internal what => s!"The compiler does not support this yet ({what})."
    | _ => d.text v

namespace Scripts
variable (s : Scripts)

/-! ## What is wrong with the declarations -/

/-- The reports about the declarations of a file, and why some of them have no answer. -/
def reports (known : Known) (script : Script) : List Diag × List Reason :=
  let v := s.view known
  let answers := script.made.flatMap fun (m : Made) => (known.getD m.id []).map fun (one : Sigma Answer) =>
    let i := one.1
    -- With all answers there are, as the first ones were given without. Those have the errors of circles.
    let a := s.work known i
    -- What the default of a field is as a constant only matters to a constant, and its body has the errors.
    if (i matches .const _) && m.decl.kind == DeclKind.field then ([], [])
    else (a.diags ++ one.2.diags, if i.failed a.ans then a.because else [])
  let out := v.workFile { file := script.id, heads := script.made.map fun m => (m.id, m.head), bodies := [], directives := [] }
  (Judge.firsts (answers.flatMap (·.1) ++ out.allDiags), answers.flatMap (·.2) ++ out.why ++ out.decls.flatMap (·.2.because))

/-- Of the file `file` without an error of its own: where the reason leads. -/
def rests (known : Known) (file : UInt32) (why : Reason) : Problem :=
  let why := origin known (s.made.size + 1) why
  let isGap (d : Diag) : Bool := !d.isError || d.issue matches .internal _
  let (from_, unsupported) : UInt32 × Bool := match why with
    | .item i => (i.owner.file, (known.find? i).any (·.diags.all isGap))
    | .syntax file => (file, (s.files.get? file).any fun f => f.text matches .odd)
    | .here p => (p.piece.file, false)
    | .internal p => (p.piece.file, true)
  -- Then the file has an error of its own after all, and that is said already.
  let own : Option Diag := if from_ != file then none else
    (match why with
      | .item i => (known.find? i).bind (·.diags.find? Diag.isError)
      | _ => none) <|> (s.files.get? file).bind fun script => (s.reports known script).1.find? Diag.isError
  if let some d := own then problemOf (s.view known) s.position d else
  let path := (s.files.get? from_).elim "" (·.path)
  { unsupported, at_ := none
    text := if from_ == file then "A declaration of this script has no answer."
      else s!"This script uses \"{path}\", which {if unsupported then "the compiler does not support yet" else "has an error"}." }

/-! ## What is not supported -/

def notYet (at_ : Option Position) (what : String) : Problem :=
  { unsupported := true, at_, text := s!"The compiler does not support {what} yet." }

/-- Those of the language (§2.5) but for exports, of which `Check.fits_2_5` knows the names. -/
def annotations : List String :=
  ["abstract", "icon", "owner", "parent", "static_unload", "tool", "late", "onready", "reflect", "rpc", "readonly", "warning_ignore"]

/-- What of the class of a file cannot stand in a program yet. The checks know it. -/
def limits (v : DeclView) (script : Script) : List Problem :=
  let nodes := match script.text with
    | .read _ nodes => nodes
    | _ => #[]
  -- These stand among the members and are of none of them.
  let groups := nodes.toList.filterMap fun r => do
    let n := v.text (← if r.kind == .annotation then nameOf r else none)
    if !Grammar.exportGroups.contains n then none
    return notYet (positionIn script (.node 0) r.loc.id) s!"@{n}"
  groups ++ script.made.flatMap fun (m : Made) =>
    let e := m.decl
    let says (what : String) : List Problem := [notYet (s.position (declPlace v m.id)) what]
    let only (cases : List (Bool × String)) : List Problem := cases.flatMap fun (is, what) => if is then says what else []
    let notes (known : List String) : List Problem := e.annotations.zipIdx.flatMap fun (n, i) =>
      let name := v.text n
      if known.contains name then []
      else if name.startsWith "export" || annotations.contains name then says s!"@{name}"
      else [problemOf v s.position ⟨.undeclared n, .code (Check.noteAt m.id i), []⟩]
    if m.id.path == 0 then
      only [(!e.typeParams.isEmpty, "type parameters"),
        ((v.item (.cls m.id)).says.base.cls matches .script _, "a script that extends another script"),
        (!m.head.interfaces.isEmpty, "\"implements\"")] ++ notes []
    else if e.parent != some ⟨script.id, 0⟩ then []
    else match e.kind with
      | .var => only [(e.static, "static variables"), (e.getter.isSome || e.setter.isSome, "\"get\" and \"set\"")] ++ notes ["reflect"]
      | .func =>
        only [(e.isInit || e.isStaticInit, s!"\"{(e.name.map v.text).getD ""}\""), (e.static, "static functions"), (e.async, "async functions"),
          (!e.typeParams.isEmpty, "type parameters"), (e.params.any fun p => p.optional || p.rest, "optional parameters")] ++ notes ["reflect"]
      | .signal => says "signals"
      | .cls => says "classes inside a script"
      | .struct_ => says "structs"
      | .enum_ => says "enums"
      | .iface => says "interfaces"
      | .const => notes []
      | .case | .field => []

/-! ## Its class -/

/-- The engine's classes from `c` upwards, up to `n`. -/
def engineAbove (v : DeclView) : Nat → ClassRef → List String
  | 0, _ => []
  | n + 1, .script d => engineAbove v n (v.item (.cls d)).says.base.cls
  | n + 1, .engine c => v.text c :: match (v.fact (.hostClass (.engine c))).bind (·.base) with
    | some b => engineAbove v n b
    | none => []

def classOf (v : DeclView) (script : Script) (m : Made) : Class :=
  let native := nativeBase v.hier (.script m.id)
  let reflect (e : Decl) : Bool := (e.annotations.map v.text).contains "reflect"
  let named : List (DeclId × Decl × NameId) := (v.fact (.members m.id)).filterMap fun d => do
    let e ← v.decl? d
    return (d, e, ← e.name)
  { decl := m.id
    name := { file := match m.decl.name with
      | some n => .cls (v.text n)
      | none => .path script.path }
    bases := engineAbove v (v.classDepth (.script m.id) + 1) (.script m.id)
    members := named.filterMap fun (d, e, n) => do
      if e.kind != .var || e.static then none
      return { decl := d, name := v.text n, type := (← v.item (.type d .value)).ty, reflect := reflect e }
    funcs := named.filterMap fun (d, e, n) => do
      if e.kind != .func then none
      let params ← (List.range e.params.length).mapM fun i => (v.item (.type d (.param i))).map TyN.ty
      let overrides := match v.fact (.hostMember (.cls (.engine native)) n) with
        | some (_, .method f) => f.virtual && !f.static
        | _ => false
      return { decl := d, name := v.text n, params, result := (← v.item (.type d .result)).ty, hosted := overrides || reflect e } }

/-- The code to check. An annotation without arguments has none. -/
def bodiesOf (script : Script) : List ((b : BodyId) × b.role.Tree) :=
  script.made.flatMap fun m => m.bodies.filterMap fun
    | { role := .annotation _, tree := .mk _ _ _ [], .. } => none
    | c => some ⟨⟨m.id, c.role⟩, c.tree⟩

def file (known : Known) (script : Script) : Except (List Problem) File :=
  match script.text, script.made with
  | .refused why, _ =>
    .error [{ unsupported := false, at_ := some (positionOf script why.place), text := s!"Syntax error: {why.what} (§{why.clause})." }]
  | .odd, _ | _, [] => .error [notYet none "the syntax of this script"]
  | .read .., m :: _ =>
    let v := s.view known
    let (diags, why) := s.reports known script
    let errors := (diags.filter (·.isError)).map (problemOf v s.position)
    let rests := if errors.isEmpty then (why.take 1).map (s.rests known script.id) else []
    -- What else is wrong in the bodies is still to be found.
    .ok { id := script.id, cls := classOf v script m, bodies := bodiesOf script, problems := errors ++ rests ++ s.limits v script }

end Scripts

/-- `host` answers for the engine, and has the numbers of the names. -/
def project (host : DeclView) (snapshot : Snapshot) : Project :=
  let s := scriptsOf host snapshot
  let known := s.solve
  { view := s.view known, files := (s.all.drop 1).map (s.file known), position := s.position, rests := s.rests known }

end Front.Build
