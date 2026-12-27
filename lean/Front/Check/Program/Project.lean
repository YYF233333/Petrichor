module

public import Front.Check.Program.Notes
public import Front.Check.Program.Project.Classes
public import Front.Check.Program.Project.Scenes

public section

/-
From the sources of a project to what its bodies are checked by, and its programs written from: a
view of all declarations, and of each file its class and the code in it, or why there is neither.
-/

namespace Front.Check.Program
open Types Out Syntax SyntaxKinds

namespace Scripts
variable (s : Scripts)

/-! ## What is wrong with the declarations -/

/-- The reports about the declarations of a file, and why some of them have no answer. -/
def reports (known : Known) (script : Script) : List Diag × List Reason :=
  let v := s.view known
  let answers := script.made.flatMap fun (m : Made) => (known.getD m.id []).map fun (one : Sigma Answer) =>
    let i := one.1
    -- The check of the bodies says it.
    if i matches .body _ then ([], []) else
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
  let (from_, unsupported) := s.blame known why
  -- Then the file has an error of its own after all, and that is said already.
  let own : Option Diag := if from_ != file then none else
    (match why with
      | .item i => (known.find? i).bind (·.diags.find? Diag.isError)
      | _ => none) <|> (s.files.get? file).bind fun script => (s.reports known script).1.find? Diag.isError
  if let some d := own then s.problem (s.view known) d else
  let path := (s.files.get? from_).elim "" (·.path)
  { unsupported, at_ := none
    text := if from_ == file then "A declaration of this script has no answer."
      else s!"This script uses \"{path}\", which {if unsupported then "the compiler does not support yet" else "has an error"}." }

/-! ## What is not supported -/

/-- What of the class of a file cannot stand in a program yet. The checks know it. -/
def limits (v : DeclView) (described : Described) (script : Script) : List Problem :=
  let cs := described.classes
  script.made.flatMap fun (m : Made) =>
    let e := m.decl
    let says (what : String) : List Problem := [notYet (s.position (declPlace v m.id)) what]
    let only (cases : List (Bool × String)) : List Problem := cases.flatMap fun (is, what) => if is then says what else []
    let around : Option DeclKind := (e.parent.bind v.decl?).map (·.kind)
    -- One that is wrong there has an error (`Scripts.annotated`).
    let notes (known : List String) : List Problem := e.annotations.zipIdx.flatMap fun (n, i) =>
      let name := v.text n
      if name == "warning_ignore" || known.contains name || stands name e around != some true then []
      else [notYet (s.position (Check.noteAt m.id i)) s!"@{name}"]
    let generic := (!e.typeParams.isEmpty, "type parameters")
    let inGeneric := e.parent.any fun k => !(v.scopeIds k).isEmpty
    let inside := (inGeneric, "a type in a class with type parameters")
    let given (as : List IfaceApp) := (as.any (!·.args.isEmpty), "an interface with type arguments")
    if !(around matches none | some .cls | some .iface | some .struct_) then [] else
    match e.kind with
    | .cls =>
      let up := (v.item (.cls m.id)).says
      let served := (cs.find? m.id).any fun c => !(cs.demands c).isEmpty && (cs.line c).any (!·.typeParams.isEmpty)
      only [inside, given up.implements, (served, "an interface with properties on a class with type parameters"),
        ((cs.find? m.id).any (hostServes v cs), "an interface with a function that the engine's class has")] ++ notes ["abstract"]
    | .iface => only [generic, inside, given (v.item (.iface m.id)).says.parents]
    | .var =>
      if around == some .iface then notes ["readonly"] else
      -- How the inspector shows it is not worked out for each type and each of these annotations (`Exports.shown`).
      let exports := if described.unshown.contains m.id then [] else (Check.exports.map (·.1)).filter isExport
      notes (["onready", "late"] ++ if inGeneric then [] else "reflect" :: exports)
    | .func =>
      let name := (e.name.map v.text).getD ""
      -- The engine calls these on every object, but the run time only `_notification` so far. The others would never run.
      let hook := around != some .struct_ && name != "_notification" && !e.static && (Check.hooks.lookup name).isSome
      only [(hook, s!"\"{name}\""), (e.async, "async functions"),
        (e.params.any (·.rest), "parameters that take any number of values")] ++ notes ["reflect", "abstract"]
    | .signal => if around == some .iface then says "signals of an interface"
      else if inGeneric then says "signals of a class with type parameters" else notes ["reflect"]
    | .struct_ | .enum_ => only [generic, inside] ++ notes []
    | .const => notes []
    | .case | .field => []

/-! ## What a file gives -/

/-- The code to check. `Scripts.notes` checks the annotations. -/
def bodiesOf (script : Script) : List ((b : BodyId) × b.role.Tree) :=
  script.made.flatMap fun m => m.bodies.filterMap fun c =>
    if c.role matches .annotation _ then none else some ⟨⟨m.id, c.role⟩, c.tree⟩

def file (known : Known) (described : Described) (script : Script) : Except (List Problem) File :=
  let classes := script.made.filterMap fun m => described.classes.find? m.id
  match script.text, classes with
  | .refused why, _ =>
    .error [{ unsupported := false, at_ := some (positionOf script why.place), text := s!"Syntax error: {why.what} (§{why.clause})." }]
  -- What is known of it can be wrong all the same: the name of its class.
  | .odd, _ | _, [] =>
    .error (notYet none "the syntax of this script" ::
      ((s.reports known script).1.filter (·.isError)).map (s.problem (s.view known)))
  | .read _ nodes, cls :: inner =>
    let v := s.view known
    let (diags, why) := s.reports known script
    let why := why ++ classes.flatMap described.why
    let notes := s.notes v script
    let diags := diags.filter fun d => !notes.misplaced.contains d.at_
    let errors := (diags.filter (·.isError)).map (s.problem v) ++ notes.problems
    let rests := if errors.isEmpty then (why.take 1).map (s.rests known script.id) else []
    -- What else is wrong in the bodies is still to be found.
    .ok { id := script.id, cls, inner, heads := script.made.map fun m => (m.id, m.head)
          related := script.made.flatMap fun m => m.related.map (·.2)
          exports := (script.made.filterMap (Exports.ofVariable v) ++ Exports.headings v script nodes).map (·.body)
          bodies := bodiesOf script, problems := errors ++ rests ++ s.limits v described script
          said := diags.filter (!·.isError), ignored := notes.ignored }

end Scripts

/-- With what the check of its scenes, resource files and settings gives. None where nobody has supplied them. -/
structure Whole extends Project where
  world : Option Scene.Scenes
  scenes : Option (List SceneBuilt)

/-- `host` answers for the engine, and has the numbers of the names. -/
def project (host : DeclView) (snapshot : Snapshot) : Whole :=
  let (s, known, inspected) := (scriptsOf host snapshot).solve
  let described := s.described known
  let view := s.view known
  { view, inspected, files := (s.all.drop 1).map (s.file known described), classes := described.classes, world := s.scenes
    position := s.position, span := s.span, rests := s.rests known, problem := s.problem view, scenes := s.scenesBuilt known }

end Front.Check.Program
