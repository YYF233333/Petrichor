module

public import Front.Check.Program.Project.Solve
public import Front.Check.Program.Notes
public import Front.Check.Scene

public section

/-
What the check of the scenes, the resource files and the autoloads of a project gives (§6.6.1, §7.1.2). The rules
are those of `Front.Check.Scene`, on scenes as `Front.Scene` opens them. Here each report gets its place and its text.

None of it takes a program away. Whether a script can run, its own file says, and a scene that lacks a value can still
be tried in the editor. The check on the command line and an export count every error (§7.1.2). So all of them get the
same answer.

What was not checked is a `Gap` and never silence: a rule that rests on something unknown reports nothing, which looks
as if nothing were wrong.
-/

namespace Front.Check.Program
open Types Out

/-- Of a mistake in the file itself, as `Issue.code` is of those that the rules find. -/
def codeOf : Scene.Why → String
  | .missing _ => "no_file"
  | .other _ => "not_scene"
  | .itself _ => "cycle"
  | _ => "broken_file"

/-- The project has it, and this compiler does not look. All else that is not known, only the project can tell. -/
def isOurs : Scene.Why → Bool
  | .unread _ .notAsked => true
  | _ => false

namespace Scripts
variable (s : Scripts) (known : Known)

/-- What rests on `why` was not checked. -/
def gapOf (why : Reason) : Gap :=
  let (file, unsupported) := s.blame known (origin known (s.made.size + 1) why)
  let what := if unsupported then "uses something that the compiler does not support yet" else "has an error"
  { unsupported, text := s!"What rests on \"{s.fact (.path file)}\" was not checked, because that file {what}." }

/-- The class, if it is one of this language. -/
def own? : Option ClassRef → Option DeclId
  | some (.script d) => if s.made.contains d then some d else none
  | _ => none

/-- What the rules find in a file, or in the settings. `place` puts a text behind its place in the file. `classes` are those whose
variables all need a value here (`Check.filled_6_6_1`), and which these are is not always known. -/
def ruled (file : Option UInt32) (path : String) (place : Stand → String → String) (classes : List DeclId) : SceneBuilt :=
  let v := s.view known
  let (done, diags) := (Check.savedRules file).run v ()
  let (lacking, said) := diags.partition isGap
  let text (d : Diag) : String := place d.at_ (s.textOf v path d)
  let unseen (d : Diag) : String := match d.issue with
    | .unknownMember _ (.script c) =>
      s!"What this names in {quoted (s.fact (.path c.file))} was not checked, as the compiler does not read the members of scripts of other languages yet."
    | _ => (s.problem v d).text
  let because := match done, lacking with
    -- What the compiler lacks is said below.
    | .error (.internal _), _ :: _ | .ok _, _ => []
    | .error why, _ => [why]
  let open_ := classes.eraseDups.filterMap fun d => (known.find? (.required d)).bind (·.because.head?)
  { path
    errors := (said.filter (·.isError)).map fun d => { code := d.issue.code, text := text d }
    notices := (said.filter (!·.isError)).map fun d => { hint := d.issue.severity == .hint, code := d.issue.code, text := text d }
    gaps := (because ++ open_).eraseDups.map (s.gapOf known) ++
      (lacking.map unseen).eraseDups.map fun text => { unsupported := true, text } }

def sceneBuilt (w : Scene.Scenes) (file : UInt32) : SceneBuilt :=
  let path := w.pathOf file
  let stored := w.stored file
  let place (at_ : Stand) (text : String) : String :=
    let (path, at_) := match at_ with | .saved _ spot => s.savedPlace stored file spot | at_ => s.standing at_
    placed path at_ text
  -- As `Check.object` has it: a scene that others use may leave a value to them (§6.6.1).
  let classes := (stored.map (·.saved)).elim [] fun saved =>
    if saved.role == .used && saved.objects.head?.any (·.path.isSome) then [] else saved.objects.filterMap (s.own? ·.cls.script)
  let ruled := s.ruled known (some file) path place classes
  let text (g : Scene.Gap) : String := placed (w.pathOf g.file) (g.mark.map fun m => ⟨m.line, m.column⟩) g.why.text
  -- A mistake in another file is one of that file, and here only something that is not known.
  let (wrong, open_) := (w.gaps file).partition fun g => g.file == file && g.why.wrong
  { ruled with
    errors := wrong.map (fun g => { code := codeOf g.why, text := text g }) ++ ruled.errors
    gaps := open_.map (fun g => { unsupported := isOurs g.why, text := text g }) ++ ruled.gaps }

/-- The main scene and the autoloads: whether they are there, and whether a script can be an autoload. A scene among them has its
own check. -/
def settingsBuilt (w : Scene.Scenes) : SceneBuilt :=
  let v := s.view known
  let named := (w.world.main.map ("The main scene", ·)).toList ++ w.world.autoloads.map fun a => (s!"The autoload {quoted a.name}", a.path)
  let (gone, unseen) := (named.filterMap fun (what, path) => match w.paths.find "" path with
    | .missing => some (what, Scene.Why.missing path)
    | .unseen => some (what, .unseen path)
    | _ => none).partition (·.2.wrong)
  let text (what : String) (why : Scene.Why) : String := placed settings none s!"{what}: {why.text}"
  let place : Stand → String → String
    | .autoload n, text => placed settings none s!"The autoload {quoted (v.text n)}: {text}"
    | _, text => placed settings none text
  let classes := (v.fact .autoloads).filterMap fun a => match a.resource with
    | .script c => s.own? c
    | _ => none
  let ruled := s.ruled known none settings place classes
  { ruled with
    errors := gone.map (fun (what, why) => { code := codeOf why, text := text what why }) ++ ruled.errors
    gaps := unseen.map (fun (what, why) => { unsupported := isOurs why, text := text what why }) ++ ruled.gaps }

/-- The scene and resource files. One that nobody has read is among them, or it would seem to be in order. An imported file,
as a model, is not: it has no script of the project. -/
def toCheck (w : Scene.Scenes) : List UInt32 :=
  w.world.files.zipIdx.filterMap fun (f, i) =>
    if f.held matches .layer _ || f.held matches .unread _ && Scene.isPath f.path then some (w.paths.scripts.size + 1 + i).toUInt32 else none

/-- By their paths, and the settings behind them. None where nobody has supplied them. -/
def scenesBuilt : Option (List SceneBuilt) :=
  s.scenes.map fun w => (toCheck w).map (s.sceneBuilt known w) ++ [s.settingsBuilt known w]

end Scripts

end Front.Check.Program
