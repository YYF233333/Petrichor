import Front.Build.Answers
import Front.Build.Body
import Front.Build.Body.Named
import Front.Build.Early
import Front.Build.Emit
import Front.Build.Link
import Front.Build.Project
import Front.Build.Project.Scenes
import Front.Build.Wire

/-
The compiler: from the source files of a project to an artifact for each, or to why there is
none. A file with an error takes along those that need its program, and leaves the others theirs.
-/

namespace Front.Build
open Out

/-- Why there is no code of a body. -/
def Project.refused (p : Project) (f : File) (r : Refused) : List Problem :=
  match r.diags.filter Diag.isError, r.because with
  | [], some why => [p.rests f.id why]
  | [], none => [{ unsupported := true, at_ := none, text := "The compiler has no code for a part of this script, and no reason." }]
  | ds, _ => ds.map p.problem

/-- The bodies that have an interpretation and the diagnostics of all bodies of one file. -/
structure FileBodies where
  file : File
  bodies : List Body := []
  failed : List Problem := []
  said : List Diag := []

def Project.bodies (p : Project) (f : File) : FileBodies :=
  let bodies := (f.bodies.map fun b => body p.view b.1 b.2) ++ f.named p.view
  bodies.foldr (init := { file := f }) fun b out =>
    match b with
    | .ok b => { out with bodies := b :: out.bodies, said := b.said ++ out.said }
    | .error r => { out with failed := p.refused f r ++ out.failed, said := r.diags.filter (!·.isError) ++ out.said }

/-- A file is ready for a program if it has no problem. What is said of it beside that decides nothing here (§7.1.2). -/
def Project.checked (p : Project) (debug : Bool) (selected : FileBodies) (early : List Problem) :
    Except (List Problem) Checked × List Notice :=
  let ⟨f, bodies, failed, said⟩ := selected
  -- That something is not supported is said once at a place, and not where there is an error: a declaration that is not
  -- supported has a body that says so too, and one with an error would not get further without it.
  let among (ps : List Problem) (q : Problem) : Bool := q.unsupported && q.at_.isSome && ps.any (·.at_ == q.at_)
  let problems := failed.filter (!among f.problems ·) ++ early ++ f.problems
  let problems := problems.filter (!among (problems.filter (!·.unsupported)) ·)
  let checked := if !problems.isEmpty then .error problems else .ok
    { debug, cls := f.cls, inner := f.inner, classes := p.classes, bodies, uses := f.uses p.view bodies, loc := locOf p.view
      line := fun at_ => (p.position at_).map (·.line) }
  (checked, heard p.view p.position p.span f.ignored (f.said ++ said) problems)

/-- What makes the program of a file. -/
def Project.maker (p : Project) (library : CoreK.Program) (c : Checked) : Link.Maker where
  path := c.cls.path
  root := (Sym.of c.cls.name .self).text
  run sigma := do
    let file : Emit.M (Array CoreE.EEntry) := do
      let entries ← Emit.file
      -- By these rows it is known to be out of date once one of the classes has changed.
      for d in c.uses do discard <| Emit.scriptClass Emit.deep d
      return entries
    let (entries, s) ← (file.run { checked := c, library, view := p.view }).run { sigma }
    return { sigma := s.sigma, entries, owners := s.owners, lines := s.lines }
  fits whole := (c.cls :: c.inner).forM fun k => c.classes.answers k whole

/-- The programs of the files that are ready for one. -/
def Project.programs (p : Project) (debug : Bool) (ready : List Checked) : List (Except Link.Why Emitted) :=
  match Emit.library.get with
  | .ok library => Link.link debug (ready.map (p.maker library))
  | .error why => ready.map fun _ => .error (.stop { at_ := none, text := s!"src/ops/library.e: {why}" })

/-! ## What the user reads -/

/-- A file can have both kinds, so each problem says which it is. -/
def Problem.shown (path : String) (p : Problem) : String :=
  placed path p.at_ s!"{if p.unsupported then "[unsupported] " else ""}{p.text}"

/-- A file with an error in its source is `invalid`, whatever else in it is not supported. -/
def built (path : String) (file : Except (List Problem) Emitted × List Notice) : Built :=
  let notices := file.2.map fun n => { hint := n.hint, code := n.code, text := placed path n.at_ n.text }
  match file.1 with
  | .ok program => { path, status := .done, program, errors := [], notices }
  | .error problems =>
    { path, status := if problems.all (·.unsupported) then .unsupported else .invalid
      program := ⟨.empty, .empty⟩, errors := (problems.map (·.shown path)).eraseDups, notices }

private def dependencyProblem (path : String) (gap : Bool) : Problem :=
  let why := if gap then "the compiler does not support yet" else "has an error"
  { unsupported := gap, at_ := none, text := s!"This script uses \"{path}\", which {why}." }

/-- What became of each script, in the order of the snapshot. -/
def Project.built (p : Project) (s : Snapshot) : List Built :=
  -- A base in another file can fill a slot before an initializer in this one reads it.
  let selected := p.files.map (·.map p.bodies)
  let early := p.early (selected.flatMap fun file => file.toOption.elim [] (·.bodies))
  let files : List (String × Except (List Problem) Checked × List Notice) := (s.scripts.zip selected).map fun (source, file) => (source.path, match file with
    | .ok x => p.checked s.debug x (early x.file)
    -- Of a file without a tree nothing else is known.
    | .error problems => (.error problems, []))
  let ready := files.filterMap fun (path, checked, _) => checked.toOption.map (path, ·)
  let programs : Std.HashMap String (Except Link.Why Emitted) :=
    .ofList ((ready.map (·.1)).zip (p.programs s.debug (ready.map (·.2))))
  -- Whether nothing says anything against the source of the script, which has no program.
  let unsupported (path : String) : Bool := match files.find? (·.1 == path) with
    | some (_, .error problems, _) => problems.all (·.unsupported)
    | _ => true
  files.map fun (path, checked, notices) =>
    let made : Option (Except Link.Why Emitted) := programs[path]?
    let program : Except (List Problem) Emitted := match checked, made with
      | .error problems, _ => .error problems
      | .ok _, some (.ok program) => .ok program
      | .ok _, some (.error (.stop s)) => .error [{ unsupported := true, at_ := s.at_.bind p.position, text := s.text }]
      | .ok _, some (.error (.rests other)) =>
        .error [dependencyProblem other (unsupported other)]
      | .ok _, none => .error [{ unsupported := true, at_ := none, text := "The compiler has made no program of this script, and gives no reason." }]
    Build.built path (program, notices)

/-- `host` answers for the engine. -/
def build (host : DeclView) (s : Snapshot) : List Built :=
  let p := project host s
  p.built s

end Front.Build
