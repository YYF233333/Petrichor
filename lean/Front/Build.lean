import Front.Build.Project
import Front.Build.Body
import Front.Build.Emit
import Front.Build.Wire

/-
The compiler: from the source files of a project to an artifact for each, or to why there is
none. A file with an error leaves the others their programs.
-/

namespace Front.Build
open Out

/-- Why there is no code of a body. -/
def Project.refused (p : Project) (f : File) (r : Refused) : List Problem :=
  match r.diags.filter Diag.isError, r.because with
  | [], some why => [p.rests f.id why]
  | [], none => [{ unsupported := true, at_ := none, text := "The compiler has no code for a part of this script, and no reason." }]
  | ds, _ => ds.map (problemOf p.view p.position p.span)

/-- What the check of all bodies finds, and not only that of the first with a problem: the problems, the bodies without one,
and the warnings and hints of both. -/
def Project.bodies (p : Project) (f : File) : List Problem × List Body × List Diag :=
  (f.bodies.map fun b => body p.view b.1 b.2).foldr (init := ([], [], [])) fun one (problems, bodies, said) =>
    match one with
    | .ok b => (problems, b :: bodies, b.said ++ said)
    | .error r => (p.refused f r ++ problems, bodies, r.diags.filter (!·.isError) ++ said)

/-- A file gets its program if it has no problem. What is said of it beside that decides nothing here (§7.1.2). -/
def Project.file (p : Project) (debug : Bool) (f : File) : Except (List Problem) Emitted × List Notice :=
  let (failed, bodies, said) := p.bodies f
  -- That something is not supported is said once at a place, and not where there is an error: a declaration that is not
  -- supported has a body that says so too, and one with an error would not get further without it.
  let among (ps : List Problem) (q : Problem) : Bool := q.unsupported && q.at_.isSome && ps.any (·.at_ == q.at_)
  let problems := failed.filter (!among f.problems ·) ++ f.problems
  let problems := problems.filter (!among (problems.filter (!·.unsupported)) ·)
  let program := if !problems.isEmpty then .error problems else
    (emit { debug, cls := f.cls, bodies, loc := locOf p.view, line := fun at_ => (p.position at_).map (·.line) }).mapError fun s =>
      [{ unsupported := true, at_ := s.at_.bind p.position, text := s.text }]
  (program, heard p.view p.position p.span f.ignored (f.said ++ said) problems)

/-! ## What the user reads -/

def shownAt (path : String) (at_ : Option Position) (text : String) : String :=
  match at_ with
  | some at_ => s!"{path}:{at_.line}:{at_.column}: {text}"
  | none => s!"{path}: {text}"

/-- A file can have both kinds, so each problem says which it is. -/
def Problem.shown (path : String) (p : Problem) : String :=
  shownAt path p.at_ s!"{if p.unsupported then "[unsupported] " else ""}{p.text}"

/-- A file with an error in its source is `invalid`, whatever else in it is not supported. -/
def built (path : String) (file : Except (List Problem) Emitted × List Notice) : Built :=
  let notices := file.2.map fun n => { hint := n.hint, code := n.code, text := shownAt path n.at_ n.text }
  match file.1 with
  | .ok program => { path, status := .done, program, errors := [], notices }
  | .error problems =>
    { path, status := if problems.all (·.unsupported) then .unsupported else .invalid
      program := ⟨.empty, .empty⟩, errors := (problems.map (·.shown path)).eraseDups, notices }

/-- `host` answers for the engine. -/
def build (host : DeclView) (s : Snapshot) : List Built :=
  let p := project host s
  (s.scripts.zip p.files).map fun (source, file) => built source.path <| match file with
    | .ok f => p.file s.debug f
    -- Of a file without a tree nothing else is known.
    | .error problems => (.error problems, [])

end Front.Build
