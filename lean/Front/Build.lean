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

/-- Why there is no code of a body. `diags` can have warnings too. -/
def Project.refused (p : Project) (f : File) (r : Refused) : List Problem :=
  match r.diags.filter Diag.isError, r.because with
  | [], some why => [p.rests f.id why]
  | [], none => [{ unsupported := true, at_ := none, text := "The compiler has no code for a part of this script, and no reason." }]
  | ds, _ => ds.map (problemOf p.view p.position)

/-- The problems of all bodies are found, and not only those of the first that has one. -/
def Project.bodies (p : Project) (f : File) : Except (List Problem) (List Body) :=
  let (failed, bodies) := (f.bodies.map fun b => body p.view b.1 b.2).foldr (init := ([], [])) fun one (failed, bodies) =>
    match one with
    | .ok b => (failed, b :: bodies)
    | .error r => (p.refused f r :: failed, bodies)
  if failed.isEmpty then .ok bodies else .error failed.flatten

def Project.file (p : Project) (debug : Bool) (f : File) : Except (List Problem) Emitted := do
  let bodies ← (p.bodies f).mapError (· ++ f.problems)
  if !f.problems.isEmpty then throw f.problems
  (emit { debug, cls := f.cls, bodies, loc := locOf p.view, line := fun at_ => (p.position at_).map (·.line) }).mapError fun s =>
    [{ unsupported := true, at_ := s.at_.bind p.position, text := s.text }]

/-- A file can have both kinds, so each problem says which it is. -/
def Problem.shown (path : String) (p : Problem) : String :=
  let place := match p.at_ with
    | some at_ => s!"{path}:{at_.line}:{at_.column}"
    | none => path
  s!"{place}: {if p.unsupported then "[unsupported] " else ""}{p.text}"

/-- A file with an error in its source is `invalid`, whatever else in it is not supported. -/
def built (path : String) : Except (List Problem) Emitted → Built
  | .ok program => { path, status := .done, program, errors := [] }
  | .error problems =>
    { path, status := if problems.all (·.unsupported) then .unsupported else .invalid
      program := ⟨.empty, .empty⟩, errors := (problems.map (·.shown path)).eraseDups }

/-- `host` answers for the engine. -/
def build (host : DeclView) (s : Snapshot) : List Built :=
  let p := project host s
  (s.scripts.zip p.files).map fun (source, file) => built source.path (file.bind (p.file s.debug))

end Front.Build
