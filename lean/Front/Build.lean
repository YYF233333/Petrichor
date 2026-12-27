module

public import Front.Verify.Dispatch
public import Front.Build.Generic
public import Front.Build.Emit
public import Front.Build.Link
public import Front.Build.Output

public section

/-
From the checked files of a project to an artifact for each, or to why there is
none. A file with an error takes along those that need its program, and leaves the others theirs.
-/

namespace Front.Build
open Out Front.Check.Program

/-- What makes the program of a file. -/
def maker (p : Analysis) (library : Emit.Library) (tasks : Bool) (c : Check.Program.Checked) : Link.Maker where
  path := c.cls.path
  root := (Sym.of c.cls.name .self).text
  run sigma := do
    let file : Emit.M (Array CoreE.EEntry) := do
      let entries ← Emit.file
      -- By these rows it is known to be out of date once one of the classes has changed.
      for d in c.uses do discard <| Emit.scriptClass Emit.deep d
      return entries
    let (entries, s) ← (file.run { checked := c, library, tasks, externals := p.externals }).run { sigma }
    return { sigma := s.sigma, entries, owners := s.owners, lines := s.lines }
  fits whole := (c.cls :: c.inner).forM fun k => Verify.Classes.answers c.classes k whole

/-- The programs of the files that are ready for one. -/
def programs (p : Analysis) (ready : List Check.Program.Checked) : List (Except Link.Why Emitted) :=
  match Emit.library.get with
  | .ok library =>
    -- All files have the same declarations, and any of them can use a generic one of another.
    let expanded := Generic.expanded p.externals Emit.deep ready
    let tasks := expanded.scripts.any fun c =>
      (c.cls :: c.inner).any (fun k => k.funcs.any (·.async) || k.values.any fun (_, v) => v.funcs.any (·.async)) ||
      c.bodies.any (fun b => b.closures.any fun f => f.head.type matches .func true ..)
    (Link.link p.debug (expanded.scripts.map (maker p library tasks))).map fun made => made.mapError fun
      | .stop s => .stop { s with at_ := s.at_.map expanded.place }
      | why => why
  | .error why => ready.map fun _ => .error (.stop { at_ := none, text := s!"reading the library rows: {why}" })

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
      program := ⟨.empty, .empty⟩, errors := (problems.map (Problem.shown path)).eraseDups, notices }

private def dependencyProblem (path : String) (gap : Bool) : Problem :=
  let why := if gap then "the compiler does not support yet" else "has an error"
  { unsupported := gap, at_ := none, text := s!"This script uses \"{path}\", which {why}." }

/-- What became of each script, in the order of the snapshot. -/
def assemble (p : Analysis) : List Built :=
  let files := p.files
  let ready := files.filterMap fun (path, checked, _) => checked.toOption.map (path, ·)
  let programs : Std.HashMap String (Except Link.Why Emitted) :=
    .ofList ((ready.map (·.1)).zip (programs p (ready.map (·.2))))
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

end Front.Build
