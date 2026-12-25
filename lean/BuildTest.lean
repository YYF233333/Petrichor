import CoreK.Text
import Front.Build
import Front.Check.Program

/-!
Compiles scripts as `PETRICHOR_FRONT_BUILD` does, without an engine.

    build-test OUT ROOT FILE...     writes to the folder OUT for each file the artifact `N.petk`, its
                                    table `N.lines` and the program as text `N.txt`, N from 0 on

ROOT is the folder of the project, and a FILE is named by its path in there. A line for each file
says what became of it: `done`, `invalid` or `unsupported`, a tab and its path. Its errors stand
behind it, each on a line with a tab before it, and then its warnings and hints: a tab, `warning` or
`hint`, a tab, the name that `@warning_ignore` takes, a tab, and the text. The exit code tells only
whether the program ran.

The host here is a stand-in: it knows only the classes in `classes`, with a few of their methods, and
no operators of the engine. That a program uses the engine rightly, only a run in Godot can show.
-/

open Front Types

structure EngineClass where
  name : String
  base : Option String
  /-- Virtual methods that give nothing, by the types of their parameters. -/
  virtuals : List (String × List (String × Builtin)) := []
  /-- Other methods that take and give nothing. -/
  methods : List String := []

/-- Each behind its base. -/
def classes : List EngineClass := [
  { name := "Object", base := none, methods := ["free"] },
  { name := "RefCounted", base := "Object" },
  { name := "Resource", base := "RefCounted" },
  { name := "Node", base := "Object"
    virtuals := [("_ready", []), ("_enter_tree", []), ("_exit_tree", []), ("_process", [("delta", .float)]), ("_physics_process", [("delta", .float)])] },
  { name := "CanvasItem", base := "Node", virtuals := [("_draw", [])] },
  { name := "Node2D", base := "CanvasItem" }]

structure Names where
  texts   : Array String
  numbers : Std.HashMap String NameId

def Names.of (texts : List String) : Names :=
  texts.foldl (init := ⟨#[], {}⟩) fun all s =>
    if all.numbers.contains s then all else ⟨all.texts.push s, all.numbers.insert s all.texts.size.toUInt32⟩

def Names.number (ns : Names) (s : String) : NameId := (ns.numbers[s]?).getD 0xFFFFFFFF
def Names.text (ns : Names) (n : NameId) : String := (ns.texts[n.toNat]?).getD ""

def classOf (ns : Names) (c : ClassRef) : Option EngineClass :=
  match c with
  | .engine n => classes.find? (·.name == ns.text n)
  | .script _ => none

/-- The class and those above it. -/
def upward (c : EngineClass) : Nat → List EngineClass
  | 0 => []
  | n + 1 => c :: ((c.base.bind fun b => classes.find? (·.name == b)).elim [] (upward · n))

def chain (c : EngineClass) : List EngineClass := upward c classes.length

/-- The method `m` that the class itself declares. -/
def EngineClass.method? (c : EngineClass) (ns : Names) (m : String) : Option HostMember :=
  match c.virtuals.lookup m with
  | some params => some (.method { params := params.map fun (x, t) => { name := ns.number x, type := .builtin t }, result := .void, virtual := true })
  | none => if c.methods.contains m then some (.method { params := [], result := .void }) else none

def answer (ns : Names) : (f : Fact) → f.Ans
  | .text n => ns.text n
  | .name s => ns.number s
  | .global n => ((classes.find? (·.name == ns.text n)).map fun _ => Global.host (.engine n)).toList
  | .hostClass c => (classOf ns c).map fun e =>
      { base := e.base.map fun b => .engine (ns.number b), depth := (chain e).length - 1, create := none }
  | .hostNames c => (classOf ns c).elim [] fun e => (e.virtuals.map (·.1) ++ e.methods).map ns.number
  | .hostMember (.cls c) n => (classOf ns c).bind fun e =>
      (chain e).findSome? fun up => (up.method? ns (ns.text n)).map (some (.engine (ns.number up.name)), ·)
  | _ => default

def host (ns : Names) : DeclView := { fact := answer ns, item := fun _ => default }

def main (args : List String) : IO UInt32 := do
  let out :: root :: files := args | IO.eprintln "build-test OUT ROOT FILE..."; return 1
  let scripts ← files.mapM fun (f : String) => return ({ path := s!"res://{f}", bytes := ← IO.FS.readBinFile (System.FilePath.mk root / f) } : Check.Program.Source)
  let written := scripts.flatMap fun s => match Grammar.read s.bytes with
    | .ok s => s.names.toList
    | .error _ => []
  let ns := Names.of (words.toList ++ classes.flatMap (fun c => c.name :: c.methods ++ c.virtuals.flatMap fun m => m.1 :: m.2.map (·.1)) ++ written ++
    (List.range 16).map (s!"_{·}") ++ ["message", "REQUESTED", "OWNER_FREED", "AWAITED_FREED"])
  let folder := System.FilePath.mk out
  IO.FS.createDirAll folder
  let checked := Check.Program.check (host ns) { debug := true, scripts }
  for (b, i) in (Build.assemble checked).zipIdx do
    let status ← match b.status with
      | .done => do
        IO.FS.writeBinFile (folder / s!"{i}.petk") b.program.artifact
        IO.FS.writeBinFile (folder / s!"{i}.lines") b.program.lines
        let (p, admission) ← IO.ofExcept (KArtifact.decode b.program.artifact)
        if admission == .none then throw (IO.userError s!"{b.path}: the artifact does not say that it was admitted")
        IO.FS.writeFile (folder / s!"{i}.txt") p.print
        pure "done"
      | .invalid => pure "invalid"
      | .unsupported => pure "unsupported"
    IO.println s!"{status}\t{b.path}"
    for e in b.errors do IO.println s!"\t{e}"
    for n in b.notices do IO.println s!"\t{if n.hint then "hint" else "warning"}\t{n.code}\t{n.text}"
  return 0
