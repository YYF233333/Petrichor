import CoreK.Text
import Front.Build
import TestKit.Project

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

open Front Types TestKit.Project

def main (args : List String) : IO UInt32 := do
  let out :: root :: files := args | IO.eprintln "build-test OUT ROOT FILE..."; return 1
  let scripts ← files.mapM fun (f : String) => return ({ path := s!"res://{f}", bytes := ← IO.FS.readBinFile (System.FilePath.mk root / f) } : Check.Program.Source)
  let written := scripts.flatMap fun s => match Grammar.read s.bytes with
    | .ok s => s.names.toList
    | .error _ => []
  let ns := names written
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
