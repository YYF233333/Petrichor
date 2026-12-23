/-
The command of `Meaning.Cases`, apart from it so that another program can use the count.
-/
import Meaning.Cases

open Meaning in
def main (args : List String) : IO UInt32 := do
  let [trees, dir] := args | IO.eprintln "CasesMain.lean TREES CASES"; return 2
  let mut t : Cases.Total := {}
  for line in (← IO.FS.lines trees) do
    let (v, h) ← match Handed.read line with
      | .error e => pure (({ name := (line.take 80).toString, standing := .unread e } : Cases.Verdict), none)
      | .ok h => match h.files.head? with
        | none => pure ({ name := h.name, standing := .unread "no file" }, none)
        | some first => pure (Cases.judge h (← IO.FS.readFile (System.FilePath.mk dir / first.path)), some h)
    for l in v.lines do IO.println l
    t := t.add v
    if let (.accepted, some h) := (v.standing, h) then t := { t with coverage := t.coverage.add h }
  for l in t.lines do IO.println l
  return if t.good then 0 else 1
