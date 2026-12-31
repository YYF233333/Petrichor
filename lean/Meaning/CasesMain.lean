import Meaning.Cases

namespace Meaning.Cases

def compare (trees dir : String) : IO UInt32 := do
  let mut t : Total := {}
  let input ← IO.getStdin
  for line in (← IO.FS.lines trees) do
    let requests : List Input ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Lean.Json.parse (← input.getLine))))
    let h ← IO.ofExcept (Handed.read line)
    let some first := h.files.head? | throw (IO.userError s!"{h.name}: no file")
    let v := judge h (← IO.FS.readFile (System.FilePath.mk dir / first.path)) (requests.map Input.read)
    for l in v.lines do IO.println l
    t := t.add v
    if let .accepted := v.standing then t := { t with coverage := t.coverage.add h }
  for l in t.lines do IO.println l
  return if t.good then 0 else 1

end Meaning.Cases
