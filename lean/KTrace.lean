/-
`corek-trace`: the runs of tests/exec/runs.txt on Lean's Core-K semantics,
the cases the C++ executor runs (tests/exec/test_runs.cpp).
-/
import TestKit

namespace KTrace
open CoreK CoreE TestKit

def parseValue (text : String) : Option Value :=
  go text.length text.toSlice
where
  go : Nat → String.Slice → Option Value
    | 0, _ => none
    | fuel + 1, s => do
      if let some inner := s.dropPrefix? "Full(" then
        return .full (← go fuel (← inner.dropSuffix? ")"))
      if let some n := s.dropPrefix? "#" then return .handle (← n.toNat?)
      if let some (id, bit) := ((s.dropPrefix? "obj").map (·, 0)) <|> ((s.dropPrefix? "ref").map (·, 0x8000000000000000)) then
        let (id, b) := match id.copy.splitOn "@" with
          | [id, b] => (id, some b)
          | _ => (id.copy, none)
        let n ← id.toNat?
        guard (n + bit < UInt64.size)
        match b with
        | some b => return .bound (UInt64.ofNat (n + bit)) (← b.toNat?)
        | none => return .obj (UInt64.ofNat (n + bit))
      if let some n := s.dropPrefix? "fault" then return .fault (← n.toNat?)
      if let some n := s.dropPrefix? "reason" then return .reason (← n.toNat?)
      if let some n := s.dropPrefix? "ticket" then return .ticket (← n.toNat?)
      if let some n := s.dropPrefix? "sync" then return .ctx .sync (← n.toNat?)
      if let some n := s.dropPrefix? "run" then return .ctx .run (← n.toNat?)
      match s.copy with
      | "true" => return .bool true
      | "false" => return .bool false
      | "site" => return .site
      | "()" => return .unit
      | "Empty" => return .empty
      | _ =>
        let i ← s.toInt?
        let v := Int64.ofInt i
        guard (v.toInt == i)
        return .int v

def addSlot (p : Program) (store : Store) (slot : String) : Option Store := do
  let [name, rest] := slot.splitOn "[" | none
  let [keys, value] := rest.splitOn "]=" | none
  let i ← p.storages.findIdx? (·.name == name)
  let loc ← if keys.isEmpty then pure [] else (keys.splitOn ",").mapM parseValue
  return store.insert (UInt32.ofNat i, loc) (← parseValue value)

def words (s : String) : List String :=
  (s.splitToList Char.isWhitespace).filter (!·.isEmpty)

def parseAnswer (p : Program) (cmd body : String) : Option Input := do
  let (payload, slots) ← match body.splitOn ";" with
    | [vs] => some (vs, [])
    | [vs, after] => some (vs, words after)
    | _ => none
  let store ← slots.foldlM (addSlot p) {}
  match cmd, words payload with
  | "reply", i :: vs => return .reply (← i.toNat?) (← vs.mapM parseValue) store
  | "resume", [v] => return .resume (← parseValue v) store
  | "stop", [r] => return .stop (← parseValue r) store
  | _, _ => none

/-- A case in progress, with storage names resolved in its own program. -/
structure Case where
  line : Nat
  path : String
  p : Program
  eid : Nat
  args : List Value
  store : Store := {}
  answers : Array Input := #[]

def readCase (dir : System.FilePath) (line : Nat) (body : String) : IO Case := do
  let path :: entry :: args := words body
    | throw (IO.userError s!"line {line}: expected case <path> <entry> <args...>")
  let some vs := args.mapM parseValue
    | throw (IO.userError s!"line {line}: invalid arguments in {body}")
  let p ← try
    IO.ofExcept (CoreK.parse (← IO.FS.readFile (dir / path)))
  catch e => throw (IO.userError s!"line {line}: {path}: {e}")
  let some eid := p.entries.findIdx? (·.name == entry)
    | throw (IO.userError s!"line {line}: no entry {entry} in {path}")
  return { line, path, p, eid, args := vs }

def runCase (c : Case) (events : Bool) : String :=
  let (st, tr) := runK c.p (scripted c.answers) 10000 (CoreK.start c.p c.eid c.args c.store)
  if events then showRun c.p st.status tr else showStatus st.status

def runFile (runs dir : System.FilePath) (printOnly : Bool) : IO UInt32 := do
  let mut current : Option Case := none
  let mut total := 0
  let mut failed := 0
  for (raw, line) in ((← IO.FS.readFile runs).splitOn "\n").zipIdx 1 do
    let text := raw.trimAscii.copy
    if text.isEmpty || text.startsWith "#" then continue
    let cmd := (text.takeWhile (fun c : Char => !c.isWhitespace)).copy
    let body := (text.drop cmd.length).trimAsciiStart.copy
    let bad := IO.userError s!"line {line}: cannot read {text}"
    match current, cmd with
    | none, "case" => current := some (← readCase dir line body)
    | none, _ => throw bad
    | some c, "store" =>
      if !c.answers.isEmpty then throw bad
      let some store := addSlot c.p c.store body | throw bad
      current := some { c with store }
    | some c, "expect" | some c, "exit" =>
      if body.isEmpty then throw bad
      let got := runCase c (cmd == "expect")
      if printOnly then
        IO.println got
      else if got.trimAscii.copy == body then
        IO.println s!"ok {c.line}"
      else
        IO.println s!"FAIL {c.line} {c.path} {(c.p.entry c.eid).name}"
        IO.println s!"  want {body}"
        IO.println s!"  got  {got}"
        failed := failed + 1
      total := total + 1
      current := none
    | some c, _ =>
      let some answer := parseAnswer c.p cmd body | throw bad
      current := some { c with answers := c.answers.push answer }
  if let some c := current then
    throw (IO.userError s!"line {c.line}: case has no expect or exit")
  if !printOnly then IO.println s!"{total - failed}/{total} passed"
  return UInt32.ofNat (min 255 failed)

end KTrace

/-- `corek-trace <runs> <tests dir>` and `corek-trace --print <runs> <tests dir>`. -/
def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--print", runs, dir] => KTrace.runFile runs dir true
    | [runs, dir] => KTrace.runFile runs dir false
    | _ => throw (IO.userError "usage: corek-trace [--print] <runs> <tests dir>")
  catch e =>
    IO.eprintln e
    return 1
