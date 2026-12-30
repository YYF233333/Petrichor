/-
`corek-trace`: the runs of tests/exec/runs.txt on Lean's Core-K semantics,
the cases the C++ executor runs (tests/exec/test_runs.cpp).
-/
import TestKit

namespace KTrace
open CoreK CoreE TestKit

/-- A value without parts, as `Value.show` writes it. -/
def parseLeaf (text : String) : Option Value := do
  let s := text.toSlice
  if let some n := s.dropPrefix? "#" then return .handle (← n.toNat?)
  if let some (id, bit) := ((s.dropPrefix? "obj").map (·, 0)) <|> ((s.dropPrefix? "ref").map (·, 0x8000000000000000)) then
    let (id, b) := match id.copy.splitOn "@" with
      | [id, b] => (id, some b)
      | _ => (id.copy, none)
    let n ← id.toNat?
    guard (n + bit < UInt64.size)
    match b with
    | some b =>
      -- The class of the binding, which only a call through a slot asks for.
      let (b, cls) := match b.splitOn ":" with
        | [b, cls] => (b, cls)
        | _ => (b, "")
      return .bound (UInt64.ofNat (n + bit)) (← b.toNat?) cls
    | none => return .obj (UInt64.ofNat (n + bit))
  if let some digits := s.dropPrefix? "0x" then
    guard (digits.copy.length == 16)
    let n ← digits.copy.toList.foldlM (init := 0) fun n d => (hexDigit? d).map (16 * n + ·)
    return .float (UInt64.ofNat n)
  if let some n := s.dropPrefix? "fault" then return .fault (← n.toNat?)
  if let some n := s.dropPrefix? "reason" then return .reason (← n.toNat?)
  if let some n := s.dropPrefix? "ticket" then return .ticket (← n.toNat?)
  match text with
  | "true" => return .bool true
  | "false" => return .bool false
  | "site" => return .site
  | "()" => return .unit
  | _ =>
    let i ← s.toInt?
    let v := Int64.ofInt i
    guard (v.toInt == i)
    return .int v

/-- The items of `s` between the commas that no parenthesis encloses. -/
def splitItems (s : String) : List String :=
  if s.isEmpty then [] else
  let (items, last, _) := s.toList.foldl (init := (([] : List String), "", 0)) fun (items, item, depth) c =>
    if c == ',' && depth == 0 then (items ++ [item], "", 0)
    else (items, item.push c, if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth)
  items ++ [last]

/-- A value of type `t` as `Value.show` writes it, but without blanks:
`(ref1,5)`, `Give(ref1,3)`, `None`. -/
def parseValue (p : Program) (t : TyId) (text : String) : Option Value :=
  go (text.length + 1) t text
where
  go : Nat → TyId → String → Option Value
    | 0, _, _ => none
    | fuel + 1, t, s => do
      let tag := (s.takeWhile (· != '(')).copy
      let inside := (s.drop tag.length).copy
      let parts (ts : List TyId) : Option Value := do
        let items ← if inside.isEmpty then some [] else
          ((inside.toSlice.dropPrefix? "(").bind (·.dropSuffix? ")")).map fun s => splitItems s.copy
        guard (items.length == ts.length)
        return .product (← (items.zip ts).mapM fun (x, u) => go fuel u x)
      match p.kindOf (p.deref t) with
      | .ctx =>
        let some (.sum arms .context) := p.types[(p.deref t).toNat]? | none
        let fields ← arms.toList.lookup tag
        match tag, ← parts (fields.toList.map (·.2)) with
        | "sync", .pair (.int i) .unit => guard (i >= 0); return .ctx .sync i.toInt.toNat
        | "run", .pair (.handle task) .unit => return .ctx .run task
        | _, _ => none
      | .opt a =>
        if s == "Empty" then return .empty
        guard (tag == "Full")
        let .pair v _ ← parts [a] | none
        return .full v
      | .sum arms => return p.made (p.deref t) (some tag) (← parts (← arms.lookup tag)).items
      | .prod ts =>
        guard tag.isEmpty
        return p.made (p.deref t) none (← parts ts).items
      | _ => parseLeaf s

def parseValues (p : Program) (ts : List TyId) (texts : List String) : Option (List Value) := do
  guard (ts.length == texts.length)
  (ts.zip texts).mapM fun (t, s) => parseValue p t s

def addSlot (p : Program) (store : Store) (slot : String) : Option Store := do
  -- The family's type arguments can have brackets, its locators cannot.
  let [family, value] := slot.splitOn "]=" | none
  let parts := family.splitOn "["
  let i ← p.storages.findIdx? (familyText p · == "[".intercalate parts.dropLast)
  let keys ← parts.getLast?
  let s ← p.storages[i]?
  return store.insert (UInt32.ofNat i, ← parseValues p s.locators.toList (splitItems keys)) (← parseValue p s.content value)

def words (s : String) : List String :=
  (s.splitToList Char.isWhitespace).filter (!·.isEmpty)

/-- What a line of the script answers to the request or the wait where the run
stands, whose types say how its values read. -/
def parseAnswer (p : Program) (st : CoreK.State) (cmd body : String) : Option Input := do
  let (payload, slots) ← match body.splitOn ";" with
    | [vs] => some (vs, [])
    | [vs, after] => some (vs, words after)
    | _ => none
  let store ← slots.foldlM (addSlot p) {}
  match awaits p st, cmd, words payload with
  | .reply r, "reply", i :: vs =>
    let i ← i.toNat?
    return .reply i (← parseValues p (← r.replies[i]?).payload.toList vs) store
  | .park t, "resume", [v] => return .resume (← parseValue p t v) store
  | .park _, "stop", [r] => return .stop (← parseLeaf r) store
  | _, _, _ => none

/-- A case in progress, with storage names resolved in its own program. -/
structure Case where
  line : Nat
  path : String
  p : Program
  eid : Nat
  args : List Value
  store : Store := {}
  /-- The answers' lines: `reply`, `resume` or `stop`, and what follows it. -/
  answers : Array (String × String) := #[]

def readCase (dir : System.FilePath) (line : Nat) (body : String) : IO Case := do
  let path :: entry :: args := words body
    | throw (IO.userError s!"line {line}: expected case <path> <entry> <args...>")
  let p ← try
    IO.ofExcept (CoreK.parse (← IO.FS.readFile (dir / path)))
  catch e => throw (IO.userError s!"line {line}: {path}: {e}")
  let some eid := p.entries.findIdx? (·.name == entry)
    | throw (IO.userError s!"line {line}: no entry {entry} in {path}")
  let some vs := parseValues p (p.entry eid).inputs.toList args
    | throw (IO.userError s!"line {line}: invalid arguments in {body}")
  return { line, path, p, eid, args := vs }

/-- Runs the case again with each answer more, as the run says what the next
one answers. -/
def runCase (c : Case) (events : Bool) : Except String String :=
  go c.answers.toList #[]
where
  go (rest : List (String × String)) (given : Array Input) : Except String String :=
    let (st, tr) := runK c.p (scripted given) 10000 (CoreK.start c.p c.eid c.args c.store)
    match st.status, rest with
    | .run, (cmd, body) :: rest =>
      match parseAnswer c.p st cmd body with
      | some a => go rest (given.push a)
      | none => .error s!"line {c.line}: the run does not take the answer {cmd} {body}"
    | _, _ => .ok (if events then showRun c.p st.status tr else showStatus st.status)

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
      let got ← IO.ofExcept (runCase c (cmd == "expect"))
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
      unless cmd == "reply" || cmd == "resume" || cmd == "stop" do throw bad
      current := some { c with answers := c.answers.push (cmd, body) }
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
