import Front.Check.Lookup
import Front.Check.Sample

/-
Every entry of the table of the language's operations, at values without a holding, with one,
and at a type parameter: its code keeps the rules of Core-E, and raises the program errors
that methods.txt gives it.
-/

namespace Problems.Table.Builtin
open Check Types Sample

abbrev int : Ty := .builtin .int
abbrev str : Ty := .builtin .string

def kindOf : Ty → String
  | .builtin b => builtinName b
  | _ => "X"

/-- Types for `n` variables. -/
def choices : Nat → List (List Ty)
  | 0 => [[]]
  | n + 1 => [int, str, .param ⟨⟨9, 0⟩, 0⟩].flatMap fun t => (choices n).map (t :: ·)

/-- A packed array settles the type of its items. -/
def typesFor (name : String) (e : Builtin.Entry) : List (List Ty) :=
  if name.startsWith "packed_" then [[.builtin .packedInt32Array, int], [.builtin .packedStringArray, str]]
  else choices e.vars

/-- The errors that the program raises by a check of its own, and whether something in it can
fail by itself: an entry of the library, or a request that answers with an error. -/
def raised (p : CoreK.Program) : List String × Bool :=
  let named := p.requests.toList.filterMap fun r =>
    if r.name.startsWith "rt.fail_with." then some (r.name.drop 13).toString
    else if r.name.startsWith "rt.fail." then some (r.name.drop 8).toString else none
  let mine := p.contracts.toList.filter (·.name != "f")
  let asks := p.requests.toList.filter fun r => !r.name.startsWith "rt.fail" && r.replies.any (·.kind == .fault)
  -- `Sample.written` asks for this one itself.
  (named.erase "SlotEmpty", !mine.isEmpty || !asks.isEmpty)

/-- Checks that a row makes and an entry can never fail, with the reason. -/
def never : List (String × String) :=
  -- It inserts at 0, and a place at the front is always there.
  [("array_push_front", "IndexOutOfRange")]

/-- Where methods.txt and library.e disagree, and neither is corrected yet. -/
def disagree : List (String × String) :=
  -- `object.handles` answers without an error, also for an object that is gone.
  [("in__StringName_Object", "ObjectFreed")]

/-- What is wrong with an entry, and how many forms it has. -/
def wrong (name : String) (faults : List String) (e : Builtin.Entry) : List String × Nat := Id.run do
  let mut found := []
  let mut forms := 0
  for ts in typesFor name e do
    for given in List.range 8 do
      if let some f := e.form ts given then
        forms := forms + 1
        let (p, why) := written (f.run names .none)
        if let some why := why then found := s!"{name} at {ts.map kindOf}, {given} given: {why}" :: found
        let (errors, fails) := raised p.sigma
        for k in errors do
          if !faults.contains k && !never.contains (name, k) then found := s!"{name} raises {k}, which methods.txt does not say" :: found
        if !fails then
          for k in faults do
            if !errors.contains k && !disagree.contains (name, k) then found := s!"{name} cannot raise {k}, which methods.txt says" :: found
      else if e.least ≤ given && given ≤ (e.params ts).length then
        found := s!"{name} has no form for {given} arguments" :: found
  if forms == 0 then found := s!"{name} has no form" :: found
  return (found.eraseDups, forms)

#eval show IO Unit from do
  let mut forms := 0
  let mut found := []
  for (name, faults, e) in Builtin.Table.all do
    let (w, n) := wrong name faults e
    found := found ++ w
    forms := forms + n
  unless found.isEmpty do throw (.userError ("\n".intercalate found))
  IO.println s!"{Builtin.Table.all.length} entries, {forms} forms"

/-! ## The entries by hand -/

open SyntaxKinds in
def operators : List BinaryOp :=
  [.in_, .notIn, .equal, .notEqual, .less, .lessEqual, .greater, .greaterEqual, .bitOr, .bitXor, .bitAnd, .shiftLeft,
   .shiftRight, .add, .subtract, .multiply, .divide, .modulo, .power]

/-- Types for both sides of an operator. -/
def sides : List Ty :=
  [int, .builtin .float, .builtin .bool, str, .builtin .stringName, .builtin .bareDict, .array str, .dict str int,
   .option str, .signal () [int], .task int, Ty.mkFunc false [int] [] none str, .param ⟨⟨9, 0⟩, 0⟩, .variant]

/-- What is wrong with the entries at the types that they are asked for. -/
def wrongAt (what : String) (es : List Builtin.Entry) (tss : List (List Ty)) (given : List Nat) : List String × Nat := Id.run do
  let mut found := []
  let mut forms := 0
  for e in es do
    for ts in tss do
      for n in given do
        if let some f := e.form ts n then
          forms := forms + 1
          if let some why := (written (f.run names .none)).2 then found := s!"{what}, {n} given: {why}" :: found
  return (found.eraseDups, forms)

#eval show IO Unit from do
  let mut forms := 0
  let mut found := []
  for op in operators do
    for l in sides do
      for r in sides do
        let (w, n) := wrongAt s!"{reprStr op} {kindOf l} {kindOf r}" (Builtin.binary op l r) [[], [l, r], [int, int], [str, int]] [2]
        found := found ++ w
        forms := forms + n
  for w in Front.words do
    let n := UInt32.ofNat (Front.words.idxOf w)
    for given in List.range 6 do
      let any := [List.replicate given int, List.replicate given str, List.replicate given .variant, [], [int], [str, int]]
      let (e, k) := wrongAt w (Builtin.called n given) any [given]
      found := found ++ e
      forms := forms + k
  for t in sides do
    let (w, n) := wrongAt s!"{kindOf t}(...)" (Builtin.explicit t) [[], [str], [int]] [0, 1]
    found := found ++ w
    forms := forms + n
    for r in [t, .array t, .dict t t, .array (.builtin .packedByteArray), .builtin .packedByteArray, .builtin .packedStringArray] do
      if let some x := Builtin.index r then
        forms := forms + 1
        if let some why := unfit x.read then found := s!"{kindOf r}[k]: {why}" :: found
        if let some f := x.write then
          forms := forms + 1
          if let some why := unfit f then found := s!"{kindOf r}[k] = v: {why}" :: found
  unless found.isEmpty do throw (.userError ("\n".intercalate found.eraseDups))
  IO.println s!"{forms} forms by hand and by lookup"

end Problems.Table.Builtin
