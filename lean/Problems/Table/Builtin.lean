import Language.Table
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

end Problems.Table.Builtin
