/-
What the test programs share (Main, MainE, KTrace): fixtures and their
reports, and runs with their stores, hosts and text.
-/
import CoreE.Trace
import CoreK.Text

namespace TestKit
open CoreK CoreE

/-! ## Fixtures -/

/-- The files of `dir` with extension `ext`, by name. -/
def files (dir : System.FilePath) (ext : String) : IO (Array System.FilePath) := do
  return ((← dir.readDir).map (·.path)).filter (·.extension == some ext) |>.qsort (·.toString < ·.toString)

def report (ok : Bool) (path : System.FilePath) (what : String) : IO Bool := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {path.fileName.getD ""}: {what}"
  return ok

/-- The first type of the table whose text reads as another type. -/
def misread (types : Array TyNode) : Option String :=
  let known := Std.HashMap.ofList (types.toList.zipIdx.map fun (n, i) => (n, UInt32.ofNat i))
  (List.range types.size).findSome? fun i =>
    let text := showTy types (UInt32.ofNat i)
    match (do (← lex text) |> fun toks => (do return (← parseTy, ← peek)).run { toks, types, tyMap := known }) with
    | .ok ((t, .eof), _) => if t.toNat == i then none else some s!"type {i} prints as {text}, which is type {t}"
    | .ok _ => some s!"type {i} prints as {text}, which has more than a type"
    | .error e => some s!"type {i} prints as {text}: {e}"

/-- A program's text reads and prints back unchanged, and so does that of every
type in its table. -/
def roundTrip {α : Type} (parse : String → Except String α) (print : α → String) (types : α → Array TyNode)
    (path : System.FilePath) : IO Bool := do
  let text ← IO.FS.readFile path
  match parse text with
  | .error e => report false path e
  | .ok p =>
    if let some e := misread (types p) then return ← report false path e
    let out := print p
    if out == text then return true
    IO.FS.writeFile (path.withExtension "printed") out
    report false path "printed text differs"

/-- `fmt <in> <out>` writes the canonical text of a program. -/
def format {α : Type} (parse : String → Except String α) (print : α → String) (src dst : String) : IO UInt32 := do
  match parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p => IO.FS.writeFile dst (print p); return 0

/-! ## Runs -/

/-- A slot of a store: its family's name, its locators and its content. -/
abbrev Slot := (String × List Value) × Value

structure RunCase where
  file : String
  entry : String
  args : List Value
  store : List Slot := []
  script : List Input := []
  expect : String

/-- The `RefCounted` object `ref<n>` (`CoreK.showObject`). -/
def item (n : UInt64) : Value := .obj (0x8000000000000000 ||| n)

/-- A row as an op names it: `value.copy[Item]`. -/
def rowText (p : Program) (name : String) (targs : Array TyId) : String := name ++ showArgs (showTy p.types) targs

def familyText (p : Program) (s : Storage) : String := rowText p s.name s.targs

def storeOf (p : Program) (xs : List Slot) : Store :=
  xs.foldl (init := {}) fun m ((name, loc), v) =>
    m.insert (UInt32.ofNat ((p.storages.findIdx? (familyText p · == name)).getD 0), loc) v

def reply (idx : Nat) (vs : List Value) : Input := .reply idx vs {}

/-- Answers the n-th request or wait of the trace with the n-th input. -/
def scripted (script : Array Input) : THost := fun tr =>
  let n := tr.countP fun | .ask .. | .park _ => true | _ => false
  script[n - 1]?.getD .none

def showVs (vs : List Value) : String := commas (vs.map Value.show)

def showStatus : Status → String
  | .run => "running"
  | .done k vs given handed =>
    s!"{k.tag}({showVs vs}) gives [{showVs given}]" ++ (if handed.isEmpty then "" else s!" hands [{showVs handed}]")
  | .stuck why => s!"stuck {repr why}"

def showEvent (p : Program) : Event → String
  | .load s key got => s!"load {slot s key}={got.show}"
  | .swap s key new old => s!"swap {slot s key}:{(new.map Value.show).getD "Empty"}<-{old.show}"
  | .ask r args => s!"{(p.requests[r.toNat]?.map fun q => rowText p q.name q.targs).getD "?"}({showVs args})"
  | .park t => s!"await {t.show}"
where
  slot (s : UInt32) (key : List Value) : String :=
    s!"{(p.storages[s.toNat]?.map (familyText p)).getD "?"}[{showVs key}]"

def showRun (p : Program) (st : Status) (tr : List Event) : String :=
  "; ".intercalate (tr.map (showEvent p)) ++ " => " ++ showStatus st

end TestKit
