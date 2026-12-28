import Front.Input
import Front.ProgramWire
import Front.Resolve
import Front.Sample

/-
Runs the calls that work out headers (`Front.Resolve`) on the project `legal` of `Front.Sample`, whose answers
were worked out by hand. Each call has to give the answer that stands there, and to need every item that it asks
for: with an error in its place the call must come out differently. No theorem sees a question asked too much,
since the results are the same. In a project it could close a circle that is none.

Given a folder, it also writes an input and an answer of a build there, for the tests of C++.
-/

open Types Front Front.Sample

namespace HeaderTest

/-! ## What `legal` writes -/

def n (s : String) : Written := .name 0 (nameOf s)

def extended : List (DeclId × Written) :=
  [(main, n "Node"), (d, n "Base"), (broken, n "Nowhere"), (child, n "Ints"), (x, n "Inner"), (inner, n "Node")]

def typed : List ((DeclId × Part) × Written) :=
  [((message, .value), n "String"), ((baseN, .value), n "int"), ((holderGet, .result), n "T"),
    ((dGet, .result), n "S"), ((itemValue, .value), n "T"), ((circleR, .value), n "float")]

def headers : List Item :=
  let declared : List Item := shared.flatMap fun (d, e) =>
    (if e.typeParams.isEmpty then [] else [.params d]) ++
    (match e.kind with
      | .cls => [.base d, .cls d]
      | .iface => [.iface d]
      | .const => if e.typed then [] else [.alias d none]
      | _ => [])
  declared ++ typed.map fun ((d, p), _) => Item.type d p

/-! ## The calls -/

/-- The call that works out a header, with the errors it reports. -/
def call (v : DeclView) : (i : Item) → i.Ans × DeclView.Report
  | .alias k u => v.solveAlias k u (.apply 0 (n "Stack") [n "int"])
  | .base c => v.solveBase c (extended.lookup c)
  | .params g => v.solveParams g (if g = holder then [[n "Ord"]] else [[]])
  | .cls c => v.solveCls c (if c = d then [.apply 0 (n "Holder") [n "S"]] else [])
  | .iface i => v.solveIface i []
  | .type g p => match typed.lookup (g, p) with
    | some w => v.solveType g p w
    | none => (none, {})
  | i => ((inferInstance : Inhabited i.Ans).default, {})

def placeholder (i : Item) : i.Ans := (inferInstance : Inhabited i.Ans).default

def same : (i : Item) → i.Ans → i.Ans → Bool
  | .alias .., a, b => a == b
  | .base _, a, b => a == b
  | .params _, a, b => a == b
  | .cls _, a, b => a == b
  | .iface _, a, b => a == b
  | .type .., a, b => a == b
  | .legal _, a, b => a == b
  | _, _, _ => false

/-- The call on `legal`, and the items that it asks for. -/
@[noinline] unsafe def watch (i : Item) : IO ((i.Ans × DeclView.Report) × List Item) := do
  let log ← IO.mkRef (#[] : Array Item)
  let view : DeclView := { legal with item := fun j => unsafeBaseIO do
    log.modify (·.push j)
    return legal.item j }
  let a ← IO.lazyPure fun _ => call view i
  return (a, (← log.get).toList.eraseDups)

unsafe def check (i : Item) : IO Unit := do
  let ((a, said), asked) ← watch i
  unless same i a (legal.item i) do throw <| .userError s!"{repr i} has another answer than the one worked out"
  unless said.errors.isEmpty == (i != Item.base broken) do throw <| .userError s!"{repr i} reports {said.errors.length} errors"
  if i.failed a && said.errors.isEmpty && said.because.isEmpty then
    throw <| .userError s!"{repr i} failed and does not say why"
  for j in asked do
    unless legal.mayAsk i j do throw <| .userError s!"{repr i} asked for {repr j}"
    -- An answer or a result that is an error itself shows nothing.
    if same i a (placeholder i) || same j (legal.item j) (placeholder j) then continue
    let without : DeclView := { legal with item := fun k => if k = j then placeholder k else legal.item k }
    let (b, others) := call without i
    if same i a b && said == others then throw <| .userError s!"{repr i} does not need {repr j}"

end HeaderTest

/-- C++ constructs this input independently and reads the answer with the production decoder. -/
private def buildSample (folder : System.FilePath) : IO Unit := do
  let path := "res://café.pet"
  let layer : Front.Scene.Layer :=
    { externals := [], subs := [], nodes := [], connections := [], broken := none
      own := some { id := "", type := "Resource", props := [
        { name := "values", value := .array none [.int (-7), .string "家"] }] } }
  let world : Front.Scene.World :=
    { files := [⟨"res://a.tres", "Resource", .layer layer⟩,
                ⟨"res://b.gd", "Script", .script ⟨some "B", some (.engine "Node"), [path]⟩⟩,
                ⟨"res://c.scn", "PackedScene", .unread .notAsked⟩,
                ⟨"res://d.png", "", .other⟩]
      skipped := ["res://skip/"], uids := [("uid://a", path)], main := some "res://c.scn"
      autoloads := [⟨"Game", path, true⟩] }
  let input := Front.ProgramWire.snapshot.encode ⟨true, [⟨path, "extends Node\n".toUTF8⟩], some world⟩
  let output := Front.ProgramWire.answer
    [⟨path, .unsupported, ⟨.empty, .empty⟩, ["missing"], [⟨true, "unused", "家"⟩]⟩]
    (some [⟨"res://a.tres", [⟨"broken", "line 3"⟩], [], [⟨false, "file"⟩]⟩])
  IO.FS.writeBinFile (folder / "build.input") input
  IO.FS.writeBinFile (folder / "build.answer") output

unsafe def main (args : List String) : IO Unit := do
  if let some folder := args.head? then
    IO.FS.createDirAll folder
    buildSample folder
  for i in HeaderTest.headers do HeaderTest.check i
  IO.println s!"{HeaderTest.headers.length} headers have the answers worked out by hand"
