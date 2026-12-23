/-
What is handed over for one program: its trees, its sources, where their places stand in the
text, and its Core-E. A file of programs has one line of JSON for each (`Handed.line`), whose
form Lean derives (`Meaning.Json`).

Whoever hands over
- makes the trees from the decisions that the Core-E is written from, and not from the Core-E;
- gives the parser's own tree of each whole file to `Handed.make`, which turns it into the nodes
  that the comparison reads;
- lists in `File.outside` what has no tree, with why. What only names such an item keeps its
  tree: the verifier finds it.
-/
import Meaning.Json

namespace Meaning

/-- §4.1.3.1a Where the compiler reports an error at a place: the byte of the file at which its range
begins. -/
structure Start where
  place : CoreK.Loc
  byte : Nat
  deriving Lean.ToJson, Lean.FromJson

/-- §2.1.1.1 The Core-E of a file, by `CoreE.EProgram.print`, or why there is none. -/
inductive CoreText where
  | text (core : String)
  | missing (why : String)
  deriving Lean.ToJson, Lean.FromJson

/-- §2.1.1.1 A file, as `lib/item.pet`. -/
structure HandedFile where
  path : String
  /-- §1.4.2 What `Source.node` makes of the parser's tree. -/
  source : Node
  starts : List Start
  core : CoreText
  /-- The text of what was cut out of the file before it was read and compiled, for the runner to answer for it
  (`Cases.itemDrop`). A line without this field has a whole file. -/
  cut : Option String := none
  deriving Lean.ToJson, Lean.FromJson

/-- §2.1.1.1 -/
structure Handed where
  /-- The name of the program, as `ch4/assign`. -/
  name : String
  program : Program
  /-- In the order of `Program.files`. -/
  files : List HandedFile
  deriving Lean.ToJson, Lean.FromJson

/-- §2.1.1.1 One file of a program, from the parser's tree of all of it. -/
def HandedFile.make (path : String) (source : Source) (starts : List Start) (core : CoreText) (cut : Option String := none) :
    HandedFile where
  path
  source := source.node
  starts
  core
  cut

/-- §2.1.1.1 The line of a file of programs. -/
def Handed.line (h : Handed) : String := (Lean.toJson h).compress

/-- §2.1.1.1 -/
def Handed.read (line : String) : Except String Handed := do Lean.fromJson? (← Lean.Json.parse line)

end Meaning
