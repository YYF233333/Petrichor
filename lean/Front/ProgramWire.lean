module

public import Front.Build.Output
public import Front.Check.Program.Input
public import Front.Scene.Wire

public section

/-
The bytes of `PETRICHOR_FRONT_BUILD` and `PETRICHOR_FRONT_CHECK` (src/admit/front.h), in 32-bit words,
little-endian. Bytes and texts stand behind the count of their bytes, a list behind the count of its items.
-/

namespace Front.ProgramWire
open Front.Check.Program Front.Build

/-- Shared with the C++ driver by wire_gen.py. Change when either message layout changes. -/
def revision : UInt32 := 0x50455401

def source : Codec Source :=
  (Scene.Wire.text.pair Scene.Wire.bytes).iso (fun (p, b) => ⟨p, b⟩) (fun x => (x.path, x.bytes)) (fun _ => rfl)

/-- The same version word starts the request and the answer. -/
def version : Codec Unit :=
  Codec.word.refine (fun n => if n == revision then some () else none) (fun _ => revision) (fun _ => rfl)

def snapshot : Codec Snapshot :=
  (version.pair (Codec.bool.pair ((Codec.list source).pair (Codec.option Scene.Wire.world)))).iso
    (fun (_, d, ss, w) => ⟨d, ss, w⟩) (fun s => ((), s.debug, s.scripts, s.world)) (fun _ => rfl)

def putBytes := Scene.Wire.bytes.put
def putText := Scene.Wire.text.put

def Status.number : Status → UInt32
  | .done => 0
  | .invalid => 1
  | .unsupported => 2

def putList {α : Type} (put : α → ByteArray → ByteArray) (as : List α) (out : ByteArray) : ByteArray :=
  Codec.putMany put as (Codec.putNat as.length out)

/-- 0 for a warning and 1 for a hint, its name, and its text. -/
def putTold (t : Told) (out : ByteArray) : ByteArray :=
  putText t.text (putText t.code (Codec.putWord (if t.hint then 1 else 0) out))

def putBuilt (b : Built) (out : ByteArray) : ByteArray :=
  let out := Codec.putWord (Status.number b.status) (putText b.path out)
  let out := putList putText b.errors (putBytes b.program.lines (putBytes b.program.artifact out))
  putList putTold b.notices out

def putFault (f : Fault) (out : ByteArray) : ByteArray := putText f.text (putText f.code out)

def putGap (g : Gap) (out : ByteArray) : ByteArray := putText g.text (Codec.bool.put g.unsupported out)

def putScene (s : SceneBuilt) (out : ByteArray) : ByteArray :=
  putList putGap s.gaps (putList putTold s.notices (putList putFault s.errors (putText s.path out)))

/-- None where they were not checked, which is not that nothing is wrong: one that was is in the list without errors too. -/
def putScenes (scenes : Option (List SceneBuilt)) (out : ByteArray) : ByteArray :=
  match scenes with
  | none => Codec.putWord 0 out
  | some ss => putList putScene ss (Codec.putWord 1 out)

def answer (bs : List Built) (scenes : Option (List SceneBuilt) := none) : ByteArray :=
  putScenes scenes (putList putBuilt bs (version.put () .empty))

/-! ## The answer of a check -/

def putPosition (at_ : Option Position) (out : ByteArray) : ByteArray :=
  match at_ with
  | none => Codec.putWord 0 out
  | some p => Codec.putWord p.column (Codec.putWord p.line (Codec.putWord 1 out))

/-- `severity` is 0 for an error, 1 for a warning and 2 for a hint. Only the last two have a `code`. -/
def putReport (severity : UInt32) (code : String) (at_ : Option Position) (text : String) (out : ByteArray) : ByteArray :=
  putText text (putPosition at_ (putText code (Codec.putWord severity out)))

/-- What a build says of the source of a script, with each place by itself. -/
def putChecked (file : String × Except (List Problem) Checked × List Notice) (out : ByteArray) : ByteArray :=
  let (path, checked, notices) := file
  let errors : List (Option Position × String) := match checked with
    | .ok _ => []
    | .error problems => (problems.map fun p => (p.at_, p.said)).eraseDups
  let reports : List (ByteArray → ByteArray) :=
    errors.map (fun (at_, text) => putReport 0 "" at_ text) ++
    notices.map fun n => putReport (if n.hint then 2 else 1) n.code n.at_ n.text
  putList (fun put => put) reports (putText path out)

def analysis (a : Analysis) : ByteArray :=
  putScenes a.scenes (putList putChecked a.files (version.put () .empty))

end Front.ProgramWire
