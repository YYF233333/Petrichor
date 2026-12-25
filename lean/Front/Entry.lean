import Front.Ask
import Front.Build
import Front.ProgramWire
import Front.Check.Program
import Front.Check.Scene
import Front.InputDecode
import Front.OutWire
import Front.Text
import Front.Work

/-
One call of the front end (src/admit/front.h): from the bytes of its input to those of
its answer and of what it says beside it. src/admit/front.cpp calls it.
-/

namespace Front
open Types Out

namespace DeclView
variable (v : DeclView)

/-- `PETRICHOR_FRONT_TEXTS`: as messages show the types, or as they can be written in
the declaration `at_`. -/
def texts (at_ : Option DeclId) (ts : List Types.View) : List (Option String) :=
  match at_ with
  | none => ts.map fun t => some (v.shown none t)
  | some d => ts.map fun t => (v.writeAt { decl := d } t.ty).map v.source

/-- The answer and what is said beside it, or none if the input is not what the job
takes. The numbers are those of PetrichorFrontJob. -/
def call (job : UInt8) (input : ByteArray) : Option (ByteArray × ByteArray) :=
  match job with
  | 0 =>
    match InputWire.read InputWire.Get.item input with
    | .ok (_, ⟨i, src⟩) =>
      let a := v.workItem i src
      some ((Wire.result i).encode a.ans, Wire.itemSaid.encode (a.said v))
    | .error _ => none
  | 1 =>
    match InputWire.read InputWire.Get.cycle input with
    | .ok (_, items) =>
      let items := items.map (·.1)
      some (Wire.substitutes items onCycle .empty,
        Wire.itemSaid.encode ⟨(cycleDiags v v.bodiesIn items).map (·.shown v), []⟩)
    | .error _ => none
  | 2 =>
    match InputWire.read InputWire.Get.file input with
    | .ok (_, f) => some (.empty, Wire.fileSaid.encode ((v.workFile f).said v))
    | .error _ => none
  | 3 =>
    (Wire.savedInput.decode input).map fun file => (.empty, Wire.savedSaid.encode ((Check.savedOut v file).said v))
  | 5 =>
    (Wire.texts.decode input).map fun (at_, ts) => ((Codec.list (Codec.option Codec.string)).encode (v.texts at_ ts), .empty)
  | 6 => (ProgramWire.snapshot.decode input).map fun s =>
    let p := Check.Program.check v s
    (ProgramWire.answer (Build.assemble p) p.scenes, .empty)
  | _ => none

end DeclView

@[export petrichor_front_lean]
def front (job : UInt8) (input : ByteArray) (host : USize) : Option (ByteArray × ByteArray) :=
  (DeclView.ofHost host).call job input

end Front
