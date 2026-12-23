import Front.Ask
import Front.Check.Decl.Items
import Front.Check.Decl.Tables
import Front.Check.Scene
import Front.Check.Unit
import CoreE.Text
import Front.InputDecode
import Front.OutWire
import Front.Text

/-
One call of the front end (src/admit/front.h): from the bytes of its input to those of
its answer and of what it says beside it. src/admit/front.cpp calls it.

What no part of the checker does yet gets a report that the compiler could not compile
it, which begins with the name of the part (tests/front/parts.txt), and no answer. Probes
are refused until theirs is written.
-/

namespace Front
open Types Out

namespace DeclView
variable (v : DeclView)

/-- `d` and what stands in it. C++ numbers a path after the one it extends. -/
def within (d : DeclId) : List DeclId :=
  d :: (v.fact (.members d)).flatMap fun m => if _h : d.path < m.path then within m else []
termination_by 2 ^ 32 - d.path.toNat
decreasing_by
  have := UInt32.lt_iff_toNat_lt.mp _h
  have := m.path.toNat_lt
  omega

def bodiesIn (file : UInt32) : List BodyId :=
  (v.within ⟨file, 0⟩).flatMap fun d => ((v.decl? d).elim [] Decl.roles).map (BodyId.mk d)

/-- As `Check.unwritten`, at the declaration `d`. -/
def unwritten (part : String) (d : DeclId) : Diag × Reason :=
  let at_ := declPlace v d
  (⟨.internal s!"{part}: not written yet", .code at_, []⟩, .internal at_)

/-- The part that has to answer for an item that `Check.declItem` leaves. -/
def part : Item → String
  | .const _ => "constants"
  | .type .. => "goals"
  | .required _ => "classes"
  | _ => "files"

/-- A body by itself, so that a change in one checks no other. What others need to know of it
(`Summary`) is not worked out yet, and the parts that ask for it say so. -/
def bodyItem : (i : Item) → i.Source → Option (Answer i)
  | .body b, t =>
    let o := Check.Project.body v (Check.Project.names v) b t
    let missing := o.diags.filterMap fun d => match d.issue, d.at_ with
      | .internal _, .code p => some (.internal p)
      | _, _ => none
    some { ans := o.summary, diags := o.diags, because := missing.take 1 }
  | _, _ => none

/-- `PETRICHOR_FRONT_ITEM` -/
def workItem (i : Item) (src : i.Source) : Answer i :=
  match v.header? i src with
  | some (ans, r) =>
    { ans, diags := r.errors.map fun (at_, why) => ofWhy (i.piece src) i.under at_ why, because := r.because }
  | none => (((Check.declItem v i src).orElse fun _ => Check.valueItem v (Check.Project.names v) i src).orElse fun _ => bodyItem v i src).getD <|
    let (diag, why) := v.unwritten (part i) i.owner
    { ans := (inferInstance : Inhabited i.Ans).default, diags := [diag], because := [why] }

/-- `PETRICHOR_FRONT_FILE`. The file asks for `legal` of each declaration in it: whether a type
in a header meets its constraints has to be known also where nothing names the declaration. Its
bodies are items (`bodyItem`), so the input has none. -/
def workFile (f : FileInput) : FileOut :=
  let faulty := (f.heads.map (·.1)).filter fun d => !v.item (.legal d)
  { decls := f.heads.filterMap fun (d, h) => (v.decl? d).map fun e => (d, Check.declOut v d e h)
    -- The program is a call of its own (`Check.Unit`).
    bodies := [], program := .error (faulty.map (.item <| .legal ·)) }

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
  | 6 =>
    match InputWire.read InputWire.Get.file input with
    | .ok (_, f) => match Check.Unit.program v (Check.Project.names v) f with
      | .ok p => some (p.print.toUTF8, .empty)
      | .error ws => some (("none\n" ++ "".intercalate (ws.eraseDups.map fun (what, d) => s!"{what}: {v.pathText d}\n")).toUTF8, .empty)
    | .error _ => none
  | _ => none

end DeclView

@[export petrichor_front_lean]
def front (job : UInt8) (input : ByteArray) (host : USize) : Option (ByteArray × ByteArray) :=
  (DeclView.ofHost host).call job input

end Front
