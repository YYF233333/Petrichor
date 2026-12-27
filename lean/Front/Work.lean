module

public import Front.Check.Decl.Items
public import Front.Check.Decl.Tables
public import Front.Check.Required

public section

/-
What one call of the front end works out: an item, or the declarations of a file. The calls of
src/admit/front.h (`Front.Entry`) and the project checker (`Front.Check.Program`) both go through here.

Missing checks are reported separately from errors in source programs.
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
  | _ => "files"

/-- A body by itself, so that a change in one checks no other. Of what others need to know of it (`Summary`) there is so far what
an `_init` does for the fields, and which slots an accessor reads. The parts that ask for the rest say so. -/
def bodyItem : (i : Item) → i.Source → Option (Answer i)
  | .body b, t => some (Check.bodyAnswer v b t)
  -- Why the summary of a body is not certain, the view does not tell. `Front.Check.Program` has the whole answer.
  | .required c, _ => some (Check.requiredItem v (fun b => some { ans := v.item (.body b) }) c)
  | _, _ => none

/-- `PETRICHOR_FRONT_ITEM` -/
def workItem (i : Item) (src : i.Source) : Answer i :=
  match v.header? i src with
  | some (ans, r) =>
    { ans, diags := r.errors.map fun (at_, why) => ofWhy (i.piece src) i.under at_ why, because := r.because }
  | none => (((Check.declItem v i src).orElse fun _ => Check.valueItem v i src).orElse fun _ => bodyItem v i src).getD <|
    let (diag, why) := v.unwritten (part i) i.owner
    { ans := (inferInstance : Inhabited i.Ans).default, diags := [diag], because := [why] }

/-- `PETRICHOR_FRONT_FILE`. The file asks for `legal` of each declaration in it: whether a type
in a header meets its constraints has to be known also where nothing names the declaration. Its
bodies are items (`bodyItem`), so the input has none. -/
def workFile (f : FileInput) : FileOut :=
  let faulty := (f.heads.map (·.1)).filter fun d => !v.item (.legal d)
  { decls := f.heads.filterMap fun (d, h) => (v.decl? d).map fun e => (d, Check.declOut v d e h)
    why := faulty.map (.item <| .legal ·) }

end DeclView

end Front
