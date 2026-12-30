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
def revision : UInt32 := 0x50455405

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

/-- Of a script. `excerpt` is the source at the place, or empty. -/
structure Report where
  severity : Out.Severity
  code     : String
  at_      : Option Position
  excerpt  : String
  text     : String
  deriving BEq

def putReport (r : Report) (out : ByteArray) : ByteArray :=
  putText r.text (putText r.excerpt (putPosition r.at_ (putText r.code (Wire.severity.put r.severity out))))

def putExport (r : ExportRow) (out : ByteArray) : ByteArray :=
  let out := Codec.putWord r.hint (Codec.putWord r.usage (Codec.string.put r.name out))
  let out := Codec.string.put r.className ((Codec.option Codec.word).put r.kind out)
  let out := (Codec.option Codec.string).put r.text out
  let putPart := fun (start, cases) out =>
    (Codec.list (Codec.string.pair Codec.int64)).put cases.toList (Codec.string.put start out)
  let out := (Codec.list Codec.word64).put r.numbers.toList (putList putPart r.parts.toList out)
  Wire.constVal.put r.initial (Wire.view.put r.type.ty.unnamed out)

def putEnum (e : Numbered) (out : ByteArray) : ByteArray :=
  (Codec.list Codec.int64).put (e.cases.map (·.2)) (Wire.declId.put e.decl out)

def putClass (cs : Classes) (c : Class) (out : ByteArray) : ByteArray :=
  let out := Codec.string.put (".".intercalate c.name.inner) (Wire.declId.put c.decl out)
  let line := if c.typeParams.isEmpty then cs.lineAt c else []
  let bases := line.filterMap fun (base, args) =>
    if args.isEmpty then none else some (Types.TyN.cls (.script base.decl) (args.map Types.Ty.unnamed))
  let properties := line.flatMap fun (base, args) => base.properties.map (ExportRow.subst (base.typeParams.zip args))
  let out := (Codec.list Wire.view).put bases ((Codec.option Wire.classRef).put c.parent out)
  putList putExport properties out

/-- What a build says of the source of each script. The first one is the file 1. -/
def analysis (a : Analysis) : ByteArray :=
  let reports (file : UInt32) (checked : Except (List Problem) Checked) (notices : List Notice) : List Report :=
    let excerpt (at_ : Option Span) : String := (at_.bind (a.excerpt file)).getD ""
    let errors : List Report := match checked with
      | .ok _ => []
      | .error problems => problems.map fun p => .mk .error p.code p.at_ (excerpt p.span) p.said
    let told : List Report := notices.map fun n => .mk (if n.hint then .hint else .warning) n.code n.at_ (excerpt n.span) n.text
    errors.eraseDups ++ told
  let putFile (file : (String × Except (List Problem) Checked × List Notice) × Nat) (out : ByteArray) : ByteArray :=
    let ((path, checked, notices), i) := file
    let out := putList putReport (reports (i + 1).toUInt32 checked notices) (putText path out)
    match checked with
    | .error _ => Codec.putWord 0 (Codec.putWord 0 out)
    | .ok x =>
      let classes := x.cls :: x.inner
      putList (putClass x.classes) classes (putList putEnum (classes.flatMap (·.enums)) out)
  putScenes a.scenes (putList putFile a.files.zipIdx (version.put () .empty))

end Front.ProgramWire
