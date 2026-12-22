import Front.Check.Goal
import Front.Check.Fit
import Front.Sample

/-
Examples for conversions, worked out from docs/spec 03 §3.1.1 by hand, on the project of
`Front.Sample`: `D` extends `Base`. Each says what is done with the value, or the error, and
the code that does it has to keep `Check.Fit`.
-/

namespace Problems.Table.Convert
open Check Out Types CoreK
open Front.Sample (legal)

inductive Does where
  | same | up | row
  /-- `Some` around it. -/
  | wrap (d : Does)
  /-- `None` stays `None`, and what is in a `Some` is done with. -/
  | under (d : Does)
  | result (a b : Does)
  /-- The forms of the types allow nothing. -/
  | no
  | err (codes : List String)
  /-- The code breaks a rule of Core-E. -/
  | unfit (why : String)
  deriving DecidableEq, Repr

def does : {s t : Ty} → How s t → Does
  | _, _, .same => .same
  | _, _, .up _ => .up
  | _, _, .row _ | _, _, .rows .. => .row
  | _, _, .wrap h => .wrap (does h)
  | _, _, .under h => .under (does h)
  | _, _, .result h k => .result (does h) (does k)

def text (b : Builtin) : String :=
  match b with
  | .bool => "bool" | .int => "int" | .float => "float" | .string => "String" | .stringName => "StringName" | .nodePath => "NodePath"
  | .vector2 => "Vector2" | .vector2i => "Vector2i" | .bareArray => "Array" | .bareDict => "Dictionary" | .bareSignal => "Signal"
  | .bareCallable => "Callable" | _ => "Other"

def N : Names where
  host c := match c with | .engine n => s!"Engine{n}" | .script d => s!"Script{d.file}_{d.path}"
  decl d := s!"Script{d.file}_{d.path}"
  enum _ := "E"
  param _ := "X"
  builtin := text
  field _ := "x"
  held := held
  parts _ := []
where
  held : Ty → Bool
    | .builtin b => [.string, .stringName, .nodePath, .bareArray, .bareDict, .bareSignal, .bareCallable].contains b
    | .array _ | .dict .. | .variant | .signal .. | .func .. => true
    | .option t => held t
    | .result a b => held a || held b
    | _ => false

/-- The code that gives back what the conversion makes of the entry's input. -/
def fits {s t : Ty} (h : How s t) : Option String :=
  let act : W (Code × TyId × TyId) := do
    let i ← N.id s
    let j ← N.id t
    let x ← modifyGet (·.fresh "x" i)
    let v ← h.run N .none (.ofVar s x i)
    let outer ← modifyGet (·.start)
    let b ← v.give outer .none
    return (b.code, i, j)
  let ((c, i, j), w) := act {}
  match ({ name := "f", params := [(0, i)], outputs := [j], body := Emit.fold w.frames (.ret [c]), vars := w.vars
           labels := w.labels } : DraftEntry).entry? with
  | none => some "a gap"
  | some e =>
    let (a, T) := w.tables.named "T"
    let (b, T) := T.named "E"
    let (sum, T) := T.type (.sum #[("Ok", #[("", a)]), ("Err", #[("", b)])]) false
    let k : Contract := { name := "f", typeParams := #[], inputs := #[i], outputs := #[j], delta := some false, thread := none
                          version := none, exits := #[⟨.ok⟩, ⟨.fault⟩], effects := #[] }
    let sigma : Program := { types := T.types, typeDecls := #[.data "Result" #["T", "E"] sum], storages := #[], prims := T.prims.rows
                             requests := T.requests.rows, contracts := #[k], entries := #[] }
    match Fit.program { sigma, entries := #[e] } fun _ => Fit.owns sigma [] 8 with
    | .ok _ => none
    | .error e => some e

def go (s t : Ty) (origin : Origin := {}) : Does :=
  match (convert { origin, at_ := default, is := s, wants := t } s t).run legal {} with
  | (.ok (some h), []) => match fits h with | none => does h | some why => .unfit why
  | (.ok none, []) => .no
  | (_, ds) => .err (ds.map (·.issue.code))

def int : Ty := .builtin .int
def float : Ty := .builtin .float
def str : Ty := .builtin .string
def name : Ty := .builtin .stringName
def D : Ty := .cls (.script Front.Sample.d) []
def Base : Ty := .cls (.script Front.Sample.base) []
def hit : Ty := .signal () [int]
def host : Origin := { signal := .host }

-- Points 1 and 2.
#guard go int int = .same
#guard go D Base = .up
#guard go Base D = .no
#guard go int float = .row
#guard go float int = .no
#guard go (.builtin .vector2i) (.builtin .vector2) = .row
#guard go str name = .row
#guard go name str = .row
#guard go name (.builtin .nodePath) = .no
-- Point 3. `None` of an `int?` is `Some(None)` as an `int??`: the new layer goes around.
#guard go (.option int) (.option (.option int)) = .wrap .same
#guard go int (.option (.option int)) = .wrap (.wrap .same)
#guard go (.option int) (.option (.option float)) = .wrap (.under .row)
#guard go (.option int) (.option float) = .under .row
#guard go (.option str) (.option name) = .under .row
#guard go (.option int) int = .no
#guard go (.option (.option int)) (.option int) = .no
-- All layers of an object's type go up at once.
#guard go (.option D) (.option Base) = .up
#guard go (.option D) (.option (.option Base)) = .wrap .up
-- A `Variant` in an `Option`: `NIL` is `Some(NIL)`, and no `int??` is pressed into it.
#guard go .variant (.option .variant) = .wrap .same
#guard go int (.option .variant) = .wrap .row
#guard go (.option int) (.option .variant) = .under .row
#guard go (.option (.option int)) (.option .variant) = .err ["mismatch"]
-- The error names the types as they are written, not the parts at fault.
#guard ((convert { at_ := default, is := .option (.option int), wants := .option .variant } (.option (.option int)) (.option .variant)).run legal {}).2.map (·.issue) =
  [.mismatch (.option (.option int)) (.option .variant)]
#guard go (.option int) (.option (.option .variant)) = .wrap (.under .row)
-- Point 4.
#guard go (.result int str) (.result (.option float) name) = .result (.wrap .row) .row
#guard go (.result int str) (.result str name) = .no
#guard go (.array int) (.array float) = .no
-- Point 5.
#guard go int .variant = .row
#guard go (.option int) .variant = .row
#guard go (.array int) (.builtin .bareArray) = .row
#guard go int (.builtin .bareArray) = .no
#guard go int (.builtin .bareCallable) = .no
#guard go (Ty.mkFunc false [int] [] none str) (.builtin .bareCallable) = .row
#guard go (.option .variant) .variant = .err ["mismatch"]
#guard go (.array (.option int)) (.builtin .bareArray) = .err ["mismatch"]
-- A signal only where it is known to be open to the host (§6.1.1, §3.7.1 point 3).
#guard go hit .variant = .err ["mismatch"]
#guard go hit .variant host = .row
#guard go hit (.option .variant) host = .wrap .row
#guard go (.option hit) .variant host = .row
#guard go hit (.builtin .bareSignal) host = .row

end Problems.Table.Convert
