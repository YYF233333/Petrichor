import Front.Check.Conv
import Front.Check.Sample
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

def go (s t : Ty) (origin : Origin := {}) (Δ : Env := []) : Does :=
  match (convert { origin, at_ := default, Δ, is := s, wants := t } s t).run legal {} with
  | (.ok (some h), []) =>
    match (Sample.written (ps := [s]) fun | .cons v .nil => h.run Sample.names .none v).2 with
    | none => does h
    | some why => .unfit why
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
-- A type parameter. `X` alone goes to `Variant?` by what it stands for, and with a layer to
-- spare that one goes around. From `X?` on it is an error, unless `X` cannot be nullable.
def X : TypeParamId := ⟨⟨9, 0⟩, 0⟩
def native : Env := [⟨X, { caps := [.native] }⟩]
def node : Env := [⟨X, { uppers := [.cls ⟨.script Front.Sample.base, []⟩], caps := [.native] }⟩]
#guard go (.param X) (.option (.param X)) {} native = .wrap .same
#guard go (.param X) (.option .variant) {} native = .row
#guard go (.param X) (.option (.option .variant)) {} native = .wrap .row
#guard go (.option (.param X)) (.option .variant) {} native = .no
#guard go (.option (.param X)) (.option (.option .variant)) {} native = .no
#guard go (.option (.param X)) (.option (.option .variant)) {} node = .wrap (.under .row)
#guard go (.param X) (.option .variant) {} [⟨X, {}⟩] = .err ["mismatch"]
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
