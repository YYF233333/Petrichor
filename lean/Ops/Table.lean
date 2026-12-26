/-
The rows of Σ④ (spec §8.2.2): each primitive's signature, written once, with
its meaning from Ops.Prims. The type of a row's meaning is computed from its
signature, so a meaning that does not fit does not compile. A precondition
names a check of this table and the fault that the lowering raises where the
check is false; a check carries the proof that it decides its precondition.

The rest of the operation table is src/ops/ops.txt. `ops-gen` (Ops.Gen)
prints these rows in its line format, and src/ops/ops_gen.py reads them with
it; a fault named here needs a `fault` row there.
-/
module

import Ops.Prims

public section

namespace Ops

inductive Ty where
  | int | bool | float
  deriving DecidableEq, Repr

abbrev Ty.denote : Ty → Type
  | .int => Int64
  | .bool => Bool
  | .float => Float

/-- The Lean type of a function from arguments `as` to `r`. -/
abbrev Fn : List Ty → Ty → Type
  | [], r => r.denote
  | a :: as, r => a.denote → Fn as r

/-- The Lean type of a proposition about arguments `as`. -/
abbrev Pred : List Ty → Type
  | [] => Prop
  | a :: as => a.denote → Pred as

/-- `f` is true exactly where `p` holds. -/
@[expose] def Decides : (as : List Ty) → Fn as .bool → Pred as → Prop
  | [], f, p => f = true ↔ p
  | _ :: as, f, p => ∀ x, Decides as (f x) (p x)

structure Pre where
  /-- A check of this table. -/
  check : String
  /-- The operands passed to the check, by position. -/
  args : List Nat
  fault : String
  deriving Repr

structure Prim where
  name : String
  args : List Ty
  res : Ty
  eval : Fn args res
  /-- The C name of the `@[export]` definition. -/
  c : String
  pre : Option Pre := none

structure Check where
  name : String
  args : List Ty
  eval : Fn args .bool
  c : String
  /-- The precondition that the check decides. -/
  holds : Pred args
  decides : Decides args eval holds

def prims : List Prim := [
  { name := "addInt", args := [.int, .int], res := .int, eval := addInt, c := "pet_add_int" },
  { name := "subInt", args := [.int, .int], res := .int, eval := subInt, c := "pet_sub_int" },
  { name := "mulInt", args := [.int, .int], res := .int, eval := mulInt, c := "pet_mul_int" },
  { name := "negInt", args := [.int], res := .int, eval := negInt, c := "pet_neg_int" },
  { name := "divInt", args := [.int, .int], res := .int, eval := divInt, c := "pet_div_int",
    pre := some { check := "divisorOk", args := [1], fault := "IntDivByZero" } },
  { name := "modInt", args := [.int, .int], res := .int, eval := modInt, c := "pet_mod_int",
    pre := some { check := "divisorOk", args := [1], fault := "IntDivByZero" } },
  { name := "eqInt", args := [.int, .int], res := .bool, eval := eqInt, c := "pet_eq_int" },
  { name := "ltInt", args := [.int, .int], res := .bool, eval := ltInt, c := "pet_lt_int" },
  { name := "leInt", args := [.int, .int], res := .bool, eval := leInt, c := "pet_le_int" },
  { name := "posmodInt", args := [.int, .int], res := .int, eval := posmodInt, c := "pet_posmod_int",
    pre := some { check := "divisorOk", args := [1], fault := "IntDivByZero" } },
  { name := "powInt", args := [.int, .int], res := .int, eval := powInt, c := "pet_pow_int",
    pre := some { check := "powOk", args := [0, 1], fault := "IntPowNegative" } },
  { name := "bitNot", args := [.int], res := .int, eval := bitNot, c := "pet_bit_not" },
  { name := "bitAnd", args := [.int, .int], res := .int, eval := bitAnd, c := "pet_bit_and" },
  { name := "bitOr", args := [.int, .int], res := .int, eval := bitOr, c := "pet_bit_or" },
  { name := "bitXor", args := [.int, .int], res := .int, eval := bitXor, c := "pet_bit_xor" },
  { name := "shiftLeft", args := [.int, .int], res := .int, eval := shiftLeft, c := "pet_shift_left",
    pre := some { check := "shiftOk", args := [1], fault := "ShiftRange" } },
  { name := "shiftRight", args := [.int, .int], res := .int, eval := shiftRight, c := "pet_shift_right",
    pre := some { check := "shiftOk", args := [1], fault := "ShiftRange" } },
  { name := "wrapInt32", args := [.int], res := .int, eval := wrapInt32, c := "pet_wrap_int32" },
  { name := "wrapUint8", args := [.int], res := .int, eval := wrapUint8, c := "pet_wrap_uint8" },
  { name := "indexFrom", args := [.int, .int], res := .int, eval := indexFrom, c := "pet_index_from" },
  { name := "rangeHas", args := [.int, .int, .int], res := .bool, eval := rangeHas, c := "pet_range_has" },
  { name := "fitsInt", args := [.int, .int, .int], res := .bool, eval := fitsInt, c := "pet_fits_int" },
  { name := "notBool", args := [.bool], res := .bool, eval := notBool, c := "pet_not_bool" },
  { name := "eqBool", args := [.bool, .bool], res := .bool, eval := eqBool, c := "pet_eq_bool" },
  { name := "addFloat", args := [.float, .float], res := .float, eval := addFloat, c := "pet_add_float" },
  { name := "subFloat", args := [.float, .float], res := .float, eval := subFloat, c := "pet_sub_float" },
  { name := "mulFloat", args := [.float, .float], res := .float, eval := mulFloat, c := "pet_mul_float" },
  { name := "divFloat", args := [.float, .float], res := .float, eval := divFloat, c := "pet_div_float" },
  { name := "negFloat", args := [.float], res := .float, eval := negFloat, c := "pet_neg_float" },
  { name := "eqFloat", args := [.float, .float], res := .bool, eval := eqFloat, c := "pet_eq_float" },
  { name := "ltFloat", args := [.float, .float], res := .bool, eval := ltFloat, c := "pet_lt_float" },
  { name := "leFloat", args := [.float, .float], res := .bool, eval := leFloat, c := "pet_le_float" },
  { name := "eqIntFloat", args := [.int, .float], res := .bool, eval := eqIntFloat, c := "pet_eq_int_float" },
  { name := "ltIntFloat", args := [.int, .float], res := .bool, eval := ltIntFloat, c := "pet_lt_int_float" },
  { name := "ltFloatInt", args := [.float, .int], res := .bool, eval := ltFloatInt, c := "pet_lt_float_int" },
  { name := "leIntFloat", args := [.int, .float], res := .bool, eval := leIntFloat, c := "pet_le_int_float" },
  { name := "leFloatInt", args := [.float, .int], res := .bool, eval := leFloatInt, c := "pet_le_float_int" },
  { name := "floatOfInt", args := [.int], res := .float, eval := floatOfInt, c := "pet_float_of_int" },
  { name := "intOfFloat", args := [.float], res := .int, eval := intOfFloat, c := "pet_int_of_float",
    pre := some { check := "floatFitsInt", args := [0], fault := "FloatToInt" } },
  { name := "float32", args := [.float], res := .float, eval := float32, c := "pet_float32" }]

def checks : List Check := [
  { name := "divisorOk", args := [.int], eval := divisorOk, c := "pet_divisor_ok",
    holds := fun b => b ≠ 0,
    decides := fun b => by simp [Decides, divisorOk] },
  { name := "shiftOk", args := [.int], eval := shiftOk, c := "pet_shift_ok",
    holds := fun b => 0 ≤ b ∧ b < 64,
    decides := fun b => by simp [Decides, shiftOk] },
  { name := "powOk", args := [.int, .int], eval := powOk, c := "pet_pow_ok",
    holds := fun a b => 0 ≤ b ∨ a ≠ 0,
    decides := fun a b => by simp [Decides, powOk] },
  { name := "inRange", args := [.int, .int], eval := inRange, c := "pet_in_range",
    holds := fun i n => 0 ≤ i ∧ i < n,
    decides := fun i n => by simp [Decides, inRange] },
  { name := "insertOk", args := [.int, .int], eval := insertOk, c := "pet_insert_ok",
    holds := fun i n => 0 ≤ i ∧ i ≤ n,
    decides := fun i n => by simp [Decides, insertOk] },
  { name := "depthOk", args := [.int], eval := depthOk, c := "pet_depth_ok",
    holds := fun d => d < 1024,
    decides := fun d => by simp [Decides, depthOk] },
  { name := "floatFitsInt", args := [.float], eval := floatFitsInt, c := "pet_float_fits_int",
    holds := fun a => -(0x8000000000000000 : UInt64).toFloat ≤ a ∧ a < (0x8000000000000000 : UInt64).toFloat,
    decides := fun a => by simp [Decides, floatFitsInt] }]

/-- A precondition names a check, gives it as many operands as it takes,
each of the check's type, and every operand is an argument of the row. -/
def Prim.preOk (p : Prim) : Bool :=
  match p.pre with
  | none => true
  | some q =>
    match checks.find? (·.name == q.check) with
    | none => false
    | some c => c.args.length == q.args.length &&
        (q.args.zip c.args).all fun (i, t) => p.args[i]? == some t

def names : List String := prims.map (·.name) ++ checks.map (·.name)
def cNames : List String := prims.map (·.c) ++ checks.map (·.c)

theorem table_wf : names.Nodup ∧ cNames.Nodup ∧ prims.all Prim.preOk = true := by
  decide

theorem find_empty : prims.find? (·.name == "") = none ∧ checks.find? (·.name == "") = none :=
  ⟨rfl, rfl⟩

/-! ## Rows as text, in the line format of src/ops/ops.txt -/

def Ty.text : Ty → String
  | .int => "int"
  | .bool => "bool"
  | .float => "float"

def signature (name : String) (args : List Ty) (res : Ty) : String :=
  s!"{name}({", ".intercalate (args.map Ty.text)}) -> {res.text}"

def Prim.line (p : Prim) : String :=
  let pre := match p.pre with
    | none => ""
    | some q => s!"  pre {q.check}({", ".intercalate (q.args.map (s!"#{·}"))}) else {q.fault}"
  s!"prim {signature p.name p.args p.res}{pre}  c {p.c}"

def Check.line (c : Check) : String :=
  s!"check {signature c.name c.args .bool}  c {c.c}"

end Ops
