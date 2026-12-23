/-
The scalar primitives of Σ④ (spec §8.2.2), written once. The executor and the
compiler's constant evaluation run the C that Lean's compiler emits for this
module; src/ops/prims_c.py keeps its `@[export]` definitions and drops the
boxed wrappers and the module initializer, which need Lean's runtime. The
theorems here are about the definitions that C is compiled from.

Each primitive is total on its argument types: where it has a precondition
(Ops.Table), the lowering checks it first, and outside it the primitive still
returns a value of its type.

Two rules keep the emitted C free of the runtime, and prims_c.py rejects a
definition that breaks them:
- no closed term is extracted, so no constant waits for the initializer;
- an `Int64` constant is written `(n : UInt64).toInt64`, which the C backend
  emits as a C constant. `(n : Int64)` is made from a boxed `Nat`. A `Float`
  constant is `(n : UInt64).toFloat`.

Of `Float` the runtime keeps `isNaN`, `isFinite`, `ofBits`, `toBits` and what
uses them: `toInt64` calls `isNaN`. The definitions below do without.

The kernel evaluates operations on `Float` by `Float.Model`, except `toFloat32`,
which is opaque to it. That the C operators do what `Float.Model` says rests on
Lean's own claim and on two sets of tests: Ops.Gen's theorems, whose results the
compiled code computed, and tests/exec/float_rows.py, which compares the executor
with exact arithmetic outside Lean. AdmitGate does not check it: it follows only
functions of this package.
-/
set_option compiler.extract_closed false

namespace Ops

/-! ## `int`: 64-bit two's complement, wrapping modulo 2^64 (§4.4.1) -/

@[export pet_add_int] def addInt (a b : Int64) : Int64 := a + b
@[export pet_sub_int] def subInt (a b : Int64) : Int64 := a - b
@[export pet_mul_int] def mulInt (a b : Int64) : Int64 := a * b
@[export pet_neg_int] def negInt (a : Int64) : Int64 := -a

/-- Truncates toward zero; `MIN / -1` wraps to `MIN` (§3.5.1, §4.4.1).
Precondition `b ≠ 0`; `a / 0` is 0. -/
@[export pet_div_int] def divInt (a b : Int64) : Int64 := a / b

/-- A nonzero remainder has the sign of the dividend; `MIN % -1` is 0.
Precondition `b ≠ 0`; `a % 0` is `a`. -/
@[export pet_mod_int] def modInt (a b : Int64) : Int64 := a % b

/-- Compares the exact values (§3.5.1). -/
@[export pet_eq_int] def eqInt (a b : Int64) : Bool := a == b
@[export pet_lt_int] def ltInt (a b : Int64) : Bool := decide (a < b)
@[export pet_le_int] def leInt (a b : Int64) : Bool := decide (a ≤ b)

/-! ## `bool` -/

@[export pet_not_bool] def notBool (a : Bool) : Bool := !a
@[export pet_eq_bool] def eqBool (a b : Bool) : Bool := a == b

/-! ## `float`: IEEE 754 binary64, to nearest, ties to even (§4.4.1)

Each operation rounds once. The C must not contract two of them into one, nor
keep more bits than a binary64 has: src/ops/prims_c.py says so in the file. -/

@[export pet_add_float] def addFloat (a b : Float) : Float := a + b
@[export pet_sub_float] def subFloat (a b : Float) : Float := a - b
@[export pet_mul_float] def mulFloat (a b : Float) : Float := a * b
/-- By zero gives an infinity or `NAN` (§4.4.1). -/
@[export pet_div_float] def divFloat (a b : Float) : Float := a / b
@[export pet_neg_float] def negFloat (a : Float) : Float := -a

/-- `NAN` equals nothing, `0.0` equals `-0.0` (§4.4.2). -/
@[export pet_eq_float] def eqFloat (a b : Float) : Bool := a == b
@[export pet_lt_float] def ltFloat (a b : Float) : Bool := decide (a < b)
@[export pet_le_float] def leFloat (a b : Float) : Bool := decide (a ≤ b)

/-- To the nearest binary64, ties to even (§4.4.1). -/
@[export pet_float_of_int] def floatOfInt (a : Int64) : Float := a.toFloat
/-- To the nearest binary32, ties to even, as a vector's component is stored (§4.4.1). -/
@[export pet_float32] def float32 (a : Float) : Float := a.toFloat32.toFloat

/-- The precondition of `intOfFloat`: neither `NAN` nor an infinity, and within
`[-2^63, 2^63)` (§3.1.2). No `float` lies between `-2^63 - 1` and `-2^63`, so
truncation brings none back into the range. -/
@[export pet_float_fits_int] def floatFitsInt (a : Float) : Bool :=
  decide (-(0x8000000000000000 : UInt64).toFloat ≤ a) && decide (a < (0x8000000000000000 : UInt64).toFloat)

/-- Truncates toward zero. Precondition `floatFitsInt a`; elsewhere the result
is some `int`, as `Float.toUInt64` saturates. -/
@[export pet_int_of_float] def intOfFloat (a : Float) : Int64 :=
  if (0 : UInt64).toFloat ≤ a then a.toUInt64.toInt64 else -(-a).toUInt64.toInt64

/-! An `int` and a `float` compare by their exact values, without rounding the
`int` (§4.4.2): `9007199254740993 == 9007199254740992.0` is false. A `float`
in the range of `int` is compared by its whole part first. That part is a
`float` again without rounding, so what the `float` has beside it shows. Any
other `float` is `NAN`, or lies beyond every `int` on the side of its sign. -/

@[export pet_eq_int_float] def eqIntFloat (a : Int64) (b : Float) : Bool :=
  floatFitsInt b && a == intOfFloat b && floatOfInt (intOfFloat b) == b
@[export pet_lt_int_float] def ltIntFloat (a : Int64) (b : Float) : Bool :=
  if floatFitsInt b then decide (a < intOfFloat b) || a == intOfFloat b && decide (floatOfInt (intOfFloat b) < b)
  else decide ((0 : UInt64).toFloat < b)
@[export pet_lt_float_int] def ltFloatInt (a : Float) (b : Int64) : Bool :=
  if floatFitsInt a then decide (intOfFloat a < b) || intOfFloat a == b && decide (a < floatOfInt (intOfFloat a))
  else decide (a < (0 : UInt64).toFloat)
/-- `a <= b` is `a < b` or `a == b` (§4.4.2). -/
@[export pet_le_int_float] def leIntFloat (a : Int64) (b : Float) : Bool := ltIntFloat a b || eqIntFloat a b
@[export pet_le_float_int] def leFloatInt (a : Float) (b : Int64) : Bool := ltFloatInt a b || eqIntFloat b a

/-! ## Checks: primitives that decide a precondition (Ops.Table) -/

/-- The precondition of `divInt` and `modInt`. -/
@[export pet_divisor_ok] def divisorOk (b : Int64) : Bool := b != (0 : UInt64).toInt64

/-- Whether a call may enter one more layer: the active depth is below 1024
(§4.1.3 第 2 点). -/
@[export pet_depth_ok] def depthOk (d : Int64) : Bool := decide (d < (1024 : UInt64).toInt64)

/-! ## The spec's rules, on the definitions -/

theorem addInt_toInt (a b : Int64) : (addInt a b).toInt = (a.toInt + b.toInt).bmod (2 ^ 64) :=
  Int64.toInt_add a b
theorem subInt_toInt (a b : Int64) : (subInt a b).toInt = (a.toInt - b.toInt).bmod (2 ^ 64) :=
  Int64.toInt_sub a b
theorem mulInt_toInt (a b : Int64) : (mulInt a b).toInt = (a.toInt * b.toInt).bmod (2 ^ 64) :=
  Int64.toInt_mul a b
theorem negInt_toInt (a : Int64) : (negInt a).toInt = (-a.toInt).bmod (2 ^ 64) :=
  Int64.toInt_neg a

/-- Truncated division of the integers, wrapped to 64 bits (§3.5.1 "整除向零截断"). -/
theorem divInt_toInt (a b : Int64) : (divInt a b).toInt = (a.toInt.tdiv b.toInt).bmod (2 ^ 64) :=
  Int64.toInt_div a b

/-- The truncated remainder, whose sign is the dividend's (§3.5.1). -/
theorem modInt_toInt (a b : Int64) : (modInt a b).toInt = a.toInt.tmod b.toInt :=
  Int64.toInt_mod a b

theorem eqInt_iff (a b : Int64) : eqInt a b = true ↔ a.toInt = b.toInt := by
  simp [eqInt, Int64.toInt_inj]
theorem ltInt_iff (a b : Int64) : ltInt a b = true ↔ a.toInt < b.toInt := by
  simp [ltInt, Int64.lt_iff_toInt_lt]
theorem leInt_iff (a b : Int64) : leInt a b = true ↔ a.toInt ≤ b.toInt := by
  simp [leInt, Int64.le_iff_toInt_le]

/-! The cases §4.4.1 names. -/

theorem addInt_max_one : addInt Int64.maxValue 1 = Int64.minValue := by decide
theorem subInt_min_one : subInt Int64.minValue 1 = Int64.maxValue := by decide
theorem mulInt_min_neg_one : mulInt Int64.minValue (-1) = Int64.minValue := by decide
theorem negInt_min : negInt Int64.minValue = Int64.minValue := by decide
theorem divInt_min_neg_one : divInt Int64.minValue (-1) = Int64.minValue := by decide
theorem modInt_min_neg_one : modInt Int64.minValue (-1) = 0 := by decide
theorem divInt_truncates : divInt 7 (-2) = -3 ∧ divInt (-7) 2 = -3 := by decide
theorem modInt_sign : modInt (-7) 2 = -1 ∧ modInt 7 (-2) = 1 := by decide

end Ops
