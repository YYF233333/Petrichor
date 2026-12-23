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

/-- `r = a % b`, or `r + b` where `r` is not 0 and has not the sign of `b`
(§3.5.3). Precondition `b ≠ 0`; elsewhere the result is `a`. -/
@[export pet_posmod_int] def posmodInt (a b : Int64) : Int64 :=
  if a % b != (0 : UInt64).toInt64 && decide (a % b < (0 : UInt64).toInt64) != decide (b < (0 : UInt64).toInt64)
  then a % b + b else a % b

theorem zero_toInt : ((0 : UInt64).toInt64).toInt = 0 := by decide

theorem half_toInt (b : Int64) : (b >>> (1 : UInt64).toInt64).toInt = b.toInt / 2 := by
  have e : (b >>> (1 : UInt64).toInt64).toBitVec = b.toBitVec.sshiftRight 1 := by
    rw [Int64.toBitVec_shiftRight]; rfl
  rw [← Int64.toInt_toBitVec, e, BitVec.toInt_sshiftRight, Int64.toInt_toBitVec, Int.shiftRight_eq_div_pow]; rfl

/-- Squares and multiplies modulo 2^64 (§4.4.1). Below 0 the exponent gives the
exact quotient `1 / a^-b` truncated toward zero: of 1 it is 1, of -1 it goes by
whether `b` is odd, of others it is 0. Precondition `b ≥ 0 ∨ a ≠ 0`. -/
@[export pet_pow_int] def powInt (a b : Int64) : Int64 :=
  if b ≤ (0 : UInt64).toInt64 then
    if b == (0 : UInt64).toInt64 || a == (1 : UInt64).toInt64 then (1 : UInt64).toInt64
    else if a == -(1 : UInt64).toInt64 then
      if b &&& (1 : UInt64).toInt64 == (0 : UInt64).toInt64 then (1 : UInt64).toInt64 else a
    else (0 : UInt64).toInt64
  else
    if b &&& (1 : UInt64).toInt64 == (0 : UInt64).toInt64 then powInt (a * a) (b >>> (1 : UInt64).toInt64)
    else a * powInt (a * a) (b >>> (1 : UInt64).toInt64)
termination_by b.toInt.toNat
decreasing_by all_goals
  rename_i h _
  rw [Int64.le_iff_toInt_le, zero_toInt] at h
  rw [half_toInt]
  omega

/-! ### Bits (§3.5.1) -/

@[export pet_bit_not] def bitNot (a : Int64) : Int64 := ~~~a
@[export pet_bit_and] def bitAnd (a b : Int64) : Int64 := a &&& b
@[export pet_bit_or] def bitOr (a b : Int64) : Int64 := a ||| b
@[export pet_bit_xor] def bitXor (a b : Int64) : Int64 := a ^^^ b
/-- Fills with 0. Precondition `0 ≤ b < 64`; elsewhere `b` counts modulo 64. -/
@[export pet_shift_left] def shiftLeft (a b : Int64) : Int64 := a <<< b
/-- Fills with the sign. Precondition as for `shiftLeft`. -/
@[export pet_shift_right] def shiftRight (a b : Int64) : Int64 := a >>> b

/-! ### Narrower ints, as the engine stores them (§4.4.1) -/

/-- The low 32 bits, as a signed number. -/
@[export pet_wrap_int32] def wrapInt32 (a : Int64) : Int64 := a.toInt32.toInt64
/-- The low 8 bits, as a number from 0 to 255. -/
@[export pet_wrap_uint8] def wrapUint8 (a : Int64) : Int64 := a &&& (255 : UInt64).toInt64

/-! ### Positions -/

/-- The position that index `i` names among `n` items: below 0 it counts from
the end (§4.5.1). It may lie outside them still, which `inRange` tells. -/
@[export pet_index_from] def indexFrom (i n : Int64) : Int64 := if i < (0 : UInt64).toInt64 then n + i else i

/-- Whether a loop from `i` by `step` has not reached `stop` (§4.5.2). -/
@[export pet_range_has] def rangeHas (i stop step : Int64) : Bool :=
  if step < (0 : UInt64).toInt64 then decide (stop < i) else decide (i < stop)
/-- Whether `a` lies in the range of a narrower parameter of the engine (§6.2). -/
@[export pet_fits_int] def fitsInt (a least most : Int64) : Bool := decide (least ≤ a) && decide (a ≤ most)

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

/-- The precondition of `shiftLeft` and `shiftRight` (§4.4.1). -/
@[export pet_shift_ok] def shiftOk (b : Int64) : Bool := decide ((0 : UInt64).toInt64 ≤ b) && decide (b < (64 : UInt64).toInt64)
/-- The precondition of `powInt` (§4.4.1). -/
@[export pet_pow_ok] def powOk (a b : Int64) : Bool := decide ((0 : UInt64).toInt64 ≤ b) || a != (0 : UInt64).toInt64

/-- Whether `i` is the position of one of `n` items (§4.5.1). -/
@[export pet_in_range] def inRange (i n : Int64) : Bool := decide ((0 : UInt64).toInt64 ≤ i) && decide (i < n)
/-- Whether an item can come to stand at position `i` of `n`, the end included (§4.5.1). -/
@[export pet_insert_ok] def insertOk (i n : Int64) : Bool := decide ((0 : UInt64).toInt64 ≤ i) && decide (i ≤ n)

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

/-- The floored remainder is the truncated one, or that and the divisor. -/
theorem fmod_of_tmod (a b : Int) :
    a.fmod b = if a.tmod b ≠ 0 ∧ (a.tmod b < 0) ≠ (b < 0) then a.tmod b + b else a.tmod b := by
  rw [Int.fmod_eq_tmod]
  have z : b ∣ a ↔ a.tmod b = 0 := ⟨Int.tmod_eq_zero_of_dvd, Int.dvd_of_tmod_eq_zero⟩
  have p : 0 ≤ a → 0 ≤ a.tmod b := fun h => Int.tmod_nonneg b h
  have q : a ≤ 0 → a.tmod b ≤ 0 := fun h => by
    have := Int.tmod_nonneg b (a := -a) (by omega)
    rw [Int.neg_tmod] at this; omega
  by_cases d : b ∣ a
  · simp [d, z.mp d]
  · have d' : a.tmod b ≠ 0 := fun h => d (z.mpr h)
    simp only [d, ↓reduceIte, ne_eq, d', not_false_eq_true, true_and]
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · have := p ha
      simp [ha, hb, show ¬ a.tmod b < 0 by omega, show ¬ b < 0 by omega]
    · have := p ha
      simp [ha, hb, show ¬ a.tmod b < 0 by omega, show b < 0 by omega]
    · have := q (by omega)
      simp [ha, hb, show a.tmod b < 0 by omega, show ¬ b < 0 by omega]; omega
    · have := q (by omega)
      simp [ha, hb, show a.tmod b < 0 by omega, show b < 0 by omega]; omega

/-- The floored remainder, whose sign is the divisor's (§3.5.3). -/
theorem posmodInt_toInt (a b : Int64) : (posmodInt a b).toInt = a.toInt.fmod b.toInt := by
  rw [fmod_of_tmod, ← Int64.toInt_mod]
  unfold posmodInt
  generalize a % b = r
  have e : (r == (0 : UInt64).toInt64) = decide (r.toInt = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← Int64.toInt_inj, zero_toInt]
  have add (h : r.toInt < 0 ∧ 0 ≤ b.toInt ∨ 0 ≤ r.toInt ∧ b.toInt < 0) : (r + b).toInt = r.toInt + b.toInt := by
    rw [Int64.toInt_add]
    have := r.toInt_lt; have := r.le_toInt; have := b.toInt_lt; have := b.le_toInt
    exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [bne, e, Int64.lt_iff_toInt_lt, zero_toInt]
  by_cases h0 : r.toInt = 0
  · simp [h0]
  by_cases h1 : r.toInt < 0 <;> by_cases h2 : b.toInt < 0 <;> simp [h0, h1, h2, -Int64.toInt_add]
  · exact add (by omega)
  · exact add (by omega)

theorem bmod_pow (x : Int) (m n : Nat) : ((x.bmod m) ^ n).bmod m = (x ^ n).bmod m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_bmod_bmod, ← Int.bmod_mul_bmod, ih, Int.bmod_mul_bmod]

theorem lowBit_toInt (b : Int64) : (b &&& (1 : UInt64).toInt64).toInt = b.toInt % 2 := by
  have e : (b &&& (1 : UInt64).toInt64).toBitVec = b.toBitVec &&& 1#64 := by
    rw [Int64.toBitVec_and]; rfl
  rw [← Int64.toInt_toBitVec, e, ← Int64.toInt_toBitVec b]
  have n : (b.toBitVec &&& 1#64).toNat = b.toBitVec.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  have l := b.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, n]
  split <;> split <;> omega

/-- An exponent from 0 up gives the power modulo 2^64 (§4.4.1). -/
theorem powInt_toInt (a b : Int64) (h : 0 ≤ b.toInt) :
    (powInt a b).toInt = (a.toInt ^ b.toInt.toNat).bmod (2 ^ 64) := by
  generalize e : b.toInt.toNat = n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    unfold powInt
    by_cases z : b.toInt = 0
    · have z' : b = (0 : UInt64).toInt64 := by rw [← Int64.toInt_inj, z, zero_toInt]
      have : n = 0 := by omega
      subst z' this
      simp
    · have hb : ¬ b ≤ (0 : UInt64).toInt64 := by rw [Int64.le_iff_toInt_le, zero_toInt]; omega
      have hh := half_toInt b
      have half := ih (n / 2) (by omega) (a * a) (b >>> (1 : UInt64).toInt64) (by omega) (by omega)
      rw [Int64.toInt_mul, bmod_pow, show a.toInt * a.toInt = a.toInt ^ 2 by rw [Int.pow_succ, Int.pow_one], ← Int.pow_mul] at half
      have low : (b &&& (1 : UInt64).toInt64 == (0 : UInt64).toInt64) = decide (n % 2 = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← Int64.toInt_inj, zero_toInt, lowBit_toInt]; omega
      simp only [hb, ↓reduceIte, low, decide_eq_true_eq]
      split
      · rw [half]; congr 2; omega
      · rw [Int64.toInt_mul, half, Int.mul_bmod_bmod, Int.mul_comm, ← Int.pow_succ]; congr 2; omega

/-- One below 0 gives the quotient `1 / a^-b`, truncated toward zero (§4.4.1). -/
theorem powInt_neg (a b : Int64) (h : b.toInt < 0) (ha : a.toInt ≠ 0) :
    (powInt a b).toInt = (1 : Int).tdiv (a.toInt ^ (-b.toInt).toNat) := by
  have hb : b ≤ (0 : UInt64).toInt64 := by rw [Int64.le_iff_toInt_le, zero_toInt]; omega
  have hz : ¬ b = (0 : UInt64).toInt64 := by rw [← Int64.toInt_inj, zero_toInt]; omega
  unfold powInt
  simp only [hb, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, hz, false_or]
  generalize e : (-b.toInt).toNat = n
  by_cases h1 : a = (1 : UInt64).toInt64
  · subst h1
    simp only [↓reduceIte, show ((1 : UInt64).toInt64).toInt = 1 from by decide, Int.one_pow]; rfl
  · simp only [h1, ↓reduceIte]
    have low : (b &&& (1 : UInt64).toInt64 = (0 : UInt64).toInt64) ↔ n % 2 = 0 := by
      rw [← Int64.toInt_inj, zero_toInt, lowBit_toInt]; omega
    by_cases h2 : a = -(1 : UInt64).toInt64
    · subst h2
      simp only [↓reduceIte, low, show (-(1 : UInt64).toInt64).toInt = -1 from by decide]
      split
      · rename_i even
        rw [show n = 2 * (n / 2) by omega, Int.pow_mul, show (-1 : Int) ^ 2 = 1 from by decide, Int.one_pow]; decide
      · rename_i odd
        rw [show n = 2 * (n / 2) + 1 by omega, Int.pow_succ, Int.pow_mul, show (-1 : Int) ^ 2 = 1 from by decide, Int.one_pow]; decide
    · simp only [h2, ↓reduceIte, zero_toInt]
      have g1 : a.toInt ≠ 1 := fun h => h1 (by rw [← Int64.toInt_inj, h]; decide)
      have g2 : a.toInt ≠ -1 := fun h => h2 (by rw [← Int64.toInt_inj, h]; decide)
      have big : 2 ≤ (a.toInt ^ n).natAbs := by
        rw [Int.natAbs_pow]
        exact Nat.le_trans (show 2 ≤ a.toInt.natAbs by omega) (Nat.le_self_pow (by omega) _)
      have : ((1 : Int).tdiv (a.toInt ^ n)).natAbs = 0 := by
        rw [Int.natAbs_tdiv]; exact Nat.div_eq_of_lt (by omega)
      omega

theorem bitNot_toInt (a : Int64) : (bitNot a).toInt = -a.toInt - 1 := by
  have := a.toInt_lt; have := a.le_toInt
  rw [bitNot, Int64.toInt_not]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- What `shiftOk` lets through, as Lean takes the shift of a word. -/
theorem shift_toNat (b : Int64) (l : 0 ≤ b.toInt) (h : b.toInt < 64) :
    (b.toBitVec.smod 64).toNat = b.toInt.toNat := by
  have e : (b.toBitVec.smod 64).toInt = b.toInt := by
    rw [BitVec.toInt_smod, Int64.toInt_toBitVec, show (64 : BitVec 64).toInt = 64 from by decide,
      Int.fmod_eq_emod_of_nonneg _ (by decide)]
    exact Int.emod_eq_of_lt l h
  have := (b.toBitVec.smod 64).isLt
  rw [BitVec.toInt_eq_toNat_cond] at e
  split at e <;> omega

/-- A left shift multiplies by the power of 2, modulo 2^64. -/
theorem shiftLeft_toInt (a b : Int64) (l : 0 ≤ b.toInt) (h : b.toInt < 64) :
    (shiftLeft a b).toInt = (a.toInt * 2 ^ b.toInt.toNat).bmod (2 ^ 64) := by
  rw [shiftLeft, ← Int64.toInt_toBitVec, Int64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', shift_toNat b l h,
    BitVec.toInt_shiftLeft, ← Int64.toInt_toBitVec a, BitVec.toInt_eq_toNat_bmod, Int.bmod_mul_bmod, Nat.shiftLeft_eq]
  norm_cast

/-- A right shift divides by it, rounding down. -/
theorem shiftRight_toInt (a b : Int64) (l : 0 ≤ b.toInt) (h : b.toInt < 64) :
    (shiftRight a b).toInt = a.toInt / 2 ^ b.toInt.toNat := by
  rw [shiftRight, ← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.toInt_sshiftRight',
    Int64.toInt_toBitVec, shift_toNat b l h, Int.shiftRight_eq_div_pow]
  norm_cast

/-- The low 32 bits, signed (§4.4.1). -/
theorem wrapInt32_toInt (a : Int64) : (wrapInt32 a).toInt = a.toInt.bmod (2 ^ 32) := by
  rw [wrapInt32, Int32.toInt_toInt64, Int64.toInt_toInt32]
/-- The low 8 bits, without a sign (§4.4.1). -/
theorem wrapUint8_toInt (a : Int64) : (wrapUint8 a).toInt = a.toInt % 256 := by
  have e : (wrapUint8 a).toBitVec = a.toBitVec &&& 255#64 := by
    rw [wrapUint8, Int64.toBitVec_and]; rfl
  have n : (a.toBitVec &&& 255#64).toNat = a.toBitVec.toNat % 256 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have l := a.toBitVec.isLt
  rw [← Int64.toInt_toBitVec, e, ← Int64.toInt_toBitVec a, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, n]
  split <;> split <;> omega

theorem indexFrom_toInt (i n : Int64) (h : 0 ≤ n.toInt) :
    (indexFrom i n).toInt = if i.toInt < 0 then n.toInt + i.toInt else i.toInt := by
  simp only [indexFrom, Int64.lt_iff_toInt_lt, zero_toInt]
  split
  · have := n.toInt_lt; have := i.le_toInt
    rw [Int64.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · rfl

theorem rangeHas_iff (i stop step : Int64) :
    rangeHas i stop step = true ↔ if step.toInt < 0 then stop.toInt < i.toInt else i.toInt < stop.toInt := by
  simp only [rangeHas, Int64.lt_iff_toInt_lt, zero_toInt]
  split <;> simp
theorem fitsInt_iff (a least most : Int64) :
    fitsInt a least most = true ↔ least.toInt ≤ a.toInt ∧ a.toInt ≤ most.toInt := by
  simp [fitsInt, Int64.le_iff_toInt_le]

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
theorem powInt_zero_zero : powInt 0 0 = 1 := by decide +kernel
theorem powInt_neg_one : powInt (-1) (-3) = -1 ∧ powInt (-1) (-4) = 1 ∧ powInt (-1) Int64.minValue = 1 := by decide +kernel
theorem powInt_wraps : powInt 2 63 = Int64.minValue ∧ powInt 2 64 = 0 ∧ powInt 3 Int64.maxValue * 3 = 1 := by decide +kernel
theorem posmodInt_sign : posmodInt (-7) 3 = 2 ∧ posmodInt 7 (-3) = -2 ∧ posmodInt Int64.minValue (-1) = 0 := by decide
theorem shiftRight_sign : shiftRight (-1) 63 = -1 ∧ shiftLeft (-1) 63 = Int64.minValue := by decide
theorem wrapInt32_sign : wrapInt32 2147483648 = -2147483648 ∧ wrapInt32 4294967295 = -1 ∧ wrapUint8 (-1) = 255 := by decide
theorem modInt_sign : modInt (-7) 2 = -1 ∧ modInt 7 (-2) = 1 := by decide

end Ops
