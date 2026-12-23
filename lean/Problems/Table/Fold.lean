import Front.Check.Fold
import Front.Check.Lookup
import Front.Check.Sample

/-
Constants worked out by hand from the spec (docs/spec 03 §3.5, §3.6.3; 04 §4.4, §4.5.1). Each
line takes an operation as the checker finds it, on operands of these types, and says what
it gives.
-/

namespace Problems.Table.Fold
open Check Types SyntaxKinds
open Front (ConstVal)

def N : Names := Sample.names
def int : Ty := .builtin .int
def flt : Ty := .builtin .float
def bool : Ty := .builtin .bool
def str : Ty := .builtin .string
def nm : Ty := .builtin .stringName
def dir : Ty := .enum_ (.engine none 7) []
def v2 : Ty := .builtin .vector2
def v2i : Ty := .builtin .vector2i

instance {n : Nat} : OfNat ConstVal n := ⟨.int (.ofNat n)⟩
def i (n : Int) : ConstVal := .int (.ofInt n)
def f (x : Float) : ConstVal := .float x.toBits
def s (x : String) : ConstVal := .string x
def yes : ConstVal := .bool true
def no : ConstVal := .bool false
def xs (vs : List ConstVal) : ConstVal := .array none vs
def pt (x y : Float32) : ConstVal := .parts .vector2 [.float x.toFloat.toBits, .float y.toFloat.toBits]
def pti (x y : Int) : ConstVal := .parts .vector2i [i x, i y]
def inf : Float := 1.0 / 0.0
def nan : Float := 0.0 / 0.0

inductive Is where
  | is (v : ConstVal) | fails (kind : String) | later | missing | never
  /-- There is no such operation. -/
  | none_
  deriving DecidableEq

def shown : Folded → Is
  | .known v => .is v
  | .not (.fails kind) => .fails kind
  | .not .later => .later
  | .not (.missing _) => .missing
  | .never => .never

def is (v : ConstVal) : Is := .is v

def run {Γ : List Ty} {t : Ty} (f : Option (Form Γ t)) (vs : List ConstVal) : Is :=
  match f with | some f => shown (f.fold N vs) | none => .none_

/-- `l op r`. -/
def op (o : BinaryOp) (l r : Ty) (a b : ConstVal) : Is :=
  -- Beside a `Variant` a case is a value like any other.
  let side (t : Ty) : Builtin.Side := { type := t, plain := t matches .enum_ .. && l ≠ .variant && r ≠ .variant }
  match Builtin.binary o (side l) (side r) with
  | e :: _ =>
    let ts : List Ty := match e.vars, o, r with
      | 0, _, _ => []
      | _, .in_, .dict k v => [k, v]
      | _, .in_, .array t => [l, t]
      | _, .add, .array t => [t]
      | _, _, _ => [l]
    run (e.form ts 2) [a, b]
  | [] => .none_

def un (o : UnaryOp) (t : Ty) (a : ConstVal) : Is :=
  match Builtin.unary o { type := t, plain := t matches .enum_ .. } with
  | some e => run (e.form [] 1) [a]
  | none => .none_

/-- The first of `es` that takes so many operands. -/
def by_ (es : List Builtin.Entry) (ts : List Ty) (vs : List ConstVal) (given : Nat) : Is :=
  match es.find? fun e => (e.form ts given).isSome with
  | some e => run (e.form ts given) vs
  | none => .none_

/-- `x.m(...)`, where the type of `x` has the arguments `ts`. -/
def meth (t : Ty) (m : NameId) (ts : List Ty) (x : ConstVal) (as : List ConstVal) : Is :=
  by_ (Builtin.methods t m) ts (x :: as) as.length

/-- `f(...)`. -/
def fn (m : NameId) (ts : List Ty) (as : List ConstVal) : Is := by_ (Builtin.called m as.length) ts as as.length

/-- `T(x)`, for an `x` of the type `t`. -/
def to_ (T t : Ty) (x : ConstVal) : Is :=
  match (Builtin.explicit T).find? (·.params [] = [t]) with
  | some e => run (e.form [] 1) [x]
  | none => .none_

/-- `x[k]`. -/
def at_ (t : Ty) (x k : ConstVal) : Is :=
  match Builtin.index t with | some j => shown (j.read.fold N [x, k]) | none => .none_

/-! ## Numbers (§4.4.1) -/

#guard op .add int int 1 2 = is 3
#guard op .add int int (i 9223372036854775807) 1 = is (i (-9223372036854775808))
#guard op .divide int int (i (-7)) 2 = is (i (-3))
#guard op .modulo int int (i (-7)) 2 = is (i (-1))
#guard op .divide int int 1 0 = .fails "IntDivByZero"
#guard op .modulo int int 1 0 = .fails "IntDivByZero"
#guard op .divide int int (i (-9223372036854775808)) (i (-1)) = is (i (-9223372036854775808))
#guard op .divide flt flt (f 1) (f 0) = is (f inf)
#guard op .divide int flt 1 (f 4) = is (f 0.25)
#guard op .multiply flt int (f 1.5) 3 = is (f 4.5)
#guard op .power int int 2 10 = is 1024
#guard op .power int int 0 0 = is 1
#guard op .power int int 0 (i (-1)) = .fails "IntPowNegative"
#guard op .power int int (i (-1)) (i (-3)) = is (i (-1))
#guard op .power int int 5 (i (-1)) = is 0
#guard op .power int int 3 64 = is (i (3 ^ 64))
#guard op .shiftLeft int int 1 63 = is (i (-9223372036854775808))
#guard op .shiftLeft int int 1 64 = .fails "ShiftRange"
#guard op .shiftRight int int (i (-8)) 1 = is (i (-4))
#guard op .shiftRight int int 8 (i (-1)) = .fails "ShiftRange"
#guard op .bitAnd int int 12 10 = is 8
#guard op .bitOr int int 12 10 = is 14
#guard op .bitXor int int 12 10 = is 6
#guard un .bitNot int 0 = is (i (-1))
#guard un .negate int (i (-9223372036854775808)) = is (i (-9223372036854775808))
#guard un .negate flt (f 0) = is (.float 0x8000000000000000)

/-! ## Comparisons (§4.4.2) -/

#guard op .equal int flt (i 9007199254740993) (f 9007199254740992) = is no
#guard op .equal int flt (i 9007199254740992) (f 9007199254740992) = is yes
#guard op .less int flt (i 9007199254740992) (f 9007199254740994) = is yes
#guard op .less flt int (f inf) 3 = is no
#guard op .greater flt int (f inf) 3 = is yes
#guard op .equal flt flt (f nan) (f nan) = is no
#guard op .notEqual flt flt (f nan) (f nan) = is yes
#guard op .lessEqual flt flt (f nan) (f nan) = is no
#guard op .less int flt 3 (f nan) = is no
#guard op .equal flt flt (f 0) (.float 0x8000000000000000) = is yes
#guard op .equal dir int (.enum_ (.engine none 7) 2) 2 = is yes
#guard op .less dir dir (.enum_ (.engine none 7) 1) (.enum_ (.engine none 7) 2) = is yes
#guard op .add dir int (.enum_ (.engine none 7) 1) 1 = is 2
#guard op .equal bool bool yes no = is no

/-! ## Texts -/

#guard op .add str str (s "ab") (s "c") = is (s "abc")
#guard op .add str nm (s "ab") (.stringName "c") = is (s "abc")
#guard op .equal str nm (s "ab") (.stringName "ab") = is yes
#guard op .less str str (s "Z") (s "a") = is yes
#guard op .less str str (s "a") (s "ab") = is yes
#guard op .greaterEqual str str (s "a") (s "a") = is yes
-- Each character is one, whatever the bytes.
#guard at_ str (s "a€😀") 2 = is (s "😀")
#guard at_ str (s "a€😀") (i (-1)) = is (s "😀")
#guard at_ str (s "abc") 3 = .fails "IndexOutOfRange"
#guard fn Front.Word.len [str] [s "a€😀"] = is 3
#guard fn Front.Word.ord [] [s "€"] = is 8364
#guard fn Front.Word.char [] [8364] = is (s "€")
#guard op .in_ str str (s "bc") (s "abcd") = is yes

/-! ## Conversions (§3.1.2) -/

#guard to_ int flt (f 2.9) = is 2
#guard to_ int flt (f (-2.9)) = is (i (-2))
#guard to_ int bool yes = is 1
#guard to_ flt int 3 = is (f 3)
#guard to_ flt int (i 9007199254740993) = is (f 9007199254740992)
#guard to_ bool int 2 = is yes
#guard to_ int str (s "12") = .missing
#guard to_ int flt (f nan) = .fails "FloatToInt"
#guard to_ int flt (f 9.3e18) = .fails "FloatToInt"
#guard to_ int flt (f (-9223372036854775808.0)) = is (i (-9223372036854775808))

/-! ## Options and results (§3.5.2) -/

#guard meth (.option int) Front.Word.unwrap [int] (.some 3) [] = is 3
#guard meth (.option int) Front.Word.unwrap [int] .none [] = .fails "UnwrapFailed"
#guard meth (.option int) Front.Word.unwrap_or [int] .none [4] = is 4
#guard meth (.result int str) Front.Word.unwrap [int, str] (.ok 3) [] = is 3
#guard meth (.result int str) Front.Word.unwrap [int, str] (.err (s "no")) [] = .fails "UnwrapFailed"
#guard op .equal (.option int) (.option int) (.some 3) (.some 3) = is yes
#guard op .equal (.option int) (.option int) (.some 3) .none = is no
#guard op .less (.option int) (.option int) .none (.some (i (-3))) = is yes

/-! ## Arrays and dictionaries (§4.4.2, §4.5.1) -/

#guard at_ (.array int) (xs [5, 6, 7]) 1 = is 6
#guard at_ (.array int) (xs [5, 6, 7]) (i (-1)) = is 7
#guard at_ (.array int) (xs [5, 6, 7]) 3 = .fails "IndexOutOfRange"
#guard at_ (.array int) (xs [5, 6, 7]) (i (-4)) = .fails "IndexOutOfRange"
#guard at_ (.dict str int) (.dict none [(s "a", 1), (s "b", 2)]) (s "b") = is 2
#guard at_ (.dict str int) (.dict none [(s "a", 1), (s "b", 2)]) (s "c") = .fails "KeyMissing"
#guard fn Front.Word.len [int] [xs [5, 6, 7]] = is 3
#guard op .add (.array int) (.array int) (xs [1]) (xs [2, 3]) = is (xs [1, 2, 3])
#guard op .equal (.array int) (.array int) (xs [1, 2]) (xs [1, 2]) = is yes
#guard op .equal (.array flt) (.array flt) (xs [f nan]) (xs [f nan]) = is no
#guard op .less (.array int) (.array int) (xs [1, 2]) (xs [1, 3]) = is yes
#guard op .less (.array int) (.array int) (xs [1, 2]) (xs [1]) = is no
-- The first place where they differ decides, and a NaN is less than nothing.
#guard op .less (.array flt) (.array flt) (xs [f nan, f 1]) (xs [f nan, f 2]) = is no
#guard op .in_ int (.array flt) 1 (xs [f 0, f 1]) = is yes
#guard op .in_ str (.dict str int) (s "b") (.dict none [(s "a", 1), (s "b", 2)]) = is yes
#guard op .equal (.dict str int) (.dict str int) (.dict none [(s "a", 1), (s "b", 2)]) (.dict none [(s "b", 2), (s "a", 1)]) = is yes
#guard op .equal (.dict str int) (.dict str int) (.dict none [(s "a", 1)]) (.dict none [(s "a", 2)]) = is no
#guard meth (.array int) Front.Word.size [int] (xs [5, 6]) [] = is 2
#guard meth (.array int) Front.Word.is_empty [int] (xs []) [] = is yes
#guard meth (.array int) Front.Word.front [int] (xs []) [] = .fails "EmptyContainer"
-- A constant holds nothing that can change (§3.6.3 point 1).
#guard meth (.array int) Front.Word.append [int] (xs []) [1] = .fails "ReadOnly"

-- A result of more than 65,536 items is not computed, whatever made it: a constant can grow
-- without any number in it.
def many (n : Nat) : ConstVal := xs (List.replicate n 1)
#guard op .add (.array int) (.array int) (many 32768) (many 32768) = is (many 65536)
#guard op .add (.array int) (.array int) (many 32768) (many 32769) = .missing
#guard op .add (.array int) (.array int) (many 65536) (xs [.later]) = .missing
#guard op .add str str (s (String.ofList (List.replicate 40000 'a'))) (s (String.ofList (List.replicate 40000 'b'))) = .missing
#guard fn Front.Word.range [] [0, i 1000000000000] = .missing
#guard fn Front.Word.range [] [1, 4] = is (xs [1, 2, 3])

/-! ## `Variant` (§3.5.1, §4.4.2) -/

#guard op .equal .variant int 1 1 = is yes
#guard op .equal .variant flt 1 (f 1) = is no
#guard op .equal .variant str (.stringName "a") (s "a") = is yes
#guard op .equal .variant dir 2 (.enum_ (.engine none 7) 2) = is yes

/-! ## Math values: components of 32 bits (§4.4.1) -/

/-- `T(a, b)`, `a op b` and `x.y` as the engine's API says them. -/
def made (t : Builtin) (ps : List Ty) (vs : List ConstVal) : Is :=
  by_ (Builtin.Host.create t { (default : Front.HostBuiltin) with create := [{ params := ps.map fun p => { name := 0, type := p.unnamed }, result := .builtin t }] }) [] vs vs.length
def host (o : BinaryOp) (l r t : Builtin) (a b : ConstVal) : Is :=
  by_ (Builtin.Host.binary o l r (.builtin t)).toList [] [a, b] 2

#guard made .vector2 [flt, flt] [f 0.1, f 2] = is (pt 0.1 2)
#guard made .vector2 [] [] = is (pt 0 0)
#guard made .vector2 [v2i] [pti 1 2] = is (pt 1 2)
#guard made .vector2i [int, int] [i 4294967297, 2] = is (pti 1 2)
#guard made .color [flt, flt, flt] [f 1, f 0.5, f 0] = is (.parts .color [f 1, f 0.5, f 0, f 1])
#guard made .rect2i [v2i, v2i] [pti 1 2, pti 3 4] = is (.parts .rect2i [pti 1 2, pti 3 4])
#guard host .add .vector2i .vector2i .vector2i (pti 1 2) (pti 2147483647 4) = is (pti (-2147483648) 6)
#guard host .multiply .vector2 .float .vector2 (pt 1 2) (f 0.5) = is (pt 0.5 1)
#guard host .divide .vector2i .int .vector2i (pti 10 (-20)) (i 4294967296) = is (pti 0 0)
#guard host .divide .vector2i .int .vector2i (pti 10 (-20)) 0 = .fails "IntDivByZero"
#guard host .equal .vector2 .vector2 .bool (pt 1 2) (pt 1 2) = is yes
#guard host .less .vector2 .vector2 .bool (pt 1 2) (pt 1 3) = is yes
#guard host .multiply .transform2D .transform2D .transform2D (.value .transform2D) (.value .transform2D) = .missing
#guard shown ((Builtin.Host.member .vector2 "y" flt).1.fold N [pt 1 0.1]) = is (.float (0.1 : Float32).toFloat.toBits)

/-! ## What is no constant, and what is known later -/

#guard fn Front.Word.print [int] [1] = .never
#guard meth (.array int) Front.Word.shuffle [int] (xs [1]) [] = .never
#guard op .add int int .later 2 = .later
-- Making the first operand can fail too, and then with another error.
#guard op .divide int int .later 0 = .later
#guard op .divide int int 0 .later = .later
#guard op .add (.array int) (.array int) (xs [.later]) (xs [2]) = is (xs [.later, 2])
#guard at_ (.array int) (xs [.later, 6]) 1 = is 6
#guard op .equal (.option int) (.option int) (.some .later) .none = is no
#guard op .equal (.option int) (.option int) (.some .later) (.some 1) = .later
#guard meth (.option int) Front.Word.unwrap [int] (.some .later) [] = .later

end Problems.Table.Fold
