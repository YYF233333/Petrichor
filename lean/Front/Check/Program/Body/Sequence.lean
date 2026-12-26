import Front.Check.Program.Body.Container

/- Loops over a progression of indices. A range used as a value and a
range used by a statement share the step and the stopping rule. -/

namespace Check.Builtin.Container
open Types

/-- Check even an empty range. -/
def checkedStep : Form [int] int :=
  require (negated (of2 (core .eqInt) (.arg 0) (.int 0))) "StepZero" (.arg 0)

/-- If addition wrapped, the result moved in the wrong direction. Stop at
the bound instead of passing that value to another round. -/
def nextIn : Form [int, int, int] int :=
  .keep (add (.arg 0) (.arg 2))
    (choose (of3 Library.rangeHas (.arg 0) (.arg 3) (.arg 2)) (.arg 3) (.arg 1))

variable {Γ : List Ty}

def traverse (start : Form Γ int) (more : Form (Γ ++ [int]) bool)
    (step : Form (Γ ++ [int]) int) (body : Form (Γ ++ [int]) .void) : Form Γ .void :=
  .loop (.cons start .nil) more (.cons (.seq body step) .nil) .unit

def advance (i stop stride : Form Γ int) : Form Γ int :=
  .on (.cons i (.cons stop (.cons stride .nil))) nextIn

def materializedRange : Form [int, int, int] (.array int) :=
  let i : Form [int, int, int, int, .array int, int] int := .arg 5
  let push := of2 (Library.array_push int) (.arg 4) i
  .keep (.on (.cons (.arg 2) .nil) checkedStep) <|
    .keep (newArray int []) <|
      .seq (traverse (.arg 0) (of3 Library.rangeHas i (.arg 1) (.arg 3))
        (advance i (.arg 1) (.arg 3)) push) (.arg 4)

/-- Normalize the endpoint once, then clamp to [0,n] or [-1,n-1]
according to the direction (§4.5.1). -/
def endpoint (x n stride : Form Γ int) : Form Γ int :=
  let low := choose (lt stride (.int 0)) (.int (-1)) (.int 0)
  let high := add n low
  let j := place x n
  choose (lt j low) low (choose (lt high j) high j)

/-- Collect the whole selection before deep copying it. The copy must
preserve sharing between different elements. -/
def slice (u : Ty) : Form [.array u, int, int, int, bool] (.array u) :=
  let size := Library.array_size u
  let i : Form [.array u, int, int, int, bool, int, int, int, int, .array u, int] int := .arg 10
  let more := of3 Library.rangeHas i (.arg 8) (.arg 6)
  let step := advance i (.arg 8) (.arg 6)
  let push := of2 (Library.array_push u) (.arg 9) (of2 (arrayRead u) (.arg 0) i)
  .scope <| .keep (of1 size (.arg 0)) <|
    .keep (.on (.cons (.arg 3) .nil) checkedStep) <|
    .keep (endpoint (.arg 1) (.arg 5) (.arg 6)) <|
    .keep (endpoint (.arg 2) (.arg 5) (.arg 6)) <|
    .keep (newArray u []) <|
    .seq (traverse (.arg 7) more step push)
      (choose (.arg 4) (of1 (Library.value_deep_copy (.array u)) (.arg 9)) (.arg 9))

end Check.Builtin.Container
