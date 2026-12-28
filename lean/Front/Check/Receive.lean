module

public import Front.Check.Conv
public import Front.Check.Scenes

public section

/- Reception from a Variant (§6.1.2). Both annotated iteration and
bulk input from a bare container use these conversions. -/

namespace Check
open Types Out
open _root_.Check.Builtin (int float of1 of2)

/-- §6.1.2 permits integral floats in the signed 64-bit range only. Check
the range before truncating, and compare to the original without rounding. -/
private def receivedInt (fault : String) : Form [float] int :=
  let lo : Form [float] Builtin.bool := of2 Library.leIntFloat (.int (-9223372036854775808)) (.arg 0)
  let hi : Form [float] Builtin.bool := of2 Library.leFloatInt (.arg 0) (.int 9223372036854775807)
  let exact : Form [float, int] int :=
    .case (of2 Library.eqIntFloat (.arg 1) (.arg 0)) .bool (.raise fault (.cons (.arg 1) .nil))
  .case (.if_ lo hi (.bool false)) .bool
    (.raise fault (.cons (.keep (of1 Library.intOfFloat (.arg 0)) exact) .nil))

/-- Test the native kind before applying its selected conversion. -/
def fromKind {s t : Ty} (how : Form [s] t) (other : Form [.variant] t) : Form [.variant] t :=
  .case (of1 (Library.variant_as s) (.arg 0)) .option
    (.cons other (.cons (.on (.cons (.arg 1) .nil) how) .nil))

private def receiveInt (fault : String) : Form [.variant] int :=
  fromKind (receivedInt fault) (Builtin.promised fault (of1 (Library.variant_as int) (.arg 0)))

def receivesItem (t : Ty) : Bool := t matches .packedScene _ | .array _ | .dict ..

def receive (fault : String) : (t : Ty) → Judge St (Form [.variant] t)
  | .builtin .int => pure (receiveInt fault)
  | .enum_ (.engine ..) [] => pure (.openEnum (receiveInt fault))
  | .enum_ (.script d) [] =>
    let t : Ty := .enum_ (.script d) []
    let value := of1 (Library.variant_of int) (receiveInt fault)
    pure (Builtin.promised fault (of1 (Library.variant_as t) value))
  | t => do
    if receivesItem t then
      return Builtin.promised fault (of1 (Library.variant_item t) (.arg 0))
    let mut result : Form [.variant] t := Builtin.promised fault (of1 (Library.variant_as t) (.arg 0))
    for (_, b) in Front.builtinNames do
      if let some h ← widen (.builtin b) t then result := fromKind h.unary result
    return result

end Check
