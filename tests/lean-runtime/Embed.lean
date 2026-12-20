import CoreK.Text
import CoreK.Check

open CoreK

/-- 0 accepted, 1 rejected, 2 does not parse, 3 not UTF-8. -/
@[export corek_check_text]
def checkText (b : ByteArray) : UInt32 :=
  match String.fromUTF8? b with
  | none => 3
  | some s =>
    match parse s with
    | .error _ => 2
    | .ok p =>
      match check p with
      | .ok () => 0
      | .error _ => 1
