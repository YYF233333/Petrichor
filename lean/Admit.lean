module

import CoreE.Text
import CoreE.Lower
import CoreK.Invoke
import KArtifact.Codec

open CoreK

/-- The artifact of a Core-E program's lowering, which Core-K admission
accepts, or why there is none: the text does not read as Core-E, the program
breaks a rule of Core-E, or admission rejects the lowering. The extension
calls it in its own process (src/admit/admit.cpp). -/
@[export petrichor_admit_lean]
public def admit (text : ByteArray) : Except String ByteArray := do
  let some s := String.fromUTF8? text | throw "the text is not UTF-8"
  let k ← CoreE.lowerChecked (← CoreE.parse s)
  match check k with
  | .ok () => KArtifact.encode (← Invoke.deliver k) .whole
  | .error v => throw s!"admission: {v.show}"
