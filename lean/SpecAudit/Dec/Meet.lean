import Types.Dec.Meet
import SpecAudit.Dec.Project
import CheckTotal

/-! Methods that stand for others (02:203-207), and two object types on one
object (03:40-46). -/

namespace SpecAudit.Dec
open Types SpecAudit

def one (caps : List Cap) (uppers : List Upper := []) (d : UInt32 := 300) : List TypeParam :=
  [⟨⟨did d, 0⟩, ⟨uppers, caps⟩⟩]
def generic (d : UInt32) (caps : List Cap) (uppers : List Upper := []) : MethodSig :=
  ⟨one caps uppers d, ⟨false, [pOf (did d) 0], [], none, pOf (did d) 0⟩⟩

#guard satisfies G [] (one [.ord]) [int]
#guard !satisfies G [] (one [.ord]) [Node]
#guard satisfies G [] (one [] isNode) [Button]
#guard !satisfies G [] (one [] isNode) [int]
#guard !satisfies G [] (one []) []
-- 03:315: the body may make a default value, so there has to be one.
#guard satisfies G [] (one [.default]) [int]
#guard !satisfies G [] (one [.default]) [Loop]
#guard satisfies G [] (one [.default]) [opt Loop]
-- 02:77: a struct has one if every field has a default of its own.
#guard !satisfies G [] (one [.default]) [Pair int int]
#guard satisfies G (with_ [.default]) (one [.default]) [tx]
#guard satisfies G (with_ [.default]) (one [.default]) [opt tx]
#guard satisfies G (with_ []) (one [.default]) [arr tx]
#guard !satisfies G (with_ [.ord]) (one [.default]) [tx]
#guard satisfies G [] (one [.ord]) [Chain int]
-- Which constraint says that a value of the parameter can be built.
#guard satisfies G [] (one [.default]) [Held int]
#guard !satisfies G [] (one [.default]) [Held Loop]
#guard satisfies G (with_ [.default]) (one [.default]) [Held tx]
#guard satisfies G (with_ [.native]) (one [.default]) [Held tx]
#guard satisfies G (with_ [.nativeKey]) (one [.default]) [Held tx]
#guard satisfies G (with_ [] isNode) (one [.default]) [Held tx]
#guard !satisfies G (with_ [.ord]) (one [.default]) [Held tx]
#guard !satisfies G (with_ [.toVariant]) (one [.default]) [Held tx]
#guard !satisfies G (with_ []) (one [.default]) [Held tx]
#guard satisfies G [] (one [.ord]) [Loop]
-- 03:310: what crosses can be encoded, and a key crosses.
#guard satisfies G (with_ [.native]) (one [.toVariant]) [tx]
#guard satisfies G (with_ [.nativeKey]) (one [.native, .toVariant]) [tx]
#guard !satisfies G (with_ [.toVariant]) (one [.native]) [tx]
#guard !satisfies G (with_ [.native]) (one [.nativeKey]) [tx]
-- What the promise declares has to prove what the other asks for (02:207).
#guard replaces G [] (generic 300 []) (generic 301 [.ord])
#guard !replaces G [] (generic 300 [.ord]) (generic 301 [])
#guard replaces G [] (generic 300 [.ord]) (generic 301 [.ord])
#guard replaces G [] (generic 300 [] [.cls ⟨.engine 0, []⟩]) (generic 301 [] isNode)
#guard !replaces G [] (generic 300 []) ⟨[], ⟨false, [int], [], none, int⟩⟩

-- 02:219: what a read gives and what a write takes count each for itself.
#guard fulfils G [] (.prop Node (some Obj)) (.prop Node (some Node))
#guard !fulfils G [] (.prop Node (some Button)) (.prop Node (some Node))
#guard !fulfils G [] (.prop Obj (some Node)) (.prop Node (some Node))
#guard !fulfils G [] (.prop Node none) (.prop Node (some Node))
#guard fulfils G [] (.prop Button none) (.prop Node none)
#guard fulfils G [] (.signal [int]) (.signal [int])
#guard !fulfils G [] (.signal [int]) (.signal [flt])
#guard !fulfils G [] .other (.prop int none)
#guard fulfils G [] .unknown (.prop int none)
#guard fulfils G [] (.signal [int]) .unknown
#guard fulfils G [] .other .unknown

#guard canMeet G [] MyCtrl Button
#guard canMeet G [] Node MyCtrl
#guard !canMeet G [] MyCtrl S
#guard !canMeet G [] Node2D Control
#guard canMeet G [] Node2D S
#guard canMeet G [] A I
#guard canMeet G [] Node I
#guard canMeet G [] (scene Node2D) (scene S)
#guard !canMeet G [] (scene Node2D) (scene Control)
#guard canMeet G [] Scene (scene Node)
#guard !canMeet G [] Node (scene Node)
#guard canMeet G [] (Itf 203) (Itf 204)
#guard canMeet G [] (Itf 205) (Itf 206)
#guard canMeet G [] (.cls (.script (did 221)) []) (Itf 205)

#guard canMeet NoMembers [] MyCtrl Control
#guard canMeet NoMembers [] Control MyCtrl
#guard !canMeet NoMembers [] Node2D Control
#guard canMeet NoMembers [] A I
#guard canMeet NoMembers [] MyCtrl Button
#guard canMeet NoMembers [] Button (Itf 211)
#guard canMeet NoMembers [] (Itf 200) (Itf 205)

#eval CheckTotal.assertCleanClosure
  [``Types.satisfies, ``Types.replaces, ``Types.fulfils, ``Types.canMeet]
  [`Types]

end SpecAudit.Dec
