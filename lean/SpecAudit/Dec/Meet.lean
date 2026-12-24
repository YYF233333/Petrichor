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

-- 03:46: both can go to func(); one function takes both kinds of call.
#guard hasUpper G [] [fnOpt [] [int], fnOpt [] [str]]
#guard !hasUpper G [] [fn [int], fn [str]]
#guard !hasUpper G [] [fn [int], fn []]
#guard hasLower G [] [fn [], fn [int]]
#guard !hasLower G [] [fn [int], fn [str]]
#guard hasLower G [] [fn [Node2D], fn [Control]]
#guard !hasLower G [] [fn [] Node2D, fn [] Control]
#guard hasUpper G [] [fn [] Node2D, fn [] Control]
#guard hasUpper G [] [Node2D, A, scene Node]
#guard hasLower G [] [A, Node, Obj]
#guard !hasLower G [] [Node2D, Control]
#guard hasLower G [] [Node2D, S, I]
#guard hasLower G [] [opt A, opt Node]
#guard !hasLower G [] [opt A, Node]
#guard !hasUpper G [] [int, flt]
#guard hasUpper G [] [.void, .void]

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
-- 03:44: f() and f(x: int) by f(x: int = 0), and f(x: int) and f(x: String) by f(x: Variant)
#guard canMeet G [] (Itf 200) (Itf 201)
#guard canMeet G [] (Itf 201) (Itf 202)
#guard !canMeet G [] (Itf 203) (Itf 204)
#guard !canMeet G [] (Itf 200) (Itf 203)
-- 03:43: writable properties have one type; read-only ones need a type below.
#guard !canMeet G [] (Itf 205) (Itf 206)
#guard canMeet G [] (Itf 207) (Itf 208)
#guard !canMeet G [] (Itf 208) (Itf 209)
#guard !canMeet G [] (Itf 205) (Itf 210)
#guard !canMeet G [] (Itf 205) (Itf 207)
-- A class's variable has to serve the interface itself, and be public.
#guard canMeet G [] (.cls (.script (did 220)) []) (Itf 205)
#guard !canMeet G [] (.cls (.script (did 220)) []) (Itf 206)
#guard !canMeet G [] (.cls (.script (did 221)) []) (Itf 205)
-- Its method may be overridden, the engine's may not.
#guard canMeet G [] (.cls (.script (did 222)) []) (Itf 200)
#guard canMeet G [] (.cls (.script (did 223)) []) (Itf 200)
#guard !canMeet G [] (.cls (.script (did 223)) []) (Itf 201)
-- An engine class asks for nothing by name: a script on the object may.
#guard canMeet G [] (eng 40) (Itf 201)
#guard canMeet G [] Button (Itf 211)
#guard !canMeet G [] (.cls (.script (did 224)) []) (Itf 211)
#guard canMeet G [] (.cls (.script (did 224)) []) (Itf 212)
#guard !canMeet G (with_ [] [.cls ⟨.engine 7, []⟩, .iface ⟨did 211, []⟩]) tx (Itf 212)
#guard canMeet G (with_ [] [.cls ⟨.engine 7, []⟩, .iface ⟨did 212, []⟩]) tx (Itf 212)
-- Nor do two classes: `var text: int` here, `text: String` there.
#guard canMeet G [] MyCtrl Button
-- 02:310: the U of the scope is not the U of the other object's method.
#guard !canMeet G [par (did 80) 0] (Cell (pOf (did 80) 0)) AnyCell
#guard !canMeet G [par (did 81) 0] (Cell (pOf (did 81) 0)) AnyCell
#guard !canMeet G [] (Cell int) AnyCell
#guard canMeet G [] (Cell int) (Itf 215)
#guard canMeet G [] (Cell flt) (Itf 215)
#guard !canMeet G [par (did 86) 0] (Cell (pOf (did 86) 0)) (Itf 215)
-- 02:207, 03:42: what all methods say of U stays known.
#guard !canMeet G [] MakesOwn MakesRes
#guard canMeet G [] MakesOwn (Itf 216)
#guard !canMeet G [] MakesRes (Itf 216)
#guard !canMeet G [] MakesOwn (Itf 213)
#guard canMeet G [] MakesOwn (Itf 214)
#guard canMeet G [] MakesRes (Itf 213)
-- A third f without a constraint leaves only `Object` in common. If its own type
-- has an error, the two others do not exclude each other for that (`unknown`).
#guard canMeet G [] (Itf 240) MakesRes
#guard canMeet G [] (Itf 242) MakesRes
#guard canMeet G [] MakesRes (Itf 243)
#guard !canMeet G [] (Itf 205) (Itf 206)
#guard canMeet G [] (Itf 244) (Itf 205)
#guard canMeet G [] (Itf 245) (Itf 244)
-- 03:45: one side asks for an object in U, so it counts as one for both.
#guard !canMeet G [] (Itf 246) (Itf 248)
#guard canMeet G [] (Itf 246) (Itf 249)
-- Whether a member with an error is fixed is not known, so a private one may
-- be a method that a class below overrides. A private `var p` is known.
#guard canMeet G [] (.cls (.script (did 225)) []) (Itf 205)
#guard canMeet G [] (.cls (.script (did 220)) []) (Itf 244)
#guard !canMeet G [] (.cls (.script (did 221)) []) (Itf 244)

-- Members that the verdict does not need are not asked for.
#guard canMeet NoMembers [] MyCtrl Control
#guard canMeet NoMembers [] Control MyCtrl
#guard !canMeet NoMembers [] Node2D Control
#guard canMeet NoMembers [] A I
#guard canMeet NoMembers [] MyCtrl Button
#guard canMeet NoMembers [] Button (Itf 211)
#guard canMeet NoMembers [] (Itf 200) (Itf 205)

#eval CheckTotal.assertCleanClosure
  [``Types.satisfies, ``Types.replaces, ``Types.fulfils, ``Types.hasUpper, ``Types.hasLower, ``Types.canMeet]
  [`Types]

end SpecAudit.Dec
