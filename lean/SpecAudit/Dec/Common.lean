import Types.Dec.Common
import SpecAudit.Dec.Project
import CheckTotal

/-! Common types without a target (03:94-105) and values built for a target
(03:74-83). -/

namespace SpecAudit.Dec
open Types SpecAudit

abbrev V (t : Ty) : Src := .val {} t
def S1 (g : Src) : Src := .some g
abbrev N : Src := .none
def com (gs : List Src) (Δ : Env := []) : Option Ty := common G Δ gs

#guard com [V int, V int] = some int
#guard com [] = none
#guard com [N] = none
#guard com [N, N] = none
#guard com [N, V int] = some (opt int)
#guard com [N, S1 N, V int] = some (opt (opt int))
#guard com [S1 N] = none
#guard com [V (opt int), V int] = some (opt int)
#guard com [V .void] = none
-- 03:98
#guard com [.array []] = none
#guard com [.array [], .array [V int]] = some (arr int)
#guard com [.array [V int], .array [V flt]] = some (arr flt)
#guard com [.array [N], .array [V int]] = some (arr (opt int))
#guard com [.array [V int], V (arr flt)] = some (arr flt)
#guard com [.array [V str], V (arr flt)] = none
#guard com [V (arr int), V (arr flt)] = none
#guard com [.array [V int, V str], V bareArr] = some bareArr
#guard com [.array [S1 (.array [])], V bareArr] = none
#guard com [.array [V int], V (.builtin .packedFloat32Array)] = some (.builtin .packedFloat32Array)
#guard com [.dict [V str] [V int], .dict [V name] [V flt]] = some (.dict str flt)
#guard com [.dict [] [], V (.dict str int)] = some (.dict str int)
#guard com [.ok (V int), .err (V str)] = some (.result int str)
#guard com [.ok (V int)] = none
#guard com [.ok (V int), V (.result flt str)] = some (.result flt str)
#guard com [N, .ok (V int), .err (V str)] = some (opt (.result int str))
-- 03:99-102
#guard com [V Dir, V Dir] = some Dir
#guard com [V Dir, V Err] = some int
#guard com [V Dir, V int] = some int
#guard com [V Dir, V flt] = some flt
#guard com [V int, V flt] = some flt
#guard com [V v2i, V v2] = some v2
#guard com [V v2i, V int] = none
#guard com [V str, V name] = some str
#guard com [V name, V path] = some str
#guard com [V int, V str] = none
#guard com [V bool, V int] = none
-- 03:103
#guard com [V Button, V Node2D] = some Node
#guard com [V A, V B] = some Node
#guard com [V A, V I] = some I
#guard com [V A, V B, V I] = some I
#guard com [V Node, V I] = some Obj
#guard com [V Button, V Res] = some Obj
#guard com [V (scene Button), V (scene Node2D)] = some (scene Node)
#guard com [V (scene Button), V Scene] = some Scene
#guard com [V (scene Button), V Node] = some Obj
-- 02:171: no scene has the root `I`, which `X: A` and `B` both are.
#guard com [V (scene tx), V (scene B)] (with_ [] [.cls ⟨.script (did 12), []⟩]) = some (scene Node)
#guard com [V (scene A), V (scene B)] = some (scene Node)
#guard com [V (scene tx), V (scene Button)] (with_ [] isNode) = some (scene Node)
#guard com [V (scene tx), V Scene] (with_ [] isNode) = some Scene
#guard com [V (Box int), V (Box flt)] = some Node
#guard com [V IntBox, V (Box int)] = some (Box int)
#guard com [V tx, V Button] (with_ [] isNode) = some Node
-- 03:103: `X: A` counts as a class, `X: I` does not.
#guard com [V tx, V B] (with_ [] [.cls ⟨.script (did 12), []⟩]) = some Node
#guard com [V tx, V A] (with_ [] [.cls ⟨.script (did 12), []⟩]) = some A
#guard com [V tx, V tx] (with_ [] [.cls ⟨.script (did 12), []⟩]) = some tx
#guard com [V tx, V I] (with_ [] [.cls ⟨.script (did 12), []⟩]) = some I
#guard com [V tx, V B] (with_ [] [.iface ⟨did 20, []⟩]) = some I
#guard com [V tx, V Node] (with_ [] [.iface ⟨did 20, []⟩]) = some Obj
#guard com [V tx, V B] (with_ [] [.iface ⟨did 20, []⟩, .cls ⟨.engine 4, []⟩]) = some Node
#guard com [V tx, V int] (with_ []) = none
#guard com [V tx, N] (with_ []) = some (opt tx)
-- 03:104
#guard com [V (.task Button), V (.task Node2D)] = some (.task Node)
#guard com [V (.task int), V (.task flt)] = none
#guard com [V (.task int), V (.task (opt int))] = none
#guard com [V (.settled Button), V (.settled Node2D)] = some (.settled Node)
#guard com [V (fn [Node]), V (fn [Node2D])] = some (fn [Node2D])
#guard com [V (fn [] int), V (fn [] flt)] = none
#guard com [V (fnOpt [] [int]), V (fnOpt [] [str])] = none
-- 03:105
#guard com [V var, V int] = some var
#guard com [V (opt var), V int] = some (opt var)
#guard com [N, V var] = some var
#guard com [V (opt int), V var] = some var
#guard com [V var, V (Pair int int)] = none
#guard com [V var, .array [V int, V str]] = some var
#guard com [V Dir, V str] = none
#guard com [V (Pair int int), V (Pair int flt)] = none

def ok (g : Src) (t : Ty) : Bool := fits G [] g t
#guard ok N (opt int)
#guard ok N var
#guard !ok N int
#guard ok (S1 (V int)) (opt (opt flt))
#guard ok (S1 (V int)) var
-- 03:78: a conditional inside `Some` counts as two `Some`s.
#guard com [V bareArr, .array [S1 (V int), S1 (V str)]] = some bareArr
#guard !ok (S1 (V int)) int
#guard !ok (S1 N) var
#guard !ok (S1 N) (opt int)
#guard ok (.array [V int]) (opt (opt (arr int)))
#guard ok (.array [V int, N]) (arr (opt int))
#guard !ok (.array [V flt]) (arr int)
#guard ok (.array [V int, V str]) var
#guard !ok (.array [V (Pair int int)]) bareArr
#guard ok (.array []) (.builtin .packedStringArray)
#guard ok (.err (V int)) (opt (.result bool flt))
#guard !ok (.err (V int)) (.result bool str)
#guard !ok (.ok (V int)) var
-- 06:17: `Some(ping)` for a `Variant`
#guard ok (S1 (.val { signal := .host } (sig [int]))) var
#guard ok (S1 (.val { signal := .host } (sig [int]))) (opt var)
#guard !ok (S1 (V (sig [int]))) var
#guard !ok (S1 (.val { signal := .hidden } (sig [int]))) var
#guard !ok (S1 (S1 (.val { signal := .host } (sig [int])))) var
#guard ok (.array [.val { signal := .host } (sig [int]), S1 (.val { signal := .host } (sig [int]))]) var
#guard !ok (.array [V (sig [int])]) var
-- 03:315: whether the `Loop` can be built is a question of its own.
#guard ok (.ok (V Loop)) (.result Loop int)
#guard ok (.dict [V str] [N]) (.dict name (opt int))

#eval CheckTotal.assertCleanClosure
  [``Types.fits, ``Types.common]
  [`Types]

end SpecAudit.Dec
