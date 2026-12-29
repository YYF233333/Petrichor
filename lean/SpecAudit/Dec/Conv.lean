import Types.Dec.Conv
import SpecAudit.Dec.Project
import CheckTotal

/-! Conversion (03:9-23), comparison (03:222, 03:245-246) and `is`, `as`
(03:30-58). -/

namespace SpecAudit.Dec
open Types SpecAudit

def to (s t : Ty) (Δ : Env := []) (o : Origin := {}) : Option ConvKind := conv G Δ o s t

#guard to int int = some .same
#guard to Button Node = some .upcast
#guard to int flt = some .widen
#guard to flt int = none
#guard to v2i v2 = some .widen
#guard to v2 v2i = none
#guard to Dir int = some .widen
#guard to Dir flt = some .widen
#guard to int Dir = none
#guard to str name = some .widen
#guard to name str = some .widen
#guard to str path = some .widen
#guard to name path = none
#guard to .void .void = none
-- 03:17-21
#guard to int (opt int) = some .option
#guard to int (opt flt) = some .option
#guard to (opt int) (opt (opt flt)) = some .option
#guard to (opt Button) (opt Node) = some .upcast
#guard to (opt Button) (opt (opt Node)) = some .option
#guard to (opt int) int = none
#guard to var (opt var) = some .option
#guard to (opt int) (opt var) = some .option
#guard to (opt (opt int)) (opt var) = some .option
#guard to (opt var) var = none
#guard to (opt int) var = some .toVariant
#guard to (opt (opt int)) var = none
#guard to tx (opt tx) (with_ []) = some .option
#guard to tx var (with_ [.native]) = some .toVariant
#guard to tx var (with_ []) = none
#guard to tx (opt var) (with_ [.native]) = some .option
#guard to (opt tx) (opt var) (with_ [.native]) = some .option
#guard to (opt tx) (opt (opt var)) (with_ [.native]) = some .option
#guard to (opt (opt tx)) (opt (opt var)) (with_ [.native]) = some .option
#guard to (opt (opt tx)) (opt var) (with_ [.native]) = none
#guard to (opt (opt tx)) (opt var) (with_ [] isNode) = some .option
#guard to (opt int) (opt (opt var)) = some .option
#guard to (opt (opt int)) (opt (opt var)) = some .option
#guard to tx (opt (opt var)) (with_ [.native]) = some .option
#guard to (opt tx) (opt (opt tx)) (with_ []) = some .option
#guard to (opt tx) (opt (opt var)) (with_ [] isNode) = some .option
#guard to (.result (opt tx) str) (.result (opt (opt var)) str) (with_ [.native]) = some .result
#guard to (.settled (opt tx)) (.settled (opt (opt var))) (with_ [.native]) = some .settled
#guard to (.settled .void) (.settled .void) = some .same
#guard to (.settled .void) (.settled int) = none
#guard to (opt tx) (opt var) (with_ [] isNode) = some .option
#guard to tx (opt Node) (with_ [] isNode) = some .option
-- 03 §3.1.1 item 4
#guard to (.result int str) (.result (opt int) var) = some .result
#guard to (.result (arr int) str) (.result bareArr str) = some .result
#guard to (.result int str) (.result flt str) = none
#guard to (.result str int) (.result str (opt flt)) = none
#guard to (.result Dir str) (.result int str) = none
#guard to (.settled str) (.settled name) = none
#guard to (opt (.result (opt int) str)) (opt (.result (opt flt) str)) = none
#guard to (.result Button str) (.result Node str) = some .upcast
#guard to (.result int str) (.result str str) = none
#guard to (.task int) (.task flt) = none
#guard to (arr Node2D) (arr Node) = none
#guard to (arr int) var = some .toVariant
#guard to (arr int) bareArr = some .toBare
#guard to (arr (Pair int int)) bareArr = none
#guard to (arr (opt int)) bareArr = none
#guard to int bareArr = none
#guard to (.builtin .packedInt32Array) bareArr = none
#guard to (.dict str int) (.builtin .bareDict) = some .toBare
#guard to (.dict var int) (.builtin .bareDict) = none
#guard to (fn [int]) bareFn = some .toBare
#guard to (fnAsync [int] int) bareFn = none
#guard to (sig [int]) bareSig = none
-- 06:20, 06:17: `ping`, and `Some(ping)`, of a signal that is open to the host.
#guard to (sig [int]) bareSig [] { signal := .host } = some .toBare
#guard to (sig [int]) var [] { signal := .host } = some .toVariant
#guard to (sig [int]) (opt var) [] { signal := .host } = some .option
#guard to (opt (sig [int])) var [] { signal := .host } = some .toVariant
#guard to (opt (sig [int])) (opt var) [] { signal := .host } = some .option
#guard to (opt (opt (sig [int]))) var [] { signal := .host } = none
#guard to (opt (sig [int])) bareSig [] { signal := .host } = none
#guard to (opt (sig [int])) (opt bareSig) [] { signal := .host } = some .option
#guard to (sig [.task int]) var [] { signal := .host } = none
#guard to (arr (sig [int])) var [] { signal := .host } = none
#guard to (sig [int]) var = none
#guard to (opt (sig [int])) var = none
#guard to (opt (sig [int])) (opt var) = none
#guard to (sig [int]) var [] { signal := .hidden } = none
#guard to (opt (sig [int])) var [] { signal := .hidden } = none
-- 03:310: each constraint proves its own capability, and no two a third.
#guard to (opt tx) var (with_ [.native, .nativeKey, .ord]) = none
#guard to tx var (with_ [.native, .nativeKey, .ord]) = some .toVariant
#guard to bareArr (arr int) = none
#guard to var int = none

def eq (s t : Ty) (Δ : Env := []) : Bool := eqable G Δ {} {} s t
#guard eq int flt
#guard eq (opt int) flt
#guard eq Dir int
#guard eq Dir flt
#guard !eq Dir Err
#guard eq str name
#guard !eq str path
#guard eq Button A
#guard eq (opt Node) I
#guard !eq (arr int) (arr flt)
#guard eq (arr int) bareArr
#guard eq bareArr (opt (arr int))
#guard !eq (arr (Pair int int)) bareArr
#guard !eq (.builtin .packedInt32Array) bareArr
#guard eq (.dict str int) (.builtin .bareDict)
#guard !eq (.dict var int) (.builtin .bareDict)
#guard !eq (.dict str int) bareArr
#guard eq (arr int) var
#guard eq var (opt int)
#guard !eq var (Pair int int)
#guard eq (Pair int int) (Pair int int)
#guard eq tx tx (with_ [])
#guard !eq tx var (with_ [])
#guard eq tx var (with_ [.native])
#guard !eq (sig [int]) var
#guard eqable G [] { signal := .host } {} (sig [int]) var
#guard eqable G [] { signal := .host } {} (opt (sig [int])) var
#guard eqable G [] {} { signal := .host } var (opt (sig [int]))
#guard !eqable G [] {} { signal := .host } (sig [int]) var
#guard !eqable G [] { signal := .hidden } {} (sig [int]) var
#guard eqable G [] { signal := .hidden } {} (sig [int]) (sig [int])
#guard !eq .void .void

#guard orderable G [] int flt
#guard orderable G [] Dir int
#guard orderable G [] Dir Dir
#guard !orderable G [] Dir Err
#guard orderable G [] str name
#guard orderable G [] (opt int) (opt int)
#guard !orderable G [] (opt int) int
#guard !orderable G [] var var
#guard !orderable G [] Node Node
#guard orderable G [] (Chain int) (Chain int)

#guard encodes G [] {} (Pair int int)
-- 06:121: refused where the signal is known to be hidden, also inside `Some`.
#guard encodes G [] {} (sig [int])
#guard encodes G [] {} (opt (sig [int]))
#guard encodes G [] { signal := .host } (sig [int])
#guard !encodes G [] { signal := .hidden } (sig [int])
#guard !encodes G [] { signal := .hidden } (opt (sig [int]))
#guard !encodes G [] {} (sig [.task int])
-- 06:121: in a new container the run time finds the signal.
#guard encodes G [] { signal := .hidden } (arr (sig [int]))
#guard !encodes G [] {} (.task int)

def as (s t : Ty) (Δ : Env := []) : Option Ty := castsTo G Δ s t
#guard as Button Node = some Node
#guard as Node Button = some (opt Button)
#guard as (opt Button) Node = some (opt Node)
#guard as (opt (opt Node)) Button = some (opt Button)
#guard as MyCtrl Button = some (opt Button)
#guard as MyCtrl S = none
#guard as int flt = none
#guard as int int = some int
#guard as int Dir = none
#guard as Node (opt Button) = none
#guard as var int = some (opt int)
#guard as var Node = some (opt Node)
#guard as var I = some (opt I)
#guard as var Dir = none
#guard as var Err = some (opt Err)
#guard as var (Pair int int) = none
#guard as var (arr Node) = some (opt (arr Node))
#guard as var (arr (opt Node)) = some (opt (arr (opt Node)))
#guard as var (arr (opt int)) = none
#guard as var (arr (Pair int int)) = none
#guard as var (arr (arr int)) = none
#guard as var (arr bareArr) = some (opt (arr bareArr))
#guard as var (arr Dir) = none
#guard as var (arr var) = some (opt (arr var))
#guard as bareArr (arr int) = some (opt (arr int))
#guard as bareArr bareArr = some bareArr
#guard as (arr int) (arr flt) = none
#guard as Scene (scene Node) = some (opt (scene Node))
#guard as (scene Node) (scene Node2D) = some (opt (scene Node2D))
#guard as (scene Control) (scene Node2D) = none
#guard as bareFn (fn [int]) = some (opt (fn [int]))
-- 03:58: the signature need not cross itself.
#guard as bareFn (fn [fnOpt [] [.result int int]]) = some (opt (fn [fnOpt [] [.result int int]]))
#guard as var (fn [.result int int]) = some (opt (fn [.result int int]))
#guard as bareFn (fnAsync [int] int) = none
-- No function of the host can have this one, which is not judged here (03:58).
#guard as bareFn (fn [] (.result int int)) = some (opt (fn [] (.result int int)))
#guard as bareSig (sig [int]) = some (opt (sig [int]))
#guard as bareSig (sig [.task int]) = none
#guard as bareArr (fn [int]) = none
#guard as Node tx (with_ [] isNode) = some (opt tx)
#guard as tx tx (with_ [] isNode) = some tx
#guard as var tx (with_ [] isNode) = some (opt tx)
#guard as Node2D tx (with_ [] isNode) = some (opt tx)
#guard as Res tx (with_ [] isNode) = none
#guard as var tx (with_ [.native]) = none
#guard as tx tx (with_ [.nativeKey]) = none
#guard as tx Button (with_ [] isNode) = some (opt Button)
#guard as tx int (with_ []) = none

#eval CheckTotal.assertCleanClosure
  [``Types.conv, ``Types.eqable, ``Types.orderable, ``Types.encodes, ``Types.castsTo]
  [`Types]

end SpecAudit.Dec
