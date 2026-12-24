import Types.Dec.Cap
import SpecAudit.Dec.Project
import CheckTotal

/-! The capabilities of §3.6.1 on examples of 02:69-78, 03:246, 06:10-40 and
06:110-117. -/

namespace SpecAudit.Dec
open Types SpecAudit

-- Default values (02:69-78)
#guard [int, var, opt Node, arr Node, .dict str Loop, path, bareFn, bareSig, Err, Loop].all (has G [] .default ·)
#guard [Node, I, fn [], Dir, Chain int, .result int int, .task int, .settled int, Pair int int, sig [int],
  Ghost, .void, scene Node].all (!has G [] .default ·)
#guard has G (with_ [.default]) .default tx
#guard !has G (with_ [.ord]) .default tx

-- Order (03:246, 03:303)
#guard [bool, int, flt, str, name, v2, v2i, .builtin .rid, Dir, Err, opt int, arr flt, .result int str,
  Pair int str, Chain int, .builtin .packedVector2Array, .record [1, 2] [int, int]].all (has G [] .ord ·)
#guard [var, Node, path, bareArr, .dict int int, fn [], .task int, .settled int, sig [],
  .builtin .packedColorArray, .builtin .color, Pair int Node, Chain Node, Grow int, opt (.task int)].all
  (!has G [] .ord ·)
-- A field of the struct's own type asks for nothing more (03:309).
#guard has G [] .ord Loop
#guard has G (with_ [.ord]) .ord (Chain tx)
#guard !has G (with_ []) .ord (Chain tx)
#guard !has G (with_ [.ord]) .ord (Grow tx)
#guard has G (with_ [.ord]) .ord (Pair (arr tx) (opt tx))

-- Crossing to the host (06:10-22)
#guard [int, var, bareArr, Dir, Err, Node, A, I, scene Node, opt int, opt Node, opt I, arr Node, arr (opt Node),
  arr var, arr (arr int), .dict str int, .dict (opt Node) flt, fn [int] str, fn [opt int], fnOpt [] [int] (some Node),
  arr (fn [int])].all (has G [] .native ·)
#guard [opt var, opt (opt int), opt (opt Node), Pair int int, Chain int, .result int int, .settled int, .task int,
  fnAsync [] int, arr (Pair int int), arr (opt int), .dict str (opt flt), .dict var int, .dict (arr int) int,
  .dict (opt int) int, .dict bareSig int, sig [int], arr (sig [int]), fn [Pair int int], fn [] (opt var),
  .record [1, 2] [int, int], .void].all (!has G [] .native ·)
#guard has G (with_ [.native]) .native tx
#guard !has G (with_ [.native]) .native (opt tx)
#guard !has G (with_ [.native]) .native (arr tx)
#guard has G (with_ [.nativeKey]) .native (.dict tx int)
#guard !has G (with_ [.nativeKey]) .native (opt tx)
#guard has G (with_ [] isNode) .native (.dict (opt tx) (arr tx))
#guard !has G (with_ [.toVariant]) .native tx

-- Encoding (06:110-117)
#guard [int, var, opt var, opt (opt int), Pair int (opt str), Chain (arr int), .result int str, arr (Pair int int),
  .dict var var, Node, fn [int], sig [int], Dir].all (has G [] .data ·)
#guard [.task int, .settled int, fnAsync [] int, fn [Pair int int], sig [Pair int int], Pair int (.task int),
  Chain (.task int), Grow int, .record [1, 2] [int, int], opt (.task int)].all (!has G [] .data ·)
#guard has G (with_ [.toVariant]) .data (Pair tx (opt tx))
#guard has G (with_ [.native]) .data (Chain tx)
#guard !has G (with_ [.ord]) .data tx

-- Keys of shared dictionaries (06:35-40)
#guard [int, flt, str, name, v2, Dir, Node, opt Node, I, fn [int], bareFn].all (has G [] .key ·)
#guard [var, opt int, bareArr, arr int, .builtin .packedInt32Array, bareSig, Pair int int].all (!has G [] .key ·)

-- No search through 2^40 paths.
#guard has G [] .ord (Wide 0)
#guard has G [] .data (Wide 0)

-- Stops at the first field that refuses, before it asks for the next.
#guard !has NoField [] .ord Early
#guard !has NoField [] .data Early
#guard !has NoField [] .native Early
#guard has Deep [] .ord (Long 0 int)
#guard !has Deep [] .ord (Long 0 Node)

#eval CheckTotal.assertCleanClosure
  [``Types.has]
  [`Types]

end SpecAudit.Dec
