import Types.Dec.Shape
import SpecAudit.Dec.Project
import CheckTotal

/-! Shape of types and declarations (02:21, 02:167, 02:187, 02:281). -/

namespace SpecAudit.Dec
open Types SpecAudit

#guard [int, var, Node, A, I, Pair int str, Chain Node, Dir, Err, scene Node, opt (arr int), .dict str int,
  .result int str, .task .void, .settled int, fn [int], fnOpt [] [int] (some str), sig [int, Node],
  .record [1, 2] [int, str], Box int].all (shapedTy G [])
#guard [.void, arr .void, opt .void, sig [.void], fn [.void], Ghost, .cls (.script (did 9999)) [],
  .struct_ (did 9999) [], Box .void, .cls (.script (did 230)) [], .cls (.engine 4) [int], tx,
  .record [1] [int], .record [1, 1] [int, int], .record [1, 2] [int, int, int],
  -- not in normal form: `func(int = _, ...rest: Array[int])`
  .func false [] [int] (some int) .void].all (!shapedTy G [] ·)
#guard shapedTy G (with_ []) (arr tx)
#guard shapedEnv G (with_ [] isNode)
#guard shapedEnv G (with_ [] [.iface ⟨did 232, [tx]⟩])
#guard !shapedEnv G (with_ [] [.iface ⟨did 232, []⟩])
#guard !shapedEnv G (with_ [] ++ with_ [])

-- `class C extends Box[int] implements Source[int]`
#guard shapedClass G (.script (did 240))
  { base := some ⟨.script (did 230), [int]⟩, implements := [⟨did 232, [int]⟩], depth := 3 }
-- A base at the same height or above, no base, an engine class with a script
-- base, an interface that is not declared.
#guard !shapedClass G (.script (did 240)) { base := some ⟨.script (did 230), [int]⟩, depth := 2 }
#guard !shapedClass G (.script (did 240)) { base := none, depth := 3 }
#guard !shapedClass G (.engine 41) { base := some ⟨.script (did 230), [int]⟩, depth := 3 }
#guard !shapedClass G (.script (did 240))
  { base := some ⟨.engine 4, []⟩, implements := [⟨did 9999, []⟩], depth := 2 }
#guard shapedIface G { parents := [⟨did 232, [int]⟩], depth := 1 }
#guard !shapedIface G { parents := [⟨did 232, [int]⟩], depth := 0 }
#guard shapedStruct G ⟨2, 0⟩ ⟨[], [⟨1, false⟩]⟩
#guard shapedEnum G ⟨[par (did 250) 0], .payload [(1, [(2, pOf (did 250) 0)]), (3, [])]⟩
#guard !shapedEnum G ⟨[], .payload [(1, [(2, pOf (did 250) 0)])]⟩
#guard shapedEnum G ⟨[], .plain [1, 2]⟩

#eval CheckTotal.assertCleanClosure
  [``Types.shapedTy, ``Types.shapedEnv, ``Types.shapedClass, ``Types.shapedIface, ``Types.shapedStruct,
    ``Types.shapedEnum]
  [`Types]

end SpecAudit.Dec
