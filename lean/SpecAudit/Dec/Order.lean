import Types.Dec.Order
import SpecAudit.Dec.Project
import CheckTotal

/-! `≤` and `⊑` on examples of 02:190-208. -/

namespace SpecAudit.Dec
open Types SpecAudit

#guard sub G [] Button Control
#guard sub G [] MyCtrl Obj
#guard !sub G [] Control Button
#guard sub G [] A I
#guard sub G [] I Obj
#guard !sub G [] I Node
#guard !sub G [] Node I
#guard sub G [] IntBox (Box int)
#guard sub G [] IntBox (Source int)
#guard !sub G [] IntBox (Source flt)
#guard !sub G [] (Box int) (Box flt)
#guard !sub G [] (Box Button) (Box Control)
#guard sub G [] (scene Button) (scene Control)
#guard sub G [] (scene Button) Scene
#guard sub G [] (scene Button) Res
#guard !sub G [] Scene (scene Node)
#guard sub G (with_ [] isNode) tx Node
#guard sub G (with_ [] isNode) (scene tx) (scene Node)
#guard !sub G (with_ []) tx Obj
#guard sub G (with_ [] [.iface ⟨did 232, [tx]⟩]) tx (Source tx)

-- 02:197: the same layer varies with what is in it; containers do not.
#guard keeps G [] (opt Button) (opt Node)
#guard !keeps G [] Button (opt Node)
#guard keeps G [] (.task Node2D) (.task Node)
#guard keeps G [] (.settled Node2D) (.settled Node)
#guard keeps G [] (.result Node2D Button) (.result Node Control)
#guard !keeps G [] (arr Node2D) (arr Node)
#guard !keeps G [] (.dict str Node2D) (.dict str Node)
#guard keeps G [] .void .void
#guard !keeps G [] int flt
#guard !keeps G [] int var
#guard !keeps G [] int (opt int)

-- 02:208
#guard !keeps G [] (fn [var]) (fn [int])
#guard !keeps G [] (fnAsync [] int) (fnAsync [] flt)
#guard !keeps G [] (fnAsync [] int) (fnAsync [] (opt int))
#guard !keeps G [] (fn [flt]) (fn [int])
#guard keeps G [] (fnAsync [] Node2D) (fnAsync [] Node)
#guard !keeps G [] (fnAsync [] Node2D) (fn [] Node)

-- 02:204-206
#guard keeps G [] (fn [Node]) (fn [Node2D])
#guard !keeps G [] (fn [Node2D]) (fn [Node])
#guard keeps G [] (fnOpt [int] [str]) (fn [int])
#guard !keeps G [] (fn [int]) (fnOpt [int] [str])
#guard !keeps G [] (fnOpt [int] [str]) (fn [])
#guard keeps G [] (fnOpt [] [] (some Node)) (fnOpt [Button] [Node2D])
#guard !keeps G [] (fnOpt [] [] (some Node)) (fnOpt [Button] [int])
#guard keeps G [] (fnOpt [] [] (some Node)) (fnOpt [] [] (some Button))
#guard !keeps G [] (fnOpt [] [Node, Node]) (fnOpt [] [] (some Node))
#guard keeps G [] (fnOpt [int] [int] (some int)) (fnOpt [int] [] (some int))
#guard keeps G [] (fnOpt [int] [] (some int)) (fnOpt [int] [int] (some int))

#eval CheckTotal.assertCleanClosure
  [``Types.sub, ``Types.keeps]
  [`Types]

end SpecAudit.Dec
