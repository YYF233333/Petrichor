import Types.Dec.Wf
import SpecAudit.Dec.Project
import CheckTotal

/-! Constraints in types and among type parameters (02:91, 02:170, 02:281-287,
02:311). -/

namespace SpecAudit.Dec
open Types SpecAudit

/-- `struct Sorted[T: Ord]`, `class Holder[T: Node]`. -/
def K : Hier := { G with
  struct? := fun
    | ⟨1, 260⟩ => some ⟨[⟨⟨did 260, 0⟩, ⟨[], [.ord]⟩⟩], [⟨1, false⟩]⟩
    | s => G.struct? s
  fieldTy? := fun
    | ⟨1, 260⟩, _ => some (arr (pOf (did 260) 0))
    | s, f => G.fieldTy? s f
  cls? := fun
    | .script ⟨1, 261⟩ => some
        { typeParams := [⟨⟨did 261, 0⟩, ⟨isNode, []⟩⟩], base := some ⟨.engine 1, []⟩, depth := 2 }
    | c => G.cls? c }
def Sorted (t : Ty) : Ty := .struct_ (did 260) [t]
def Holder (t : Ty) : Ty := .cls (.script (did 261)) [t]

#guard wfTy K [] (Sorted int)
#guard !wfTy K [] (Sorted Node)
#guard !wfTy K [] (opt (arr (Sorted Node)))
#guard !wfTy K (with_ []) (Sorted tx)
#guard wfTy K (with_ [.ord]) (Sorted tx)
#guard wfTy K [] (Holder Button)
#guard !wfTy K [] (Holder Res)
#guard !wfTy K [] (Holder I)
#guard wfTy K [] (scene Button)
#guard !wfTy K [] (scene Res)
#guard !wfTy K [] (scene Obj)
#guard wfTy K (with_ [] isNode) (scene tx)
#guard !wfTy K (with_ []) (scene tx)
#guard !wfTy K [] (Pair int .void)

#guard wfEnv K (with_ [.ord, .default])
#guard wfEnv K (with_ [] (isNode ++ [.iface ⟨did 20, []⟩]))
#guard !wfEnv K (with_ [] [.cls ⟨.engine 5, []⟩, .cls ⟨.engine 6, []⟩])
#guard !wfEnv K (with_ [] [.iface ⟨did 203, []⟩, .iface ⟨did 204, []⟩])
#guard !wfEnv K (with_ [] [.cls ⟨.script (did 261), [Res]⟩])
#guard !wfEnv K (with_ [] [.iface ⟨did 22, []⟩, .iface ⟨did 23, []⟩])
#guard wfEnv K (with_ [] [.iface ⟨did 23, []⟩, .iface ⟨did 213, []⟩])

#eval CheckTotal.assertCleanClosure [``Types.wfTy, ``Types.wfEnv] [`Types]

end SpecAudit.Dec
