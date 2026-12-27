module

public import Front.Check.Names

public section

namespace Check
open Types
open Front (NodeClass)

variable {σ : Type}

def typeOfClass (c : NodeClass) : Ty := .cls (c.script.getD (.engine c.native)) []

/-- The object is a `t`, by its script or by the class that the engine gives it. -/
def isA (c : NodeClass) (t : Ty) : J σ Bool := do
  if let some s := c.script then
    if ← below [] (.cls s []) t then return true
  below [] (.cls (.engine c.native) []) t

/-- The class of the engine under `c`. -/
def nativeOf (k : Nat) (c : ClassRef) : J σ NameId :=
  ascend (fun _ _ _ => pure (.on ())) (fun _ _ _ => pure ()) (fun _ => ofHost k) k () c []
where
  /-- Above a script of another language. -/
  ofHost : Nat → ClassRef → J σ NameId
    | _, .engine n => return n
    | 0, _ => return Front.Word.Object
    | k + 1, c => do
      match ← .fact (.hostClass c) with
      | some { base := some b, .. } => ofHost k b
      | _ => return Front.Word.Object

end Check
