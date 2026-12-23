import Types.Spec.Select

/- What `callee` says for every call: what a call goes by, and what it does not (02 §2.6.3 items 2 and 3). -/

namespace Basis
open Types

variable {C : Type} {written written' actual actual' : Chain C} {b b' : Bool} {m : NameId}

/-- Behind a value the class of the object decides, wherever the call stands. -/
theorem value_by_object : callee written actual b .ofValue m = callee written' actual b' .ofValue m := rfl

/-- `super` starts above the class that it is written in, whatever the object is. -/
theorem above_by_place : callee written actual b .above m = callee written actual' b .above m := rfl

/-- A bare name is `self.m()` in a method of an object, and `C.m()` in a static method of `C`. -/
theorem bare_is : callee written actual false .bare m = callee written actual false .ofValue m ∧
    callee written actual' true .bare m = callee written actual' true (.ofClass written) m := ⟨rfl, rfl⟩

end Basis
