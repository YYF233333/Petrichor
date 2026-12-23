import Basis.Determined
import Basis.Able
import Basis.EngineTypes
import Types.Dec.Construct
import Types.Proof.Dec.Conv

/- Which method a call runs, and which functions a property may have (02 §2.6.3 items 2 and 3, §2.2 item 4). -/

namespace Basis
open Types

section
variable {C : Type} {written written' actual actual' : Chain C} {place place' : CallSite} {again again' : Bool} {m : NameId}

/-- Behind a value the class of the object decides, wherever the call stands. -/
theorem value_by_object : callee written actual place again .ofValue m = callee written' actual place' again' .ofValue m := rfl

/-- `super` starts above the class that it is written in, whatever the object is. -/
theorem above_by_place : callee written actual place again .above m = callee written actual' place again' .above m := by cases place <;> rfl

/-- A bare name is `self.m()` in a method of an object. In what runs once for `C`, and in a static method of `C` as long as no class below declares
`m` again, it is `C.m()`. -/
theorem bare_is : callee written actual .object again .bare m = callee written actual .object again .ofValue m ∧
    callee written actual .once again .bare m = callee written actual .once again (.ofClass written) m ∧
    callee written actual .static false .bare m = callee written actual .static false (.ofClass written) m := ⟨rfl, rfl, rfl⟩
end

/-! ## A bare name in a static method

GDScript runs the method that the class sees in which the name is written (`StaticByClass`). In godot#72973 a member of the project asks for that
of the class through which the static method was called. Which of the two a name means, no reader can say while that is open. -/

/-- The one that `C` sees, or that of a class below. -/
inductive Runs where
  | own | below
  deriving DecidableEq

/-- What a bare name runs, if some class below declares the method again (`true`) or none does; `none` where it is refused. -/
def BareBase (r : Bool → Option Runs) : Prop := r false = some .own

/-- As `callee` has it for a class `C` that declares `m`, and is called through itself. -/
def bareRule (again : Bool) : Option Runs := (callee [("C", fun _ => some { static := true })] [] .static again .bare 0).map fun _ => .own

def refuseBare : Choice Bool (Option Runs) BareBase where
  what := "A bare name of a static method is refused in a static method, if a class below declares that method again. The owner's choice."
  reopen := "godot#72973 is settled"
  taken again := if again then none else some .own
  other _ := some .own
  taken_meets := rfl
  other_meets := rfl
  source again := "class Base:\n\tstatic func make() -> int: return 1\n\tstatic func uses() -> int: return make()\nclass Child extends Base:\n\t" ++
    (if again then "static func make() -> int: return 2" else "pass") ++ "\n"
  example_ := true
  apart := by decide
  bears := [`Basis.bareRule]

/-- The base is `BareBase` (one line) and the choice. -/
theorem bare_determined : Determined BareBase [⟨refuseBare, id⟩] bareRule where
  holds := ⟨rfl, by simp only [List.mem_singleton, forall_eq]; intro again; cases again <;> simp [refuseBare] <;> rfl⟩
  only r p c := by
    have n : r true = none := c _ (.head _) true (by decide)
    funext again
    cases again with
    | true => exact n
    | false => exact p
  needed i l := by
    obtain rfl : i = 0 := by simpa using l
    refine ⟨refuseBare.other, rfl, fun j e h n => ?_, fun e => absurd (congrFun e true) (by decide)⟩
    cases j with
    | zero => exact (n rfl).elim
    | succ => simp at h

/-- Whichever way Godot goes, what is taken here means the same: `now` runs the own one, and `later` that of the class below. -/
theorem bare_either_way (again : Bool) (x : Runs) (h : bareRule again = some x) :
    let now : Runs := .own
    let later : Runs := if again then .below else .own
    x = now ∧ x = later := by
  cases again with
  | false => cases h; exact ⟨rfl, rfl⟩
  | true => cases h

theorem bare_met : (Runs.own = .own ∧ Runs.own = if false then .below else .own) := bare_either_way false .own rfl
met bare_either_way by bare_met

/-! ## Accessors -/

variable {H : Hier} {Δ : Env}

/-- A setter takes whatever can be written, and only that: the property and the parameter meet in one assignment. -/
theorem setter_iff (wf : Shaped H) {t : Ty} {s : FuncSig} (w : t ≠ .void → ShapedTy H Δ t) : setterFits H Δ t s = true ↔ SetterFits H Δ t s := by
  unfold setterFits SetterFits
  rcases s with ⟨a, req, opt, rest, ret⟩
  cases a <;> cases opt <;> cases rest <;> simp
  rcases req with _ | ⟨p, _ | ⟨q, ps⟩⟩ <;> simp [Option.isSome_iff_exists, conv_iff wf Δ {} _ _ _ w]

theorem getter_iff (wf : Shaped H) {t : Ty} {g : FuncSig} (w : g.ret ≠ .void → ShapedTy H Δ g.ret) : getterFits H Δ t g = true ↔ GetterFits H Δ t g := by
  unfold getterFits GetterFits
  rcases g with ⟨a, req, opt, rest, ret⟩
  cases a <;> cases req <;> cases opt <;> cases rest <;> simp [Option.isSome_iff_exists, conv_iff wf Δ {} _ _ _ w]

/-- `var x: int` with `func s(v: float)`, and `var x: float` with `func g() -> int`. -/
theorem setter_met : setterFits SpecAudit.H [] SpecAudit.int ⟨false, [.builtin .float], [], none, .void⟩ = true :=
  (setter_iff SpecAudit.shaped fun _ => .builtin _).mpr ⟨rfl, rfl, rfl, _, _, rfl, .widen .int⟩
met setter_iff by setter_met
theorem getter_met : getterFits SpecAudit.H [] (.builtin .float) ⟨false, [], [], none, SpecAudit.int⟩ = true :=
  (getter_iff SpecAudit.shaped fun _ => .builtin _).mpr ⟨rfl, rfl, rfl, rfl, _, .widen .int⟩
met getter_iff by getter_met

/-- A property may be written with whatever its own type takes, and the setter with whatever the property holds: so a setter for a class above fits,
and one for a class below does not. -/
theorem setter_above {s t : Ty} (k : Keeps H Δ s t) (v : s ≠ .void) (ne : s ≠ t) : SetterFits H Δ s ⟨false, [t], [], none, .void⟩ :=
  ⟨rfl, rfl, rfl, t, _, rfl, .upcast v ne k⟩

theorem setter_above_met : SetterFits SpecAudit.H [] SpecAudit.A ⟨false, [SpecAudit.I], [], none, .void⟩ :=
  setter_above (.sub once_met) (by simp [SpecAudit.A, SpecAudit.scr]) (by simp [SpecAudit.A, SpecAudit.scr, SpecAudit.I])
met setter_above by setter_above_met

end Basis
