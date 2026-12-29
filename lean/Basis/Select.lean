import Basis.Determined
import Basis.Able
import Basis.EngineConstruct
import Basis.EngineTypes
import Types.Dec.Construct
import Types.Proof.Dec.Conv

/- Which method a call runs, which names a class may declare, and which functions a property may have (02 §2.6.3 items 2 and 3, §2.2 items 2 and 4). -/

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

/-! ## A name that a class above has (02 §2.2.2) -/

open Godot (twoWritten overEngine besideEngine)

/-- What stands above by the name, and what the class declares. -/
def namePairs : List (Above × MemberSort) := (twoWritten.map fun p => (.script p.1.1.1, p.1.2.1)) ++ overEngine.map (·.1.1)

/-- The scripts that ask Godot about such a pair. -/
def nameScripts (p : Above × MemberSort) : List Question :=
  ((twoWritten.filter fun x => (.script x.1.1.1, x.1.2.1) = p).map fun x => .script (8000 + x.2) ("class C:\n\t" ++ x.1.1.2 ++ "\nclass D extends C:\n\t" ++ x.1.2.2 ++ "\n")) ++
    (overEngine.filter (·.1.1 = p)).map fun x => .script (8100 + x.2) ("class C extends Node:\n\t" ++ x.1.2 ++ "\n")

abbrev NamePair := { p : Above × MemberSort // p ∈ namePairs }

def GdTakes (gives : Question → String) (p : NamePair) : Prop := ∀ q ∈ nameScripts p.1, gives q = "compiles"

def gdTakes : Above × MemberSort → Bool
  | (.script a, b) => (Above.script a).again b
  | (a, b) => besideEngine a b

theorem gd_takes {gives} (script : Godot.DeclaredAgain gives) (engine : Godot.OverEngine gives) (p : NamePair) : GdTakes gives p ↔ gdTakes p.1 = true := by
  have ask : ∀ q ∈ nameScripts p.1, gives q = if gdTakes p.1 then "compiles" else "refused" := by
    intro q m
    simp only [nameScripts, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at m
    rcases m with ⟨x, ⟨m, e⟩, rfl⟩ | ⟨x, ⟨m, e⟩, rfl⟩
    · rw [script.says x m, ← e]; rfl
    · rw [engine.says x m, ← e]
      have : ∀ x ∈ overEngine, besideEngine x.1.1.1 x.1.1.2 = gdTakes x.1.1 := by decide +kernel
      rw [this x m]
  have some_ : nameScripts p.1 ≠ [] := by
    have : ∀ p ∈ namePairs, nameScripts p ≠ [] := by decide +kernel
    exact this p.1 p.2
  constructor
  · intro h
    obtain ⟨q, m⟩ := List.exists_mem_of_ne_nil _ some_
    have := ask q m
    rw [h q m] at this
    by_cases t : gdTakes p.1 = true
    · exact t
    · simp [t] at this
  · intro h q m
    rw [ask q m, h]; rfl

/-- An inner class with a name that a script above declares. -/
def inner : Above × MemberSort → Bool
  | (.script _, .class_) => true
  | _ => false

/-- Any other member with such a name, or a method that the engine calls. -/
def overrides : Above × MemberSort → Bool
  | (.script _, b) => b != .class_
  | (.hook, .method) => true
  | _ => false

/-- Nothing is taken that GDScript refuses, and what it takes is taken where a script has the name or the engine's method is overridden (A1.2).
Of the other names of the engine the base says nothing, and neither of an inner class: GDScript takes it only because its own check is never reached. -/
def NameBase (gives : Question → String) (r : NamePair → Bool) : Prop :=
  ∀ p, (r p = true → GdTakes gives p) ∧ (GdTakes gives p → overrides p.1 = true → r p = true)

def nameRule (p : NamePair) : Bool := p.1.1.again p.1.2

theorem names_checked : ∀ p ∈ namePairs, (p.1.again p.2 = true → gdTakes p = true ∧ (overrides p = true ∨ inner p = true)) ∧ (inner p = true → p.1.again p.2 = true) ∧ (gdTakes p = true → overrides p = true → p.1.again p.2 = true) := by
  decide +kernel

def engineNames {gives} (script : Godot.DeclaredAgain gives) (engine : Godot.OverEngine gives) : Choice NamePair Bool (NameBase gives) where
  what := "A name that a class of the engine has is no name for another kind of member, also not for an inner class. The owner's choice. GDScript takes `var _ready = func(): ...`, which never runs and says nothing, and `class get_name:`, behind which `node.get_name()` is an error."
  reopen := "real code has a member of another kind by such a name and cannot well do without it"
  taken := nameRule
  other p := gdTakes p.1
  taken_meets p := ⟨fun h => (gd_takes script engine p).mpr ((names_checked _ p.2).1 h).1, fun h => (names_checked _ p.2).2.2 ((gd_takes script engine p).mp h)⟩
  other_meets p := ⟨(gd_takes script engine p).mpr, fun h _ => (gd_takes script engine p).mp h⟩
  source p := match overEngine.find? (·.1.1 = p.1) with
    | some x => "class C extends Node:\n\t" ++ x.1.2 ++ "\n"
    | none => ""
  example_ := ⟨(.native, .class_), by decide +kernel⟩
  apart := by decide
  bears := [`Basis.nameRule]

/-- §2.2.2a3: in the code of the class the name means its own inner class, and in that of the base what the base has. So the meaning is one, and
nothing speaks for a refusal (A2.3). -/
def innerNames {gives} (script : Godot.DeclaredAgain gives) (engine : Godot.OverEngine gives) : Choice NamePair Bool (NameBase gives) where
  what := "An inner class can have a name that a script above declares. The owner's choice, by A2.3: the name means one thing in each of the two classes. Godot 4.8 takes it, but its source has a check for it that is never reached. If it comes to refuse this, the language takes more than GDScript, and no program changes its meaning."
  reopen := "GDScript gives this another meaning than the language does, or somebody takes the one class for the other in real code"
  taken := nameRule
  other p := nameRule p && !inner p.1
  taken_meets := (engineNames script engine).taken_meets
  other_meets p := by
    have m := (engineNames script engine).taken_meets p
    refine ⟨fun h => m.1 (by simp only [Bool.and_eq_true] at h; exact h.1), fun g o => ?_⟩
    have : inner p.1 = false := by obtain ⟨⟨a, b⟩, _⟩ := p; cases a <;> cases b <;> first | rfl | cases o
    simp only [this, Bool.not_false, Bool.and_true]; exact m.2 g o
  source p := match twoWritten.find? fun x => (.script x.1.1.1, x.1.2.1) = p.1 with
    | some x => "class C:\n\t" ++ x.1.1.2 ++ "\nclass D extends C:\n\t" ++ x.1.2.2 ++ "\n"
    | none => ""
  example_ := ⟨(.script .field, .class_), by decide +kernel⟩
  apart := by decide
  bears := [`Basis.nameRule]

/-- The base is `NameBase` (two sentences, over the answers of Godot) and the two choices. What the type leaves out: which name of a class of the engine is of
which kind. Of each kind one name of `Node` was asked for. -/
theorem names_determined {gives} (script : Godot.DeclaredAgain gives) (engine : Godot.OverEngine gives) :
    Determined (NameBase gives) [⟨engineNames script engine, id⟩, ⟨innerNames script engine, id⟩] nameRule where
  holds := ⟨(engineNames script engine).taken_meets, by simp [Entry.Says, engineNames, innerNames]⟩
  only r b c := by
    funext p
    by_cases same : nameRule p = gdTakes p.1
    · cases h : nameRule p with
      | true =>
        rcases ((names_checked _ p.2).1 h).2 with o | o
        · exact (b p).2 ((gd_takes script engine p).mpr (same ▸ h)) o
        · exact (c _ (.tail _ (.head _)) p (by simp [innerNames, h, o])).trans h
      | false =>
        by_cases t : r p = true
        · have := (gd_takes script engine p).mp ((b p).1 t)
          rw [← same, h] at this; cases this
        · simpa using t
    · exact c _ (.head _) p same
  needed i l := by
    have both : i = 0 ∨ i = 1 := by simp at l; omega
    rcases both with rfl | rfl
    · refine ⟨fun p => gdTakes p.1, (engineNames script engine).other_meets, fun j e h n => ?_,
        fun e => (engineNames script engine).apart (congrFun e (engineNames script engine).example_).symm⟩
      match j with
      | 0 => exact (n rfl).elim
      | 1 =>
        obtain rfl : _ = e := by simpa using h
        intro p d
        have o : inner p.1 = true := by
          by_cases o : inner p.1 = true
          · exact o
          · simp [innerNames, o] at d
        have t := (names_checked _ p.2).2.1 o
        exact ((names_checked _ p.2).1 t).1.trans t.symm
      | _ + 2 => simp at h
    · refine ⟨fun p => nameRule p && !inner p.1, (innerNames script engine).other_meets, fun j e h n => ?_,
        fun e => (innerNames script engine).apart (congrFun e (innerNames script engine).example_).symm⟩
      match j with
      | 0 =>
        obtain rfl : _ = e := by simpa using h
        intro p d
        by_cases o : inner p.1 = true
        · have t := (names_checked _ p.2).2.1 o
          exact absurd (t.trans ((names_checked _ p.2).1 t).1.symm) d
        · simp [engineNames, o]
      | 1 => exact (n rfl).elim
      | _ + 2 => simp at h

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
  (setter_iff SpecAudit.shaped fun _ => .builtin _).mpr ⟨rfl, rfl, rfl, _, _, rfl, .widen rfl .int⟩
met setter_iff by setter_met
theorem getter_met : getterFits SpecAudit.H [] (.builtin .float) ⟨false, [], [], none, SpecAudit.int⟩ = true :=
  (getter_iff SpecAudit.shaped fun _ => .builtin _).mpr ⟨rfl, rfl, rfl, rfl, _, .widen rfl .int⟩
met getter_iff by getter_met

/-- A property may be written with whatever its own type takes, and the setter with whatever the property holds: so a setter for a class above fits,
and one for a class below does not. -/
theorem setter_above {s t : Ty} (k : Keeps H Δ s t) (v : s ≠ .void) (ne : s ≠ t) : SetterFits H Δ s ⟨false, [t], [], none, .void⟩ :=
  ⟨rfl, rfl, rfl, t, _, rfl, .upcast v ne k⟩

theorem setter_above_met : SetterFits SpecAudit.H [] SpecAudit.A ⟨false, [SpecAudit.I], [], none, .void⟩ :=
  setter_above (.sub once_met) (by simp [SpecAudit.A, SpecAudit.scr]) (by simp [SpecAudit.A, SpecAudit.scr, SpecAudit.I])
met setter_above by setter_above_met

end Basis
