import Basis.Determined
import Basis.Model

/- What the commands of `Basis.Form` have to refuse, and what they have to take, tried with every build. -/

namespace Basis.Refuses
open Lean Elab Command

/-- `#refused "text" in c`: the command `c` fails with an error that has this text in it. Nothing of `c` stays. -/
elab "#refused " text:str " in " c:command : command => do
  let before ← get
  modify ({ · with messages := {} })
  try elabCommand c catch e => logException e
  let errors := (← get).messages.toList.filter (·.severity matches .error)
  let said : List String ← errors.mapM fun m => m.data.toString
  set before
  unless said.any fun s => (s.splitOn text.getString).length > 1 do
    throwError "not refused with \"{text.getString}\", but: {said}"

/-! ## `met` -/

theorem needsBoth (n : Nat) (a : n = 0) (b : n = 1) : (0 : Nat) = 1 := a.symm.trans b
/-- Uses the theorem, and shows that its hypotheses cannot hold together. -/
theorem noWitness : ¬ ∃ n : Nat, n = 0 ∧ n = 1 := fun ⟨n, a, b⟩ => Nat.zero_ne_one (needsBoth n a b)
#refused "applies Basis.Refuses.needsBoth only to what it assumes itself" in
  met needsBoth by noWitness

theorem needsTwo (n : Nat) (h : n = 2) : n + 1 = 3 := by rw [h]
theorem valid : 2 + 1 = 3 := needsTwo 2 rfl
theorem unrelated : 2 + 1 = 3 := rfl
#refused "does not use" in
  met needsTwo by unrelated
met needsTwo by valid
/-- What `met` proved is the statement that was made from the theorem. -/
example : ∃ n : Nat, ∃ _ : n = 2, True := needsTwo.can_be_met

theorem needsThree (n : Nat) (_ : n = 3) : True := trivial
theorem three : ∃ n : Nat, ∃ _ : n = 3, True := ⟨3, rfl, trivial⟩
met needsThree by three

/-! ## What Godot prints -/

#refused "no `saying` expects it" in
  asked Silent : "static func g(a: void): pass\n" => "refused"
#refused "and not \"2: \"" in
  asked Elsewhere : "static func g(a: void): pass\n" => "refused" saying "2: "

/-! ## The engine -/

-- Every error that is printed has to be named, and in its place.
#refused "and not \"1: Parse Error: Cannot return a value of type\"" in
  asked OneOfTwo : "static func g() -> int: return null\n" => "refused" saying "1: Parse Error: Cannot return a value of type"
#refused "and not \"1: Parse Error: Cannot return value | 1: Parse Error: Cannot return a value\"" in
  asked TwoTurned : "static func g() -> int: return null\n" => "refused" saying "1: Parse Error: Cannot return value | 1: Parse Error: Cannot return a value"

/-- A premise about the engine that nobody asked: Godot answers "2". -/
def sum : Question := .script 1 "static func f(): return 1 + 1\n"
theorem byHand {gives : Question → String} (h : gives sum = "3") : gives sum ≠ "2" := by rw [h]; decide
#refused "assumes something of the engine that no `asked` or `suppose` gives" in
  clause "0.0.0" "-" | "one and one are three" : follows byHand

/-- The same in a definition. -/
def Hidden (gives : Question → String) : Prop := gives sum = "3"
theorem inDefinition {gives : Question → String} (h : Hidden gives) : gives sum ≠ "2" := byHand h
#refused "assumes something of the engine that no `asked` or `suppose` gives" in
  clause "0.0.0" "-" | "one and one are three" : follows inDefinition

/-- And in a field. -/
structure Held where
  engine : Question → String
  three : engine sum = "3"
theorem inField (w : Held) : w.engine sum ≠ "2" := byHand w.three
#refused "assumes something of the engine that no `asked` or `suppose` gives" in
  clause "0.0.0" "-" | "one and one are three" : follows inField

/-- Behind a definition, in a structure that has no engine in its own type. -/
def Engines : Type := Question → String
theorem inName (e : Engines) (h : e sum = "3") : e sum ≠ "2" := byHand (gives := e) h
#refused "assumes something of the engine that no `asked` or `suppose` gives" in
  clause "0.0.0" "-" | "one and one are three" : follows inName

/-- A premise that was asked, of an engine that is written down in the theorem. -/
theorem ofAnother (h : Godot.IntWraps fun _ => "3") : (1 : Nat) = 2 := absurd h.says (by decide)
#refused "assumes something of the engine that no `asked` or `suppose` gives" in
  clause "0.0.0" "-" | "one is two" : follows ofAnother

/-- An example for another engine than the shared one shows nothing. -/
theorem forAnother : (fun _ => "3" : Question → String) sum ≠ "2" := byHand (gives := fun _ => "3") rfl
#refused "is about another engine than the one of Basis/Model.lean" in
  met byHand by forAnother

/-- What a claim may name: a premise that was asked, and a hypothesis with its example in the shared engine. -/
theorem asksRight {gives : Question → String} (h : Godot.IntWraps gives) (n : Nat) (two : n = 2) :
    gives (.script (n - n) "") = gives (.script 0 "") ∧ Godot.IntWraps gives := by subst two; exact ⟨rfl, h⟩
theorem asksRight_met : answer (.script 0 "") = answer (.script 0 "") ∧ Godot.IntWraps answer := asksRight ⟨rfl⟩ 2 rfl
met asksRight by asksRight_met

/-! ## `Choice` -/

/-- With `true` the input, and with `false` zero. For the input 0 both give the same. -/
def policy (useInput : Bool) (input : Nat) : Nat := if useInput then input else 0

#refused "is false" in
  def told : Choice Nat Nat (fun _ => True) where
    what := "Return the literal or zero."
    reopen := "never"
    taken := policy true
    other := policy false
    taken_meets := trivial
    other_meets := trivial
    source n := "func f() -> int: return " ++ toString n
    example_ := 0
    apart := by decide

def toldApart : Choice Nat Nat (fun _ => True) where
  what := "Return the literal or zero."
  reopen := "never"
  taken := policy true
  other := policy false
  taken_meets := trivial
  other_meets := trivial
  source n := "func f() -> int: return " ++ toString n
  example_ := 1
  apart := by decide

/-- The same again in other words: the input is not left out. -/
def toldAgain : Choice Nat Nat (fun _ => True) where
  what := "Do not return zero."
  reopen := "never"
  taken n := if n = 0 then 0 else n
  other _ := 0
  taken_meets := trivial
  other_meets := trivial
  source n := "func f() -> int: return " ++ toString n
  example_ := 1
  apart := by decide

theorem said_twice (r : Nat → Nat) : (Entry.mk (α := Nat → Nat) toldApart fun r => r).Says r ↔ (Entry.mk (α := Nat → Nat) toldAgain fun r => r).Says r := by
  refine forall_congr' fun n => ?_
  by_cases z : n = 0 <;> simp [toldApart, toldAgain, policy, z]

/-- A choice that stands under two names is needed under neither. -/
theorem not_twice (P : (Nat → Nat) → Prop) (rule : Nat → Nat) :
    ¬ Determined P [⟨toldApart, fun r => r⟩, ⟨toldAgain, fun r => r⟩] rule := fun h =>
  h.none_follows (i := 1) rfl fun r _ rest => (said_twice r).mp (rest 0 _ rfl (by decide))

/-! ## Answers -/

#refused "Godot gives \"compiles\" and not \"refused\"" in
  asked Wrong : "static func g(a: bool):\n\tvar b: bool = a\n\treturn b\n" => "refused"
#refused "Godot has not been asked this" in
  asked Unasked : "static func f(): return \"nobody asks this\"\n" => "nobody asks this"

/-! ## Clauses -/

#refused "is no theorem" in
  clause "0.0.0" "-" | "a definition" : follows policy
#refused "has no 99.9" in
  clause "0.0.0" "-" | "a number" : principle "99.9" "there is none"
#refused "no reason for a rule of the language" in
  clause "0.0.0" "-" | "a principle of the second part" : principle "E3.3" "it says how the project is built"
#refused "no reason for a rule of the language" in
  clause "0.0.0" "-" | "and behind a theorem" : follows valid from "A6.1" "E2.1"
#refused "is no choice" in
  clause "0.0.0" "-" | "a rule" : choice policy

end Basis.Refuses
