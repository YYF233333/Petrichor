import Basis.Determined
import Basis.EngineInfer
import Basis.Construct
import Types.Proof.Dec.Common

/- What types follow from the place or from the parts (03 §3.2). -/

namespace Basis
open Types

/-- A key is a name before `=`, or a text before `:`. -/
inductive KeyForm where
  | name | text
  deriving DecidableEq

/-- What the literal itself allows: the key is a text of either kind, and one in quotes before `:` has the type that it has everywhere. -/
def KeyBase (r : KeyForm → Builtin) : Prop := (∀ k, r k = .string ∨ r k = .stringName) ∧ r .text = .string

/-- The type of a key that no target says (03 §3.2.1). -/
def keyRule : KeyForm → Builtin := fun _ => .string

def textKeys : Choice KeyForm Builtin KeyBase where
  what := "Without a target the key of {a = 1} is a String, so that {a = 1} and {\"a\": 1} have one type. GDScript infers a bare Dictionary, so there is nothing to follow."
  reopen := "Godot infers a typed dictionary from a literal"
  taken := keyRule
  other | .name => .stringName | .text => .string
  taken_meets := ⟨fun _ => .inl rfl, rfl⟩
  other_meets := ⟨fun | .name => .inr rfl | .text => .inl rfl, rfl⟩
  source
    | .name => "func f() -> int:\n\tvar d := {a = 1}\n\tvar e: Dictionary[String, int] = d\n\treturn e.size()\n"
    | .text => "func f() -> int:\n\tvar d := {\"a\": 1}\n\tvar e: Dictionary[String, int] = d\n\treturn e.size()\n"
  example_ := .name
  apart := by decide
  bears := [`Basis.keyRule]

/-- The base is `KeyBase` (one line) and the choice. -/
theorem key_determined : Determined KeyBase [⟨textKeys, id⟩] keyRule where
  holds := ⟨textKeys.taken_meets, by simp [Entry.Says, textKeys]⟩
  only r p c := by
    have n : r .name = .string := c _ (.head _) .name (by decide)
    funext k
    cases k with
    | name => exact n
    | text => exact p.2
  needed i l := by
    obtain rfl : i = 0 := by simpa using l
    refine ⟨textKeys.other, textKeys.other_meets, fun j e h n => ?_, fun e => textKeys.apart (congrFun e _).symm⟩
    cases j with
    | zero => exact (n rfl).elim
    | succ => simp at h

/-! ## The common type

Step 3 of 03 §3.2.3 has a list of its own, which does not follow the table of assignments (A3.4). It is not made up either: whatever stands in
it is the least type that both go to, one that goes itself to every other such type. Among texts, which go to each other, one had to be chosen.
The pairs in `unlisted` have a least type too, and wait for real code. -/

/-- The common type of two different types of the engine, as step 3 lists it. -/
def commonOf (s t : Builtin) : Option Builtin :=
  let text (b : Builtin) := b == .string || b == .stringName || b == .nodePath
  if text s && text t then some .string
  else if (s == .int && t == .float) || (s == .float && t == .int) then some .float
  else (vectorPairs.find? fun p => (s, t) == p || (t, s) == p).map (·.2)

/-- What a type goes to, itself first. -/
def targets : Builtin → List Builtin
  | .int => [.int, .float]
  | .vector2i => [.vector2i, .vector2]
  | .vector3i => [.vector3i, .vector3]
  | .vector4i => [.vector4i, .vector4]
  | .rect2i => [.rect2i, .rect2]
  | .string => [.string, .stringName, .nodePath]
  | .stringName => [.stringName, .string]
  | .nodePath => [.nodePath, .string]
  | .basis => [.basis, .transform3D]
  | .transform2D => [.transform2D, .transform3D]
  | .transform3D => [.transform3D, .projection]
  | b => [b]

theorem targets_are (s : Builtin) (m : s ∈ builtins) : ∀ t ∈ builtins, (t ∈ targets s ↔ goes s t = true) := by
  revert s; decide +kernel

/-- What both go to. -/
def bothGo (s t : Builtin) : List Builtin := (targets s).filter ((targets t).contains ·)

/-- Of these the least ones: more than one only where they go to each other. -/
def leastOf (s t : Builtin) : List Builtin := (bothGo s t).filter fun u => (bothGo s t).all ((targets u).contains ·)

/-- A transform goes to a wider one, and yet the list has no common type for them. -/
def unlisted (s t : Builtin) : Bool :=
  let pairs := [(Builtin.transform2D, Builtin.transform3D), (.transform2D, .basis), (.basis, .transform3D), (.transform3D, .projection)]
  pairs.contains (s, t) || pairs.contains (t, s)

/-- The list of step 3 is what follows from the assignments: tried for each two of the 37 types. -/
theorem common_is_least : ∀ s ∈ builtins, ∀ t ∈ builtins, s ≠ t → unlisted s t = false →
    (commonOf s t).all ((leastOf s t).contains ·) = true ∧ ((commonOf s t).isNone → leastOf s t = []) := by
  intro s m; clear m; cases s <;> decide +kernel

theorem least_met : (commonOf .int .float).all ((leastOf .int .float).contains ·) = true ∧ ((commonOf .int .float).isNone → leastOf .int .float = []) :=
  common_is_least .int (by decide) .float (by decide) (by decide) (by decide)
met common_is_least by least_met

/-- For these the least type is one, and the text refuses them. -/
theorem unlisted_least : ∀ s ∈ builtins, ∀ t ∈ builtins, unlisted s t = true → commonOf s t = none ∧ (leastOf s t).length = 1 := by
  intro s m; clear m; cases s <;> decide +kernel

/-- Only of texts there are two that go to each other. -/
theorem two_least : ∀ s ∈ builtins, ∀ t ∈ builtins, s ≠ t → (leastOf s t).length > 1 → commonOf s t = some .string := by
  intro s m; clear m; cases s <;> decide +kernel

/-- Two different types of the engine, but for the pairs in `unlisted`. -/
abbrev Two := { p : Builtin × Builtin // p.1 ≠ p.2 ∧ unlisted p.1 p.2 = false }

/-- The common type is a least one of those that both go to, and but for the pairs that wait there is one wherever there is such a type. -/
def LeastBase (r : Two → Option Builtin) : Prop :=
  ∀ p : Two, (∀ u, r p = some u → u ∈ leastOf p.1.1 p.1.2) ∧ (leastOf p.1.1 p.1.2 ≠ [] → r p ≠ none)

def commonRule (p : Two) : Option Builtin := commonOf p.1.1 p.1.2

theorem common_meets : LeastBase commonRule := fun p => by
  have h := common_is_least p.1.1 (mem_builtins _) p.1.2 (mem_builtins _) p.2.1 p.2.2
  refine ⟨fun u e => ?_, fun ne n => ne (h.2 (by simpa [commonRule] using n))⟩
  have a := h.1
  rw [show commonOf p.1.1 p.1.2 = some u from e] at a
  simpa using a

/-- A String beside a name or a path, and the kind of the other. -/
def beside : List ((Builtin × Builtin) × Builtin) :=
  [((.string, .stringName), .stringName), ((.stringName, .string), .stringName), ((.string, .nodePath), .nodePath), ((.nodePath, .string), .nodePath)]

/-- The other candidate: what stands beside a String keeps its kind. -/
def kindKept (p : Two) : Option Builtin := (beside.lookup p.1).or (commonRule p)

theorem beside_least : ∀ e ∈ beside, e.2 ∈ leastOf e.1.1 e.1.2 := by decide
theorem beside_differs : ∀ e ∈ beside, commonOf e.1.1 e.1.2 ≠ some e.2 := by decide

theorem lookup_in {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [show a = x.1 by simpa using e]; exact .head _
    · exact .tail _ (ih h)

def textOfTexts : Choice Two (Option Builtin) LeastBase where
  what := "A String beside a StringName or a NodePath makes both a String. Each of the two kinds goes to the other."
  reopen := "real code keeps names or paths in a group with a text and needs them back as such"
  taken := commonRule
  other := kindKept
  taken_meets := common_meets
  other_meets p := by
    unfold kindKept
    cases l : beside.lookup p.1 with
    | none => exact common_meets p
    | some u =>
      refine ⟨fun v e' => ?_, fun _ => by simp⟩
      cases e'
      exact beside_least _ (lookup_in l)
  source p := "func f(a: " ++ gd p.1.1 ++ ", b: " ++ gd p.1.2 ++ ") -> void:\n\tvar xs := [a, b]\n"
  example_ := ⟨(.string, .stringName), by decide⟩
  apart := by decide
  bears := [`Basis.commonRule]

/-- Where nothing of this stands together, only one type is the least. -/
theorem one_least : ∀ s ∈ builtins, ∀ t ∈ builtins, s ≠ t → unlisted s t = false → beside.lookup (s, t) = none → (leastOf s t).length ≤ 1 := by
  intro s m; clear m; cases s <;> decide +kernel

/-- The base is `LeastBase` (two sentences, over the table of assignments) and the choice of String. -/
theorem common_determined : Determined LeastBase [⟨textOfTexts, id⟩] commonRule where
  holds := ⟨common_meets, by simp [Entry.Says, textOfTexts]⟩
  only r base says := by
    funext p
    cases l : beside.lookup p.1 with
    | some u =>
      refine says _ (.head _) p fun e => beside_differs _ (lookup_in l) ?_
      rw [show textOfTexts.other p = some u by simp [textOfTexts, kindKept, l]] at e
      exact e
    | none =>
      have one := one_least p.1.1 (mem_builtins _) p.1.2 (mem_builtins _) p.2.1 p.2.2 l
      cases x : r p with
      | none =>
        cases y : commonRule p with
        | none => rfl
        | some u => exact absurd x ((base p).2 (List.ne_nil_of_mem ((common_meets p).1 u y)))
      | some v =>
        have mv := (base p).1 v x
        cases y : commonRule p with
        | none => exact absurd y ((common_meets p).2 (List.ne_nil_of_mem mv))
        | some u =>
          have mu := (common_meets p).1 u y
          match leastOf p.1.1 p.1.2, one, mv, mu with
          | [w], _, mv, mu => rw [List.mem_singleton.mp mv, List.mem_singleton.mp mu]
          | _ :: _ :: _, o, _, _ => simp at o
  needed i l := by
    obtain rfl : i = 0 := by simpa using l
    refine ⟨kindKept, textOfTexts.other_meets, fun j e h n => ?_, fun e => textOfTexts.apart (congrFun e textOfTexts.example_).symm⟩
    cases j with
    | zero => exact (n rfl).elim
    | succ => simp at h

variable {H : Hier} {Δ : Env}

theorem types_two {a b : Ty} {ts : List Ty} (h : Src.types [.val {} a, .val {} b] ts) : ts = [a, b] := by
  match ts, h with
  | [x, y], h => simp [Src.types, Src.ty?] at h; rw [h.1, h.2]
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Src.types, Src.ty?] at h

/-- `Common` gives two different types of the engine what the list says. -/
theorem common_pair {s t : Builtin} (ne : s ≠ t) {u : Ty} (h : Common H Δ [.val {} (.builtin s), .val {} (.builtin t)] u) :
    ∃ b, u = .builtin b ∧ commonOf s t = some b := by
  cases h with
  | @mk _ u n most some_ i _ =>
    obtain rfl : n = 0 := by obtain ⟨g, m, e⟩ := some_; simp at m; rcases m with rfl | rfl <;> simpa [Src.peel, TyN.layerCount, TyN.ownLayer, TyN.peel] using e.symm
    have e : [Src.val {} (.builtin s), .val {} (.builtin t)].filterMap (·.peel.2) = [.val {} (.builtin s), .val {} (.builtin t)] := by simp [Src.peel, TyN.peel]
    rw [e] at i
    simp only [Ty.atDepth, Nat.zero_sub, Ty.options]
    clear e most some_
    generalize g : [Src.val {} (TyN.builtin s), .val {} (.builtin t)] = gs at i
    cases i with
    | same _ all =>
      subst g
      have a := all _ (.head _); have b := all _ (.tail _ (.head _))
      simp [Src.ty?] at a b
      rw [← a] at b; exact absurd (by simpa using b.symm) ne
    | @arrays ess => cases ess <;> simp at g
    | arrayLike _ _ a | dictLike _ _ a => subst g; first | (obtain ⟨_, a⟩ := a; simp at a) | (obtain ⟨_, _, a⟩ := a; simp at a)
    | @dicts es => cases es <;> simp at g
    | results _ all => subst g; have := all _ (.head _); simp at this
    | numbers ty _ all =>
      subst g; obtain rfl := types_two ty
      have a := all _ (.head _); have b := all _ (.tail _ (.head _))
      cases s <;> simp [Hier.isNumeric, Ty.isNumber] at a <;> cases t <;> simp [Hier.isNumeric, Ty.isNumber] at b <;>
        first | exact absurd rfl ne | exact ⟨_, rfl, rfl⟩
    | @vectors _ _ i f ty _ m all =>
      subst g; obtain rfl := types_two ty
      have a := all _ (.head _); have b := all _ (.tail _ (.head _))
      simp at a b
      simp only [vectorPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
        first | exact absurd rfl ne | exact ⟨_, rfl, by decide⟩
    | texts ty _ all =>
      subst g; obtain rfl := types_two ty
      have a := all _ (.head _); have b := all _ (.tail _ (.head _))
      cases s <;> simp [Ty.isTextOrPath] at a <;> cases t <;> simp [Ty.isTextOrPath] at b <;> exact ⟨_, rfl, rfl⟩
    | classes ty _ all => subst g; obtain rfl := types_two ty; have a := all _ (.head _); simp [Ty.classLike] at a
    | nominal ty _ all => subst g; obtain rfl := types_two ty; have a := all _ (.head _); simp [IsObject] at a
    | @tasks _ rs _ ty => subst g; have e := types_two ty; cases rs <;> simp at e
    | @settled _ rs _ ty => subst g; have e := types_two ty; cases rs <;> simp at e
    | funcs ty _ all => subst g; obtain rfl := types_two ty; have a := all _ (.head _); simp [Ty.isFunc] at a
    | variant a => subst g; obtain ⟨_, a⟩ := a; simp at a

/-- A group has one common type or none, whatever way it is found (03 §3.2.3). -/
theorem common_one (wf : Shaped H) {gs : List Src} (w : ∀ g ∈ gs, ShapedSrc H Δ g) {s t : Ty} (h : Common H Δ gs s) (h' : Common H Δ gs t) : s = t := h.unique wf w _ h'

theorem common_one_met : (.array SpecAudit.int : Ty) = .array SpecAudit.int := common_one SpecAudit.shaped (by simpa using ⟨.array (by simp), .array (by simpa using .val fun _ => .builtin _)⟩) SpecAudit.empty_and_one SpecAudit.empty_and_one
met common_one by common_one_met

/-- Each source can be built for it or converted to it. -/
theorem common_fits {gs : List Src} {t : Ty} (h : Common H Δ gs t) {g : Src} (m : g ∈ gs) : Fits H Δ g t := by
  cases h with
  | mk _ _ _ fits => exact fits g m

theorem common_fits_met : Fits SpecAudit.H [] (.array []) (.array SpecAudit.int) := common_fits SpecAudit.empty_and_one (.head _)
met common_fits by common_fits_met

theorem int_and_float : Common SpecAudit.H [] [.val {} (.builtin .int), .val {} (.builtin .float)] (.builtin .float) := by
  refine .mk (n := 0) (u := .builtin .float) (by simp [Src.peel, TyN.layerCount, TyN.ownLayer, TyN.peel]) (by simp [Src.peel, TyN.layerCount, TyN.ownLayer, TyN.peel]) ?_ ?_
  · have := Inside.numbers (H := SpecAudit.H) (Δ := []) (gs := [.val {} (.builtin .int), .val {} (.builtin .float)]) (ts := [.builtin .int, .builtin .float])
      (by simp [Src.types, Src.ty?]) (by simp [SameType]) (by simp [Hier.isNumeric, Ty.isNumber])
    simpa [Src.peel, TyN.peel] using this
  · simp only [Ty.atDepth, TyN.ownLayer, Nat.sub_zero, Ty.options, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact .val (.widen rfl .int)
    · exact .val (.same (by simp))

theorem pair_met : ∃ b, (.builtin .float : Ty) = .builtin b ∧ commonOf .int .float = some b := common_pair (by decide) int_and_float
met common_pair by pair_met

-- And the other way round: what step 3 lists is the common type. `common` decides `Common`, and is run on every pair of types of the engine.
#guard builtins.all fun s => builtins.all fun t => s == t || common SpecAudit.H [] [.val {} (.builtin s), .val {} (.builtin t)] == (commonOf s t).map .builtin

end Basis
