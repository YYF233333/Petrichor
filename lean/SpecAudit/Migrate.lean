import Migrate
import SpecAudit.Shape
import SpecAudit.Types

/-
Cases of migration that the reviews of f66c613d used, each on one variable
that starts as an array literal.
-/

namespace SpecAudit
open Types _root_.Migrate

abbrev arr (t : Ty) : Ty := .array t

/-- The facts of one array variable. -/
def oneSlot (fs : List Fact) : Facts := ⟨#[.array], (fs.map fun f => ⟨0, f⟩).toArray⟩

/-- The choices of one variable. -/
def only (c : Choice) : Choices := fun s => if s = 0 then c else .undecided

theorem only_undecided : only .undecided = start := by funext s; simp [only, start]

theorem mem_oneSlot {fs : List Fact} {u : Use} : u ∈ (oneSlot fs).uses ↔ u.slot = 0 ∧ u.fact ∈ fs := by
  simp only [oneSlot, List.mem_toArray, List.mem_map]
  constructor
  · rintro ⟨f, m, rfl⟩; exact ⟨rfl, m⟩
  · rintro ⟨e, m⟩; exact ⟨u.fact, m, by cases u; cases e; rfl⟩

/-! ## The premise on facts -/

/-- An enum that the engine does not have cannot come in as a value's type.
The rule used to give its array a type (Codex GhostEnum). -/
theorem ghost_fact : ¬ WfFacts H (oneSlot [.put .elem Ghost]) := by
  intro w
  obtain ⟨k, _, _, p⟩ := w ⟨0, .put .elem Ghost⟩ (mem_oneSlot.mpr ⟨rfl, .head _⟩)
  exact ghost.1 p.shaped

/-- Nor can an interface, or a type parameter: they are refused when the facts
are read, and no longer make the variable bare (Opus m10). -/
theorem iface_fact : ¬ WfFacts H (oneSlot [.put .elem (.option I)]) := by
  intro w
  obtain ⟨k, _, _, p⟩ := w ⟨0, .put .elem (.option I)⟩ (mem_oneSlot.mpr ⟨rfl, .head _⟩)
  exact p.noIface _ _ (.child (.head _) .self)

/-! ## One variable -/

section
variable {fs : List Fact} (ns : ∀ s, Fact.same s ∉ fs)
include ns

theorem alone {s t : Slot} (h : Linked (oneSlot fs) s t) : s = t := by
  induction h with
  | refl => rfl
  | same m e => exact absurd (e ▸ (mem_oneSlot.mp m).2) (ns _)
  | symm _ ih => exact ih.symm
  | trans _ _ h h' => exact h.trans h'

omit ns in
theorem about {f : Fact} : About (oneSlot fs) 0 f ↔ f ∈ fs := by
  constructor
  · rintro ⟨u, m, rfl, _⟩; exact (mem_oneSlot.mp m).2
  · intro m; exact ⟨⟨0, f⟩, mem_oneSlot.mpr ⟨rfl, m⟩, rfl, .refl _⟩

theorem evidence {c : Choice} {t : Ty} : Evidence (oneSlot fs) (only c) 0 .elem t ↔
    .put .elem t ∈ fs ∨ .held (arr t) ∈ fs ∨ c = .typed (arr t) := by
  have part {u : Ty} (h : partOf u .elem = some t) : u = arr t := by
    cases u <;> simp [partOf] at h; rw [h]
  constructor
  · rintro (h | ⟨h, p⟩ | ⟨l, h, p⟩)
    · exact .inl (about.mp h)
    · exact .inr (.inl (part p ▸ about.mp h))
    · cases alone ns l
      exact .inr (.inr (part p ▸ h))
  · rintro (h | h | h)
    · exact .put (about.mpr h)
    · exact .held (about.mpr h) rfl
    · exact .chosen (.refl _) h rfl

omit ns in
/-- A round that raises, from what it says of the one slot. -/
theorem raise_one {c d : Choice} (h : Raised H (oneSlot fs) (only c) 0 .array d) :
    Raise H (oneSlot fs) (only c) (only d) := by
  intro s
  cases s with
  | zero => exact h
  | succ s => rfl

end

theorem only_ne {c d : Choice} (h : c ≠ d) : only c ≠ only d := fun e => h (congrFun e 0)

/-- `int` is the one type an array of `int`s can have. -/
theorem int_joins {S : Ty → Prop} (h : ∀ t, S t ↔ t = int) : Joins H S int := by
  refine ⟨⟨_, (h _).mpr rfl⟩, ⟨.builtin _, fun i as o => ?_⟩, fun s m => ?_, fun u _ a => a _ ((h _).mpr rfl)⟩
  · cases o with | child m _ => simp [TyN.children] at m
  · cases (h s).mp m; exact ⟨.refl _, fun _ => rfl⟩

theorem int_writable : Writable H .elem int :=
  ⟨has_yes (by simp) rfl, by simp, by simp⟩

/-- `var a = [1]` gets a type in the first round, and in no other way: a
solver that always falls back to a bare array does not compute the round. -/
theorem typed_at_once {τ : Choices} :
    Round H (oneSlot [.put .elem int]) start τ ↔ τ = only (.typed (arr int)) := by
  have ns : ∀ s, Fact.same s ∉ [Fact.put .elem int] := by simp
  have ev {c t} : Evidence (oneSlot [.put .elem int]) (only c) 0 .elem t ↔ t = int ∨ c = .typed (arr t) := by
    rw [evidence ns]; simp
  have r : Round H (oneSlot [.put .elem int]) start (only (.typed (arr int))) := by
    rw [← only_undecided]
    refine .raise (raise_one (.typed ?_ rfl fun p m => ?_)) (only_ne (by simp))
    · rintro (h | ⟨h, _⟩ | ⟨h, n⟩ | ⟨h, e⟩)
      · simpa using about.mp h
      · simpa using about.mp h
      · rename_i p t
        have : p = .elem ∧ t = int := by
          rcases h with h | ⟨h, _⟩ | ⟨_, h, _⟩
          · simpa using about.mp h
          · simpa using about.mp h
          · simp only [only] at h; split at h <;> cases h
        obtain ⟨rfl, rfl⟩ := this
        exact n int_writable
      · simp only [only] at e; split at e <;> cases e
    · simp only [Kind.parts, List.mem_singleton] at m
      subst m
      exact ⟨int, rfl, int_joins fun t => by rw [ev]; simp⟩
  constructor
  · intro h; exact h.unique shaped r
  · rintro rfl; exact r

/-- The container also goes to a `Variant`: it stays bare. -/
theorem escapes : Round H (oneSlot [.put .elem int, .escapes]) start (only .bare) := by
  have ns : ∀ s, Fact.same s ∉ [Fact.put .elem int, .escapes] := by simp
  rw [← only_undecided]
  exact .raise (raise_one (.blocked (.escapes (about.mpr (by simp))))) (only_ne (by simp))

/-- `var a = []; a = a.slice(1)`: the only value depends on the variable
itself, and nothing else gives it a type. -/
theorem only_itself : Round H (oneSlot [.open_]) start (only .bare) := by
  have ns : ∀ s, Fact.same s ∉ [Fact.open_] := by simp
  rw [← only_undecided]
  have r : Raise H (oneSlot [.open_]) (only .undecided) (only .undecided) := by
    have ne {t} : ¬ Evidence (oneSlot [.open_]) (only .undecided) 0 .elem t := by rw [evidence ns]; simp
    refine raise_one (.undecided (p := .elem) ?_ (.head _) (fun ⟨_, e⟩ => ne e) fun p m e => ?_)
    · rintro (h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, e⟩)
      · simpa using about.mp h
      · exact h 0 (Nat.lt_succ_self 0) rfl
      · rename_i p t
        rcases h with h | ⟨h, _⟩ | ⟨_, h, _⟩
        · simpa using about.mp h
        · simpa using about.mp h
        · simp only [only] at h; split at h <;> cases h
      · simp only [only] at e; split at e <;> cases e
    · simp only [Kind.parts, List.mem_singleton] at m
      subst m
      exact absurd e.choose_spec ne
  refine .settle r ?_ ⟨0, Nat.lt_succ_self 0, rfl⟩ fun s => ?_
  · rintro ⟨s, _, t, u, e, _⟩
    simp only [only] at e; split at e <;> cases e
  · cases s with
    | zero => exact ⟨fun _ => rfl, fun h => absurd ⟨Nat.lt_succ_self 0, rfl⟩ h⟩
    | succ s => exact ⟨fun h => absurd h.1 (by simp [oneSlot]), fun _ => rfl⟩

theorem node_writable {c : ClassRef} : Writable H .elem (.cls c []) :=
  ⟨has_yes (by simp) rfl, by simp, by simp⟩

/-- `a` holds nodes and goes to `func f(x: Array[Button])`. Once the choice
has gone up to `Array[Node]`, the parameter's type cannot follow, so `a` is
bare: the fixed type is neither widened nor given to `a`. -/
theorem fixed_elsewhere {τ : Choices} :
    Round H (oneSlot [.put .elem Node, .held (arr Button)]) (only (.typed (arr Node))) τ ↔
      τ = only .bare := by
  have ns : ∀ s, Fact.same s ∉ [Fact.put .elem Node, .held (arr Button)] := by simp
  have ev {t} : Evidence (oneSlot [.put .elem Node, .held (arr Button)]) (only (.typed (arr Node)))
      0 .elem t ↔ t = Node ∨ t = Button := by
    rw [evidence ns]
    simp only [List.mem_cons, Fact.put.injEq, true_and, reduceCtorEq, List.not_mem_nil, or_false,
      Fact.held.injEq, TyN.array.injEq, false_or, Choice.typed.injEq]
    constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro (h | h) <;> simp [h]
  have join : Joins H (Evidence (oneSlot [.put .elem Node, .held (arr Button)])
      (only (.typed (arr Node))) 0 .elem) Node := by
    refine ⟨⟨Node, ev.mpr (.inl rfl)⟩, ⟨shaped_cls rfl rfl, fun i as o => ?_⟩, fun s m => ?_,
      fun u _ a => a _ (ev.mpr (.inl rfl))⟩
    · cases o with | child m _ => simp [TyN.children, eng] at m
    · rcases ev.mp m with rfl | rfl
      · exact ⟨.refl _, fun _ => rfl⟩
      · refine ⟨.sub ?_, fun h => by simp [Ty.isFunc, eng] at h⟩
        have b : Sub H [] Button Control := up rfl rfl rfl
        exact b.trans (up rfl rfl rfl)
  have steady : Raise H (oneSlot [.put .elem Node, .held (arr Button)])
      (only (.typed (arr Node))) (only (.typed (arr Node))) := by
    refine raise_one (.typed ?_ rfl fun p m => ?_)
    · rintro (h | ⟨h, _⟩ | ⟨h, n⟩ | ⟨h, e⟩)
      · simpa using about.mp h
      · simpa using about.mp h
      · rename_i p t
        have : p = .elem := by
          rcases h with h | ⟨h, k⟩ | ⟨_, h, k⟩
          · have := about.mp h; simp at this; exact this.1
          · have := about.mp h
            simp only [List.mem_cons, reduceCtorEq, Fact.held.injEq, List.not_mem_nil, or_false,
              false_or] at this
            subst this; cases p <;> simp [partOf] at k ⊢
          · simp only [only] at h
            split at h <;> cases h
            cases p <;> simp [partOf] at k ⊢
        subst this
        rcases ev.mp h with rfl | rfl <;> exact n node_writable
      · simp only [only] at e; split at e <;> cases e
    · simp only [Kind.parts, List.mem_singleton] at m
      subst m
      exact ⟨Node, rfl, join⟩
  have clash : Clash (oneSlot [.put .elem Node, .held (arr Button)]) (only (.typed (arr Node))) 0 :=
    ⟨arr Node, arr Button, rfl, about.mpr (by simp), by simp [eng]⟩
  have r : Round H (oneSlot [.put .elem Node, .held (arr Button)]) (only (.typed (arr Node)))
      (only .bare) := by
    refine .clash steady ⟨0, Nat.lt_succ_self 0, clash⟩ fun s => ?_
    cases s with
    | zero => exact ⟨fun _ => rfl, fun h => absurd ⟨Nat.lt_succ_self 0, clash⟩ h⟩
    | succ s => exact ⟨fun h => absurd h.1 (by simp [oneSlot]), fun _ => rfl⟩
  constructor
  · intro h; exact h.unique shaped r
  · rintro rfl; exact r

end SpecAudit
