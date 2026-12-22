import Migrate
import SpecAudit.Shape
import SpecAudit.Types

/-
Cases of migration that the reviews of f66c613d used, each on one variable
that starts as an array literal.
-/

namespace SpecAudit.Rounds
open Types _root_.Migrate

abbrev arr (t : Ty) : Ty := .array t

/-- The facts of one slot. -/
def oneSlot (fs : List (Fact Slot)) : Facts Unit := ⟨1, (fs.map fun f => ⟨0, f, ()⟩).toArray⟩

/-- The choices of one slot. -/
def only (c : Choice) : Choices := fun s => if s = 0 then c else .undecided

theorem only_undecided : only .undecided = start := by funext s; simp [only, start]

theorem mem_oneSlot {fs : List (Fact Slot)} {u : Use Slot Unit} :
    u ∈ (oneSlot fs).uses ↔ u.slot = 0 ∧ u.fact ∈ fs := by
  simp only [oneSlot, List.mem_toArray, List.mem_map]
  constructor
  · rintro ⟨f, m, rfl⟩; exact ⟨rfl, m⟩
  · rintro ⟨e, m⟩; exact ⟨u.fact, m, by cases u; cases e; rfl⟩

/-- An array literal goes in; an item of type `t` goes into it. -/
abbrev lit : Fact Slot := .fresh .array
abbrev el (t : Ty) : Fact Slot := .put .elem (.of t)
abbrev bareArr : Ty := .builtin .bareArray

/-! ## The premise on facts -/

/-- An enum that the engine does not have cannot come in as a value's type.
The rule used to give its array a type (Codex GhostEnum). -/
theorem ghost_fact : ¬ WfFacts H (oneSlot [el Ghost]) := by
  intro w
  exact ghost.1 (w ⟨0, el Ghost, ()⟩ (mem_oneSlot.mpr ⟨rfl, .head _⟩)).2.shaped

/-- Nor can an interface, or a type parameter: they are refused when the facts
are read, and no longer make the variable bare (Opus m10). -/
theorem iface_fact : ¬ WfFacts H (oneSlot [el (.option I)]) := by
  intro w
  have p : Plain H (.option I) := (w ⟨0, el (.option I), ()⟩ (mem_oneSlot.mpr ⟨rfl, .head _⟩)).2
  exact p.noIface _ _ (.child (.head _) .self)

/-! ## A script that meets the premise

```
extends Node2D
var target
var seen = []

func _ready():
    for b in [$Ok, $Menu]:
        aim(b)
    var old = aim($Gun)
    add_child(old)

func aim(who):
    var before = target
    target = who
    seen.append(who)
    return before
```

`$Ok` is a `Button`, `$Menu` a `Control` and `$Gun` a `Node2D`. -/

inductive Name where
  | target | seen | b | who | before | result | old
  deriving DecidableEq, Hashable

def names : Array Name := #[.target, .seen, .b, .who, .before, .result, .old]

/-- What the check of each piece tells while the type of `who` is `w`: the
members, `_ready` and `aim`. The place is the line. -/
def pieces (w : Value) : Array (Array (Use Name Nat)) := #[
  #[⟨.target, .put .whole .null, 2⟩, ⟨.seen, .fresh .array, 3⟩],
  #[⟨.b, .put .whole (.of Control), 6⟩, ⟨.who, .flow .b, 7⟩, ⟨.who, .put .whole (.of Node2D), 8⟩,
    ⟨.old, .flow .result, 8⟩, ⟨.old, .held Node, 9⟩],
  #[⟨.before, .flow .target, 12⟩, ⟨.target, .flow .who, 13⟩, ⟨.seen, .put .elem w, 14⟩,
    ⟨.result, .flow .before, 15⟩]]

theorem plain_class {c : ClassRef} {e : ClassEntry} (h : H.cls? c = some e) (p : e.typeParams = []) :
    Plain H (.cls c []) :=
  ⟨shaped_cls h p, fun i as o => by cases o with | child m _ => cases m⟩

/-- The facts of the first round, where nothing is known of `who`, and of the
last one meet the premise, and so do the choices that a run starts with. So
`RoundGoal` speaks of this script, and there is a first round. -/
theorem real_script {w : Value} (hw : w = .open_ ∨ w = .of Node) :
    ∃ F, gather names (pieces w) = .ok F ∧ F.size = 7 ∧ WfFacts H F ∧ Sane H start ∧
      ∃ τ, Round H F start τ := by
  obtain ⟨F, e⟩ := gathers (names := names) (found := pieces w) (by
    simp [pieces, names])
  have size : F.size = 7 := (gathered e).1
  refine ⟨F, e, size, gathered_wf e ?_, sane_start H, ?_⟩
  · have node : Plain H Node := plain_class rfl rfl
    have control : Plain H Control := plain_class rfl rfl
    have node2d : Plain H Node2D := plain_class rfl rfl
    rcases hw with rfl | rfl <;> simp [pieces, node, control, node2d]
  · exact (round_or_done H F start).resolve_right fun d =>
      d.decided 0 (by rw [size]; decide) rfl

/-! ## A container that the host cannot hold (03:23, 06:18) -/

/-- `names.map(func(n): return hp.get(n))` is an `Array[int?]`. A variable that
gets it beside an `Array[int]` is no `Array`: the relation at 81857755 took it
for one, and the text would not have passed the checker (Codex, P47). -/
theorem no_bare_for_nullable : ¬ Takes H bareArr (arr (.option int)) ∧ Takes H bareArr (arr int) ∧
    Takes H bareArr (arr (.option Node)) := by
  have o := option_int
  refine ⟨fun h => ?_, .bare (k := .array) rfl (has_one (by simp) rfl (has_yes (by simp) rfl)),
    .bare (k := .array) rfl o.2.2.2⟩
  generalize e : bareArr = t at h
  cases h with
  | keeps k => subst e; cases keeps_bare (k := .array) k
  | nullable => cases e
  | bare _ n => exact o.2.2.1 n

/-! ## One slot -/

section
variable {fs : List (Fact Slot)} {c : Choice}

theorem own {f : Fact Slot} : Own (oneSlot fs) 0 f ↔ f ∈ fs := by
  constructor
  · rintro ⟨u, m, rfl, _⟩; exact (mem_oneSlot.mp m).2
  · intro m; exact ⟨⟨0, f, ()⟩, mem_oneSlot.mpr ⟨rfl, m⟩, rfl, rfl⟩

theorem about {f : Fact Slot} : About (oneSlot fs) 0 f ↔ f ∈ fs :=
  ⟨fun ⟨_, m, e, _⟩ => e ▸ (mem_oneSlot.mp m).2, fun m => (own.mpr m).about⟩

variable (nf : ∀ s, Fact.flow s ∉ fs)
include nf

theorem alone {s t : Slot} (h : Linked (oneSlot fs) s t) : s = t := by
  induction h with
  | refl => rfl
  | flow m e _ => exact absurd (e ▸ (mem_oneSlot.mp m).2) (nf _)
  | symm _ ih => exact ih.symm
  | trans _ _ h h' => exact h.trans h'

theorem boxed {k : Kind} : Boxed (oneSlot fs) 0 k ↔ .fresh k ∈ fs := by
  constructor
  · intro h
    generalize 0 = s at h
    cases h with
    | fresh m e => exact e ▸ (mem_oneSlot.mp m).2
    | flow m e _ => exact absurd (e ▸ (mem_oneSlot.mp m).2) (nf _)
  · intro m
    obtain ⟨u, m, e, h⟩ := own.mpr m
    exact h ▸ .fresh m e

/-- A slot gets what is put into it, and its container. -/
theorem gets {B : Kind → Value → Prop} {v : Value} : Gets (oneSlot fs) (only c) B 0 v ↔
    .put .whole v ∈ fs ∨ ∃ k, .fresh k ∈ fs ∧ B k v := by
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, b⟩)
    · exact .inl (own.mp h)
    · exact absurd (own.mp h) (nf _)
    · exact .inr ⟨_, (boxed nf).mp h, b⟩
  · rintro (h | ⟨k, h, b⟩)
    · exact .put (own.mpr h)
    · exact .box ((boxed nf).mpr h) b

omit nf in
theorem raise_one {d : Choice} (h : Raised H (oneSlot fs) (only c) 0 d) :
    Raise H (oneSlot fs) (only c) (only d) := by
  intro s
  cases s with
  | zero => exact ⟨fun _ => h, fun l => absurd Nat.zero_lt_one l⟩
  | succ s => exact ⟨fun l => absurd l (by simp [oneSlot]), fun _ => rfl⟩

end

theorem only_ne {c d : Choice} (h : c ≠ d) : only c ≠ only d := fun e => h (congrFun e 0)

theorem last_only {fs : List (Fact Slot)} {c : Choice} :
    Last (oneSlot fs) (only c) ↔ c ≠ .undecided := by
  constructor
  · intro h; exact h 0 Nat.zero_lt_one
  · intro h s l; cases (Nat.lt_one_iff.mp l : s = 0); exact h

/-- Values of one type give that type. -/
theorem says_one {last : Prop} {p : Part} {S : Value → Prop} {t : Ty} (f : Fits H p t)
    (h : ∀ v, S v ↔ v = .of t) : Says H last p S (.type t) := by
  refine .type (fun o => by have := (h _).mp o.1; cases this)
    ⟨⟨t, (h _).mpr rfl⟩, f, fun v m _ => ?_, fun u _ a => a _ ((h _).mpr rfl) (by simp)⟩
  cases (h v).mp m
  exact .refl t

theorem plain_cls {n : NameId} {e : ClassEntry} (h : H.cls? (.engine n) = some e)
    (p : e.typeParams = []) : Plain H (eng n) :=
  ⟨shaped_cls h p, fun i as o => by cases o with | child m _ => simp [TyN.children, eng] at m⟩

theorem plain_arr {t : Ty} (h : Plain H t) : Plain H (arr t) :=
  ⟨.array h.shaped, fun i as o => by
    cases o with | child m o => cases List.mem_singleton.mp m; exact h.noIface i as o⟩

theorem spelled_arr {t : Ty} (h : Spelled t) : Spelled (arr t) := fun u o => by
  cases o with
  | self => exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  | child m o => cases List.mem_singleton.mp m; exact h u o

theorem fits_arr {t : Ty} (h : Fits H .elem t) (s : Spelled t) : Fits H .whole (arr t) :=
  ⟨plain_arr h.plain, by simp, fun _ => spelled_arr s, fun n => absurd rfl n, (by simp)⟩

theorem fits_bare : Fits H .whole bareArr :=
  ⟨plain_bare H .array, by simp, fun _ u o => (by
    cases o with
    | self => exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    | child m _ => cases m), fun n => absurd rfl n, (by simp)⟩

theorem fits_int : Fits H .elem int ∧ Spelled int := by
  have one {u : Ty} (o : Occurs u int) : u = int := by
    cases o with | self => rfl | child m _ => cases m
  refine ⟨⟨⟨.builtin _, fun i as o => (by cases one o)⟩, by simp, (by simp),
    fun _ => has_yes (by simp) rfl, (by simp)⟩, fun u o => ?_⟩
  cases one o
  exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-- A container that goes to a place without a type is bare. -/
theorem falls_bare {fs : List (Fact Slot)} {c : Choice} (nf : ∀ s, Fact.flow s ∉ fs)
    (m : lit ∈ fs) (nw : ∀ v, .put .whole v ∉ fs) (nd : .fresh .dict ∉ fs)
    (g : ∀ u, c = .typed u → Grows H u bareArr) :
    Falls H (oneSlot fs) (only c) 0 (.typed bareArr) := by
  refine .bare (k := .array) ⟨⟨_, (gets nf).mpr (.inr ⟨.array, m, rfl⟩)⟩, fun v h => ?_⟩ g
  rcases (gets nf).mp h with h | ⟨k, h, rfl⟩
  · exact absurd h (nw v)
  · cases k with
    | array => exact .refl _
    | dict => exact absurd (by assumption) nd

/-- What the container of the slot holds at `.elem`, from the facts about it. -/
theorem elems {fs : List (Fact Slot)} {c : Choice} (nf : ∀ s, Fact.flow s ∉ fs)
    (nw : ∀ v, .put .whole v ∉ fs) {v : Value} : Content (oneSlot fs) (only c) 0 .elem v ↔
      .put .elem v ∈ fs ∨ ∃ t u, .held t ∈ fs ∧ partOf t .elem = some u ∧ v = .of u := by
  constructor
  · rintro (h | ⟨h | ⟨h, _⟩, _⟩ | ⟨h, e⟩)
    · exact .inl (about.mp h)
    · exact absurd (about.mp h) (nw _)
    · exact absurd (about.mp h) (nf _)
    · exact .inr ⟨_, _, about.mp h, e, rfl⟩
  · rintro (h | ⟨t, u, h, e, rfl⟩)
    · exact .put (about.mpr h)
    · exact .held (about.mpr h) e

/-- The container has a typed content: nothing takes it away, and `S` says it. -/
theorem box_typed {fs : List (Fact Slot)} {c : Choice} (nf : ∀ s, Fact.flow s ∉ fs)
    (ne : .escapes ∉ fs) (hc : ∀ t, c = .typed t → Kind.array.holds t = true) (nv : c ≠ .variant)
    {t : Ty} (h : Says H (Last (oneSlot fs) (only c)) .elem (Content (oneSlot fs) (only c) 0 .elem)
      (.type t)) : BoxValue H (oneSlot fs) (only c) 0 .array (.of (arr t)) := by
  refine .typed (fun l => ?_) rfl fun p m => ?_
  · cases l with
    | escapes a => exact ne (about.mp a)
    | slot l e =>
      cases alone nf l
      rcases e with e | ⟨u, e, b⟩
      · exact nv e
      · rw [hc u e] at b; cases b
    | content m a => cases List.mem_singleton.mp m; cases h.unique shaped a
    | empty m _ a => cases List.mem_singleton.mp m; cases h.unique shaped a
  · cases List.mem_singleton.mp m; exact ⟨t, rfl, h⟩

/-- `var a = [1]` gets a type in the first round, and in no other way: a
solver that always falls back to a bare array does not compute the round. -/
theorem typed_at_once {τ : Choices} :
    Round H (oneSlot [lit, el int]) start τ ↔ τ = only (.typed (arr int)) := by
  have nf : ∀ s, Fact.flow s ∉ [lit, el int] := by simp
  have nw : ∀ v, Fact.put .whole v ∉ [lit, el int] := by simp
  have box : BoxValue H (oneSlot [lit, el int]) (only .undecided) 0 .array (.of (arr int)) :=
    box_typed nf (by simp) (by simp) (by simp)
      (says_one fits_int.1 fun v => by rw [elems nf nw]; simp)
  have r : Round H (oneSlot [lit, el int]) start (only (.typed (arr int))) := by
    rw [← only_undecided]
    refine .raise (raise_one (.typed (by simp [only]) (says_one (fits_arr fits_int.1 fits_int.2)
      fun v => ?_) (by simp [only]))) (only_ne (by simp))
    rw [gets nf]
    constructor
    · rintro (h | ⟨k, h, b⟩)
      · exact absurd h (nw v)
      · simp at h; subst h; exact b.unique shaped (.refl 0) box
    · rintro rfl; exact .inr ⟨.array, by simp, box⟩
  constructor
  · intro h; exact h.unique shaped r
  · rintro rfl; exact r

/-- The container also goes to a `Variant`: it stays bare. -/
theorem escapes : Round H (oneSlot [lit, el int, .escapes]) start (only (.typed bareArr)) := by
  have nf : ∀ s, Fact.flow s ∉ [lit, el int, .escapes] := by simp
  have box : BoxValue H (oneSlot [lit, el int, .escapes]) (only .undecided) 0 .array (.of bareArr) :=
    .bare (.escapes (about.mpr (by simp)))
  rw [← only_undecided]
  refine .raise (raise_one (.typed (by simp [only]) (says_one fits_bare fun v => ?_)
    (by simp [only]))) (only_ne (by simp))
  rw [gets nf]
  constructor
  · rintro (h | ⟨k, h, b⟩)
    · simp at h
    · simp at h; subst h; exact b.unique shaped (.refl 0) box
  · rintro rfl; exact .inr ⟨.array, by simp, box⟩

/-- `var a = []; a.append(a[0])`: the only value depends on the variable itself,
and nothing else gives it a type. -/
theorem only_itself : Round H (oneSlot [lit, .put .elem .open_]) start (only (.typed bareArr)) := by
  have nf : ∀ s, Fact.flow s ∉ [lit, .put .elem .open_] := by simp
  have nw : ∀ v, Fact.put .whole v ∉ [lit, .put .elem .open_] := by simp
  have nl : ¬ Last (oneSlot [lit, .put .elem .open_]) (only .undecided) := fun h => last_only.mp h rfl
  have wait : Says H (Last (oneSlot [lit, .put .elem .open_]) (only .undecided)) .elem
      (Content (oneSlot [lit, .put .elem .open_]) (only .undecided) 0 .elem) .wait :=
    .wait (fun h => nl h.2) (by rw [elems nf nw]; simp) (by simp [elems nf nw])
  have box : BoxValue H (oneSlot [lit, .put .elem .open_]) (only .undecided) 0 .array .open_ := by
    refine .open_ (fun l => ?_) (.head _) wait
    cases l with
    | escapes a => have := about.mp a; simp at this
    | slot l e => cases alone nf l; simp [only] at e
    | content m a => cases List.mem_singleton.mp m; cases wait.unique shaped a
    | empty _ l => exact nl l
  have all {v} (g : Gets (oneSlot [lit, .put .elem .open_]) (only .undecided)
      (BoxValue H (oneSlot [lit, .put .elem .open_]) (only .undecided) 0) 0 v) : v = .open_ := by
    rcases (gets nf).mp g with h | ⟨k, h, b⟩
    · exact absurd h (nw v)
    · simp at h; subst h; exact b.unique shaped (.refl 0) box
  rw [← only_undecided]
  refine .settle (raise_one (.undecided rfl (.wait (fun h => nl h.2) (fun h => ?_) ?_))) ?_ nl
    fun s => ?_
  · cases all h
  · rintro ⟨_, h⟩; cases all h
  · rintro ⟨s, l, c⟩
    cases (Nat.lt_one_iff.mp l : s = 0)
    cases c with | held e | put e => cases e
  · cases s with
    | zero =>
      exact ⟨fun _ => falls_bare nf (by simp) nw (by simp) (by simp), fun h => absurd ⟨Nat.zero_lt_one, rfl⟩ h⟩
    | succ s => exact ⟨fun h => absurd h.1 (by simp [oneSlot]), fun _ => rfl⟩

/-- `a` holds nodes and goes to `func f(x: Array[Button])`. Once the choice
has gone up to `Array[Node]`, the parameter's type cannot follow, so `a` is
bare: the fixed type is neither widened nor given to `a`. -/
theorem fixed_elsewhere {τ : Choices} :
    Round H (oneSlot [lit, el Node, .held (arr Button)]) (only (.typed (arr Node))) τ ↔
      τ = only (.typed bareArr) := by
  have nf : ∀ s, Fact.flow s ∉ [lit, el Node, .held (arr Button)] := by simp
  have nw : ∀ v, Fact.put .whole v ∉ [lit, el Node, .held (arr Button)] := by simp
  have node {u : Ty} (o : Occurs u Node) : u = Node := by
    cases o with | self => rfl | child m _ => simp [TyN.children, eng] at m
  have fits : Fits H .elem Node ∧ Spelled Node := by
    refine ⟨⟨plain_cls rfl rfl, by simp [eng], by simp, fun _ => has_yes (by simp [eng]) rfl, by simp⟩,
      fun u o => ?_⟩
    cases node o
    exact ⟨fun _ _ => by simp [eng], fun _ _ => by simp [eng]⟩
  have content {v : Value} : Content (oneSlot [lit, el Node, .held (arr Button)])
      (only (.typed (arr Node))) 0 .elem v ↔ v = .of Node ∨ v = .of Button := by
    rw [elems nf nw]; simp [partOf]
  have item : Says H (Last (oneSlot [lit, el Node, .held (arr Button)]) (only (.typed (arr Node))))
      .elem (Content (oneSlot [lit, el Node, .held (arr Button)]) (only (.typed (arr Node))) 0 .elem)
      (.type Node) := by
    refine .type (fun o => by have := content.mp o.1; simp at this) ⟨⟨Node, content.mpr (.inl rfl)⟩,
      fits.1, fun v m _ => ?_, fun u _ a => a _ (content.mpr (.inl rfl)) (by simp)⟩
    rcases content.mp m with rfl | rfl
    · exact .refl _
    · have b : Sub H [] Button Control := up rfl rfl rfl
      exact .keeps (.sub (b.trans (up rfl rfl rfl))) (by simp [hasFunc, eng])
  have box := box_typed nf (by simp) (by intro t e; cases e; rfl) (by simp) item
  have r : Raise H (oneSlot [lit, el Node, .held (arr Button)]) (only (.typed (arr Node)))
      (only (.typed (arr Node))) := by
    refine raise_one (.typed (by simp [only]) (says_one (fits_arr fits.1 fits.2) fun v => ?_)
      fun u e => by cases e; exact .sub (.refl _))
    rw [gets nf]
    constructor
    · rintro (h | ⟨k, h, b⟩)
      · exact absurd h (nw v)
      · simp at h; subst h; exact b.unique shaped (.refl 0) box
    · rintro rfl; exact .inr ⟨.array, by simp, box⟩
  have clash : Clash H (oneSlot [lit, el Node, .held (arr Button)]) (only (.typed (arr Node))) 0 :=
    .held (k := .array) (u := arr Button) rfl ((boxed nf).mpr (by simp)) rfl (about.mpr (by simp))
      (by simp [eng])
  have round : Round H (oneSlot [lit, el Node, .held (arr Button)]) (only (.typed (arr Node)))
      (only (.typed bareArr)) := by
    refine .clash r ⟨0, Nat.zero_lt_one, clash⟩ fun s => ?_
    cases s with
    | zero =>
      exact ⟨fun _ => falls_bare nf (by simp) nw (by simp) fun u e => by
        cases e; exact .bare (k := .array) rfl, fun h => absurd ⟨Nat.zero_lt_one, clash⟩ h⟩
    | succ s => exact ⟨fun h => absurd h.1 (by simp [oneSlot]), fun _ => rfl⟩
  constructor
  · intro h; exact h.unique shaped round
  · rintro rfl; exact round

end SpecAudit.Rounds
