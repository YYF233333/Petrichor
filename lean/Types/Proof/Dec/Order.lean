module

public import Types.Dec.Order
public import Types.Proof.Bounds
import all Types.Normal
import all Types.Spec.Meet
import all Types.Dec.Order

public section

/-! Correctness of nominal subtyping and value-preserving upcasts. -/

namespace Types

theorem mem_ups {H : Hier} {Δ : Env} {s t : Ty} : t ∈ upsOf H Δ s ↔ Up H Δ s t := by
  constructor
  · intro m
    cases s <;> simp only [upsOf, Sub.parents, List.map_nil, List.not_mem_nil] at m
    · split at m
      case h_2 => cases m
      rename_i e he
      split at m
      case isFalse => cases m
      rename_i l
      simp only [List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp, Option.mem_toList] at m
      rcases m with ⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩
      · exact .base he l hb
      · exact .implements he l hi
    · split at m
      case h_2 => cases m
      rename_i e he
      split at m
      case isFalse => cases m
      rename_i l
      simp only [List.map_cons, List.map_map, Function.comp, List.mem_cons, List.mem_map] at m
      rcases m with rfl | ⟨j, hj, rfl⟩
      · exact .object he l
      · exact .parent he l hj
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at m; subst m; exact .bareScene _
    · split at m
      case h_2 => cases m
      rename_i b hb
      rw [List.map_map] at m
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp m
      exact .param hb hu
  · intro h
    cases h with
    | base e l b =>
      simp [upsOf, Sub.parents, e, l, b]
    | implements e l i =>
      simp only [upsOf, Sub.parents, e, l, ↓reduceIte, List.map_append, List.map_map, List.mem_append, List.mem_map]
      exact .inr ⟨_, i, rfl⟩
    | parent e l j =>
      simp only [upsOf, Sub.parents, e, l, ↓reduceIte, List.map_cons, List.map_map, List.mem_cons, List.mem_map]
      exact .inr ⟨_, j, rfl⟩
    | object e l => simp [upsOf, Sub.parents, e, l]
    | bareScene => simp [upsOf, Sub.parents]
    | param e m => simp only [upsOf, Sub.parents, e, List.map_map, List.mem_map]; exact ⟨_, m, rfl⟩

/-- `Up` ends (`Up.lower`, `Lower.wf`), so this recursion decides `Sub`. -/
theorem Sub.step {H : Hier} {Δ : Env} {s t : Ty} : Sub H Δ s t ↔ s = t ∨
    (∃ u ∈ upsOf H Δ s, Sub H Δ u t) ∨ ∃ a b, s = .packedScene a ∧ t = .packedScene b ∧ Sub H Δ a b := by
  constructor
  · intro h
    rcases h.first with e | ⟨u, k, r⟩ | r
    · exact .inl e
    · exact .inr (.inl ⟨u, mem_ups.mpr k, r⟩)
    · exact .inr (.inr r)
  · rintro (rfl | ⟨u, m, r⟩ | ⟨a, b, rfl, rfl, r⟩)
    · exact .refl _
    · exact (mem_ups.mp m).sub.trans r
    · exact .scene r

namespace Sub

variable {H : Hier} {Δ : Env} {s t : Ty}

private theorem above_engine (wf : Shaped H) (h : Sub H Δ s t)
    (src : ∃ n args, s = .cls (.engine n) args) : ∃ n args, t = .cls (.engine n) args := by
  induction h with
  | refl => exact src
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ src)
  | base e _ b =>
    obtain ⟨n, _, eq⟩ := src
    cases eq
    obtain ⟨m, hm⟩ := ((wf.classes _ _ e).engine n rfl).2.2 _ b
    rw [subst_class_app, hm]
    exact ⟨_, _, rfl⟩
  | implements e _ i =>
    obtain ⟨n, _, eq⟩ := src
    cases eq
    rw [((wf.classes _ _ e).engine n rfl).2.1] at i
    cases i
  | _ => obtain ⟨_, _, eq⟩ := src; cases eq

private theorem canStep_of_ne (wf : Shaped H) (h : Sub H Δ s t) (ne : s ≠ t) :
    canStep H s t = true := by
  have l := (h.lower wf).resolve_left ne
  cases s, t using canStep.fun_cases with
  | case1 c as d bs =>
    simp only [canStep, Bool.and_eq_true, bne_iff_ne]
    constructor <;> intro e <;> subst c <;> simp [Hier.Lower, Ty.wraps, Hier.height] at l
  | case2 _ _ _ no =>
    obtain ⟨_, _, e⟩ := above_engine wf h ⟨_, _, rfl⟩
    exact (no _ _ e).elim
  | case3 c as d bs no no' =>
    rw [canStep.eq_3 _ _ _ _ _ no no', bne_iff_ne]
    rintro rfl
    simp [Hier.Lower, Ty.wraps, Hier.height] at l
  | case4 =>
    rw [canStep, bne_iff_ne]
    rintro rfl
    simp [Hier.Lower, Ty.wraps, Hier.height] at l
  | case5 => rw [canStep, beq_iff_eq]; exact above_iface wf _ ⟨_, _, rfl⟩ h
  | case6 => apply canStep.eq_6 <;> assumption

private def Misses (H : Hier) (Δ : Env) (t : Ty) (seen : List Ty) : Prop :=
  ∀ u ∈ seen, ¬ Sub H Δ u t

/-- A successful search stops the fold. A failed one can only add types
from which the target is unreachable. -/
private def Answers (H : Hier) (Δ : Env) (t : Ty) (P : Prop) : Option (List Ty) → Prop
  | none => P
  | some seen => ¬ P ∧ Misses H Δ t seen

private theorem visit_spec (wf : Shaped H) {next : Ty → List Ty → Option (List Ty)} {seen : List Ty}
    (step : s ≠ t → Answers H Δ t (Sub H Δ s t) (next s seen))
    (valid : Misses H Δ t seen) : Answers H Δ t (Sub H Δ s t) (visit H t next seen s) := by
  unfold visit
  split
  · subst s; exact Sub.refl _
  rename_i ne
  split
  · rename_i stop
    refine ⟨fun h => ?_, valid⟩
    simp [canStep_of_ne wf h ne] at stop
    exact valid _ stop h
  have h := step ne
  cases e : next s seen with
  | none => rw [e] at h; exact h
  | some done =>
    rw [e] at h
    obtain ⟨no, ok⟩ := h
    exact ⟨no, List.forall_mem_cons.mpr ⟨no, ok⟩⟩

private theorem visit_all (wf : Shaped H) {next : Ty → List Ty → Option (List Ty)} {us seen : List Ty}
    (step : ∀ u ∈ us, u ≠ t → ∀ done, Misses H Δ t done →
      Answers H Δ t (Sub H Δ u t) (next u done))
    (valid : Misses H Δ t seen) :
    Answers H Δ t (∃ u ∈ us, Sub H Δ u t) (us.foldlM (visit H t next) seen) := by
  induction us generalizing seen with
  | nil => exact ⟨by simp, valid⟩
  | cons u us ih =>
    have one := visit_spec wf (s := u) (next := next) (fun ne => step u (.head _) ne seen valid) valid
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, List.foldlM_cons]
    cases e : visit H t next seen u with
    | none => rw [e] at one; exact Or.inl one
    | some done =>
      rw [e] at one
      obtain ⟨no, ok⟩ := one
      rw [or_iff_right no]
      exact ih (fun x m => step x (.tail _ m)) ok

private theorem walk_eq (next : Ty → List Ty → Option (List Ty)) (seen : List Ty) :
    walk H t next (parents H Δ s).2 seen = (upsOf H Δ s).foldlM (visit H t next) seen :=
  List.foldlM_map.symm

private theorem wraps_zero (h : Up H Δ s t) : Ty.wraps t = 0 := by
  cases h with
  | param _ _ => rename_i u _ _; cases u <;> rfl
  | _ => rfl

private theorem path_iff (nt : ∀ b, t ≠ .packedScene b) :
    Sub H Δ s t ↔ s = t ∨ ∃ u ∈ upsOf H Δ s, Sub H Δ u t := by
  rw [Sub.step, or_iff_left (show ¬ (∃ a b, s = .packedScene a ∧ t = .packedScene b ∧ Sub H Δ a b)
    from fun ⟨_, b, _, e, _⟩ => nt b e)]

private theorem climb_spec (wf : Shaped H) (nt : ∀ b, t ≠ .packedScene b) (n : Nat)
    (w : Ty.wraps s = 0) (l : H.height s ≤ n) (ne : s ≠ t) (seen : List Ty)
    (valid : Misses H Δ t seen) : Answers H Δ t (Sub H Δ s t) (climb H Δ t n s seen) := by
  induction n generalizing s seen with
  | zero =>
    refine ⟨fun h => ?_, valid⟩
    have lower := (h.lower wf).resolve_left ne
    unfold Hier.Lower at lower
    omega
  | succ n ih =>
    rw [climb, walk_eq, path_iff nt, or_iff_right ne]
    refine visit_all wf (fun u m => ?_) valid
    have up := mem_ups.mp m
    have lower := up.lower wf
    unfold Hier.Lower at lower
    exact ih (wraps_zero up) (by omega)

private theorem start_depth (up : Up H Δ s t) : H.height t ≤ (parents H Δ t).1 + 1 := by
  have cls (c : ClassRef) (as : List Ty) :
      H.height (.cls c as) ≤ (parents H Δ (.cls c as)).1 + 1 := by
    cases e : H.cls? c <;> simp [Hier.height, parents, e, Option.elim] <;> split <;> omega
  have iface (i : DeclId) (as : List Ty) :
      H.height (.iface i as) ≤ (parents H Δ (.iface i as)).1 + 1 := by
    cases e : H.iface? i <;> simp [Hier.height, parents, e, Option.elim]
  cases up with
  | base | object | bareScene => exact cls _ _
  | implements | parent => exact iface _ _
  | param _ _ =>
    rename_i u _ _
    cases u
    · exact cls _ _
    · exact iface _ _

private theorem reachable_iff (wf : Shaped H) (nt : ∀ b, t ≠ .packedScene b) :
    reachable H Δ s t = true ↔ Sub H Δ s t := by
  let first x := walk H t (start H Δ t) (parents H Δ x).2
  have h : Answers H Δ t (Sub H Δ s t) (visit H t first [] s) := by
    refine visit_spec wf (fun ne => ?_) (by simp [Misses])
    rw [path_iff nt, or_iff_right ne]
    unfold first
    rw [walk_eq]
    refine visit_all wf (fun u m nu seen valid => ?_) (by simp [Misses])
    have up := mem_ups.mp m
    have k := climb_spec wf nt _ (wraps_zero up) (start_depth up) nu seen valid
    rw [climb] at k
    exact k
  change (visit H t first [] s).isNone = true ↔ _
  generalize visit H t first [] s = res at h ⊢
  cases res with
  | none => exact iff_of_true rfl h
  | some _ => exact iff_of_false (by simp) h.1

/-- Unlike `cls_below_object`, this also works when a type argument is malformed. -/
private theorem class_object (wf : Shaped H) {c : ClassRef} {as : List Ty} {e : ClassEntry}
    (hc : H.cls? c = some e) (arity : as.length = e.typeParams.length) :
    Sub H Δ (.cls c as) H.object := by
  induction n : e.depth using Nat.strongRecOn generalizing c as e with
  | ind n ih =>
    have shape := wf.classes _ _ hc
    cases hb : e.base with
    | none =>
      have := shape.root.mp hb
      subst c
      rw [(shape.engine _ rfl).1] at arity
      rw [List.eq_nil_of_length_eq_zero arity]
      exact .refl _
    | some b =>
      refine (Sub.base hc arity hb).trans ?_
      rw [subst_class_app]
      obtain ⟨w, d, hd, lt⟩ := shape.base _ hb
      cases w with
      | cls he len _ =>
        cases he.symm.trans hd
        exact ih _ (by omega) hd (by simpa using len) rfl

private theorem object_step (wf : Shaped H) (np : ∀ p, s ≠ .param p) :
    (s == H.object || !(parents H Δ s).2.isEmpty) = true ↔ Sub H Δ s H.object := by
  have empty : (upsOf H Δ s).isEmpty = (parents H Δ s).2.isEmpty := List.isEmpty_map
  rw [← empty, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro (rfl | nonempty)
    · exact .refl _
    obtain ⟨u, m⟩ := List.exists_mem_of_ne_nil _ nonempty
    cases mem_ups.mp m with
    | base e len _ | implements e len _ => exact class_object wf e len
    | parent e len _ | object e len => exact .object e len
    | bareScene a =>
      have path := wf.scene.trans (wf.resource.trans wf.refCounted)
      exact (Sub.bareScene a).trans (path.subst (σ := []) wf (by simp [Meets, Env.bound?]))
    | param => exact (np _ rfl).elim
  · intro h
    rcases (path_iff (by simp [Hier.object])).mp h with e | ⟨_, m, _⟩
    · exact .inl e
    · exact .inr (List.ne_nil_of_mem m)

private theorem toObject_iff (wf : Shaped H) :
    toObject H Δ s = true ↔ Sub H Δ s H.object := by
  by_cases p : ∃ x, s = .param x
  · obtain ⟨x, rfl⟩ := p
    rw [toObject, List.any_eq_true, path_iff (by simp [Hier.object]), or_iff_right (by simp [Hier.object])]
    refine exists_congr fun u => and_congr_right fun m => object_step wf fun p e => ?_
    have w := wraps_zero (mem_ups.mp m)
    simp [e, Ty.wraps] at w
  · have np : ∀ x, s ≠ .param x := fun x e => p ⟨x, e⟩
    rw [toObject.eq_2 _ _ _ np]
    exact object_step wf np

private theorem eq_of_other (h : Sub H Δ s t) (ns : ∀ b, t ≠ .packedScene b)
    (nc : ∀ c args, t ≠ .cls c args) (ni : ∀ i args, t ≠ .iface i args) : s = t := by
  induction h with
  | refl => rfl
  | trans _ _ ih₁ ih₂ =>
    have e := ih₂ ns nc ni
    subst e
    exact ih₁ ns nc ni
  | scene => exact (ns _ rfl).elim
  | base | object | bareScene => exact (nc _ _ rfl).elim
  | implements | parent => exact (ni _ _ rfl).elim
  | param _ _ =>
    rename_i u _ _
    cases u
    · exact (nc _ _ rfl).elim
    · exact (ni _ _ rfl).elim

end Sub

theorem sub_iff {H : Hier} (wf : Shaped H) (Δ : Env) (s t : Ty) :
    sub H Δ s t = true ↔ Sub H Δ s t := by
  induction s, t using sub.induct H with
  | case1 b a ih =>
    rw [sub, ih]
    refine ⟨Sub.scene, fun h => ?_⟩
    obtain ⟨_, e, k⟩ := below_scene h _ rfl
    cases e
    exact k
  | case2 s b no =>
    rw [sub.eq_2 _ _ _ _ no]
    refine iff_of_false (by decide) fun h => ?_
    obtain ⟨a, e, _⟩ := below_scene h _ rfl
    exact no a e
  | case3 _ _ _ eq => rw [sub, ite_eq_left eq, eq]; exact Sub.toObject_iff wf
  | case4 _ _ _ ne => rw [sub, ite_eq_right ne]; exact Sub.reachable_iff wf (by simp)
  | case5 => rw [sub]; exact Sub.reachable_iff wf (by simp)
  | case6 s t ns nc ni =>
    rw [sub.eq_5 _ _ _ _ ns nc ni, beq_iff_eq]
    exact ⟨fun e => e ▸ Sub.refl _, fun h => h.eq_of_other ns nc ni⟩

theorem FuncSig.covers_iff (F G : FuncSig) :
    F.covers G = true ↔ ∀ n, G.Accepts n → F.Accepts n := by
  simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨lo, hi⟩ n ⟨min, max⟩
    refine ⟨Nat.le_trans lo min, ?_⟩
    rcases hi with rest | ⟨fixed, cap⟩
    · exact .inl rest
    · exact .inr (Nat.le_trans (max.resolve_left (Option.not_isSome_iff_eq_none.mpr fixed)) cap)
  · intro calls
    refine ⟨(calls G.req.length ⟨Nat.le_refl _, .inr (Nat.le_add_right _ _)⟩).1, ?_⟩
    by_cases rest : F.rest.isSome = true
    · exact .inl rest
    refine .inr ⟨Option.not_isSome_iff_eq_none.mp (fun variadic => ?_),
      (calls _ ⟨Nat.le_add_right _ _, .inr (Nat.le_refl _)⟩).2.resolve_left rest⟩
    have := (calls (G.req.length + F.req.length + F.opt.length + 1)
      ⟨by omega, .inl variadic⟩).2.resolve_left rest
    omega

private def paramAt (ps : List Ty) (r : Option Ty) (i : Nat) : Option Ty :=
  (FuncSig.mk false [] ps r .void).at i

private def Params (H : Hier) (Δ : Env) (ps qs : List Ty) (r r' : Option Ty) : Prop :=
  ∀ i p q, paramAt qs r' i = some q → paramAt ps r i = some p → Keeps H Δ q p

private theorem params_step {H : Hier} {Δ : Env} {ps qs : List Ty} {r r' : Option Ty} :
    Params H Δ ps qs r r' ↔
      (∀ p q, paramAt qs r' 0 = some q → paramAt ps r 0 = some p → Keeps H Δ q p) ∧
      Params H Δ ps.tail qs.tail r r' := by
  have step (xs : List Ty) (x : Option Ty) (i : Nat) :
      paramAt xs.tail x i = paramAt xs x (i + 1) := by simp [paramAt, FuncSig.at]
  simp only [Params, step]
  constructor
  · exact fun h => ⟨h 0, fun i => h (i + 1)⟩
  · rintro ⟨head, tail⟩ (_ | i)
    · exact head
    · exact tail i

theorem keeps_iff {H : Hier} (wf : Shaped H) (Δ : Env) (s t : Ty) :
    keeps H Δ s t = true ↔ Keeps H Δ s t := by
  induction s, t using keeps.induct (motive2 := fun ps qs r r' =>
      keepsParams H Δ ps qs r r' = true ↔ Params H Δ ps qs r r') with
  | case1 a b ih =>
    rw [keeps, ih]
    refine ⟨Keeps.option, fun h => ?_⟩
    obtain ⟨_, e, k⟩ := option_left h
    cases e; exact k
  | case2 a b ih =>
    rw [keeps, ih]
    refine ⟨Keeps.task, fun h => ?_⟩
    obtain ⟨_, e, k⟩ := task_left h
    cases e; exact k
  | case3 a b ih =>
    rw [keeps, ih]
    refine ⟨Keeps.settled, fun h => ?_⟩
    obtain ⟨_, e, k⟩ := settled_left h
    cases e; exact k
  | case4 a e b f iha ihe =>
    rw [keeps, Bool.and_eq_true, iha, ihe]
    refine ⟨fun h => .result h.1 h.2, fun h => ?_⟩
    obtain ⟨⟨_, _⟩, eq, k⟩ := result_left h
    cases eq; exact k
  | case5 a ps qs r u a' ps' qs' r' v ihp ihr =>
    rw [keeps]
    simp only [Bool.and_eq_true, beq_iff_eq, FuncSig.covers_iff, ihp, ihr]
    constructor
    · rintro ⟨⟨⟨rfl, calls⟩, params⟩, ret⟩
      exact .func calls params ret
    · intro h
      have k := (keeps_func_left (F := ⟨a, ps, qs, r, u⟩) h).2
      exact ⟨⟨⟨k.async, k.accepts⟩, k.params⟩, k.ret⟩
  | case6 s t opt task settled result func =>
    rw [keeps.eq_6 _ _ _ _ opt task settled result func, sub_iff wf]
    refine ⟨Keeps.sub, fun h => ?_⟩
    cases h with
    | sub k => exact k
    | option => exact (opt _ _ rfl rfl).elim
    | task => exact (task _ _ rfl rfl).elim
    | settled => exact (settled _ _ rfl rfl).elim
    | result => exact (result _ _ _ _ rfl rfl).elim
    | func => exact (func _ _ _ _ _ _ _ _ _ _ rfl rfl).elim
  | case7 _ _ _ _ _ _ head tail | case8 _ _ _ _ head tail | case10 _ _ _ _ head tail =>
    rw [params_step, keepsParams, Bool.and_eq_true, head, tail]
    simp [paramAt, FuncSig.at]
  | case9 | case11 => simp [keepsParams, Params, paramAt, FuncSig.at]
  | case12 p q ih =>
    rw [keepsParams, ih]
    simp [Params, paramAt, FuncSig.at]
  | case13 r r' no =>
    rw [keepsParams.eq_7 _ _ _ _ no]
    refine iff_of_true rfl fun i p q hq hp => ?_
    simp only [paramAt, FuncSig.at, List.nil_append, List.getElem?_nil] at hq hp
    exact (no p q hp hq).elim

end Types
