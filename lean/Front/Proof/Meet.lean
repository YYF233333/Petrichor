module

public import Front.Reads
public import Types.Proof.Members
public import Types.Proof.Dec.Meet
import all Types.Spec.Meet
import all Types.Dec.Order
import all Types.Dec.Meet
import all Front.Decls
import all Front.Reads

public section

/-! Type tests in a project with no failed declarations. -/

namespace Front
open Types
variable {v : DeclView}

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ (l : List α) (ys : List β), l.mapM f = some ys →
    (∀ y ∈ ys, ∃ x ∈ l, f x = some y) ∧ ∀ x ∈ l, ∃ y ∈ ys, f x = some y
  | [], ys, e => by cases (by simpa using e : ys = []); simp
  | x :: l, ys, e => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, zs, hz, e⟩ := e
    cases e
    obtain ⟨a, b⟩ := mapM_mem l zs hz
    refine ⟨fun z m => ?_, fun z m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨x, .head _, hy⟩
      · obtain ⟨u, hu, k⟩ := a z m; exact ⟨u, .tail _ hu, k⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨y, .head _, hy⟩
      · obtain ⟨u, hu, k⟩ := b z m; exact ⟨u, .tail _ hu, k⟩

theorem allUp_sub {H : Hier} {Δ : Env} : ∀ n x l, allUp H Δ n x = some l → ∀ a ∈ l, Sub H Δ x a
  | 0, _, _, k => by cases k
  | n + 1, x, l, k => by
    obtain ⟨ls, e, rfl⟩ := Option.map_eq_some_iff.mp k
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact .refl _
    · obtain ⟨l, hl, m⟩ := List.mem_flatten.mp m
      obtain ⟨u, hu, e⟩ := (mapM_mem _ _ e).1 l hl
      exact (mem_ups.mp (List.mem_map_of_mem hu)).sub.trans (allUp_sub n _ l e a m)

theorem allUp_mem {H : Hier} {Δ : Env} {c : ClassRef} {as : List Ty} : ∀ n x l, allUp H Δ n x = some l →
    Sub H Δ x (.cls c as) → .cls c as ∈ l
  | 0, _, _, k => by cases k
  | n + 1, x, l, k => by
    obtain ⟨ls, e, rfl⟩ := Option.map_eq_some_iff.mp k
    intro s
    rcases Sub.step.mp s with rfl | ⟨y, hy, s⟩ | ⟨_, _, _, e, _⟩
    · exact .head _
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      obtain ⟨l, hl, e⟩ := (mapM_mem _ _ e).2 u hu
      exact .tail _ (List.mem_flatten.mpr ⟨l, hl, allUp_mem n _ l e s⟩)
    · cases e

theorem basesMeet_sound {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} (k : basesMeet H Δ s t = true) :
    BasesMeet H Δ s t := by
  unfold basesMeet at k
  split at k
  · rename_i as bs ha hb
    simp only [List.all_eq_true, Bool.not_eq_true'] at k
    refine ⟨fun m xs n ys a b => ?_, fun m xs n ys a b => ?_⟩ <;>
    · have := k _ (allUp_mem _ _ _ ha a) _ (allUp_mem _ _ _ hb b)
      simp only [apart, Bool.and_eq_false_iff, Bool.not_eq_false', sub_iff wf] at this
      exact this
  · cases k
/-- So where a demand is made, a type that all of `ks` allow is one that a member
can have (`OneFor.prop`). -/
theorem scopeMeets_sound (wf : Shaped v.hier) {Δ : Env} (k : scopeMeets Δ v = true) : BasesOk v.hier Δ := by
  intro p b hb u hu u' hu'
  obtain ⟨q, f, rfl⟩ := Option.map_eq_some_iff.mp hb
  simp only [scopeMeets, List.all_eq_true] at k
  exact basesMeet_sound wf (k q (List.mem_of_find?_eq_some f) u hu u' hu')

/-! ## A project without errors -/

/-! ### The steps up are enough -/

theorem height_step {H : Hier} {Δ : Env} {s t : Ty} (up : Up H Δ s t) :
    H.height t ≤ (Sub.parents H Δ t).1 + 1 ∧ Ty.wraps t = 0 := by
  have cls (c : ClassRef) (as : List Ty) : H.height (.cls c as) ≤ (Sub.parents H Δ (.cls c as)).1 + 1 := by
    cases e : H.cls? c <;> simp [Hier.height, Sub.parents, e, Option.elim] <;> split <;> omega
  have iface (i : DeclId) (as : List Ty) : H.height (.iface i as) ≤ (Sub.parents H Δ (.iface i as)).1 + 1 := by
    cases e : H.iface? i <;> simp [Hier.height, Sub.parents, e, Option.elim]
  cases up with
  | base | object | bareScene => exact ⟨cls _ _, rfl⟩
  | implements | parent => exact ⟨iface _ _, rfl⟩
  | @param _ _ u _ _ =>
    cases u
    · exact ⟨cls _ _, rfl⟩
    · exact ⟨iface _ _, rfl⟩

theorem max_mem {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.foldr max 0
  | m :: l, k => by
    rcases List.mem_cons.mp k with rfl | k
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (max_mem k) (Nat.le_max_right ..)

/-- Whatever holds of a type once it holds of those right above it, with a step
less, holds within `steps`. -/
theorem steps_enough {H : Hier} (wf : Shaped H) {Δ : Env} {P : Nat → Ty → Prop}
    (next : ∀ n x, (∀ u ∈ (Sub.parents H Δ x).2, P n (u ())) → P (n + 1) x) (x : Ty) : P (steps H Δ x) x := by
  have climb : ∀ n x, Ty.wraps x = 0 → H.height x < n → P n x := by
    intro n
    induction n with
    | zero => intro _ _ l; omega
    | succ n ih =>
      refine fun x w l => next n x fun u m => ?_
      have up := mem_ups.mp (List.mem_map_of_mem (f := (· ())) m)
      have lower := up.lower wf
      have w' := (height_step up).2
      unfold Hier.Lower at lower
      exact ih _ w' (by omega)
  refine next _ x fun u m => ?_
  obtain ⟨l, w⟩ := height_step (mem_ups.mp (List.mem_map_of_mem (f := (· ())) m))
  have := max_mem (List.mem_map_of_mem (f := fun u => (Sub.parents H Δ (u ())).1) m)
  exact climb _ _ w (by omega)

theorem allUp_some {H : Hier} (wf : Shaped H) (Δ : Env) (x : Ty) : ∃ l, allUp H Δ (steps H Δ x) x = some l := by
  refine steps_enough (P := fun n x => ∃ l, allUp H Δ n x = some l) wf (fun n x k => ?_) x
  have all : ∀ us : List (Unit → Ty), (∀ u ∈ us, ∃ l, allUp H Δ n (u ()) = some l) →
      ∃ ls, us.mapM (fun u => allUp H Δ n (u ())) = some ls := by
    intro us
    induction us with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons u us ih =>
      intro k
      obtain ⟨l, e⟩ := k u (.head _)
      obtain ⟨ls, f⟩ := ih fun u m => k u (.tail _ m)
      exact ⟨l :: ls, by simp [List.mapM_cons, e, f]⟩
  obtain ⟨ls, e⟩ := all _ k
  exact ⟨_, by unfold allUp; rw [e]; rfl⟩

theorem basesMeet_iff {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} :
    basesMeet H Δ s t = true ↔ BasesMeet H Δ s t := by
  refine ⟨basesMeet_sound wf, fun k => ?_⟩
  obtain ⟨as, ha⟩ := allUp_some wf Δ s
  obtain ⟨bs, hb⟩ := allUp_some wf Δ t
  simp only [basesMeet, ha, hb, List.all_eq_true]
  intro a ma b mb
  have x := allUp_sub _ _ _ ha a ma
  have y := allUp_sub _ _ _ hb b mb
  unfold apart
  split
  · simpa [← sub_iff wf, OnOneChain] using k.1 _ _ _ _ x y
  · simpa [← sub_iff wf, OnOneChain] using k.2 _ _ _ _ x y
  · rfl

/-- There the question is always asked, so nothing that excludes is passed
over. -/
theorem mayMeet_full (ok : ∀ i : Item, i.failed (v.item i) = false) (wf : Shaped v.hier) {Δ : Env}
    (m : ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, ∀ u' ∈ p.bound.uppers, BasesMeet v.hier Δ u.ty u'.ty) (s t : Ty) :
    mayMeet Δ s t v = canMeet v.hier Δ s t := by
  have cl (t : Ty) : clean Δ t v = true := by simp [clean, ok]
  have up (x : Ty) : openUp Δ (steps v.hier Δ x) x v = true :=
    steps_enough (P := fun n x => openUp Δ n x v = true) wf (fun n x k => by
      simp only [openUp, cl, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun _ _ => trivial, k⟩) x
  have e : cleanEnv Δ v = true := by simp [cleanEnv, ok]
  have b : scopeMeets Δ v = true := by
    simp only [scopeMeets, List.all_eq_true]
    exact fun p hp u hu u' hu' => (basesMeet_iff wf).mpr (m p hp u hu u' hu')
  simp [mayMeet, meetOpen, e, b, up]

/-! ### Its members -/

/-- It has no `unknown` member, so none hides a refusal there. -/
theorem member_known (ok : ∀ i : Item, i.failed (v.item i) = false) {o : OwnerRef} {n : NameId} {m : Member}
    (e : v.member? o n = some m) : m.kind ≠ .unknown := by
  have known (Δ : Env) (k : MemberKind) : v.known Δ k = k := by
    unfold DeclView.known
    exact ite_eq_left (List.all_eq_true.mpr fun i _ => by simp [ok i])
  have bounded (d : DeclId) : v.bounded d = true := by
    refine List.all_eq_true.mpr fun a _ => ?_
    have : (v.item (.params a)).fault = false := ok (.params a)
    simp [this]
  have type (d : DeclId) (q : Part) : ∃ t, v.item (.type d q) = some t := by
    have := ok (.type d q)
    exact Option.isSome_iff_exists.mp (by simpa [Item.failed, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using this)
  have params (d : DeclId) (e : Decl) : ∃ ps, v.paramViews d e = some ps := by
    unfold DeclView.paramViews
    induction e.params.zipIdx with
    | nil => exact ⟨[], rfl⟩
    | cons x l ih =>
      obtain ⟨ps, k⟩ := ih
      obtain ⟨t, ht⟩ := type d (.param x.2)
      exact ⟨(x.1, t) :: ps, by simp [List.mapM_cons, ht, k]⟩
  have host (c : ClassRef) (k : v.hostMember? c n = some m) : m.kind ≠ .unknown := by
    unfold DeclView.hostMember? at k
    split at k
    · split at k
      · cases k
        rw [known]
        unfold DeclView.hostMember
        repeat' split
        all_goals simp
      · cases k
    · cases k
  have script (d : DeclId) (k : (match v.fact (.named d n) with
      | m :: _ => (v.decl? m).bind (v.scriptMember? d m)
      | [] => none) = some m) : m.kind ≠ .unknown := by
    split at k
    · rename_i a _ _
      obtain ⟨y, he, k⟩ := Option.bind_eq_some_iff.mp k
      unfold DeclView.scriptMember? at k
      simp only [bounded, known, ite_true] at k
      split at k
      · split at k <;> cases k
        · simp
        · obtain ⟨t, ht⟩ := type a .value
          simp [ht]
      · split at k <;> cases k
        · simp
        · obtain ⟨ps, hp⟩ := params a y
          obtain ⟨t, ht⟩ := type a .result
          simp [DeclView.sigView?, he, hp, ht]
      · cases k
        obtain ⟨ps, hp⟩ := params a y
        simp [hp]
      · cases k; simp
    · cases k
  unfold DeclView.member? at e
  cases o with
  | iface i => exact script i e
  | cls c =>
    cases c with
    | engine _ => exact host _ e
    | script d =>
      simp only at e
      split at e
      · exact script d e
      · exact host _ e

end Front
