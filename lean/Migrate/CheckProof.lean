import Migrate.Check

namespace Migrate
open Types

private def NoIface (t : Ty) : Prop := ∀ i args, ¬ Occurs (.iface i args) t

private theorem noIface_iff (t : Ty) :
    NoIface t ↔ (∀ i args, t ≠ .iface i args) ∧ ∀ u ∈ t.children, NoIface u := by
  constructor
  · intro h
    exact ⟨fun i args e => h i args (e ▸ .self), fun _ m i args o => h i args (.child m o)⟩
  · rintro ⟨root, children⟩ i args o
    cases o with
    | self => exact root i args rfl
    | child m o => exact children _ m i args o

private theorem shaped_without_interfaces (H : Hier) (t : Ty) :
    shapedTy { H with iface? := fun _ => none } [] t = true ↔
      shapedTy H [] t = true ∧ NoIface t := by
  let H' := { H with iface? := fun _ => none }
  have result (u : Ty) (ih : shapedTy H' [] u = true ↔ shapedTy H [] u = true ∧ NoIface u) :
      (u == .void || shapedTy H' [] u) = true ↔ (u == .void || shapedTy H [] u) = true ∧ NoIface u := by
    by_cases h : u = .void
    · subst u
      rw [noIface_iff]
      simp [TyN.children]
    · simp [h, ih]
  change shapedTy H' [] t = true ↔ _
  induction t using TyN.rec
    (motive_2 := fun ts => shapedTy.all H' [] ts = true ↔
      shapedTy.all H [] ts = true ∧ ∀ u ∈ ts, NoIface u)
    (motive_3 := fun r => shapedTy.rest H' [] r = true ↔
      shapedTy.rest H [] r = true ∧ ∀ u ∈ r.toList, NoIface u) with
  | nil => simp [shapedTy.all]
  | cons u us hu hus =>
    rw [shapedTy.all, shapedTy.all, Bool.and_eq_true, Bool.and_eq_true, hu, hus, List.forall_mem_cons]
    simp only [and_assoc, and_left_comm]
  | none => simp [shapedTy.rest]
  | some u ih => simp [shapedTy.rest, ih]
  | iface i ts _ =>
    have h : ¬ NoIface (.iface i ts) := fun p => p i ts .self
    simp [shapedTy, H', h]
  | enum_ e ts ih =>
    rw [noIface_iff]
    cases e with
    | script => simp [shapedTy, Option.any_eq_true, ih, H', TyN.children, ← and_assoc]
    | engine => cases ts <;> simp [shapedTy, H', TyN.children]
  | task u ih | settled u ih =>
    rw [noIface_iff, shapedTy, shapedTy, result u ih]
    simp [TyN.children]
  | func a ps qs r u hp hq hr hu =>
    rw [noIface_iff, shapedTy, shapedTy]
    simp only [Bool.and_eq_true, hp, hq, hr, result u hu, TyN.children, List.forall_mem_cons,
      List.forall_mem_append]
    simp [and_assoc, and_left_comm, and_comm]
  | _ =>
    rw [noIface_iff]
    simp [shapedTy, TyN.children, Option.any_eq_true, *, H', ← and_assoc, and_comm]

theorem factsOk_iff
    (shape : ∀ H Δ t, shapedTy H Δ t = true ↔ ShapedTy H Δ t)
    {P : Type} (H : Hier) (F : Facts P) : factsOk H F = true ↔ WfFacts H F := by
  have plain (t : Ty) : shapedTy { H with iface? := fun _ => none } [] t = true ↔ Plain H t := by
    rw [shaped_without_interfaces, shape]
    exact ⟨fun ⟨s, n⟩ => ⟨s, n⟩, fun p => ⟨p.shaped, p.noIface⟩⟩
  simp only [factsOk, Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, decide_eq_true_eq, WfFacts]
  refine forall_congr' fun u => forall_congr' fun _ => and_congr_right' ?_
  cases u.fact with
  | put _ v => cases v <;> simp [WfFact, plain]
  | held t => exact plain t
  | _ => simp [WfFact]

end Migrate
