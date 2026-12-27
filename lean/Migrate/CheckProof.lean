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
    ShapedTy { H with iface? := fun _ => none } [] t ↔ ShapedTy H [] t ∧ NoIface t := by
  have void {u : Ty} (h : u ≠ .void → NoIface u) : NoIface u := by
    by_cases e : u = .void
    · exact (noIface_iff u).mpr (by subst e; exact ⟨nofun, nofun⟩)
    · exact h e
  constructor
  · intro h
    induction h with
    | iface e => cases e
    | task _ ih | settled _ ih =>
      refine ⟨by constructor; exact fun n => (ih n).1, (noIface_iff _).mpr ⟨nofun, ?_⟩⟩
      simpa [TyN.children] using void fun n => (ih n).2
    | func _ _ _ _ last hp hq hr hu =>
      refine ⟨.func (fun a m => (hp a m).1) (fun a m => (hq a m).1) (fun a e => (hr a e).1) (fun n => (hu n).1) last,
        (noIface_iff _).mpr ⟨nofun, ?_⟩⟩
      simp only [TyN.children, List.forall_mem_cons, List.forall_mem_append, Option.mem_toList]
      exact ⟨void fun n => (hu n).2, ⟨fun a m => (hp a m).2, fun a m => (hq a m).2⟩, fun a e => (hr a e).2⟩
    | _ =>
      refine ⟨by constructor <;> first | assumption | simp_all, (noIface_iff _).mpr ⟨nofun, ?_⟩⟩
      simp_all [TyN.children]
  · rintro ⟨h, n⟩
    induction h with
    | iface => exact (n _ _ .self).elim
    | _ =>
      have := ((noIface_iff _).mp n).2
      constructor <;> first | assumption | simp_all [TyN.children]

theorem factsOk_iff
    (shape : ∀ H Δ t, shapedTy H Δ t = true ↔ ShapedTy H Δ t)
    {P : Type} (H : Hier) (F : Facts P) : factsOk H F = true ↔ WfFacts H F := by
  have plain (t : Ty) : shapedTy { H with iface? := fun _ => none } [] t = true ↔ Plain H t := by
    rw [shape, shaped_without_interfaces]
    exact ⟨fun ⟨s, n⟩ => ⟨s, n⟩, fun p => ⟨p.shaped, p.noIface⟩⟩
  simp only [factsOk, Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, decide_eq_true_eq, WfFacts]
  refine forall_congr' fun u => forall_congr' fun _ => and_congr_right' ?_
  cases u.fact with
  | put _ v => cases v <;> simp [WfFact, plain]
  | held t => exact plain t
  | _ => simp [WfFact]

end Migrate
