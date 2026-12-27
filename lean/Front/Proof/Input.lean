module

public import Front.Input
import all Front.Input

public section

/-! `FileInput.check` finds everything wrong with an input that the view can
show. -/

namespace Front
open Types

theorem input_check : InputCheckGoal := by
  intro v f h all heads_ bodies_ inits
  simp only [FileInput.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨⟨ds, heads⟩, bs⟩, known⟩, wanted⟩, dirs⟩ := h
  have head {d : DeclId} (m : d ∈ f.declIds) : d.file = f.file ∧ ∃ e, v.decl? d = some e := by
    obtain ⟨⟨d, h⟩, m', rfl⟩ := List.mem_map.mp m
    obtain ⟨a, b⟩ := heads _ m'
    obtain ⟨e, he, _⟩ := Option.any_eq_true _ _ |>.mp b
    exact ⟨a, e, he⟩
  have want {b : BodyId} : (b ∈ f.declIds.flatMap fun d => ((v.decl? d).elim [] Decl.roles).map (BodyId.mk d)) ↔
      b.owner ∈ f.declIds ∧ ∃ e, v.decl? b.owner = some e ∧ b.role ∈ e.roles := by
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨d, m, r, hr, rfl⟩
      cases e : v.decl? d with
      | none => simp [e] at hr
      | some x => exact ⟨m, x, rfl, by simpa [e] using hr⟩
    · rintro ⟨m, e, he, hr⟩
      exact ⟨_, m, _, by simpa [he] using hr, rfl⟩
  exact {
    distinct := ds
    heads := fun d => ⟨fun m => ⟨(head m).1, Option.isSome_iff_exists.mpr (head m).2⟩, fun ⟨a, b⟩ => all d a b⟩
    fits := fun d h m => (Option.any_eq_true _ _).mp (heads _ m).2
    once := bs
    bodies := fun b => ⟨fun m => have w := want.mp (known b m); ⟨(head w.1).1, w.2⟩,
      fun ⟨a, e, he, hr⟩ => wanted b (want.mpr ⟨all _ a (by simp [he]), e, he, hr⟩)⟩
    pieces := ⟨heads_, bodies_⟩
    inits := inits
    directives := dirs }

end Front
