import Types.Dec.Order

/-
Proofs that the functions of Types/Dec/Order.lean decide their relations are not
written yet: problem P40. What stands here is a step towards them.
-/

namespace Types

theorem mem_ups {H : Hier} {Δ : Env} {s t : Ty} : t ∈ upsOf H Δ s ↔ Up H Δ s t := by
  constructor
  · intro m
    cases s <;> simp only [upsOf, List.not_mem_nil] at m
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
      simp only [List.mem_cons, List.mem_map] at m
      rcases m with rfl | ⟨j, hj, rfl⟩
      · exact .object he l
      · exact .parent he l hj
    · simp only [List.mem_singleton] at m; subst m; exact .bareScene _
    · split at m
      case h_2 => cases m
      rename_i b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp m
      exact .param hb hu
  · intro h
    cases h with
    | base e l b => simp only [upsOf, e, l, ↓reduceIte, List.mem_map, List.mem_append]; exact ⟨_, .inl ⟨_, by simpa using b, rfl⟩, rfl⟩
    | implements e l i => simp only [upsOf, e, l, ↓reduceIte, List.mem_map, List.mem_append]; exact ⟨_, .inr ⟨_, i, rfl⟩, rfl⟩
    | parent e l j => simp only [upsOf, e, l, ↓reduceIte, List.mem_cons, List.mem_map]; exact .inr ⟨_, j, rfl⟩
    | object e l => simp [upsOf, e, l]
    | bareScene => simp [upsOf]
    | param e m => simp only [upsOf, e, List.mem_map]; exact ⟨_, m, rfl⟩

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

end Types
