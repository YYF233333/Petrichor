import Types.Proof.Cover

/-! When a `match` covers everything, on the examples of 03 §3.8. -/

namespace SpecAudit.Cover
open Types Types.Match

/-- `bool`, the struct with two `bool` fields, `enum Chain { End, Link(tail: Chain) }`
and `struct Loop: var next: Loop`. -/
inductive Ex where
  | bool | pair | chain | loop | int

abbrev end_ : Tag := .number 0
abbrev link : Tag := .number 1

def cases_ : Split Ex
  | .bool => some [(.bool true, []), (.bool false, [])]
  | .pair => some [(.fields, [.bool, .bool])]
  | .chain => some [(end_, []), (link, [.chain])]
  | .loop => some [(.fields, [.loop])]
  | .int => none

abbrev yes : Pat := .tag (.bool true) []
abbrev no : Pat := .tag (.bool false) []

/-- 03:405: `S(a = true, b = true)` and `S(a = false, b = false)` leave out the
pairs that differ. -/
theorem crossed : Missing cases_ .pair [(0, .tag .fields [yes, yes]), (1, .tag .fields [no, no])]
    (.tag .fields [yes, no]) := by
  refine ⟨.tag rfl (.head _) rfl ?_, ?_⟩
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨.tag rfl (.head _) rfl (by simp), .tag rfl (.tail _ (.head _)) rfl (by simp)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.part (x := (yes, no)) (.tail _ (.head _)) (.tag (by decide)),
      .part (x := (no, yes)) (.head _) (.tag (by decide))⟩

/-- 03:405: `Chain.End` and `Chain.Link(tail = _)` cover a `Chain`. -/
theorem chain : Covers cases_ .chain [(0, .tag end_ []), (1, .tag link [.any])] (.covered 1) := by
  refine .covered (.inr ⟨by decide +kernel, ?_⟩) ?_
  · rintro v ⟨s, m⟩
    have a := m (0, .tag end_ []) (by simp)
    have b := m (1, .tag link [.any]) (by simp)
    cases s with
    | any => cases a
    | tag e h =>
      cases e
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases a with
        | tag n => exact n rfl
        | part h => cases h
      · cases b with
        | tag n => exact n rfl
        | part h n =>
          have := List.of_mem_zip h
          simp at this
          rw [this.1] at n; cases n
  · intro j l
    have : j = 0 := by omega
    subst this
    rintro (⟨r, m, _, e⟩ | ⟨_, x⟩)
    · simp at m; rcases m with rfl | rfl <;> cases e
    · refine x (.tag link [.any]) ⟨.tag rfl (.tail _ (.head _)) rfl ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq]
        exact .any
      · intro r m
        simp at m
        subst m
        exact .tag (by decide)

/-- An empty `match` covers nothing, not even a type that no value can be built
of (03 §3.6.2). -/
theorem empty (t : Ex) : Covers cases_ t [] (.missing .any) := by
  refine .missing (by simp [Large, kinds, limit]) ⟨.any, by simp⟩ fun w m => ?_
  cases w with
  | any => exact .inl rfl
  | tag => exact .inr .any
  | other => cases m.1

/-- The first missing one says `_` where the case does not matter: after
`S(a = true, b = true)` and `S(a = false, b = true)` it is `S(a = _, b = false)`. -/
theorem first : Covers cases_ .pair [(0, .tag .fields [yes, yes]), (1, .tag .fields [no, yes])]
    (.missing (.tag .fields [.any, no])) := by
  refine .missing (by decide +kernel) ⟨.tag rfl (.head _) rfl ?_, ?_⟩ ?_
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨.any, .tag rfl (.tail _ (.head _)) rfl (by simp)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.part (x := (yes, no)) (.tail _ (.head _)) (.tag (by decide)),
      .part (x := (yes, no)) (.tail _ (.head _)) (.tag (by decide))⟩
  · rintro w ⟨s, m⟩
    have a := m (0, .tag .fields [yes, yes]) (by simp)
    have b := m (1, .tag .fields [no, yes]) (by simp)
    -- What misses both rows has `b = false`, or a case for `a` that none of them has.
    have bool {v : Pat} (s : Stands cases_ .bool v) : v = .any ∨ v = yes ∨ v = no := by
      cases s with
      | any => exact .inl rfl
      | @tag _ _ g ts vs e h l =>
        cases e
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases vs <;> simp at l ⊢
    have same {p : Pat} {b : Bool} (h : Misses p (.tag (.bool b) [])) (e : p = .tag (.bool b) []) :
        False := by
      subst e
      cases h with
      | tag n => exact n rfl
      | part h => cases h
    cases s with
    | any => cases a
    | @tag _ _ g ts vs e h l s =>
      cases e
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      obtain ⟨rfl, rfl⟩ := h
      match vs, l with
      | [v, w], _ =>
        have sv := bool (s (.bool, v) (by simp))
        have sw := bool (s (.bool, w) (by simp))
        have split {p q : Pat} (h : Misses (.tag .fields [p, q]) (.tag .fields [v, w])) :
            Misses p v ∨ Misses q w := by
          cases h with
          | tag n => exact absurd rfl n
          | part h n =>
            simp at h
            rcases h with rfl | rfl
            · exact .inl n
            · exact .inr n
        rcases sw with rfl | rfl | rfl
        · rcases split a with a | a <;> rcases split b with b | b <;>
            first | (cases a; done) | (cases b; done) | skip
          rcases sv with rfl | rfl | rfl
          · cases a
          · exact (same a rfl).elim
          · exact (same b rfl).elim
        · rcases split a with a | a
          · rcases split b with b | b
            · rcases sv with rfl | rfl | rfl
              · cases a
              · exact (same a rfl).elim
              · exact (same b rfl).elim
            · exact (same b rfl).elim
          · exact (same a rfl).elim
        · rcases sv with rfl | rfl | rfl
          · exact .inl rfl
          all_goals exact .inr (.part (as := []) (us := []) rfl (.head _) rfl .any)

end SpecAudit.Cover
