import Front.Check.Typed

/-
Equal types have equal numbers in the table of Σ. `Val t` rests on it: Lean sees to it that
an operand has the type of its place, and `checkE` compares the numbers.
-/

namespace Check
open Types CoreK Emit

/-- `T'` has every type of `T` under the same number. Whatever the writer does makes the
table grow and nothing else. -/
def Grows (T T' : Tables) : Prop := ∀ (n : TyNode) (i : TyId), T.typeIds[n]? = some i → T'.typeIds[n]? = some i

theorem Grows.refl (T : Tables) : Grows T T := fun _ _ h => h

theorem Grows.trans {A B C : Tables} (h : Grows A B) (k : Grows B C) : Grows A C := fun n i e => k n i (h n i e)

theorem type_grows (T : Tables) (n : TyNode) (held : Weight) : Grows T (T.type n held).2 := by
  intro m i h
  unfold Tables.type
  split
  · exact h
  · rename_i none_
    simp only [Std.HashMap.getElem?_insert]
    split
    · rename_i e
      rw [eq_of_beq e] at none_
      rw [none_] at h
      cases h
    · exact h

/-- A row that is there is found again, and nothing is added. -/
theorem type_again {T T' : Tables} (n : TyNode) (held : Weight) (g : Grows (T.type n held).2 T') :
    T'.type n held = ((T.type n held).1, T') := by
  have has : (T.type n held).2.typeIds[n]? = some (T.type n held).1 := by
    unfold Tables.type
    split
    · assumption
    · simp
  have := g n _ has
  generalize (T.type n held).1 = i at this
  unfold Tables.type
  simp only [this]

theorem addAll_grows : ∀ (rs : List (TyId → TyRow)) (T : Tables) (i : TyId), Grows T (T.addAll i rs).2
  | [], T, _ => .refl T
  | r :: rs, T, i => (type_grows T (r i).1 (r i).2).trans (addAll_grows rs _ _)

theorem addAll_again : ∀ (rs : List (TyId → TyRow)) {T T' : Tables} (i : TyId), Grows (T.addAll i rs).2 T' →
    T'.addAll i rs = ((T.addAll i rs).1, T')
  | [], _, _, _, _ => rfl
  | r :: rs, T, T', i, g => by
    have h := type_again (r i).1 (r i).2 ((addAll_grows rs _ _).trans g)
    simp only [Tables.addAll, h]
    exact addAll_again rs _ g

variable (N : Names)

theorem close_grows (t : Ty) (x : List TyId × Tables) : Grows x.2 (N.close t x).2 :=
  (type_grows _ _ _).trans (addAll_grows _ _ _)

theorem close_again (t : Ty) {is : List TyId} {T T' : Tables} (g : Grows (N.close t (is, T)).2 T') :
    N.close t (is, T') = ((N.close t (is, T)).1, T') := by
  unfold Names.close at g ⊢
  have h := type_again (N.rows t is).1.1 (N.rows t is).1.2 ((addAll_grows _ _ _).trans g)
  simp only [h]
  exact addAll_again _ _ g

mutual

theorem number_grows : ∀ (t : Ty) (T : Tables), Grows T (N.number t T).2
  | .void, T | .variant, T | .builtin _, T | .param _, T => by unfold Names.number; exact close_grows N _ ([], T)
  | .cls _ ts, T | .iface _ ts, T | .struct_ _ ts, T | .enum_ _ ts, T | .signal _ ts, T | .record _ ts, T => by
    unfold Names.number; exact (numbers_grows ts T).trans (close_grows N _ _)
  | .packedScene a, T | .option a, T | .task a, T | .settled a, T | .array a, T => by
    unfold Names.number; exact (number_grows a T).trans (close_grows N _ ([_], _))
  | .result a b, T | .dict a b, T => by
    unfold Names.number; exact ((number_grows a T).trans (number_grows b _)).trans (close_grows N _ ([_, _], _))
  | .func _ ps qs none a, T => by
    unfold Names.number
    exact (((number_grows a T).trans (numbers_grows ps _)).trans (numbers_grows qs _)).trans
      (close_grows N _ ((N.number a T).1 :: _, (N.numbers qs (N.numbers ps (N.number a T).2).2).2))
  | .func _ ps qs (some r) a, T => by
    unfold Names.number
    exact ((((number_grows a T).trans (numbers_grows ps _)).trans (numbers_grows qs _)).trans (number_grows r _)).trans
      (close_grows N _ (_, _))

theorem numbers_grows : ∀ (ts : List Ty) (T : Tables), Grows T (N.numbers ts T).2
  | [], T => by unfold Names.numbers; exact .refl T
  | t :: ts, T => by unfold Names.numbers; exact (number_grows t T).trans (numbers_grows ts _)

end

mutual

/-- **Equal types have equal numbers.** Whoever asks for the number of `t` after somebody
else has, however much the table has grown since, gets the same one, and adds nothing. -/
theorem number_again : ∀ (t : Ty) {T T' : Tables}, Grows (N.number t T).2 T' → N.number t T' = ((N.number t T).1, T')
  | .void, T, T', g | .variant, T, T', g | .builtin _, T, T', g | .param _, T, T', g => by
    unfold Names.number at g ⊢; exact close_again N _ g
  | .cls _ ts, T, T', g | .iface _ ts, T, T', g | .struct_ _ ts, T, T', g | .enum_ _ ts, T, T', g
  | .signal _ ts, T, T', g | .record _ ts, T, T', g => by
    unfold Names.number at g ⊢
    simp only [numbers_again ts ((close_grows N _ _).trans g)]
    exact close_again N _ g
  | .packedScene a, T, T', g | .option a, T, T', g | .task a, T, T', g | .settled a, T, T', g | .array a, T, T', g => by
    unfold Names.number at g ⊢
    simp only [number_again a ((close_grows N _ ([_], _)).trans g)]
    exact close_again N _ g
  | .result a b, T, T', g | .dict a b, T, T', g => by
    unfold Names.number at g ⊢
    have g2 := (close_grows N _ ([_, _], _)).trans g
    simp only [number_again a ((number_grows N b _).trans g2), number_again b g2]
    exact close_again N _ g
  | .func _ ps qs none a, T, T', g => by
    unfold Names.number at g ⊢
    have g3 := (close_grows N _ (_, _)).trans g
    have g2 := (numbers_grows N qs _).trans g3
    simp only [number_again a ((numbers_grows N ps _).trans g2), numbers_again ps g2, numbers_again qs g3]
    exact close_again N _ g
  | .func _ ps qs (some r) a, T, T', g => by
    unfold Names.number at g ⊢
    have g4 := (close_grows N _ (_, _)).trans g
    have g3 := (number_grows N r _).trans g4
    have g2 := (numbers_grows N qs _).trans g3
    simp only [number_again a ((numbers_grows N ps _).trans g2), numbers_again ps g2, numbers_again qs g3, number_again r g4]
    exact close_again N _ g

theorem numbers_again : ∀ (ts : List Ty) {T T' : Tables}, Grows (N.numbers ts T).2 T' →
    N.numbers ts T' = ((N.numbers ts T).1, T')
  | [], _, _, _ => by unfold Names.numbers; rfl
  | t :: ts, T, T', g => by
    unfold Names.numbers at g ⊢
    simp only [number_again t ((numbers_grows N ts _).trans g), numbers_again ts g]

end

/-! ## What the writer remembers -/

/-- Each number that the writer remembers is the one that the table gives. -/
structure Remembers (w : Writer) : Prop where
  builtin : ∀ b, w.builtins.getD b.ctorIdx unknown ≠ unknown →
    N.number (.builtin b) w.tables = (w.builtins.getD b.ctorIdx unknown, w.tables)
  other : ∀ (t : Ty) (i : TyId), w.numbers[t]? = some i → N.number t w.tables = (i, w.tables)

theorem Remembers.start : Remembers N {} := ⟨fun _ h => absurd rfl h, fun _ _ h => by simp at h⟩

/-- A table that has grown gives the same. So every step keeps this that adds rows and
leaves alone what is remembered. -/
theorem again_later {t : Ty} {i : TyId} {T T' : Tables} (h : N.number t T = (i, T)) (g : Grows T T') :
    N.number t T' = (i, T') := by
  have := number_again N t (T := T) (T' := T') (by rw [h]; exact g)
  rw [this, h]

theorem Remembers.grown {w w' : Writer} (h : Remembers N w) (g : Grows w.tables w'.tables)
    (b : w'.builtins = w.builtins) (n : w'.numbers = w.numbers) : Remembers N w' where
  builtin x known := by
    rw [b] at known ⊢
    exact again_later N (h.builtin x known) g
  other t i e := again_later N (h.other t i (n ▸ e)) g

private theorem ctorIdx_inj {a b : Builtin} (h : a.ctorIdx = b.ctorIdx) : a = b := by
  have back : ∀ x : Builtin, Builtin.ofNat x.ctorIdx = x := by intro x; cases x <;> rfl
  rw [← back a, ← back b, h]

/-- **The number of a type is the table's**, remembered or not, and what is remembered
stays right. With `number_again`: equal types get equal numbers, whoever asks and when. -/
theorem id_number (t : Ty) {w : Writer} (h : Remembers N w) :
    (N.id t w).1 = (N.number t w.tables).1 ∧ (N.id t w).2.tables = (N.number t w.tables).2 ∧ Remembers N (N.id t w).2 := by
  have asked (s : Ty) : N.number s (N.number s w.tables).2 = ((N.number s w.tables).1, (N.number s w.tables).2) :=
    number_again N s (.refl _)
  have old {s u : Ty} {i : TyId} (e : N.number s w.tables = (i, w.tables)) :
      N.number s (N.number u w.tables).2 = (i, (N.number u w.tables).2) := again_later N e (number_grows N u _)
  unfold Names.id
  split
  · rename_i b
    simp only [bne_iff_ne, ne_eq]
    split
    · rename_i known
      have e := h.builtin b known
      exact ⟨by rw [e], by rw [e], h⟩
    · refine ⟨rfl, rfl, ⟨fun x known => ?_, fun s i e => old (h.other s i e)⟩⟩
      simp only [Array.getD_put] at known ⊢
      split
      · rename_i same
        rw [ctorIdx_inj same]
        exact asked _
      · rename_i other
        rw [ite_eq_right other] at known
        exact old (h.builtin x known)
  · split
    · rename_i i known
      have e := h.other t i known
      exact ⟨by rw [e], by rw [e], h⟩
    · refine ⟨rfl, rfl, ⟨fun x known => old (h.builtin x known), fun s i e => ?_⟩⟩
      simp only [Std.HashMap.getElem?_insert] at e
      split at e
      · rename_i same
        rw [← eq_of_beq same]
        cases e
        exact asked t
      · exact old (h.other s i e)

end Check
