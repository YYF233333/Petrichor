module

public import Front.Sample
import all Language.Words
import all Front.Sample

public section

/-
What `Sample.nameOf` and `Sample.textOf` say of each other. In a module of its own, as the kernel
looks up every word of the language here: both parts together would take more memory than one module
should.
-/

namespace Front.Sample

theorem positional_ok (i : Nat) (h : i < 65536) : textOf (nameOf s!"_{i}") = s!"_{i}" := by
  have e : (s!"_{i}").toList = '_' :: Nat.toDigits 10 i := by
    simp [toString, String.toList_append, Nat.toList_repr]
  have ne : Nat.toDigits 10 i ≠ [] := by
    intro c
    have := Nat.length_toDigits_pos (b := 10) (n := i)
    simp [c] at this
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil ne
  have dig : (c :: cs).all Char.isDigit = true := by
    rw [← hc, List.all_eq_true]
    exact fun x m => Nat.isDigit_of_mem_toDigits (by omega) (by omega) m
  have first : (s!"_{i}").toByteArray.data.toList.head? = some 95 := by
    simp only [toString, String.toByteArray_append, ByteArray.data_append, Array.toList_append, List.head?_append]
    exact Option.or_eq_some_iff.mpr (.inl (by decide +kernel))
  have num : nameOf s!"_{i}" = UInt32.ofNat (positions + i) := by
    have p : position? s!"_{i}" = some i := by
      unfold position?
      rw [first, e, hc]
      simp only [dig, ite_true]
      rw [← hc, Nat.ofDigitChars_ten_toDigits]
      rfl
    unfold nameOf
    rw [p]
  have back : (UInt32.ofNat (positions + i)).toNat = positions + i := by
    exact UInt32.toNat_ofNat_of_lt' (by unfold positions; simp only [UInt32.size]; omega)
  rw [num]
  unfold textOf
  rw [back]
  simp [toString]

theorem words_ok {i : Nat} {s : String} (h : words.toList[i]? = some s) : textOf (.ofNat i) = s ∧ nameOf s = .ofNat i := by
  obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.mp h
  have small : words.toList.length < positions := by decide +kernel
  have back : (UInt32.ofNat i).toNat = i :=
    UInt32.toNat_ofNat_of_lt' (by have : positions < UInt32.size := by decide
                                  omega)
  constructor
  · unfold textOf
    rw [back, ite_eq_right (by omega)]
    simp [names, List.getD, List.getElem?_append_left l, h]
  · have under : ∀ w ∈ words.toList, w.toByteArray.data.toList.head? = some 95 → w = "_init" ∨ w = "_static_init" := by
      decide +kernel
    have none_ : position? s = none := by
      unfold position?
      by_cases b : s.toByteArray.data.toList.head? = some 95
      · rcases under s (List.mem_of_getElem? h) b with rfl | rfl <;> simp [Char.isDigit]
      · simp [b]
    have place := (by decide +kernel : ∀ p ∈ words.toList.zipIdx, (places.find (key p.1)).getD names.length = p.2)
      (s, i) (List.mk_mem_zipIdx_iff_getElem?.mpr h)
    unfold nameOf
    rw [none_]
    exact congrArg UInt32.ofNat place

end Front.Sample
