import Front.Sample
import Front.Proof.Hier
import Front.Proof.Facts

/-
The two premises can hold together: `Sample.legal` meets both, with one class
in it that has an error. So no theorem over them is empty.
-/

namespace Front.Sample
open Types

theorem of_any {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-! ## Tables -/

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp h
  simp [e]

theorem decl_mem {m : DeclId} {e : Decl} (h : legal.decl? m = some e) : (m, e) ∈ shared := mem_of_lookup h

theorem decl_of_mem {m : DeclId} {e : Decl} (h : (m, e) ∈ shared) : legal.decl? m = some e :=
  (by decide +kernel : ∀ p ∈ shared, shared.lookup p.1 = some p.2) (m, e) h

/-! ## Names -/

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
  have num : nameOf s!"_{i}" = UInt32.ofNat (positions + i) := by
    unfold nameOf
    rw [e, hc]
    simp only [dig, ite_true]
    rw [← hc, Nat.ofDigitChars_ten_toDigits]
  have back : (UInt32.ofNat (positions + i)).toNat = positions + i := by
    exact UInt32.toNat_ofNat_of_lt' (by unfold positions; simp only [UInt32.size]; omega)
  rw [num]
  unfold textOf
  rw [back]
  simp [toString]

/-- A text as a number, which the kernel compares faster. -/
def key (s : String) : Nat := s.toList.foldl (fun n c => n * 2097152 + c.toNat) 1

def distinct : List Nat → Bool
  | [] => true
  | k :: ks => !ks.any (Nat.beq k) && distinct ks

theorem distinct_nodup : ∀ {ks : List Nat}, distinct ks = true → ks.Nodup
  | [], _ => .nil
  | k :: ks, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.mpr ⟨fun m => h.1 k m (Nat.beq_refl k), distinct_nodup h.2⟩

set_option maxRecDepth 100000 in
theorem words_nodup : words.toList.Nodup := by
  have h := List.nodup_iff_pairwise_ne.mp (distinct_nodup (by decide +kernel : distinct (words.toList.map key) = true))
  exact List.Pairwise.imp (fun h e => h (congrArg key e)) (List.pairwise_map.mp h)

theorem words_ok {i : Nat} {s : String} (h : words.toList[i]? = some s) : textOf (.ofNat i) = s ∧ nameOf s = .ofNat i := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.mp h
  have small : words.toList.length < positions := by decide +kernel
  have back : (UInt32.ofNat i).toNat = i :=
    UInt32.toNat_ofNat_of_lt' (by have : positions < UInt32.size := by decide
                                  omega)
  constructor
  · unfold textOf
    rw [back, ite_eq_right (by omega)]
    simp [names, List.getD, List.getElem?_append_left l, h]
  · have at_ : names.idxOf s = i := by
      unfold names
      rw [List.idxOf_append, ite_eq_left (e ▸ List.getElem_mem l), ← e, words_nodup.idxOf_getElem]
    have plain : ∀ s ∈ words.toList, (match s.toList with | '_' :: c :: cs => (c :: cs).all Char.isDigit | _ => false) = false := by
      decide +kernel
    have := plain s (e ▸ List.getElem_mem l)
    unfold nameOf
    split
    · rename_i c cs t
      simp only [t] at this
      simp [this, at_]
    · simp [at_]

/-! ## The facts -/

theorem ne_nil_filter {p : DeclId × Decl → Bool} (h : (shared.filter p).map (·.1) ≠ []) :
    ∃ x ∈ shared, p x = true := by
  obtain ⟨_, m⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨x, hx, _⟩ := List.mem_map.mp m
  exact ⟨x, List.mem_filter.mp hx⟩

theorem seen_covers {v : DeclView} (f : v.fact = facts shared) : (seen shared).Covers v where
  decls d h := by
    rw [f] at h
    obtain ⟨e, h⟩ := Option.ne_none_iff_exists'.mp h
    exact List.mem_map.mpr ⟨_, mem_of_lookup h, rfl⟩
  outer d h := by
    rw [f] at h
    obtain ⟨x, m, p⟩ := ne_nil_filter h
    exact (by decide +kernel : ∀ x ∈ shared, ∀ p ∈ x.2.parent, p ∈ (seen shared).outer) x m d (by simpa using p)
  named d n h := by
    rw [f] at h
    obtain ⟨x, m, p⟩ := ne_nil_filter h
    simp only [Bool.and_eq_true, beq_iff_eq] at p
    exact List.mem_filterMap.mpr ⟨x, m, by simp only [p.1, p.2]⟩
  globals n h := by
    rw [f] at h
    simp only [seen, List.mem_append, List.mem_map, List.mem_filterMap]
    by_cases a : n = nameOf "Base"
    · exact .inl ⟨_, by simp, a.symm⟩
    by_cases b : n = nameOf "Main"
    · exact .inl ⟨_, by simp, b.symm⟩
    by_cases c : n = nameOf "ConversionError"
    · exact .inl ⟨_, by simp, c.symm⟩
    by_cases d : n = nameOf "CancelReason"
    · exact .inl ⟨_, by simp, d.symm⟩
    cases e : hosts.lookup (.engine n) with
    | some g => exact .inr ⟨_, mem_of_lookup e, rfl⟩
    | none => simp [facts, a, b, c, d, e] at h
  hosts c h := by
    rw [f] at h
    obtain ⟨g, h⟩ := Option.ne_none_iff_exists'.mp h
    exact List.mem_map.mpr ⟨_, mem_of_lookup h, rfl⟩
  members h n k := by
    rw [f] at k
    simp only [facts] at k
    split at k
    · rename_i c; exact ⟨h, by simp [seen, c.1, c.2], by cases h <;> simp [HostRef.covers], rfl⟩
    · exact absurd rfl k
  resources w p h := by rw [f] at h; exact absurd rfl h

/-- The names are proved all at once: there are too many to try each. -/
theorem facts_checked {v : DeclView} (f : v.fact = facts shared) (h : v.wrongFacts (seen shared) = []) : FactsOk v := by
  refine facts_check v _ (seen_covers f) h (List.append_eq_nil_iff.mpr ⟨?_, ?_⟩)
  · refine List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun (s, i) m => ?_)
    have := words_ok (List.mk_mem_zipIdx_iff_getElem?.mp m)
    simpa [DeclView.name, f, facts] using this
  · refine List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun i m => ?_)
    have := positional_ok i (List.mem_range.mp m)
    simpa [DeclView.hier, DeclView.name, f, facts] using this

theorem facts_ok : FactsOk legal := facts_checked rfl (by decide +kernel)

/-! ## The items -/

theorem links_ok {c : DeclId} (h : Header ClassLinks)
    (b : shapedTy legal.hier (legal.env c) h.says.base.ty = true ∧
      (match h.says.base.cls with | .script d => (legal.decl? d).isSome | _ => true) = true ∧
      (legal.cls? h.says.base.cls).any (·.depth < h.says.depth) = true ∧
      ∀ i ∈ h.says.implements, shapedTy legal.hier (legal.env c) i.ty = true ∧
        (legal.iface? i.iface).any (·.depth < h.says.depth) = true) :
    (Item.cls c).Ok legal h := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  refine ⟨⟨(shapedTy_iff ..).mp b₁, fun d e => ?_⟩, fun i m => ?_, ?_⟩
  · rw [e] at b₂; exact b₂
  · obtain ⟨e, a, l⟩ := of_any (b₄ i m).2
    exact ⟨(shapedTy_iff ..).mp (b₄ i m).1, e, a, by simpa using l⟩
  · obtain ⟨e, a, l⟩ := of_any b₃
    exact ⟨e, a, by simpa using l⟩

theorem items_ok : ItemsOk legal where
  names := by
    intro i h
    cases i with
    | alias k u =>
      show (Item.alias k u).Ok legal (if k = ints then _ else _)
      split
      · rename_i e; subst e
        exact (shapedTy_iff ..).mp (by decide +kernel : shapedTy legal.hier (legal.env ints) (.cls (.script stack) [int]) = true)
      · trivial
    | base c =>
      show (Item.base c).Ok legal ((bases.lookup c).getD none)
      cases e : bases.lookup c with
      | none => trivial
      | some b =>
        cases b with
        | none => trivial
        | some b =>
          have := (by decide +kernel : ∀ x ∈ bases, ∀ b ∈ x.2,
            shapedTy legal.hier (legal.env x.1) b.ty = true ∧
            (match b.cls with | .script d => (legal.decl? d).isSome | _ => true) = true)
            (c, some b) (mem_of_lookup e) b rfl
          refine ⟨(shapedTy_iff ..).mp this.1, fun d e => ?_⟩
          have t := this.2
          rw [e] at t; exact t
    | _ => first | trivial | (simp [DeclView.stratum] at h; done) | (simp only [DeclView.stratum] at h; split at h <;> simp at h)
  params := by
    intro d b hb
    have hb : b ∈ (if d = holder then (⟨[{ caps := [.ord] }], false⟩ : Header (List Bound))
      else if d = stack then ⟨[{}], false⟩ else ⟨[], true⟩).says := hb
    repeat' split at hb
    all_goals simp at hb
    all_goals subst hb
    all_goals simp
  cls := by
    intro d e h k
    have := (by decide +kernel : ∀ x ∈ shared, x.2.kind = .cls → (classes.lookup x.1).isSome = true)
      (d, e) (decl_mem h) k
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp this
    have ok := (by decide +kernel : ∀ x ∈ classes, shapedTy legal.hier (legal.env x.1) x.2.says.base.ty = true ∧
      (match x.2.says.base.cls with | .script d => (legal.decl? d).isSome | _ => true) = true ∧
      (legal.cls? x.2.says.base.cls).any (·.depth < x.2.says.depth) = true ∧
      ∀ i ∈ x.2.says.implements, shapedTy legal.hier (legal.env x.1) i.ty = true ∧
        (legal.iface? i.iface).any (·.depth < x.2.says.depth) = true) (d, c) (mem_of_lookup hc)
    show (Item.cls d).Ok legal ((classes.lookup d).getD _)
    rw [hc]
    exact links_ok c ok
  iface := by intro d e _ _ i m; cases m
  types := by
    intro d p
    show (Item.type d p).Ok legal (types.lookup (d, p))
    cases e : types.lookup (d, p) with
    | none => trivial
    | some t =>
      exact .inr ((shapedTy_iff ..).mp ((by decide +kernel : ∀ x ∈ types,
        shapedTy legal.hier (legal.env x.1.1) x.2.ty = true) ((d, p), t) (mem_of_lookup e)))

/-- The type relations may be used on this project. -/
theorem shaped : Shaped legal.hier := hier_shaped legal facts_ok items_ok

/-- The class with an error is there, with `Object` in place of its base. -/
example : (legal.hier.cls? (.script broken)).map (·.base) = some (some object) := by decide +kernel
example : (legal.item (.cls broken)).fault = true := by decide +kernel

/-- `func(a: S, b: S = ..., ...xs: Array[S])` for a signal type `S`: `b` goes into the rest,
and the names of the parameters of `S` stay only if both have the same (§3.4.3). -/
def ofSignals (b xs : SigNames) : View :=
  let s (names : SigNames) : View := .signal names [.builtin .int]
  Front.SigView.view ⟨false, [s none], [s b], some (s xs), .void⟩

example : ofSignals (some [1]) (some [1]) =
    .func false [.signal none [.builtin .int]] [] (some (.signal (some [1]) [.builtin .int])) .void := by decide +kernel
example : ofSignals (some [1]) (some [2]) =
    .func false [.signal none [.builtin .int]] [] (some (.signal none [.builtin .int])) .void := by decide +kernel

end Front.Sample
