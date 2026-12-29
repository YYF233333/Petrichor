module

public import Types.Dec.Conv
public import Types.Proof.Conv
public import Types.Proof.Dec.Meet
import all Types.Spec.Meet
import all Types.Spec.Conv
import all Types.Dec.Meet
import all Types.Dec.Conv

public section

/-! Decisions for §3.1 and §3.5.1, and preservation of conversions under substitution. -/

namespace Types

variable {H : Hier} {Δ : Env} {o : Origin} {s t : Ty} {k l : ConvKind}

private theorem nonvoid (w : ShapedTy H Δ s) : s ≠ .void := by
  rintro rfl
  cases w

private theorem unoptions {n : Nat} (w : ShapedTy H Δ (Ty.options n s)) : ShapedTy H Δ s := by
  induction n with
  | zero => exact w
  | succ n ih => cases w with | option w => exact ih w

private theorem peeled (w : s ≠ .void → ShapedTy H Δ s) :
    s.peel.2 ≠ .void → ShapedTy H Δ s.peel.2 := by
  intro v
  have ws := w (by rintro rfl; exact v rfl)
  rw [(options_of_peel s).1] at ws
  exact unoptions ws

open Capability in
private theorem value_has (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s) {P : Facet} :
    has H Δ P s = true ↔ Has H Δ P s := by
  by_cases v : s = .void
  · subst s
    have no : has H Δ P .void = false := by
      unfold has
      rw [run_cons (j := ⟨none, fun _ => ⟨none, P, .void⟩⟩) (tail := []) (by rfl)]
      simp [expand, granted]
      cases P <;> rfl
    rw [no]
    exact iff_of_false (by decide) (not_has_no (by cases P <;> rfl))
  exact has_iff wf (w v)

namespace Conv

private theorem widens_iff : widens H s t = true ↔ Widens H s t := by
  constructor
  · unfold widens
    split <;> intro h <;> first | contradiction | (constructor <;> assumption)
  · intro h
    cases h <;> first | rfl | assumption

private theorem signal_params (wf : Shaped H) {ps : List Ty}
    (w : ShapedTy H Δ (.signal () ps)) :
    ps.all (has H Δ .native) = true ↔ ∀ p ∈ ps, Has H Δ .native p := by
  cases w with
  | signal w =>
    rw [List.all_eq_true]
    exact forall_congr' fun p => forall_congr' fun m => has_iff wf (w p m)

private theorem toHost_iff (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s) :
    toHost H Δ o s = true ↔ ToHost H Δ o s := by
  unfold toHost
  split
  · rw [Bool.and_eq_true, beq_iff_eq, signal_params wf (w (by simp))]
    refine ⟨fun h => .signal h.1 h.2, fun h => ?_⟩
    cases h with
    | signal a b => exact ⟨a, b⟩
    | native h => exact absurd h (not_has_no rfl)
  · have w' := w (by simp)
    cases w' with
    | option ws =>
      rw [Bool.and_eq_true, beq_iff_eq, signal_params wf ws]
      refine ⟨fun h => .nullable h.1 h.2, fun h => ?_⟩
      cases h with
      | nullable a b => exact ⟨a, b⟩
      | native h => exact absurd (has_part h rfl (.head _)) (not_has_no rfl)
  · rename_i hs ho
    rw [value_has wf w]
    refine ⟨.native, fun h => ?_⟩
    cases h with
    | native h => exact h
    | signal => exact (hs _ _ rfl).elim
    | nullable => exact (ho _ _ rfl).elim

private theorem goesBare_iff (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s) :
    goesBare H Δ o s t = true ↔ GoesBare H Δ o s t := by
  constructor
  · unfold goesBare
    split
    · exact fun h => .array ((value_has wf w).mp h)
    · exact fun h => .dict ((value_has wf w).mp h)
    · exact fun h => .func ((value_has wf w).mp h)
    · exact fun h => .signal ((toHost_iff wf w).mp h)
    · simp
  · intro h
    cases h with
    | signal h => exact (toHost_iff wf w).mpr h
    | _ => exact (value_has wf w).mpr (by assumption)

private theorem room_iff (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s) {n m : Nat} :
    room H Δ n m s t = true ↔ (t = .variant → s ≠ .variant → Has H Δ .notNil s ∨ n < m) := by
  simp only [room, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, value_has wf w]
  grind

end Conv

open Conv

theorem eqable_iff (wf : Shaped H) (Δ : Env) (o o' : Origin) (s t : Ty)
    (ws : s ≠ .void → ShapedTy H Δ s) (wt : t ≠ .void → ShapedTy H Δ t) :
    eqable H Δ o o' s t = true ↔ Eqable H Δ o o' s t := by
  simp only [eqable, Eqable, numbers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    Meet.object_iff, toHost_iff wf (peeled ws), toHost_iff wf (peeled wt),
    goesBare_iff wf (peeled ws), goesBare_iff wf (peeled wt), or_assoc]
  generalize s.peel.2 = a
  generalize t.peel.2 = b
  constructor
  · rintro (⟨rfl, v⟩ | ⟨⟨n, x⟩, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h | h)
    · exact .same v
    · exact .numbers x y n
    · exact .texts x y
    · exact .objects x y
    · exact .variantLeft h
    · exact .variantRight h
    · exact .bareLeft h
    · exact .bareRight h
  · intro h
    cases h <;> simp_all only [ne_eq, not_false_eq_true, and_true, true_or, or_true]

theorem orderable_iff (wf : Shaped H) (Δ : Env) (s t : Ty)
    (ws : s ≠ .void → ShapedTy H Δ s) :
    orderable H Δ s t = true ↔ Orderable H Δ s t := by
  simp only [orderable, numbers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, value_has wf ws]
  constructor
  · rintro ((⟨rfl, h⟩ | ⟨⟨n, x⟩, y⟩) | ⟨x, y⟩)
    · exact .same h
    · exact .numbers x y n
    · exact .texts x y
  · intro h
    cases h <;> simp_all only [and_true, true_or, or_true]

private theorem originAllows_iff :
    originAllows o t = true ↔ ∀ ps, t = .signal () ps → o.signal ≠ .hidden := by
  cases t <;> simp [originAllows]

theorem encodes_iff (wf : Shaped H) (Δ : Env) (o : Origin) (t : Ty)
    (w : t ≠ .void → ShapedTy H Δ t) :
    encodes H Δ o t = true ↔ Encodes H Δ o t := by
  rw [encodes, Bool.and_eq_true, originAllows_iff, value_has wf w, and_comm, Encodes]

/-! ## Dynamic views -/

private theorem target_iff : target Δ t = true ↔ IsTarget Δ t := by
  cases t <;> simp [target, IsTarget, Meet.object_iff]

private theorem labels_iff : labels H t = true ↔ Labels H t := by
  constructor
  · unfold labels
    split <;> intro h <;> first | contradiction | (constructor <;> assumption)
  · intro h
    cases h <;> first | rfl | assumption

private theorem label_elem (h : Labels H t) : Has H Δ .elem t := by
  cases h with
  | nullable c =>
    apply has_of_parts (by simp) rfl
    simp only [List.mem_singleton, Prod.mk.injEq]
    rintro _ _ ⟨rfl, rfl⟩
    exact has_yes (by simp) rfl
  | engineEnum h => exact has_yes (by simp) (by simp [Hier.asks, h, ask])
  | _ => exact has_yes (by simp) rfl

private theorem dict_native {u v : Ty} (hu : Labels H u) (hv : Labels H v) (key : Has H Δ .key u) :
    Has H Δ .native (.dict u v) := by
  apply has_of_parts (by simp) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact label_elem hu
  · exact label_elem hv
  · exact key

private theorem view_objects (wf : Shaped H) (ht : IsObject Δ t)
    (h : s = .variant ∨ IsObject Δ s ∧ CanMeet H Δ s t) : view H Δ s t = true := by
  have e : view H Δ s t =
      (Meet.object Δ t && (s == .variant || (Meet.object Δ s && canMeet H Δ s t))) := by
    cases t <;> first | rfl | contradiction
  rw [e]
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Meet.object_iff, beq_iff_eq, canMeet_iff wf,
    ht, true_and] using h

private theorem testable_iff (wf : Shaped H) (wt : ShapedTy H Δ t) :
    (Keeps H Δ s t ∨ view H Δ s t = true) ↔ Testable H Δ s t := by
  constructor
  · rintro (h | h)
    · exact .keeps h
    unfold view at h
    split at h <;> simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, labels_iff,
      Meet.object_iff, canMeet_iff wf] at h
    · subst s; exact .builtin _
    · obtain ⟨rfl, p⟩ := h; exact .engineEnum p
    · exact .array h.1 h.2
    · cases wt with
      | dict wk _ =>
        exact .dict h.1.1.1 h.1.1.2 h.2 (dict_native h.1.1.2 h.2 ((has_iff wf wk).mp h.1.2))
    · exact .func h
    · exact .signal h.1 ((signal_params wf wt).mp h.2)
    · rcases h with ⟨ht, rfl | ⟨hs, hm⟩⟩
      · exact .object ht
      · exact .objects hs ht hm
  · intro h
    cases h with
    | keeps h => exact .inl h
    | objects a b c => exact .inr (view_objects wf b (.inr ⟨a, c⟩))
    | object b => exact .inr (view_objects wf b (.inl rfl))
    | builtin => exact .inr rfl
    | engineEnum p => exact .inr p
    | array a b => simp only [view, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, labels_iff,
        a, b, and_self, or_true]
    | dict a b c d =>
      cases wt with
      | dict wk _ =>
        have key := has_part (Q := .key) d rfl (.tail _ (.tail _ (.head _)))
        right
        simp only [view, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, labels_iff, has_iff wf wk]
        exact ⟨⟨⟨a, b⟩, key⟩, c⟩
    | func a => exact .inr (by simpa only [view, Bool.or_eq_true, beq_iff_eq] using a)
    | signal a b =>
      right
      rw [view, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, signal_params wf wt]
      exact ⟨a, b⟩

private theorem peel_zero : s.peel.1 = 0 ↔ ∀ u, s ≠ .option u := by
  refine ⟨fun z u e => ?_, peel_flat⟩
  subst s
  simp [TyN.peel] at z

theorem castsTo_iff (wf : Shaped H) (Δ : Env) (s t r : Ty)
    (wt : ShapedTy H Δ t) :
    castsTo H Δ s t = some r ↔ CastsTo H Δ s t r := by
  classical
  simp only [castsTo, target_iff, keeps_iff wf, peel_zero]
  constructor
  · intro h
    split at h
    · rename_i ht
      split at h
      · rename_i hk
        split at h <;> cases h
        · rename_i flat
          rw [TyN.peel.eq_2 _ flat] at hk
          exact .sure ht flat hk
        · rename_i n
          exact .tested ht (.inl (by simpa using n)) (.keeps hk)
      · split at h <;> cases h
        rename_i nk hv
        refine .tested ht ?_ ((testable_iff wf wt).mp (.inr hv))
        by_cases flat : ∀ u, s ≠ .option u
        · rw [TyN.peel.eq_2 _ flat] at nk
          exact .inr nk
        · exact .inl (by simpa using flat)
    · cases h
  · intro h
    cases h with
    | sure ht flat hk => simp [ht, flat, TyN.peel.eq_2 _ flat, hk]
    | tested ht uns htst =>
      rw [ite_eq_left ht]
      split
      · rename_i hk
        rw [ite_eq_right]
        intro flat
        rw [TyN.peel.eq_2 _ flat] at hk
        exact (uns.resolve_right (fun n => n hk)).elim fun u e => flat u e
      · rename_i nk
        rw [ite_eq_left (((testable_iff wf wt).mpr htst).resolve_left nk)]

/-! ## Reconstructing the conversion kind -/

private theorem keeps_peel (h : Keeps H Δ s t) :
    s.peel.1 = t.peel.1 ∧ Keeps H Δ s.peel.2 t.peel.2 := by
  induction s using TyN.peel.induct generalizing t with
  | case1 s ih =>
    obtain ⟨t, rfl, k⟩ := option_left h
    simpa only [TyN.peel, Nat.add_right_cancel_iff] using ih k
  | case2 s hs =>
    have ht : ∀ u, t ≠ .option u := by
      rintro u rfl
      obtain ⟨v, e, _⟩ := option_right h
      exact hs v e
    rw [TyN.peel.eq_2 _ hs, TyN.peel.eq_2 _ ht]
    exact ⟨rfl, h⟩

private theorem kept (v : s ≠ .void) (h : Keeps H Δ s t) : ∃ k, Conv H Δ o s t k := by
  by_cases e : s = t
  · subst t; exact ⟨_, .same v⟩
  · exact ⟨_, .upcast v e h⟩

namespace Conv

private theorem value (h : Conv H Δ o s t k) : s ≠ .void := by
  induction h with
  | same v | upcast v => exact v
  | widen _ w => cases w <;> simp
  | @option _ _ _ n _ _ _ _ _ _ _ _ _ ih =>
    cases n with
    | zero => exact ih
    | succ => simp [Ty.options]
  | toVariant _ h =>
    rintro rfl
    cases h with | native h => exact not_has_no rfl h
  | _ => simp

private theorem same_iff (h : Conv H Δ o s t k) : k = .same ↔ s = t := by
  constructor
  · rintro rfl
    cases h
    rfl
  · rintro rfl
    exact h.unique (.same h.value)

private theorem preserves_iff (h : Conv H Δ o s t k) : preserves k = true ↔ Keeps H Δ s t := by
  simp only [preserves, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (rfl | rfl)
    · cases h; exact .refl _
    · cases h with | upcast _ _ u => exact u
  · intro u
    by_cases e : k = .same
    · exact .inl e
    exact .inr (Decidable.byContradiction fun n => h.not_keeps e n u)

private theorem wrap (h : Conv H Δ o s t k) (p : preserves k = true) (n : Nat) :
    Conv H Δ o (Ty.options n s) (Ty.options n t) k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [preserves, Bool.or_eq_true, beq_iff_eq] at p
    rcases p with rfl | rfl
    · rw [Ty.options, Ty.options, (same_iff ih).mp rfl]
      exact .same (by simp)
    · have ne := mt ih.same_iff.mpr (by simp)
      exact .upcast (by simp [Ty.options]) (fun e => ne (TyN.option.inj e))
        (.option (ih.preserves_iff.mp rfl))

private theorem lift_layers {n m : Nat} (hs : ∀ u, s ≠ .option u) (ht : ∀ u, t ≠ .option u)
    (pos : 1 ≤ m) (le : n ≤ m) (r : t = .variant → s ≠ .variant → Has H Δ .notNil s ∨ n < m)
    (h : Conv H Δ o s t k) :
    Conv H Δ o (Ty.options n s) (Ty.options m t) (layers n m k) := by
  unfold layers
  simp only [Bool.and_eq_true, beq_iff_eq]
  split
  · rename_i a
    obtain ⟨rfl, p⟩ := a
    exact wrap h p n
  · rename_i no
    refine .option hs ht pos le r (fun u => no ?_) h
    have p := keeps_peel u
    rw [options_peel hs, options_peel ht] at p
    exact ⟨p.1, h.preserves_iff.mpr p.2⟩

private theorem lift_arms {a b e f : Ty} (x : Conv H Δ .side a b k) (y : Conv H Δ .side e f l) :
    Conv H Δ o (.result a e) (.result b f) (arms k l) := by
  classical
  simp only [arms, Bool.and_eq_true, beq_iff_eq, x.same_iff, y.same_iff, x.preserves_iff,
    y.preserves_iff]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact .same (by simp)
  · rename_i ne
    split
    · rename_i hk
      exact .upcast (by simp) (fun e => ne (TyN.result.inj e)) (.result hk.1 hk.2)
    · rename_i no
      refine .result (fun u => no ?_) x y
      obtain ⟨⟨_, _⟩, eq, h⟩ := result_left u
      cases eq
      exact h

private theorem lift_side {a b : Ty} (x : Conv H Δ .side a b k) : Conv H Δ o (.settled a) (.settled b) (side k) := by
  unfold side
  split
  · rename_i p
    by_cases e : k = .same
    · subst e; cases x; exact .same (by simp)
    · have up : k = .upcast := by simpa [preserves, e] using p
      subst up
      exact .upcast (by simp) (fun q => e (x.same_iff.mpr (TyN.settled.inj q))) (.settled (x.preserves_iff.mp p))
  · rename_i no
    refine .settled (fun u => no (x.preserves_iff.mpr ?_)) x
    obtain ⟨_, e, h⟩ := settled_left u
    cases e
    exact h

private theorem atom_sound (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s)
    (h : atom H Δ o s t = some k) : Conv H Δ o s t k := by
  unfold atom at h
  split at h
  · cases h
  rename_i v
  split at h
  · cases h; subst t; exact .same v
  rename_i ne
  split at h
  · cases h; exact .upcast v ne ((keeps_iff wf Δ s t).mp (by assumption))
  split at h
  · rename_i hw
    cases h
    obtain ⟨free, hw⟩ := Bool.and_eq_true_iff.mp hw
    exact .widen (by simpa using free) (widens_iff.mp hw)
  split at h
  · rename_i hv
    cases h
    obtain ⟨e, a⟩ := Bool.and_eq_true_iff.mp hv
    have := eq_of_beq e
    subst t
    exact .toVariant ne ((toHost_iff wf w).mp a)
  split at h
  · rename_i hb
    cases h
    cases (goesBare_iff wf w).mp hb with
    | array a => exact .toArray a
    | dict d => exact .toDict d
    | func f => exact .toCallable f
    | signal s => exact .toSignal s
  · cases h

private theorem atom_complete (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s)
    (opt : ∀ u, t ≠ .option u) (res : ∀ a e b f, s = .result a e → t = .result b f → False)
    (set : ∀ a b, s = .settled a → t = .settled b → False)
    (h : Conv H Δ o s t k) : (atom H Δ o s t).isSome = true := by
  classical
  simp only [atom, h.value, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, keeps_iff wf, widens_iff,
    toHost_iff wf w, goesBare_iff wf w]
  split
  · rfl
  rename_i ne
  split
  · rfl
  rename_i nk
  split
  · rfl
  rename_i nw
  split
  · rfl
  rename_i nv
  split
  · rfl
  rename_i nb
  cases h with
  | same => exact (ne rfl).elim
  | upcast _ _ u => exact (nk u).elim
  | widen free x => exact (nw ⟨free, x⟩).elim
  | @option _ _ _ _ m _ _ _ pos =>
    cases m with
    | zero => omega
    | succ => exact (opt _ rfl).elim
  | result => exact (res _ _ _ _ rfl rfl).elim
  | settled => exact (set _ _ rfl rfl).elim
  | toVariant _ x => exact (nv ⟨rfl, x⟩).elim
  | toArray x => exact (nb (.array x)).elim
  | toDict x => exact (nb (.dict x)).elim
  | toCallable x => exact (nb (.func x)).elim
  | toSignal x => exact (nb (.signal x)).elim

private theorem sound (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s)
    (h : conv H Δ o s t = some k) : Conv H Δ o s t k := by
  induction o, s, t using conv.induct H Δ generalizing k with
  | case1 o s b n m check ih =>
    rw [conv, ite_eq_left check, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, room_iff wf (peeled w)] at check
    have step := lift_layers (options_of_peel s).2 (options_of_peel b).2 (Nat.succ_pos _)
      check.1 check.2 (ih (peeled w) hl)
    rw [Ty.options, ← (options_of_peel s).1, ← (options_of_peel b).1] at step
    exact step
  | case2 o s b n m check => rw [conv, ite_eq_right check] at h; cases h
  | case3 o a e b f iha ihe =>
    cases w (by simp) with
    | result wa we =>
      rw [conv] at h
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨k, hk, l, hl, rfl⟩ := h
      exact lift_arms (iha (fun _ => wa) hk) (ihe (fun _ => we) hl)
  | case4 o a =>
    rw [conv, ite_eq_left rfl] at h
    cases h
    exact .same (by simp)
  | case5 o a b ne iha =>
    cases w (by simp) with
    | settled wa =>
      rw [conv, ite_eq_right ne, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      exact lift_side (iha wa hk)
  | case6 o s t opt res set =>
    rw [conv.eq_4 _ _ _ _ _ opt res set] at h
    exact atom_sound wf w h

private theorem keeps_variant (u : Keeps H Δ s .variant) : s = .variant := by
  cases u with
  | sub h => exact h.tail.resolve_right id

private theorem option_inputs (w : ShapedTy H Δ s) (h : Conv H Δ o s t k)
    (pos : 1 ≤ t.peel.1) :
    s.peel.1 ≤ t.peel.1 ∧
    (t.peel.2 = .variant → s.peel.2 ≠ .variant → Has H Δ .notNil s.peel.2 ∨ s.peel.1 < t.peel.1) ∧
    ∃ l, Conv H Δ o s.peel.2 t.peel.2 l := by
  by_cases u : Keeps H Δ s t
  · obtain ⟨e, inner⟩ := keeps_peel u
    rw [(options_of_peel s).1] at w
    refine ⟨Nat.le_of_eq e, fun v n => ?_, kept (nonvoid (unoptions w)) inner⟩
    rw [v] at inner
    exact absurd (keeps_variant inner) n
  cases h with
  | same => exact (u (.refl _)).elim
  | upcast _ _ h => exact (u h).elim
  | @option _ _ _ _ _ _ hs ht _ le r _ c =>
    rw [options_peel hs, options_peel ht]
    exact ⟨le, r, _, c⟩
  | widen _ x => cases x <;> contradiction
  | _ => contradiction

private theorem result_inputs {a b e f : Ty} (wa : ShapedTy H Δ a) (we : ShapedTy H Δ e)
    (h : Conv H Δ o (.result a e) (.result b f) k) :
    (∃ k, Conv H Δ .side a b k) ∧ (∃ l, Conv H Δ .side e f l) := by
  by_cases u : Keeps H Δ (.result a e) (.result b f)
  · obtain ⟨⟨_, _⟩, eq, x, y⟩ := result_left u
    cases eq
    exact ⟨kept (nonvoid wa) x, kept (nonvoid we) y⟩
  generalize ea : TyN.result a e = s at h u
  generalize eb : TyN.result b f = t at h u
  cases h with
  | same => exact (u (.refl _)).elim
  | upcast _ _ h => exact (u h).elim
  | result _ x y => cases ea; cases eb; exact ⟨⟨_, x⟩, ⟨_, y⟩⟩
  | @option _ _ _ _ m _ _ _ pos => cases m with
    | zero => omega
    | succ => cases eb
  | widen _ x => cases x <;> cases eb
  | _ => cases eb

private theorem settled_input {a b : Ty} (ne : a ≠ b)
    (h : Conv H Δ o (.settled a) (.settled b) k) : ∃ k, Conv H Δ .side a b k := by
  by_cases u : Keeps H Δ (.settled a) (.settled b)
  · obtain ⟨_, eq, x⟩ := settled_left u
    cases eq
    exact kept (fun e => ne (by subst e; exact (fixed_left rfl x).symm)) x
  generalize ea : TyN.settled a = s at h u
  generalize eb : TyN.settled b = t at h u
  cases h with
  | same => exact (u (.refl _)).elim
  | upcast _ _ h => exact (u h).elim
  | settled _ x => cases ea; cases eb; exact ⟨_, x⟩
  | @option _ _ _ _ m _ _ _ pos => cases m with
    | zero => omega
    | succ => cases eb
  | widen _ x => cases x <;> cases eb
  | _ => cases eb

private theorem complete (wf : Shaped H) (w : s ≠ .void → ShapedTy H Δ s)
    (h : Conv H Δ o s t k) : (conv H Δ o s t).isSome = true := by
  induction o, s, t using conv.induct H Δ generalizing k with
  | case1 o s b n m check ih =>
    rw [conv, ite_eq_left check, Option.isSome_map]
    obtain ⟨_, _, _, c⟩ := option_inputs (w h.value) h (Nat.succ_pos _)
    exact ih (peeled w) c
  | case2 o s b n m check =>
    obtain ⟨le, r, _⟩ := option_inputs (w h.value) h (Nat.succ_pos _)
    exact (check (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true le, (room_iff wf (peeled w)).mpr r⟩)).elim
  | case3 o a e b f iha ihe =>
    cases w h.value with
    | result wa we =>
      obtain ⟨⟨_, ca⟩, ⟨_, ce⟩⟩ := result_inputs wa we h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (iha (fun _ => wa) ca)
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (ihe (fun _ => we) ce)
      rw [conv, hk, hl]
      rfl
  | case4 o a => rw [conv, ite_eq_left rfl]; rfl
  | case5 o a b ne iha =>
    cases w h.value with
    | settled wa =>
      rw [conv, ite_eq_right ne, Option.isSome_map]
      obtain ⟨_, c⟩ := settled_input ne h
      exact iha wa c
  | case6 o s t opt res set =>
    rw [conv.eq_4 _ _ _ _ _ opt res set]
    exact atom_complete wf w opt res set h

end Conv

theorem conv_iff (wf : Shaped H) (Δ : Env) (o : Origin) (s t : Ty) (k : ConvKind)
    (w : s ≠ .void → ShapedTy H Δ s) :
    conv H Δ o s t = some k ↔ Conv H Δ o s t k := by
  refine ⟨Conv.sound wf w, fun h => ?_⟩
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.mp (Conv.complete wf w h)
  rw [e, h.unique (Conv.sound wf w e)]

/-! ## Substitution in generic bodies (§2.7.3) -/

variable {Δ' : Env} {σ : Subst Unit}

private theorem ToHost.subst (wf : Shaped H) (hσ : Meets H Δ Δ' σ) (w : ShapedTy H Δ s)
    (h : ToHost H Δ o s) : ToHost H Δ' o (s.subst σ) := by
  have params {ps : List Ty} (w : ShapedTy H Δ (.signal () ps))
      (p : ∀ t ∈ ps, Has H Δ .native t) :
      ∀ t ∈ ps.map (Ty.subst σ), Has H Δ' .native t := by
    cases w with
    | signal ws =>
      intro t m
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp m
      exact (p u mu).subst wf hσ (ws u mu)
  cases h with
  | native h => exact .native (h.subst wf hσ w)
  | signal a p => rw [subst_signal]; exact .signal a (params w p)
  | nullable a p =>
    cases w with
    | option w => rw [subst_option, subst_signal]; exact .nullable a (params w p)

private theorem ToHost.converts (h : ToHost H Δ o s) : ∃ k, Conv H Δ o s .variant k := by
  by_cases e : s = .variant
  · subst s; exact ⟨_, .same (by simp)⟩
  · exact ⟨_, .toVariant e h⟩

namespace Conv

variable {n m : Nat}

/-- A preserving conversion may gain layers on substitution, equally on both sides. -/
private theorem layers_kept (w : ShapedTy H Δ s) (u : Keeps H Δ s t) (pos : 1 ≤ m) (le : n ≤ m) :
    ∃ k, Conv H Δ o (Ty.options n s) (Ty.options m t) k := by
  obtain ⟨e, inner⟩ := keeps_peel u
  have ws := (options_of_peel s).1
  have wt := (options_of_peel t).1
  rw [ws] at w
  obtain ⟨k, c⟩ := kept (o := o) (nonvoid (unoptions w)) inner
  rw [ws, wt, options_add, options_add]
  refine ⟨_, lift_layers (options_of_peel s).2 (options_of_peel t).2 (by omega) (by omega)
    (fun v ne => ?_) c⟩
  rw [v] at inner
  exact absurd (keeps_variant inner) ne

/-- A native instance `U?` brings a layer, and the target has room for it. Its
payload crosses without using NIL, so it brings no second one. -/
private theorem layers_host (h : ToHost H Δ o s) (r : Has H Δ .notNil s ∨ n < m)
    (pos : 1 ≤ m) (le : n ≤ m) :
    ∃ k, Conv H Δ o (Ty.options n s) (Ty.options m .variant) k := by
  by_cases flat : ∀ u, s ≠ .option u
  · obtain ⟨_, c⟩ := h.converts
    exact ⟨_, lift_layers flat (by simp) pos le (fun _ _ => r) c⟩
  obtain ⟨u, rfl⟩ : ∃ u, s = .option u := by simpa using flat
  have z := r.resolve_left (not_has_no rfl)
  have inner : ToHost H Δ o u ∧ Has H Δ .notNil u := by
    cases h with
    | native h => exact ⟨.native (has_part h rfl (.head _)), has_part h rfl (.tail _ (.head _))⟩
    | nullable a ps => exact ⟨.signal a ps, has_yes (by simp) rfl⟩
  obtain ⟨_, c⟩ := inner.1.converts
  have hu : ∀ v, u ≠ .option v := by
    rintro v rfl
    exact not_has_no rfl inner.2
  have more : Ty.options n (.option u) = Ty.options (n + 1) u := options_add n 1 u
  exact ⟨_, more ▸ lift_layers hu (by simp) pos z (fun _ _ => .inl inner.2) c⟩

private theorem layers_subst (wf : Shaped H) (hσ : Meets H Δ Δ' σ) (fill : Fills H Δ Δ' σ)
    (w : ShapedTy H Δ s) (ht : ∀ u, t ≠ .option u) (pos : 1 ≤ m) (le : n ≤ m)
    (r : t = .variant → s ≠ .variant → Has H Δ .notNil s ∨ n < m) (c : Conv H Δ o s t k)
    (inst : Conv H Δ' o (s.subst σ) (t.subst σ) l) :
    ∃ k', Conv H Δ' o (Ty.options n (s.subst σ)) (Ty.options m (t.subst σ)) k' := by
  by_cases u : Keeps H Δ s t
  · exact layers_kept (w.subst fill) (u.subst wf hσ) pos le
  have fixed (a : ∀ v, s.subst σ ≠ .option v) (b : ∀ v, t.subst σ ≠ .option v)
      (v : t.subst σ ≠ .variant) :
      ∃ k', Conv H Δ' o (Ty.options n (s.subst σ)) (Ty.options m (t.subst σ)) k' :=
    ⟨_, lift_layers a b pos le (fun e => (v e).elim) inst⟩
  cases c with
  | same => exact (u (.refl _)).elim
  | upcast _ _ h => exact (u h).elim
  | @option _ _ _ _ m' _ _ _ pos' =>
    cases m' with
    | zero => omega
    | succ => exact (ht _ rfl).elim
  | toVariant ne h =>
    exact layers_host (h.subst wf hσ w) ((r rfl ne).imp_left (Has.subst wf hσ w)) pos le
  | widen _ x => cases x <;> apply fixed <;> simp
  | @toCallable _ _ _ _ rest =>
    apply fixed
    · cases rest <;> simp [subst_func, Ty.mkFunc]
    · simp
    · simp
  | _ => apply fixed <;> simp

end Conv

/-- Instantiation preserves the conversion, though its rule may change. -/
theorem Conv.subst (wf : Shaped H) (hσ : Meets H Δ Δ' σ) (fill : Fills H Δ Δ' σ)
    (w : ShapedTy H Δ s) (h : Conv H Δ o s t k) :
    ∃ k', Conv H Δ' o (s.subst σ) (t.subst σ) k' := by
  induction h with
  | same => exact ⟨_, .same (nonvoid (w.subst fill))⟩
  | upcast _ _ h => exact kept (nonvoid (w.subst fill)) (h.subst wf hσ)
  | widen free x =>
    cases x <;> simp only [subst_builtin, subst_enum] <;>
      exact ⟨_, .widen free (by constructor <;> assumption)⟩
  | option _ ht pos le r _ c ih =>
    rw [options_subst, options_subst]
    have ws := unoptions w
    obtain ⟨_, inst⟩ := ih ws
    exact layers_subst wf hσ fill ws ht pos le r c inst
  | result _ _ _ iha ihe =>
    cases w with
    | result wa we =>
      obtain ⟨_, a⟩ := iha wa
      obtain ⟨_, e⟩ := ihe we
      exact ⟨_, lift_arms a e⟩
  | settled _ c iha =>
    cases w with
    | settled wa =>
      obtain ⟨_, a⟩ := iha (wa c.value)
      exact ⟨_, lift_side a⟩
  | toVariant _ h => exact (h.subst wf hσ w).converts
  | toArray h => exact ⟨_, .toArray (h.subst wf hσ w)⟩
  | toDict h => exact ⟨_, .toDict (h.subst wf hσ w)⟩
  | toCallable h =>
    have h' := h.subst wf hσ w
    rw [subst_func] at h' ⊢
    obtain ⟨_, e⟩ := mkFunc_eq _ _ _ _ _
    rw [e] at h' ⊢
    exact ⟨_, .toCallable h'⟩
  | toSignal h =>
    have h' := h.subst wf hσ w
    rw [subst_signal] at h' ⊢
    exact ⟨_, .toSignal h'⟩

end Types
