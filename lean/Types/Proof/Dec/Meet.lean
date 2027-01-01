module

public import Types.Dec.Meet
public import Types.Proof.Conv
public import Types.Proof.Bounds
public import Types.Proof.Dec.Order
public import Types.Proof.Dec.Cap
public import Types.Proof.Dec.Finite
import all Types.Spec.Assign
import all Types.Spec.Meet
import all Types.Dec.Meet

public section

namespace Types

variable {H : Hier} {Δ : Env}

theorem Env.canBuild_iff (Δ : Env) (p : TypeParamId) :
    Δ.canBuild p = true ↔ Δ.builds p := by
  simp [canBuild, builds, Option.any_eq_true, or_assoc]

theorem satisfies_iff (wf : Shaped H) (Δ : Env) (ps : List TypeParam) (args : List Ty)
    (w : ∀ a ∈ args, ShapedTy H Δ a) :
    satisfies H Δ ps args = true ↔ Satisfies H Δ ps args := by
  simp only [satisfies, Satisfies, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Prod.forall,
    Bool.or_eq_true, bne_iff_ne, sub_iff wf]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun a =>
    forall_congr' fun m => ?_
  have wa := w a (List.of_mem_zip m).2
  have e : (fun p => Δ.canBuild p = true) = Δ.builds :=
    funext fun p => propext (Δ.canBuild_iff p)
  apply and_congr Iff.rfl
  simp only [has_iff wf wa, finite_iff H wf Δ _ a wa, e, Decidable.or_iff_not_imp_left,
    Decidable.not_not]
  constructor
  · intro h
    exact ⟨fun c hc => (h c hc).1, fun d => (h .default d).2 rfl⟩
  · rintro ⟨h, d⟩ c hc
    exact ⟨h c hc, fun eq => d (eq ▸ hc)⟩

/-- What is asked of a value on its way to the host. -/
def Facet.ofForm : Facet → Prop
  | .native | .elem | .key | .object | .notNil => True
  | _ => False

private theorem asks_form (H : Hier) {P : Facet} (f : P.ofForm) (t : Ty) :
    (∀ ps args tys, H.asks P t ≠ .fields ps args tys) ∧ ∀ ps, H.asks P t = .parts ps → ∀ q ∈ ps, q.1.ofForm := by
  have ok {b : Bool} : (∀ ps args tys, ask b ≠ .fields ps args tys) ∧ ∀ ps, ask b = .parts ps → ∀ q ∈ ps, q.1.ofForm := by
    unfold ask yes; split <;> simp <;> rintro _ rfl <;> simp
  cases P <;> first | exact f.elim | skip
  all_goals
    cases t <;> simp only [Hier.asks] <;>
      first
      | exact ok
      | (rename_i a _ _ _ _; cases a <;> simp [yes, funcParts, Facet.ofForm] <;> grind [Facet.ofForm])
      | (simp [yes]; done)
      | (refine ⟨by simp, ?_⟩; intro ps e; cases e; simp [Facet.ofForm])

theorem hasForm_iff (H : Hier) (Δ : Env) {P : Facet} (f : P.ofForm) (t : Ty) : hasForm H Δ P t = true ↔ Has H Δ P t := by
  induction h : Capability.cost t using Nat.strongRecOn generalizing P t with
  | _ n ih =>
    subst h
    by_cases p : ∃ p, t = .param p
    · obtain ⟨p, rfl⟩ := p
      rw [hasForm, has_param]
      simp [Option.any_eq_true]
    have np : ∀ q, t ≠ .param q := fun q e => p ⟨q, e⟩
    have forms := asks_form H f t
    have small := Capability.asks_cost H P t
    rw [hasForm.eq_2 _ _ _ _ np]
    split
    · rename_i ps e
      rw [e] at small
      have each (q : Facet × Ty) (m : q ∈ ps) := ih _ (Nat.lt_of_le_of_lt (Capability.cost_mem (List.mem_map_of_mem m)) small) (forms.2 _ e q m) q.2 rfl
      simp only [List.all_eq_true, List.mem_attach, forall_const, Subtype.forall]
      exact ⟨fun h => has_of_parts np e fun Q u m => (each (Q, u) m).mp (h (Q, u) m), fun h q m => (each q m).mpr (has_part h e m)⟩
    · rename_i other
      cases e : H.asks P t with
      | no => simp [not_has_no e]
      | parts ps => exact absurd e (other ps)
      | fields ps args tys => exact absurd e (forms.1 _ _ _)

theorem object_kind {t : Ty} (h : IsObject Δ t) : Δ.hostKind t = .object := by
  cases t <;> first | rfl | exact h.elim | skip
  obtain ⟨b, e, n⟩ := h
  simp [Env.hostKind, e, n]

/-- Going up unchanged keeps the kind. -/
theorem Keeps.kind {s t : Ty} (h : Keeps H Δ s t) : Δ.hostKind s = Δ.hostKind t := by
  induction h with
  | sub h =>
    rcases h.head with e | o
    · rw [e]
    · rcases h.tail with e | o'
      · rw [e]
      · rw [object_kind o, object_kind o']
  | option _ ih => exact ih
  | _ => rfl

theorem inside_flat {t : Ty} (n : ∀ u, t ≠ .option u) : t.inside = t := by
  cases t <;> first | rfl | exact absurd rfl (n _)

theorem Keeps.inside {s t : Ty} (h : Keeps H Δ s t) : Keeps H Δ s.inside t.inside := by
  by_cases o : ∃ u, s = .option u
  · obtain ⟨u, rfl⟩ := o
    obtain ⟨v, rfl, k⟩ := option_left h
    exact k
  · by_cases o' : ∃ u, t = .option u
    · obtain ⟨u, rfl⟩ := o'
      obtain ⟨v, rfl, _⟩ := option_right h
      exact absurd ⟨v, rfl⟩ o
    · rwa [inside_flat fun u e => o ⟨u, e⟩, inside_flat fun u e => o' ⟨u, e⟩]

/-- What crosses has at most one layer, and then neither a second nor a
`Variant` in it. -/
theorem crosses_inside {t : Ty} (h : Has H Δ .native t) : Has H Δ .native t.inside ∧ (∀ u, t.inside ≠ .option u) ∧
    ((∀ u, t ≠ .option u) ∨ t = .option t.inside ∧ t.inside ≠ .variant) := by
  by_cases o : ∃ u, t = .option u
  · obtain ⟨u, rfl⟩ := o
    have n := has_part h rfl (.tail _ (.head _))
    exact ⟨has_part h rfl (.head _), by rintro v rfl; exact not_has_no rfl n, .inr ⟨rfl, by rintro rfl; exact not_has_no rfl n⟩⟩
  · have n : ∀ u, t ≠ .option u := fun u e => o ⟨u, e⟩
    rw [inside_flat n]
    exact ⟨h, n, .inl n⟩

theorem inside_options {n : Nat} {s : Ty} (hs : ∀ u, s ≠ .option u) (h : Has H Δ .native (Ty.options n s)) :
    n ≤ 1 ∧ (Ty.options n s).inside = s := by
  match n with
  | 0 => exact ⟨by omega, inside_flat hs⟩
  | 1 => exact ⟨by omega, rfl⟩
  | n + 2 => exact ((crosses_inside h).2.1 _ rfl).elim

/-- What `Stays` comes down to: the target is a `Variant`, or inside a layer says
no more than the kind, or is above the source there. -/
theorem Stays.within {s t : Ty} (h : Stays H Δ s t) :
    t = .variant ∨ (∃ b, t.inside = .builtin b) ∨ Keeps H Δ s.inside t.inside := by
  obtain ⟨⟨k, c⟩, ns, nt, _⟩ := h
  by_cases hk : Keeps H Δ s t
  · exact .inr (.inr hk.inside)
  cases c with
  | same => exact (hk (.refl _)).elim
  | upcast _ _ k => exact (hk k).elim
  | widen _ w => cases w <;> exact .inr (.inl ⟨_, rfl⟩)
  | toVariant => exact .inl rfl
  | toArray | toDict | toCallable | toSignal => exact .inr (.inl ⟨_, rfl⟩)
  | result | settled => exact absurd ns (not_has_no rfl)
  | @option _ s t n m _ hs ht pos _ _ c =>
    obtain ⟨m1, et⟩ := inside_options ht nt
    obtain rfl : m = 1 := by omega
    obtain ⟨_, es⟩ := inside_options hs ns
    have ns' := (crosses_inside ns).1
    rw [es] at ns'
    rw [es, et]
    by_cases hk : Keeps H Δ s t
    · exact .inr (.inr hk)
    cases c with
    | same => exact (hk (.refl _)).elim
    | upcast _ _ k => exact (hk k).elim
    | widen _ w => cases w <;> exact .inr (.inl ⟨_, rfl⟩)
    | toVariant => exact ((crosses_inside nt).2.2.elim (fun n => (n _ rfl).elim) fun n => (n.2 rfl).elim)
    | toArray | toDict | toCallable | toSignal => exact .inr (.inl ⟨_, rfl⟩)
    | result | settled => exact absurd ns' (not_has_no rfl)
    | @option _ _ _ _ m _ _ _ pos =>
      cases m with
      | zero => omega
      | succ => exact (ht _ rfl).elim

private theorem crosses_nonvoid {t : Ty} (h : Has H Δ .native t) : t ≠ .void := by rintro rfl; exact not_has_no rfl h

/-- Where no layer is in the way, one kind on both sides makes the assignment. -/
private theorem assign_kind {a t : Ty} (na : Has H Δ .native a) (fa : ∀ u, a ≠ .option u)
    (h : stays.within H Δ a t = true) (wf : Shaped H) : (∃ k, Conv H Δ {} a t k) ∧ Δ.hostKind a = Δ.hostKind t := by
  by_cases b : ∃ b, t = .builtin b
  · obtain ⟨b, rfl⟩ := b
    replace h : Δ.hostKind a = .kind b := by simpa [stays.within] using h
    refine ⟨?_, h⟩
    cases a with
    | builtin b' => cases h; exact ⟨_, .same (by simp)⟩
    | enum_ e as =>
      cases h
      refine ⟨_, .widen rfl (.enumInt ?_)⟩
      by_cases p : H.isPlainEnum e = true
      · exact p
      · exact (not_has_no (by simp [Hier.asks, ask, p]) na).elim
    | array => cases h; exact ⟨_, .toArray na⟩
    | dict => cases h; exact ⟨_, .toDict na⟩
    | func => cases h; exact ⟨_, .toCallable na⟩
    | signal => exact (not_has_no rfl na).elim
    | option => exact (fa _ rfl).elim
    | param p => simp only [Env.hostKind] at h; split at h <;> cases h
    | _ => cases h
  · have k : Keeps H Δ a t := by
      refine (keeps_iff wf Δ a t).mp ?_
      unfold stays.within at h
      split at h
      · exact (b ⟨_, rfl⟩).elim
      · exact h
    refine ⟨?_, k.kind⟩
    by_cases e : a = t
    · subst e; exact ⟨_, .same (crosses_nonvoid na)⟩
    · exact ⟨_, .upcast (crosses_nonvoid na) e k⟩

private theorem within_of (wf : Shaped H) {a t : Ty} (h : (∃ b, t = .builtin b) ∨ Keeps H Δ a t) (e : Δ.hostKind a = Δ.hostKind t) :
    stays.within H Δ a t = true := by
  unfold stays.within
  split
  · rw [e]; simp [Env.hostKind]
  · rename_i n
    exact (keeps_iff wf Δ a t).mpr (h.resolve_left fun ⟨b, e⟩ => n b e)

theorem stays_iff (wf : Shaped H) (Δ : Env) (s t : Ty) : stays H Δ s t = true ↔ Stays H Δ s t := by
  simp only [stays, Bool.and_eq_true, hasForm_iff H Δ (P := .native) trivial]
  constructor
  · rintro ⟨⟨ns, nt⟩, h⟩
    refine ⟨?_, ns, nt, ?_⟩ <;> split at h
    · by_cases e : s = .variant
      · subst e; exact ⟨_, .same (by simp)⟩
      · exact ⟨_, .toVariant e (.native ns)⟩
    · rename_i t
      obtain ⟨na, fa, la⟩ := crosses_inside ns
      obtain ⟨_, ft, _⟩ := crosses_inside nt
      obtain ⟨k, c⟩ := (assign_kind na fa h wf).1
      by_cases hk : Keeps H Δ s (.option t)
      · by_cases e : s = .option t
        · subst e; exact ⟨_, .same (by simp)⟩
        · exact ⟨_, .upcast (crosses_nonvoid ns) e hk⟩
      rcases la with flat | ⟨e, _⟩
      · rw [inside_flat flat] at c
        exact ⟨_, .option (n := 0) (m := 1) flat ft (Nat.le_refl _) (.inl (Nat.zero_le _)) hk c⟩
      · rw [e] at hk ⊢
        exact ⟨_, .option (n := 1) (m := 1) fa ft (Nat.le_refl _) (.inl (Nat.le_refl _)) hk c⟩
    · obtain ⟨e, h⟩ := Bool.and_eq_true_iff.mp h
      have e := eq_of_beq e
      have flat := (crosses_inside ns).2.1
      rw [e] at flat
      exact (assign_kind ns flat h wf).1
    · exact .inl rfl
    · rename_i t
      obtain ⟨na, fa, la⟩ := crosses_inside ns
      have k := (assign_kind na fa h wf).2
      rcases la with flat | ⟨e, _⟩
      · rw [inside_flat flat] at k; exact .inr k
      · rw [e]; exact .inr k
    · obtain ⟨e, h⟩ := Bool.and_eq_true_iff.mp h
      have e := eq_of_beq e
      have flat := (crosses_inside ns).2.1
      rw [e] at flat
      exact .inr (assign_kind ns flat h wf).2
  · intro h
    refine ⟨⟨h.2.1, h.2.2.1⟩, ?_⟩
    have w := h.within
    obtain ⟨⟨k, c⟩, ns, nt, e⟩ := h
    have kind_in {u : Ty} (n : Has H Δ .native u) : Δ.hostKind u.inside = Δ.hostKind u := by
      cases u <;> rfl
    split
    · rfl
    · rename_i t
      have nv : t ≠ .variant := (crosses_inside nt).2.2.elim (fun n => (n _ rfl).elim) (·.2)
      have na : Δ.hostKind (.option t) ≠ .any := by
        have flat := (crosses_inside nt).2.1
        intro a
        cases t <;> first | exact nv rfl | exact flat _ rfl | (cases a; done) | (simp only [Env.hostKind] at a; split at a <;> cases a)
      exact within_of wf (w.resolve_left (by simp)) ((kind_in ns).trans (e.resolve_left na))
    · rename_i nv no
      have ft : t.inside = t := inside_flat no
      have na : Δ.hostKind t ≠ .any := by
        intro a
        cases t <;> first | exact nv rfl | exact no _ rfl | (cases a; done) | (simp only [Env.hostKind] at a; split at a <;> cases a)
      have flat : ∀ u, s ≠ .option u := by
        intro u o
        cases c with
        | same => exact no _ o
        | upcast _ _ k => subst o; obtain ⟨v, rfl, _⟩ := option_left k; exact no _ rfl
        | widen _ w => cases w <;> cases o
        | @option _ _ _ _ m _ _ _ pos => cases m with
          | zero => omega
          | succ => exact no _ rfl
        | toVariant => exact nv rfl
        | _ => cases o
      rw [inside_flat flat]
      rw [inside_flat flat, ft] at w
      exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, within_of wf (w.resolve_left nv) (e.resolve_left na)⟩

theorem enters_iff (wf : Shaped H) (Δ : Env) (s t : Ty) : enters H Δ s t = true ↔ Enters H Δ s t := by
  rw [enters, Enters, Bool.or_eq_true, keeps_iff wf, stays_iff wf]

theorem stands_iff (wf : Shaped H) (Δ : Env) (F G : FuncSig) : stands H Δ F G = true ↔ Stands H Δ F G := by
  simp only [stands, Stands, Bool.and_eq_true, beq_iff_eq, FuncSig.covers_iff, enters_iff wf, List.all_eq_true, List.mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ⟨fun h i p' p e' e => ?_, fun h i _ => ?_⟩
  · have tail {s : FuncSig} {j k : Nat} (hj : s.req.length + s.opt.length ≤ j) (hk : s.req.length + s.opt.length ≤ k) : s.at j = s.at k := by
      rw [s.at_ge j hj, s.at_ge k hk]
    by_cases l : i < max (F.req.length + F.opt.length) (G.req.length + G.opt.length) + 1
    · have := h i l
      rw [e', e] at this
      exact (enters_iff wf ..).mp this
    · have := h _ (Nat.lt_succ_self _)
      rw [← tail (k := i) (Nat.le_max_right _ _) (by omega) (s := G), ← tail (k := i) (Nat.le_max_left _ _) (by omega) (s := F)] at *
      rw [e', e] at this
      exact (enters_iff wf ..).mp this
  · split
    · rename_i p' p e' e
      exact (enters_iff wf ..).mpr (h i p' p e' e)
    · rfl

theorem replaces_iff (wf : Shaped H) (Δ : Env) (F G : MethodSig) :
    replaces H Δ F G = true ↔ Replaces H Δ F G := by
  unfold replaces Replaces
  rw [Bool.and_eq_true, satisfies_iff wf, stands_iff wf]
  intro a m
  obtain ⟨p, h, rfl⟩ := List.mem_map.mp m
  apply ShapedTy.param
  simp only [Env.bound?, Option.isSome_map, List.find?_isSome, beq_iff_eq]
  exact ⟨p, List.mem_append_left _ h, rfl⟩

theorem fulfils_iff (wf : Shaped H) (Δ : Env) (m r : MemberKind) :
    fulfils H Δ m r = true ↔ Fulfils H Δ m r := by
  unfold fulfils Fulfils
  split <;> simp [replaces_iff wf, keeps_iff wf, Option.any_eq_true]

namespace Meet

variable {s t : Ty}

private def Closed (H : Hier) (Δ : Env) (seen : List Ty) : Prop :=
  ∀ a ∈ seen, ∀ u : Upper, Sub H Δ a u.ty → u.ty ∈ seen

private def Visited (H : Hier) (Δ : Env) (seen done : List Ty) (P : Ty → Prop) : Prop :=
  Closed H Δ done ∧ seen ⊆ done ∧ ∀ u : Upper, u.ty ∈ done ↔ u.ty ∈ seen ∨ P u.ty

private theorem visit_all {f : Ty → List Ty → List Ty} {xs : List Ty}
    (each : ∀ x ∈ xs, ∀ seen, Closed H Δ seen → Visited H Δ seen (f x seen) (Sub H Δ x))
    {seen : List Ty} (c : Closed H Δ seen) :
    Visited H Δ seen (xs.foldr f seen) (fun t => ∃ x ∈ xs, Sub H Δ x t) := by
  induction xs generalizing seen with
  | nil => exact ⟨c, List.Subset.refl _, by simp⟩
  | cons x xs ih =>
    obtain ⟨c', m, e⟩ := ih (fun y hy => each y (.tail _ hy)) c
    obtain ⟨c'', m', e'⟩ := each x (.head _) _ c'
    exact ⟨c'', m.trans m', fun u => by rw [List.foldr_cons, e', e]; simp [or_comm, or_left_comm]⟩

private theorem to_upper (s : Ty) (u : Upper) :
    Sub H Δ s u.ty ↔ s = u.ty ∨ ∃ x ∈ upsOf H Δ s, Sub H Δ x u.ty := by
  rw [Sub.step]
  cases u <;> simp [Upper.ty, ClassApp.ty, IfaceApp.ty]

private theorem visit_self {seen done : List Ty}
    (k : Visited H Δ seen done (fun t => ∃ x ∈ upsOf H Δ s, Sub H Δ x t)) :
    Visited H Δ seen (s :: done) (Sub H Δ s) := by
  have eq (u : Upper) : u.ty ∈ s :: done ↔ u.ty ∈ seen ∨ Sub H Δ s u.ty := by
    rw [List.mem_cons, k.2.2, to_upper]
    simp only [eq_comm (a := s), or_left_comm]
  refine ⟨?_, fun _ m => .tail _ (k.2.1 m), eq⟩
  intro a m u h
  rcases List.mem_cons.mp m with rfl | ma
  · exact (eq _).mpr (.inr h)
  · exact .tail _ (k.1 _ ma _ h)

private theorem up_zero (h : Up H Δ s t) : Ty.wraps t = 0 := by
  cases h with
  | param _ _ => rename_i u _ _; cases u <;> rfl
  | _ => rfl

private theorem climb_spec (wf : Shaped H) (n : Nat) (z : Ty.wraps s = 0) (l : H.height s ≤ n)
    (seen : List Ty) (c : Closed H Δ seen) :
    Visited H Δ seen (climb H Δ n s seen) (Sub H Δ s) := by
  induction n generalizing s seen with
  | zero =>
    rw [climb]
    split
    · rename_i m
      exact ⟨c, List.Subset.refl _, fun u => (or_iff_left_of_imp (c s m u)).symm⟩
    · apply visit_self
      have empty : upsOf H Δ s = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro t h
        have := (mem_ups.mp h).lower wf
        unfold Hier.Lower at this
        omega
      exact ⟨c, List.Subset.refl _, by simp [empty]⟩
  | succ n ih =>
    rw [climb]
    split
    · rename_i m
      exact ⟨c, List.Subset.refl _, fun u => (or_iff_left_of_imp (c s m u)).symm⟩
    · refine visit_self (visit_all (fun t ht => ih (up_zero (mem_ups.mp ht)) ?_) c)
      have := (mem_ups.mp ht).lower wf
      unfold Hier.Lower at this
      omega

private theorem asUpper_iff (t : Ty) (u : Upper) : asUpper t = some u ↔ t = u.ty := by
  cases u with
  | cls a | iface a => cases a; cases t <;> simp [asUpper, Upper.ty, ClassApp.ty, IfaceApp.ty]

theorem mem_above (wf : Shaped H) (s : Ty) (u : Upper) :
    u ∈ above H Δ s ↔ Sub H Δ s u.ty := by
  have v := visit_self (s := s) (visit_all (H := H) (Δ := Δ) (seen := [])
    (f := fun t => climb H Δ (H.height t) t)
    (fun _ h => climb_spec wf _ (up_zero (mem_ups.mp h)) (Nat.le_refl _)) (by simp [Closed]))
  simp only [above, List.mem_filterMap, asUpper_iff, exists_eq_right, v.2.2,
    List.not_mem_nil, false_or]

theorem bases_iff (wf : Shaped H) (s t : Ty) :
    bases H Δ (above H Δ s) (above H Δ t) = true ↔ BasesMeet H Δ s t := by
  simp only [bases, List.all_eq_true, mem_above wf]
  constructor
  · intro h
    constructor
    · intro m as n bs a b
      simpa only [aligned, Bool.or_eq_true, sub_iff wf, OnOneChain, Upper.ty, ClassApp.ty] using
        h (.cls ⟨.engine m, as⟩) a (.cls ⟨.engine n, bs⟩) b
    · intro m as n bs a b
      simpa only [aligned, Bool.or_eq_true, sub_iff wf, OnOneChain, Upper.ty, ClassApp.ty] using
        h (.cls ⟨.script m, as⟩) a (.cls ⟨.script n, bs⟩) b
  · intro h x a y b
    unfold aligned
    split
    · rw [Bool.or_eq_true, sub_iff wf, sub_iff wf]
      exact h.1 _ _ _ _ a b
    · rw [Bool.or_eq_true, sub_iff wf, sub_iff wf]
      exact h.2 _ _ _ _ a b
    · rfl

theorem roots_iff (wf : Shaped H) (s t : Ty) :
    roots H Δ s t = true ↔ ∀ r q, s = .packedScene r → t = .packedScene q → BasesMeet H Δ r q := by
  unfold roots
  split
  · simp [bases_iff wf]
  · rename_i no
    exact iff_of_true rfl fun r q a b => (no r q a b).elim

theorem object_iff (Δ : Env) (s : Ty) : object Δ s = true ↔ IsObject Δ s := by
  cases s <;> simp [object, IsObject, Option.any_eq_true]


theorem largest_le {α : Type} {f : α → Nat} {xs : List α} {n : Nat} :
    largest f xs ≤ n ↔ ∀ x ∈ xs, f x ≤ n := by
  induction xs <;> simp [largest, Nat.max_le, *]

theorem le_largest {α : Type} (f : α → Nat) {xs : List α} {x : α} (m : x ∈ xs) :
    f x ≤ largest f xs := largest_le.mp (Nat.le_refl _) _ m


end Meet

open Meet in
theorem canMeet_iff (wf : Shaped H) (Δ : Env) (s t : Ty) :
    canMeet H Δ s t = true ↔ CanMeet H Δ s t := by
  simp only [canMeet, Bool.or_eq_true, sub_iff wf, CanMeet, or_assoc, Bool.and_eq_true,
    bases_iff wf, roots_iff wf, BasesAndRootsMeet]

end Types
