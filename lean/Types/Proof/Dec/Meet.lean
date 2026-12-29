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

/-- `HasUpper`, `HasLower` and `OneFor` speak of the members of a list, so a
decision may list requirements in any order and drop repeated ones. -/
def SameSet {α : Type} (xs ys : List α) : Prop := ∀ a, a ∈ xs ↔ a ∈ ys

theorem SameSet.map {α β : Type} (f : α → β) {xs ys : List α} (h : SameSet xs ys) :
    SameSet (xs.map f) (ys.map f) := fun b => by simp only [List.mem_map, h _]

theorem SameSet.filterMap {α β : Type} (f : α → Option β) {xs ys : List α} (h : SameSet xs ys) :
    SameSet (xs.filterMap f) (ys.filterMap f) := fun b => by simp only [List.mem_filterMap, h _]

/-- A list with the same members as `f` of a list is itself `f` of a list. -/
theorem of_map {α β : Type} {f : α → β} {xs : List α} {ys : List β} (h : SameSet (xs.map f) ys) :
    ∃ zs : List α, ys = zs.map f ∧ (∀ z ∈ zs, z ∈ xs) := by
  have : ∀ y ∈ ys, ∃ a, y = f a ∧ a ∈ xs := fun y m => by
    obtain ⟨a, m, e⟩ := List.mem_map.mp ((h y).mpr m); exact ⟨a, e.symm, m⟩
  clear h
  induction ys with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨a, e, m⟩ := this y (.head _)
    obtain ⟨zs, e', m'⟩ := ih fun y m => this y (.tail _ m)
    exact ⟨a :: zs, by rw [e, e']; rfl, by simpa using ⟨m, m'⟩⟩

theorem of_map_inj {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) {xs : List α}
    {ys : List β} (h : SameSet (xs.map f) ys) : ∃ zs : List α, ys = zs.map f ∧ SameSet xs zs := by
  obtain ⟨zs, rfl, m⟩ := of_map h
  refine ⟨zs, rfl, fun a => ⟨fun ma => ?_, m a⟩⟩
  obtain ⟨b, mb, e⟩ := List.mem_map.mp ((h (f a)).mp (List.mem_map.mpr ⟨a, ma, rfl⟩))
  exact inj _ _ e ▸ mb

theorem raw_inj (F G : FuncSig) (h : F.raw = G.raw) : F = G := by
  cases F; cases G; simpa [FuncSig.raw, and_assoc] using h

variable {H : Hier} {Δ Γ : Env}

section
variable (move : (∀ t, IsObject Δ t → IsObject Γ t) ∧
  (∀ s t, BasesAndRootsMeet H Δ s t → BasesAndRootsMeet H Γ s t))
include move

mutual

private theorem HasUpper.transfer {ts : List Ty} :
    HasUpper H Δ ts → ∀ us, SameSet ts us → HasUpper H Γ us
  | .same t h, _, s => .same t fun u m => h u ((s u).mpr m)
  | .objects h, _, s => .objects fun u m => move.1 u (h u ((s u).mpr m))
  | .option h, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp) s
    exact .option (h.transfer _ k)
  | .task h, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp) s
    exact .task (h.transfer _ k)
  | .settled h, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp) s
    exact .settled (h.transfer _ k)
  | .result a b, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp [Prod.ext_iff]) s
    exact .result (a.transfer _ (k.map _)) (b.transfer _ (k.map _))
  | .func a n acc r p, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj raw_inj s
    exact .func a n (fun f m => acc f ((k f).mpr m)) (r.transfer _ (k.map _))
      fun i l => (p i l).transfer _ (k.filterMap _)

private theorem HasLower.transfer {ts : List Ty} :
    HasLower H Δ ts → ∀ us, SameSet ts us → HasLower H Γ us
  | .same t h, _, s => .same t fun u m => h u ((s u).mpr m)
  | .objects h b, _, s => .objects (fun u m => move.1 u (h u ((s u).mpr m))) fun u m v k =>
      move.2 u v (b u ((s u).mpr m) v ((s v).mpr k))
  | .option h, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp) s
    exact .option (h.transfer _ k)
  | .task h, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp) s
    exact .task (h.transfer _ k)
  | .settled h, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp) s
    exact .settled (h.transfer _ k)
  | .result a b, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj (by simp [Prod.ext_iff]) s
    exact .result (a.transfer _ (k.map _)) (b.transfer _ (k.map _))
  | .func a acc r p, _, s => by
    obtain ⟨_, rfl, k⟩ := of_map_inj raw_inj s
    exact .func a (fun f m => acc f ((k f).mpr m)) (r.transfer _ (k.map _))
      fun i => (p i).transfer _ (k.filterMap _)
end
end

theorem HasUpper.set {ts : List Ty} (h : HasUpper H Δ ts) :
    ∀ us, SameSet ts us → HasUpper H Δ us :=
  h.transfer ⟨fun _ => id, fun _ _ => id⟩

theorem HasLower.set {ts : List Ty} (h : HasLower H Δ ts) :
    ∀ us, SameSet ts us → HasLower H Δ us :=
  h.transfer ⟨fun _ => id, fun _ _ => id⟩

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
  | @option _ s t n m _ hs ht pos _ _ _ c =>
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
      obtain ⟨_, ft, lt⟩ := crosses_inside nt
      have nv : t ≠ .variant := lt.elim (fun n => (n _ rfl).elim) (·.2)
      obtain ⟨k, c⟩ := (assign_kind na fa h wf).1
      by_cases hk : Keeps H Δ s (.option t)
      · by_cases e : s = .option t
        · subst e; exact ⟨_, .same (by simp)⟩
        · exact ⟨_, .upcast (crosses_nonvoid ns) e hk⟩
      rcases la with flat | ⟨e, _⟩
      · rw [inside_flat flat] at c
        exact ⟨_, .option (n := 0) (m := 1) flat ft (Nat.le_refl _) (Nat.zero_le _) (fun v => (nv v).elim) hk c⟩
      · rw [e] at hk ⊢
        exact ⟨_, .option (n := 1) (m := 1) fa ft (Nat.le_refl _) (Nat.le_refl _) (fun v => (nv v).elim) hk c⟩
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

theorem lowerBases_iff (wf : Shaped H) (ts : List Ty) :
    lowerBases H Δ ts = true ↔ ∀ s ∈ ts, ∀ t ∈ ts, BasesAndRootsMeet H Δ s t := by
  simp only [lowerBases, List.all_eq_true, List.forall_mem_map, Bool.and_eq_true,
    bases_iff wf, roots_iff wf, BasesAndRootsMeet]

theorem largest_le {α : Type} {f : α → Nat} {xs : List α} {n : Nat} :
    largest f xs ≤ n ↔ ∀ x ∈ xs, f x ≤ n := by
  induction xs <;> simp [largest, Nat.max_le, *]

theorem le_largest {α : Type} (f : α → Nat) {xs : List α} {x : α} (m : x ∈ xs) :
    f x ≤ largest f xs := largest_le.mp (Nat.le_refl _) _ m

theorem same_iff {α : Type} [DecidableEq α] [Inhabited α] {xs : List α} :
    same xs = true ↔ ∃ x, ∀ y ∈ xs, y = x := by
  cases xs with
  | nil => exact iff_of_true rfl ⟨default, by simp⟩
  | cons x xs => simp [same]

private theorem mapM_iff {α β : Type} {f : α → Option β} {g : β → α}
    (inv : ∀ x y, f x = some y ↔ x = g y) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ xs = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases ys <;> simp [Option.bind_eq_some_iff, inv, ih]

private theorem payload_iff (ts : List Ty) (us : List Ty) :
    ts.mapM payload = some us ↔ ts = us.map TyN.option :=
  mapM_iff (by intro t u; cases t <;> simp [payload]) ts us

private theorem taskResult_iff (ts : List Ty) (us : List Ty) :
    ts.mapM taskResult = some us ↔ ts = us.map TyN.task :=
  mapM_iff (by intro t u; cases t <;> simp [taskResult]) ts us

private theorem settledResult_iff (ts : List Ty) (us : List Ty) :
    ts.mapM settledResult = some us ↔ ts = us.map TyN.settled :=
  mapM_iff (by intro t u; cases t <;> simp [settledResult]) ts us

private theorem arms_iff (ts : List Ty) (ps : List (Ty × Ty)) :
    ts.mapM arms = some ps ↔ ts = ps.map fun p => .result p.1 p.2 :=
  mapM_iff (by intro t p; cases p; cases t <;> simp [arms]) ts ps

private theorem signature_iff (ts : List Ty) (fs : List FuncSig) :
    ts.mapM signature = some fs ↔ ts = fs.map FuncSig.raw :=
  mapM_iff (by intro t f; cases f; cases t <;> simp [signature, FuncSig.raw]) ts fs

private def tests (next : Bool → List Ty → Bool) (qs : Option (List Query)) : Bool :=
  qs.any fun xs => xs.all (fun q => next q.1 q.2)

private theorem tests_functions (next : Bool → List Ty → Bool) (up : Bool) (fs : List FuncSig) :
    tests next (functions up fs) =
      (same (fs.map (·.async)) &&
        let n := if up then largest (fun f => f.req.length) fs else largest arity fs + 1
        (!up || fs.all (fun f => f.rest.isSome || n ≤ arity f)) &&
        (List.range n).all (fun i => next (!up) (fs.filterMap (·.at i))) &&
        next up (fs.map (·.ret))) := by
  unfold functions
  dsimp only
  generalize (if up then largest (fun f : FuncSig => f.req.length) fs else largest arity fs + 1) = n
  rw [← Bool.and_assoc, ← Bool.and_assoc]
  generalize (same (fs.map (·.async)) && (!up || fs.all (fun f => f.rest.isSome || n ≤ arity f))) = ok
  cases ok <;> simp [tests, List.all_map, Function.comp_def]

private theorem tests_children (H : Hier) (Δ : Env) (next : Bool → List Ty → Bool)
    (up : Bool) (ts : List Ty) :
    tests next (children H Δ up ts) =
    (same ts ||
    (ts.all (object Δ) && (up || lowerBases H Δ ts)) ||
    (ts.mapM payload).any (next up) ||
    (ts.mapM taskResult).any (next up) ||
    (ts.mapM settledResult).any (next up) ||
    (ts.mapM arms).any (fun ps => next up (ps.map (·.1)) && next up (ps.map (·.2))) ||
    (ts.mapM signature).any (fun fs => tests next (functions up fs))) := by
  unfold children
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [Bool.eq_false_iff.mpr h]
    cases ts with
    | nil => simp [same] at h
    | cons t ts =>
      cases t <;> simp [payload, taskResult, settledResult, arms, signature, tests,
        Option.any_bind, Function.comp_def]

private def check (H : Hier) (Δ : Env) : Nat → Bool → List Ty → Bool
  | 0, _, _ => true
  | n + 1, up, ts => tests (check H Δ n) (children H Δ up ts)

/- The cache records successes only. Its entries carry the remaining depth
so their meaning is independent of where the visit started. -/
private def Valid (H : Hier) (Δ : Env) (done : Done) : Prop :=
  ∀ n q, (n, q) ∈ done → check H Δ (n+1) q.1 q.2 = true

private def Answer (H : Hier) (Δ : Env) (out : Option Done) (ok : Bool) : Prop :=
  out.isSome = ok ∧ ∀ d, out = some d → Valid H Δ d

private theorem visit_all_queries {f : Done → Query → Option Done} {test : Query → Bool}
    (step : ∀ d q, Valid H Δ d → Answer H Δ (f d q) (test q))
    (qs : List Query) {d : Done} (v : Valid H Δ d) :
    Answer H Δ (qs.foldlM f d) (qs.all test) := by
  induction qs generalizing d with
  | nil => exact ⟨rfl, fun _ e => by cases e; exact v⟩
  | cons q qs ih =>
    obtain ⟨eq, a⟩ := step d q v
    rw [List.foldlM_cons, List.all_cons, ← eq]
    cases e : f d q with
    | none => exact ⟨rfl, fun _ h => by cases h⟩
    | some d' => exact ih (a d' e)

private theorem visit_check (H : Hier) (Δ : Env) (n : Nat) (d : Done) (q : Query)
    (v : Valid H Δ d) : Answer H Δ (visit H Δ n d q) (check H Δ n q.1 q.2) := by
  induction n generalizing d q with
  | zero => exact ⟨rfl, fun _ e => by cases e; exact v⟩
  | succ n ih =>
    rw [visit]
    split
    · rename_i m
      exact ⟨(v n q m).symm, fun _ e => by cases e; exact v⟩
    · rw [check]
      cases e : children H Δ q.1 q.2 with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some qs =>
        change Answer H Δ ((qs.foldlM (visit H Δ n) d).bind fun d' => some ((n, q) :: d')) _
        obtain ⟨eq, ok⟩ := visit_all_queries (test := fun p => check H Δ n p.1 p.2) ih qs v
        cases h : qs.foldlM (visit H Δ n) d with
        | none =>
          rw [h] at eq
          exact ⟨eq, fun _ a => by cases a⟩
        | some done =>
          rw [h] at eq
          refine ⟨eq, ?_⟩
          intro d' a
          change some ((n, q) :: done) = some d' at a
          cases a
          intro j p m
          rcases List.mem_cons.mp m with a | m
          · cases a
            rw [check, e]
            exact eq.symm
          · exact ok _ h j p m

private theorem visit_eq (H : Hier) (Δ : Env) (n : Nat) (up : Bool) (ts : List Ty) :
    (visit H Δ n [] (up, ts)).isSome = check H Δ n up ts :=
  (visit_check H Δ n [] (up, ts) (by simp [Valid])).1

private theorem functions_upper (next : Bool → List Ty → Bool) (fs : List FuncSig) :
    tests next (functions true fs) = true ↔ ∃ a n, (∀ f ∈ fs, f.async = a ∧ f.Accepts n) ∧
      next true (fs.map (·.ret)) = true ∧ ∀ i, i < n → next false (fs.filterMap (·.at i)) = true := by
  simp only [tests_functions, Bool.not_true, Bool.false_or, ite_true, Bool.and_eq_true,
    same_iff, List.forall_mem_map, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, eq⟩, ⟨lim, args⟩, ret⟩
    exact ⟨a, _, fun f m => ⟨eq f m, le_largest (fun g : FuncSig => g.req.length) m,
      lim f m⟩, ret, args⟩
  · rintro ⟨a, n, good, ret, args⟩
    have l : largest (fun g : FuncSig => g.req.length) fs ≤ n :=
      largest_le.mpr fun f m => (good f m).2.1
    exact ⟨⟨a, fun f m => (good f m).1⟩, ⟨fun f m =>
      (good f m).2.2.imp_right (Nat.le_trans l), fun i hi => args i (Nat.lt_of_lt_of_le hi l)⟩, ret⟩

private theorem tail_at (fs : List FuncSig) (i : Nat) (hi : largest arity fs ≤ i) :
    fs.filterMap (·.at i) = fs.filterMap (·.rest) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨l, l'⟩ := Nat.max_le.mp hi
    have h : (f.req ++ f.opt).length ≤ i := by simpa [arity] using l
    have eq : f.at i = f.rest := by simp [FuncSig.at, List.getElem?_eq_none h]
    simp only [List.filterMap_cons, ih l', eq]

private theorem functions_lower (next : Bool → List Ty → Bool) (fs : List FuncSig) :
    tests next (functions false fs) = true ↔ ∃ a, (∀ f ∈ fs, f.async = a) ∧
      next false (fs.map (·.ret)) = true ∧ ∀ i, next true (fs.filterMap (·.at i)) = true := by
  simp only [tests_functions, Bool.not_false, Bool.true_or, Bool.false_eq_true, ite_false,
    Bool.and_eq_true, true_and, same_iff, List.forall_mem_map, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨a, eq⟩, args, ret⟩
    refine ⟨a, eq, ret, fun i => ?_⟩
    by_cases h : i < largest arity fs + 1
    · exact args _ h
    rw [tail_at _ _ (by omega)]
    simpa only [tail_at fs _ (Nat.le_refl _)] using args _ (Nat.lt_succ_self _)
  · rintro ⟨a, eq, ret, args⟩
    exact ⟨⟨a, eq⟩, fun i _ => args i, ret⟩

private def Small (ts : List Ty) (n : Nat) : Prop := ∀ t ∈ ts, depth t ≤ n

private theorem small_depths (ts : List Ty) : Small ts (depths ts) := by
  induction ts with
  | nil => simp [Small]
  | cons t ts ih =>
    rw [depths]
    exact List.forall_mem_cons.mpr ⟨Nat.le_max_left _ _, fun u m =>
      Nat.le_trans (ih u m) (Nat.le_max_right _ _)⟩

private theorem small_func {fs : List FuncSig} {n : Nat} (h : Small (fs.map FuncSig.raw) (n + 1)) :
    Small (fs.map (·.ret)) n ∧ ∀ i, Small (fs.filterMap (·.at i)) n := by
  simp only [Small, List.forall_mem_map, FuncSig.raw, depth, Nat.succ_le_succ_iff,
    Nat.max_le] at h
  constructor
  · exact fun t mt => by
      obtain ⟨f, m, rfl⟩ := List.mem_map.mp mt
      exact (h f m).2.2
  · intro i t mt
    obtain ⟨f, m, e⟩ := List.mem_filterMap.mp mt
    obtain ⟨⟨p, q⟩, r, _⟩ := h f m
    unfold FuncSig.at at e
    split at e
    · rename_i u eq
      cases e
      rcases List.mem_append.mp (List.mem_of_getElem? eq) with l | l
      · exact Nat.le_trans (small_depths f.req _ l) p
      · exact Nat.le_trans (small_depths f.opt _ l) q
    · rw [e] at r
      exact r

private theorem small_result {ps : List (Ty × Ty)} {n : Nat}
    (h : Small (ps.map fun p => .result p.1 p.2) (n + 1)) :
    Small (ps.map (·.1)) n ∧ Small (ps.map (·.2)) n := by
  simp only [Small, List.forall_mem_map, depth, Nat.succ_le_succ_iff, Nat.max_le] at *
  exact ⟨fun p m => (h p m).1, fun p m => (h p m).2⟩

private theorem check_iff (wf : Shaped H) (Δ : Env) (n : Nat) (ts : List Ty) (h : Small ts n) :
    (check H Δ n true ts = true ↔ HasUpper H Δ ts) ∧
    (check H Δ n false ts = true ↔ HasLower H Δ ts) := by
  induction n generalizing ts with
  | zero =>
    have empty : ts = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t m
      have := h t m
      cases t <;> simp [depth] at this
    subst ts
    exact ⟨iff_of_true rfl (.same .void (by simp)), iff_of_true rfl (.same .void (by simp))⟩
  | succ n ih =>
    constructor
    · rw [check, tests_children]
      simp only [Bool.or_eq_true, Bool.and_eq_true, same_iff, List.all_eq_true, object_iff,
        true_or, and_true, Option.any_eq_true, payload_iff, taskResult_iff,
        settledResult_iff, arms_iff, signature_iff, functions_upper, or_assoc]
      constructor
      · rintro (⟨t, e⟩ | o | ⟨us, rfl, a⟩ | ⟨us, rfl, a⟩ | ⟨us, rfl, a⟩ |
          ⟨ps, rfl, a, b⟩ | ⟨fs, rfl, z, k, args, ret, pars⟩)
        · exact .same t e
        · exact .objects o
        · exact .option ((ih us (by simpa [Small, depth] using h)).1.mp a)
        · exact .task ((ih us (by simpa [Small, depth] using h)).1.mp a)
        · exact .settled ((ih us (by simpa [Small, depth] using h)).1.mp a)
        · obtain ⟨l, r⟩ := small_result h
          exact .result ((ih _ l).1.mp a) ((ih _ r).1.mp b)
        · obtain ⟨r, p⟩ := small_func h
          exact .func z k args ((ih _ r).1.mp ret) fun j hj => (ih _ (p j)).2.mp (pars j hj)
      · intro a
        cases a with
        | same t e => exact .inl ⟨t, e⟩
        | objects o => exact .inr (.inl o)
        | @option us b =>
          exact .inr (.inr (.inl ⟨us, rfl, (ih us (by simpa [Small, depth] using h)).1.mpr b⟩))
        | @task us b =>
          exact .inr (.inr (.inr (.inl ⟨us, rfl, (ih us (by simpa [Small, depth] using h)).1.mpr b⟩)))
        | @settled us b =>
          exact .inr (.inr (.inr (.inr (.inl ⟨us, rfl,
            (ih us (by simpa [Small, depth] using h)).1.mpr b⟩))))
        | result a b =>
          obtain ⟨l, r⟩ := small_result h
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, (ih _ l).1.mpr a, (ih _ r).1.mpr b⟩)))))
        | func z k args ret pars =>
          obtain ⟨r, p⟩ := small_func h
          exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl, z, k, args, (ih _ r).1.mpr ret,
            fun j hj => (ih _ (p j)).2.mpr (pars j hj)⟩)))))
    · rw [check, tests_children]
      simp only [Bool.or_eq_true, Bool.and_eq_true, same_iff, List.all_eq_true, object_iff,
        Bool.false_eq_true, false_or, lowerBases_iff wf, Option.any_eq_true, payload_iff, taskResult_iff,
        settledResult_iff, arms_iff, signature_iff, functions_lower, or_assoc]
      constructor
      · rintro (⟨t, e⟩ | ⟨o, b⟩ | ⟨us, rfl, a⟩ | ⟨us, rfl, a⟩ | ⟨us, rfl, a⟩ |
          ⟨ps, rfl, a, b⟩ | ⟨fs, rfl, z, args, ret, pars⟩)
        · exact .same t e
        · exact .objects o b
        · exact .option ((ih us (by simpa [Small, depth] using h)).2.mp a)
        · exact .task ((ih us (by simpa [Small, depth] using h)).2.mp a)
        · exact .settled ((ih us (by simpa [Small, depth] using h)).2.mp a)
        · obtain ⟨l, r⟩ := small_result h
          exact .result ((ih _ l).2.mp a) ((ih _ r).2.mp b)
        · obtain ⟨r, p⟩ := small_func h
          exact .func z args ((ih _ r).2.mp ret) fun j => (ih _ (p j)).1.mp (pars j)
      · intro a
        cases a with
        | same t e => exact .inl ⟨t, e⟩
        | objects o b => exact .inr (.inl ⟨o, b⟩)
        | @option us b =>
          exact .inr (.inr (.inl ⟨us, rfl, (ih us (by simpa [Small, depth] using h)).2.mpr b⟩))
        | @task us b =>
          exact .inr (.inr (.inr (.inl ⟨us, rfl, (ih us (by simpa [Small, depth] using h)).2.mpr b⟩)))
        | @settled us b =>
          exact .inr (.inr (.inr (.inr (.inl ⟨us, rfl,
            (ih us (by simpa [Small, depth] using h)).2.mpr b⟩))))
        | result a b =>
          obtain ⟨l, r⟩ := small_result h
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, (ih _ l).2.mpr a, (ih _ r).2.mpr b⟩)))))
        | func z args ret pars =>
          obtain ⟨r, p⟩ := small_func h
          exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl, z, args, (ih _ r).2.mpr ret,
            fun j => (ih _ (p j)).1.mpr (pars j)⟩)))))

end Meet

theorem hasUpper_iff (wf : Shaped H) (Δ : Env) (ts : List Ty) :
    hasUpper H Δ ts = true ↔ HasUpper H Δ ts := by
  rw [hasUpper, Meet.visit_eq]
  exact (Meet.check_iff wf Δ _ ts (Meet.small_depths ts)).1

theorem hasLower_iff (wf : Shaped H) (Δ : Env) (ts : List Ty) :
    hasLower H Δ ts = true ↔ HasLower H Δ ts := by
  rw [hasLower, Meet.visit_eq]
  exact (Meet.check_iff wf Δ _ ts (Meet.small_depths ts)).2

namespace Meet

/-- The nominal order can see the upper sets of parameters, but neither
their order nor their capabilities. -/
private def SameBounds (Δ Γ : Env) : Prop :=
  ∀ p (u : Upper), (∃ b, Δ.bound? p = some b ∧ u ∈ b.uppers) ↔
    ∃ b, Γ.bound? p = some b ∧ u ∈ b.uppers

private theorem change_env (wf : Shaped H) {s t : Ty} (h : Sub H Δ s t)
    (e : Ty.wraps s = 0 ∨ SameBounds Δ Γ) : Sub H Γ s t := by
  induction h with
  | refl => exact .refl _
  | trans a _ l r =>
    refine (l e).trans (r (e.imp_left fun h => ?_))
    rcases a.lower wf with rfl | lower
    · exact h
    · unfold Hier.Lower at lower
      omega
  | base a b c => exact .base a b c
  | implements a b c => exact .implements a b c
  | parent a b c => exact .parent a b c
  | object a b => exact .object a b
  | scene _ ih => exact .scene (ih (.inr (e.resolve_left (by simp [Ty.wraps]))))
  | bareScene => exact .bareScene _
  | @param p b u a m =>
    obtain ⟨_, ha, hm⟩ := (e.resolve_left (by simp [Ty.wraps]) p u).mp ⟨b, a, m⟩
    exact .param ha hm

private theorem sub_nominal (wf : Shaped H) (v : Upper) (σ : Subst Unit) (t : Ty) :
    Sub H Δ (v.ty.subst σ) t ↔ Sub H Γ (v.ty.subst σ) t := by
  have z : Ty.wraps (v.ty.subst σ) = 0 := by cases v <;> rfl
  exact ⟨fun h => change_env wf h (.inl z), fun h => change_env wf h (.inl z)⟩

private theorem lower_env (wf : Shaped H) (e : SameBounds Δ Γ) {ts : List Ty}
    (h : HasLower H Δ ts) : HasLower H Γ ts := by
  refine h.transfer ⟨?_, ?_⟩ ts (fun _ => Iff.rfl)
  · intro t a
    cases t with
    | param p =>
      obtain ⟨b, eq, ne⟩ := a
      obtain ⟨u, m⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨b', eq', m'⟩ := (e p u).mp ⟨b, eq, m⟩
      exact ⟨b', eq', List.ne_nil_of_mem m'⟩
    | _ => exact a
  · have eq (s t : Ty) : Sub H Δ s t ↔ Sub H Γ s t :=
      ⟨fun a => change_env wf a (.inr e), fun a => change_env wf a (.inr fun p u => (e p u).symm)⟩
    simp only [BasesAndRootsMeet, BasesMeet, OnOneChain, eq]
    intros
    assumption

private theorem sameBounds_append (ps qs : Env) (ids : ps.map (·.id) = qs.map (·.id))
    (same : ∀ i : Nat, ∀ p q : TypeParam, ps[i]? = some p → qs[i]? = some q →
      SameSet p.bound.uppers q.bound.uppers) : SameBounds (ps ++ Δ) (qs ++ Δ) := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [SameBounds]
  | cons p ps ih =>
    cases qs with
    | nil => cases ids
    | cons q qs =>
      obtain ⟨head, tail⟩ := List.cons.inj ids
      have a := same 0 p q rfl rfl
      have b := ih qs tail fun i => same (i+1)
      intro x u
      by_cases e : q.id = x
      · simp [Env.bound?, head, e, a u]
      · simpa [Env.bound?, List.find?_cons, head, e] using b x u

private theorem mem_boundsAt (wf : Shaped H) (Γ : Env) (args : List Ty) (i : Nat)
    (m : MethodSig) (u : Upper) :
    u ∈ boundsAt H args i m ↔ ∃ (p : TypeParam) (v : Upper), m.typeParams[i]? = some p ∧
      v ∈ p.bound.uppers ∧ Sub H Γ (v.ty.subst (.of m.typeParams args)) u.ty := by
  simp only [boundsAt, List.mem_flatMap, Option.mem_toList, mem_above wf,
    sub_nominal (Δ := []) (Γ := Γ) wf, exists_and_left]

private theorem object_eq (H : Hier) (u : Upper) :
    u = .cls ⟨.engine H.objectId, []⟩ ↔ u.ty = H.object := by
  cases u with
  | cls a | iface a => cases a; simp [Upper.ty, Hier.object, IfaceApp.ty, ClassApp.ty]

theorem shared_spec (wf : Shaped H) (Δ : Env) {ms : List MethodSig} (ne : ms ≠ []) (n : Nat) :
    Shares H Δ ms n (shared H ms n) := by
  have args : (shared H ms n).map TypeParam.ty =
      (List.range n).map (fun i => TyN.param (N := Unit) (ownParam i)) := by
    simp [shared, List.map_map, Function.comp_def, TypeParam.ty]
  refine ⟨by simp [shared, List.map_map, Function.comp_def], fun i q eq => ?_⟩
  simp only [shared, List.getElem?_map, Option.map_eq_some_iff] at eq
  obtain ⟨j, hj, rfl⟩ := eq
  have h := List.getElem?_eq_some_iff.mp hj
  have lt : i < n := by simpa using h.1
  have jeq := Option.some.inj ((List.getElem?_range lt).symm.trans hj)
  subst j
  refine ⟨rfl, fun u => ?_⟩
  rw [args]
  cases ms with
  | nil => contradiction
  | cons m ms =>
    simp only [List.mem_eraseDups, List.mem_append, List.map_cons, List.mem_filter,
      List.all_eq_true, List.forall_mem_map, List.contains_iff_mem, List.forall_mem_cons,
      mem_boundsAt wf (shared H (m :: ms) n ++ Δ)]
    apply or_congr _ Iff.rfl
    generalize m :: ms = ls
    have c : ls.any (constrained i) = true ↔ ∃ m ∈ ls, ∃ p : TypeParam,
        m.typeParams[i]? = some p ∧ p.bound.uppers ≠ [] := by
      simp [List.any_eq_true, constrained, Option.any_eq_true]
    rw [← c]
    split <;> rename_i test <;> simp [object_eq, test]


private theorem oneParam_iff (wf : Shaped H) (Δ : Env) (ts : List Ty) : oneParam H Δ ts = true ↔ OneParam H Δ ts := by
  simp only [oneParam, OneParam, Bool.or_eq_true, hasUpper_iff wf, List.all_eq_true, hasForm_iff H Δ (P := .native) trivial]

private theorem oneResult_iff (wf : Shaped H) (Δ : Env) (ts : List Ty) : oneResult H Δ ts = true ↔ OneResult H Δ ts := by
  have : Inhabited HostKind := ⟨.any⟩
  simp only [oneResult, OneResult, Bool.or_eq_true, Bool.and_eq_true, hasLower_iff wf, same_iff]
  refine or_congr Iff.rfl (and_congr_left fun _ => ?_)
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_filter, List.mem_map, bne_iff_ne, ne_eq,
    and_imp, forall_exists_index, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨k, all⟩, no⟩
    by_cases a : ∃ t ∈ ts, Δ.hostKind t ≠ .any
    · obtain ⟨t, m, n⟩ := a
      refine ⟨k, ?_, fun u m => Decidable.or_iff_not_imp_left.mpr (all u m)⟩
      rintro rfl
      exact no ⟨⟨t, m, all t m n⟩, by simp⟩
    · exact ⟨.any, by simp, fun t m => .inl (Decidable.byContradiction fun n => a ⟨t, m, n⟩)⟩
  · rintro ⟨k, n, all⟩
    refine ⟨⟨k, fun t m a => (all t m).resolve_left a⟩, ?_⟩
    rintro ⟨⟨t, m, e⟩, a⟩
    exact n (((all t m).resolve_left (by rw [e]; exact a)).symm.trans e)

private theorem oneEntry_iff (wf : Shaped H) (Δ : Env) (fs : List FuncSig) : oneEntry H Δ fs = true ↔ OneEntry H Δ fs := by
  simp only [oneEntry, OneEntry, Bool.and_eq_true, same_iff, List.forall_mem_map, oneResult_iff wf, oneParam_iff wf, List.all_eq_true,
    List.mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases l : i < largest arity fs + 1
  · exact h i l
  · rw [tail_at fs i (by omega), ← tail_at fs _ (Nat.le_refl _)]
    exact h _ (Nat.lt_succ_self _)

private theorem kind_env (e : SameBounds Δ Γ) (t : Ty) : Δ.hostKind t = Γ.hostKind t := by
  match t with
  | .param p =>
    have : ((Δ.bound? p).any fun b => !b.uppers.isEmpty) = (Γ.bound? p).any fun b => !b.uppers.isEmpty := by
      rw [Bool.eq_iff_iff]
      simp only [Option.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
      constructor <;> rintro ⟨b, eb, u, m⟩
      · obtain ⟨b', eb', m'⟩ := (e p u).mp ⟨b, eb, m⟩; exact ⟨b', eb', u, m'⟩
      · obtain ⟨b', eb', m'⟩ := (e p u).mpr ⟨b, eb, m⟩; exact ⟨b', eb', u, m'⟩
    simp only [Env.hostKind, this]
  | .option t => exact kind_env e t
  | .void | .variant | .builtin _ | .enum_ _ _ | .cls _ _ | .iface _ _ | .packedScene _ | .array _ | .dict _ _ | .func _ _ _ _ _
  | .signal _ _ | .struct_ _ _ | .result _ _ | .task _ | .settled _ | .record _ _ => rfl

private theorem uppers_env (wf : Shaped H) (e : SameBounds Δ Γ) {ts : List Ty} (h : HasUpper H Δ ts) : HasUpper H Γ ts := by
  refine h.transfer ⟨?_, ?_⟩ ts (fun _ => Iff.rfl)
  · intro t a
    cases t with
    | param p =>
      obtain ⟨b, eq, ne⟩ := a
      obtain ⟨u, m⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨b', eq', m'⟩ := (e p u).mp ⟨b, eq, m⟩
      exact ⟨b', eq', List.ne_nil_of_mem m'⟩
    | _ => exact a
  · have eq (s t : Ty) : Sub H Δ s t ↔ Sub H Γ s t :=
      ⟨fun a => change_env wf a (.inr e), fun a => change_env wf a (.inr fun p u => (e p u).symm)⟩
    simp only [BasesAndRootsMeet, BasesMeet, OnOneChain, eq]
    intros
    assumption

/-- What the parameters of two scopes grant is the same where their bounds are
and neither names a capability that the other does not. -/
private theorem grants_append (ps qs : Env) (ids : ps.map (·.id) = qs.map (·.id))
    (same : ∀ i : Nat, ∀ p q : TypeParam, ps[i]? = some p → qs[i]? = some q →
      p.bound.caps = q.bound.caps ∧ SameSet p.bound.uppers q.bound.uppers) (r : Need) (g : Env.Grants (ps ++ Δ) r) : Env.Grants (qs ++ Δ) r := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all
  | cons p ps ih =>
    cases qs with
    | nil => cases ids
    | cons q qs =>
      obtain ⟨head, tail⟩ := List.cons.inj ids
      obtain ⟨caps, uppers⟩ := same 0 p q rfl rfl
      have rest := ih qs tail fun i => same (i+1)
      cases r with
      | never => exact g
      | of x P =>
        obtain ⟨b, e, gb⟩ := g
        by_cases h : q.id = x
        · simp only [List.cons_append, Env.bound?, List.find?_cons, head, h, beq_self_eq_true, Option.map_some, Option.some.injEq] at e
          subst e
          refine ⟨q.bound, by simp [Env.bound?, h], ?_⟩
          have ne : p.bound.uppers ≠ [] ↔ q.bound.uppers ≠ [] := by
            constructor <;> intro n <;> obtain ⟨u, m⟩ := List.exists_mem_of_ne_nil _ n
            · exact List.ne_nil_of_mem ((uppers u).mp m)
            · exact List.ne_nil_of_mem ((uppers u).mpr m)
          cases P <;> simpa [Bound.Grants, caps, ne] using gb
        · have : Env.Grants (ps ++ Δ) (.of x P) := ⟨b, by simpa [Env.bound?, List.find?_cons, head, h] using e, gb⟩
          obtain ⟨b', e', gb'⟩ := rest this
          exact ⟨b', by simpa [Env.bound?, List.find?_cons, h] using e', gb'⟩

private theorem shared_entry (wf : Shaped H) {ms : List MethodSig} {n : Nat} {Γ' : Env}
    (a : Shares H Δ ms n Γ) (b : Shares H Δ ms n Γ')
    (l : OneEntry H (Γ ++ Δ) (ms.map (·.at Γ))) : OneEntry H (Γ' ++ Δ) (ms.map (·.at Γ')) := by
  have ids := a.1.trans b.1.symm
  have args : Γ.map TypeParam.ty = Γ'.map TypeParam.ty := by
    have e := congrArg (List.map (TyN.param (N := Unit))) ids
    rw [List.map_map, List.map_map] at e
    exact e
  have env : SameBounds (Γ ++ Δ) (Γ' ++ Δ) := by
    apply sameBounds_append Γ Γ' ids
    intro i p q hp hq u
    rw [(a.2 i p hp).2 u, (b.2 i q hq).2 u, args]
    simp only [sub_nominal (Δ := Γ ++ Δ) (Γ := Γ' ++ Δ) wf]
  have grants (r : Need) : Env.Grants (Γ ++ Δ) r → Env.Grants (Γ' ++ Δ) r := by
    refine grants_append Γ Γ' ids (fun i p q hp hq => ⟨(a.2 i p hp).1.trans (b.2 i q hq).1.symm, fun u => ?_⟩) r
    rw [(a.2 i p hp).2 u, (b.2 i q hq).2 u, args]
    simp only [sub_nominal (Δ := Γ ++ Δ) (Γ := Γ' ++ Δ) wf]
  have same : ms.map (·.at Γ) = ms.map (·.at Γ') := by simp only [MethodSig.at, args]
  rw [← same]
  exact ⟨l.1, l.2.1.imp (lower_env wf env) fun ⟨⟨k, n, a⟩, b⟩ => ⟨⟨k, n, fun t m => kind_env env t ▸ a t m⟩, lower_env wf env b⟩,
    fun i => (l.2.2 i).imp (uppers_env wf env) fun h t m r nr => grants r (h t m r nr)⟩

private theorem methods_iff (wf : Shaped H) (Δ : Env) (ms : List MethodSig) :
    methods H Δ ms = true ↔ ms ≠ [] ∧ ∃ n Γ, (∀ m ∈ ms, m.typeParams.length = n) ∧
      Shares H Δ ms n Γ ∧ OneEntry H (Γ ++ Δ) (ms.map (·.at Γ)) := by
  cases ms with
  | nil => simp [methods]
  | cons m ms =>
    have sh := shared_spec wf Δ (ms := m :: ms) (by simp) m.typeParams.length
    simp only [methods, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, oneEntry_iff wf,
      List.forall_mem_cons]
    constructor
    · rintro ⟨eq, l⟩
      exact ⟨by simp, _, _, ⟨rfl, eq⟩, sh, l⟩
    · rintro ⟨_, _, _, ⟨rfl, eq⟩, a, l⟩
      exact ⟨eq, shared_entry wf a sh l⟩

end Meet

theorem OneEntry.set {fs gs : List FuncSig} (h : OneEntry H Δ fs) (s : SameSet fs gs) : OneEntry H Δ gs := by
  obtain ⟨⟨a, ha⟩, r, p⟩ := h
  have rets := s.map (·.ret)
  have inside := rets.map (·.inside)
  refine ⟨⟨a, fun f m => ha f ((s f).mpr m)⟩, r.imp (·.set _ inside) fun ⟨⟨k, n, a⟩, l⟩ =>
    ⟨⟨k, n, fun t m => a t ((rets t).mpr m)⟩, l.set _ fun t => by simp only [List.mem_filter, inside t]⟩, fun i => ?_⟩
  have at_ := s.filterMap (·.at i)
  exact (p i).imp (·.set _ (at_.map _)) fun h t m => h t ((at_ t).mpr m)

theorem OneFor.set {ks ks' : List MemberKind} (h : OneFor H Δ ks) (s : SameSet ks ks') :
    OneFor H Δ ks' := by
  cases h with
  | unknown m => exact .unknown ((s _).mp m)
  | signal ps e => exact .signal ps fun k m => e k ((s _).mpr m)
  | writable t w a =>
    obtain ⟨r, v, m⟩ := w
    exact .writable t ⟨r, v, (s _).mp m⟩ fun k mk => a k ((s _).mpr mk)
  | readonly rs eq l =>
    subst ks
    obtain ⟨us, e, k⟩ := of_map_inj (by simp) s
    exact .readonly us e (l.set _ k)
  | method ms n Γ eq len shares l =>
    have m := s.map MemberKind.method?
    rw [eq] at m
    obtain ⟨ms', e, k⟩ := of_map_inj (by simp) m
    refine .method ms' n Γ e (fun x h => len x ((k x).mpr h)) ?_ (l.set (k.map _))
    simpa only [Shares, k _] using shares

namespace Meet

private theorem signals_iff (ks : List MemberKind) :
    signals ks = true ↔ ∃ ps, ∀ k ∈ ks, k = .signal ps := by
  cases ks with
  | nil => simp [signals]
  | cons k ks => cases k <;> simp [signals]

private theorem acceptsProp_iff (wf : Shaped H) (t : Ty) (k : MemberKind) :
    acceptsProp H Δ t k = true ↔
      ∃ r w, k = .prop r w ∧ Keeps H Δ t r ∧ ∀ v, w = some v → r = t ∧ v = t := by
  cases k <;> simp [acceptsProp, Option.all_eq_true, keeps_iff wf, and_assoc]
  exact and_comm

private theorem first_writer {ks : List MemberKind} {t : Ty} (eq : ks.findSome? writer = some t) :
    ∃ v, MemberKind.prop t (some v) ∈ ks := by
  obtain ⟨k, m, e⟩ := List.exists_of_findSome?_eq_some eq
  unfold writer at e
  split at e
  · cases e
    exact ⟨_, m⟩
  · cases e

private theorem reader_iff (ks : List MemberKind) (rs : List Ty) :
    ks.mapM reader = some rs ↔ ks = rs.map (.prop · none) := by
  apply mapM_iff
  intro k r
  cases k with
  | prop t w => cases w <;> simp [reader]
  | _ => simp [reader]

private theorem method_list (ks : List MemberKind) (ms : List MethodSig) :
    ks.mapM MemberKind.method? = some ms ↔ ks.map MemberKind.method? = ms.map some := by
  induction ks generalizing ms with
  | nil => cases ms <;> simp
  | cons k ks ih =>
    rw [List.mapM_cons]
    cases ms <;> simp [Option.bind_eq_some_iff, ih]

theorem oneFor_iff (wf : Shaped H) (Δ : Env) (ks : List MemberKind) :
    (.unknown ∈ ks ∨ known H Δ ks = true) ↔ OneFor H Δ ks := by
  simp only [known, Bool.or_eq_true, or_assoc, signals_iff,
    Option.any_eq_true, List.all_eq_true, acceptsProp_iff wf, reader_iff, hasLower_iff wf,
    method_list, methods_iff wf]
  constructor
  · rintro (m | ⟨ps, eq⟩ | ⟨t, w, all⟩ | ⟨rs, e, l⟩ | ⟨ms, eq, _, n, Γ, a, b, c⟩)
    · exact .unknown m
    · exact .signal ps eq
    · exact .writable t ⟨t, first_writer w⟩ all
    · exact .readonly rs e l
    · exact .method ms n Γ eq a b c
  · intro one
    cases one with
    | unknown m => exact .inl m
    | signal ps h => exact .inr (.inl ⟨ps, h⟩)
    | writable t w all =>
      obtain ⟨r, v, m⟩ := w
      have someW : (ks.findSome? writer).isSome := List.findSome?_isSome_iff.mpr
        ⟨_, m, rfl⟩
      obtain ⟨s, eq⟩ := Option.isSome_iff_exists.mp someW
      obtain ⟨v, mem⟩ := first_writer eq
      obtain ⟨_, _, e, _, ok⟩ := all _ mem
      cases e
      obtain rfl := (ok v rfl).1
      exact .inr (.inr (.inl ⟨_, eq, all⟩))
    | readonly rs e l => exact .inr (.inr (.inr (.inl ⟨rs, e, l⟩)))
    | method ms n Γ eq a b c =>
      by_cases ne : ms = []
      · subst ms
        have empty : ks = [] := by simpa using eq
        exact .inr (.inl ⟨[], by simp [empty]⟩)
      · exact .inr (.inr (.inr (.inr ⟨ms, eq, ne, n, Γ, a, b, c⟩)))

private theorem interface_iff (u : Ty) : interface u = true ↔ ∃ i as, u = .iface i as := by
  cases u <;> simp [interface]

private theorem script_iff (v : Upper) :
    script v = true ↔ ∃ c as, v = .cls ⟨.script c, as⟩ := by
  cases v with
  | cls c => cases c with | mk r as => cases r <;> simp [script]
  | iface => simp [script]

private theorem mem_owners (wf : Shaped H) (s : Ty) (u : Upper) :
    u ∈ owners H Δ (above H Δ s) ↔ Asks H Δ s u.ty := by
  simp only [owners, List.mem_filter, mem_above wf, Bool.or_eq_true, interface_iff,
    List.any_eq_true, Bool.and_eq_true, script_iff, sub_iff wf, Asks]
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨v, a, ⟨c, as, rfl⟩, b⟩
    exact ⟨c, as, a, b⟩
  · rintro ⟨c, as, a, b⟩
    exact ⟨.cls ⟨.script c, as⟩, a, ⟨c, as, rfl⟩, b⟩

private theorem lookup_iff (H : Hier) (n : NameId) (u : Upper) (m : Member) :
    lookup H n u = some m ↔ Declares H n u.ty m := by
  cases u with
  | cls c =>
    cases c with | mk c args =>
      simp only [lookup, owner, Upper.ty, ClassApp.ty]
      constructor
      · intro h
        by_cases name : n ∈ H.memberNames (.cls c)
        · simp only [name, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨_, ⟨e, he, rfl⟩, _, hm, rfl⟩ := h
          exact .cls he name hm
        · simp [name] at h
      · intro d
        cases d with
        | cls he name hm => simp [name, he, hm]
  | iface i =>
    cases i with | mk i args =>
      simp only [lookup, owner, Upper.ty, IfaceApp.ty]
      constructor
      · intro h
        by_cases name : n ∈ H.memberNames (.iface i)
        · simp only [name, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨_, ⟨e, he, rfl⟩, _, hm, rfl⟩ := h
          exact .iface he name hm
        · simp [name] at h
      · intro d
        cases d with
        | iface he name hm => simp [name, he, hm]

variable {n : NameId} {s t u v : Ty} {m k : Member}

private theorem named (wf : Shaped H) (d : Demands H Δ n s u m) :
    ∃ a ∈ owners H Δ (above H Δ s), a.ty = u ∧ n ∈ H.memberNames (owner a) := by
  obtain ⟨a, d⟩ := d
  cases d with
  | @cls c _ args _ _ name _ =>
    exact ⟨.cls ⟨c, args⟩, (mem_owners wf _ _).mpr a, rfl, name⟩
  | @iface i _ args _ _ name _ =>
    exact ⟨.iface ⟨i, args⟩, (mem_owners wf _ _).mpr a, rfl, name⟩

private theorem mem_demands (wf : Shaped H) :
    (u, m) ∈ demands (candidates H n (owners H Δ (above H Δ s))) ↔ Demands H Δ n s u m := by
  simp only [demands, candidates, List.filterMap_map, Function.comp_def,
    List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, j, d, rfl, rfl⟩
    exact ⟨(mem_owners wf _ _).mp ha, (lookup_iff H n a j).mp d⟩
  · intro d
    obtain ⟨a, ha, rfl, _⟩ := named wf d
    exact ⟨a, ha, m, (lookup_iff H n a m).mpr d.2, rfl, rfl⟩

private theorem name_covered (wf : Shaped H) (a : Demands H Δ n s u m)
    (b : Demands H Δ n t v k) (i : ∃ j args, u = .iface j args) :
    n ∈ sharedNames H (owners H Δ (above H Δ s)) (owners H Δ (above H Δ t)) := by
  obtain ⟨x, mx, rfl, nx⟩ := named wf a
  obtain ⟨y, my, _, ny⟩ := named wf b
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, mx, by rw [ite_eq_left ((interface_iff _).mpr i)]; exact nx⟩,
    List.any_eq_true.mpr ⟨y, my, List.contains_iff_mem.mpr ny⟩⟩

private theorem fixed_iff (u : Ty) (m : Member) : fixed u m = true ↔ IsFixed u m := by
  cases u with
  | cls =>
    cases m with | mk pub k =>
      cases k with
      | method sig f => cases f <;> simp [fixed, IsFixed]
      | _ => simp [fixed, IsFixed]
  | _ => simp [fixed, IsFixed]

private theorem mem_candidate {xs : List Candidate} :
    (u, m) ∈ demands xs ↔ ∃ x ∈ xs, x.ty = u ∧ x.entry.get = some m := by
  simp only [demands, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨x, a, _, e, rfl, rfl⟩
    exact ⟨x, a, rfl, e⟩
  · rintro ⟨x, a, rfl, e⟩
    exact ⟨x, a, _, e, rfl, rfl⟩

private theorem fixed_class (h : IsFixed u m) : ¬ interface u = true := by
  obtain ⟨c, as, rfl⟩ := h.1
  simp [interface]

private theorem serves_iff (wf : Shaped H) (xs ys : List Candidate) :
    serves H Δ xs ys = true ↔ ∀ u m, (u, m) ∈ demands xs → IsFixed u m →
      ∀ i as k, (TyN.iface i as, k) ∈ demands ys → m.pub = true ∧ Fulfils H Δ m.kind k.kind := by
  simp only [serves, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.all_eq_true,
    Decidable.or_iff_not_imp_left, Bool.not_eq_false, fixed_iff, Bool.and_eq_true,
    fulfils_iff wf, mem_candidate]
  constructor
  · rintro h _ m ⟨x, mx, rfl, ex⟩ f i as k ⟨y, my, sy, ey⟩
    exact h x mx (fixed_class f) _ ex f y my (by rw [sy]; rfl) k ey
  · intro h x mx _ m ex f y my iy k ey
    obtain ⟨i, as, eq⟩ := (interface_iff _).mp iy
    exact h _ m ⟨_, mx, rfl, ex⟩ f i as k ⟨_, my, eq, ey⟩

private theorem any_fixed (xs : List Candidate) :
    xs.any (fun x => !interface x.ty && x.entry.get.any (fixed x.ty)) =
    (demands xs).any (fun p => fixed p.1 p.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true,
    Prod.exists, mem_candidate, fixed_iff]
  constructor
  · rintro ⟨x, mx, _, m, eq, f⟩
    exact ⟨x.ty, m, ⟨x, mx, rfl, eq⟩, f⟩
  · rintro ⟨_, m, ⟨x, mx, rfl, eq⟩, f⟩
    exact ⟨x, mx, Bool.eq_false_iff.mpr (fixed_class f), m, eq, f⟩

private theorem any_unknown (xs : List Candidate) :
    xs.any (fun x => x.entry.get.any (fun m => m.kind == .unknown)) = true ↔
      MemberKind.unknown ∈ (demands xs).map (fun p => p.2.kind) := by
  simp only [List.any_eq_true, Option.any_eq_true, beq_iff_eq, List.mem_map, Prod.exists, mem_candidate]
  constructor
  · rintro ⟨x, mx, m, eq, e⟩
    exact ⟨x.ty, m, ⟨x, mx, rfl, eq⟩, e⟩
  · rintro ⟨_, m, ⟨x, mx, rfl, eq⟩, e⟩
    exact ⟨x, mx, m, eq, e⟩

private theorem demands_append (xs ys : List Candidate) :
    demands (xs ++ ys) = demands xs ++ demands ys := List.filterMap_append

private def FixedSide (H : Hier) (Δ : Env) (n : NameId) (s t : Ty) : Prop :=
  ∀ u m, Demands H Δ n s u m → IsFixed u m → ∀ i as k, Demands H Δ n t (.iface i as) k →
    m.pub = true ∧ Fulfils H Δ m.kind k.kind

private def Joint (H : Hier) (Δ : Env) (n : NameId) (s t : Ty) : Prop :=
  ∃ u m v k, Demands H Δ n s u m ∧ Demands H Δ n t v k ∧
    ((∃ i as, u = .iface i as) ∨ ∃ i as, v = .iface i as)

private def OpenName (H : Hier) (Δ : Env) (n : NameId) (s t : Ty) : Prop :=
  Joint H Δ n s t →
  (∀ w j, Demands H Δ n s w j ∨ Demands H Δ n t w j → ¬ IsFixed w j) →
  ∃ ks, OneFor H Δ ks ∧ ∀ q, q ∈ ks ↔
    ∃ w j, (Demands H Δ n s w j ∨ Demands H Δ n t w j) ∧ q = j.kind

private theorem atName_iff (wf : Shaped H) (n : NameId) (s t : Ty) :
    atName H Δ (owners H Δ (above H Δ s)) (owners H Δ (above H Δ t)) n = true ↔
      FixedSide H Δ n s t ∧ FixedSide H Δ n t s ∧ OpenName H Δ n s t := by
  let a := candidates H n (owners H Δ (above H Δ s))
  let b := candidates H n (owners H Δ (above H Δ t))
  let xs := demands a
  let ys := demands b
  let ks := (xs ++ ys).map fun p => p.2.kind
  have left (u m) : (u, m) ∈ xs ↔ Demands H Δ n s u m := mem_demands wf
  have right (u m) : (u, m) ∈ ys ↔ Demands H Δ n t u m := mem_demands wf
  have both (u m) : (u, m) ∈ xs ++ ys ↔ Demands H Δ n s u m ∨ Demands H Δ n t u m := by
    rw [List.mem_append, left, right]
  have all (q) : q ∈ ks ↔ ∃ w j, (Demands H Δ n s w j ∨ Demands H Δ n t w j) ∧ q = j.kind := by
    simp only [ks, List.mem_map, Prod.exists, both, eq_comm (a := q)]
  have l (a : xs ≠ []) : ∃ u m, Demands H Δ n s u m := by
    obtain ⟨⟨u, m⟩, h⟩ := List.exists_mem_of_ne_nil xs a
    exact ⟨u, m, (left u m).mp h⟩
  have r (b : ys ≠ []) : ∃ v k, Demands H Δ n t v k := by
    obtain ⟨⟨v, k⟩, h⟩ := List.exists_mem_of_ne_nil ys b
    exact ⟨v, k, (right v k).mp h⟩
  have trigger : Joint H Δ n s t ↔ xs ≠ [] ∧ ys ≠ [] ∧
      (xs ++ ys).any (fun p => interface p.1) = true := by
    simp only [List.any_eq_true, Prod.exists, both, interface_iff]
    constructor
    · rintro ⟨u, m, v, k, a, b, i⟩
      refine ⟨List.ne_nil_of_mem ((left _ _).mpr a), List.ne_nil_of_mem ((right _ _).mpr b), ?_⟩
      rcases i with i | i
      · exact ⟨_, _, .inl a, i⟩
      · exact ⟨_, _, .inr b, i⟩
    · rintro ⟨x, y, u, m, a | b, i⟩
      · obtain ⟨_, _, d⟩ := r y
        exact ⟨_, _, _, _, a, d, .inl i⟩
      · obtain ⟨_, _, d⟩ := l x
        exact ⟨_, _, _, _, d, b, .inr i⟩
  have noFixed : (xs ++ ys).any (fun p => fixed p.1 p.2) = false ↔
      ∀ w j, Demands H Δ n s w j ∨ Demands H Δ n t w j → ¬ IsFixed w j := by
    rw [List.any_eq_false]
    simp only [Prod.forall, both, fixed_iff]
  change (serves H Δ a b && serves H Δ b a &&
    (((a ++ b).any (fun x => !interface x.ty && x.entry.get.any (fixed x.ty)) ||
    (a ++ b).any (fun x => x.entry.get.any (fun m => m.kind == .unknown))) ||
    (xs.isEmpty || ys.isEmpty || !(xs ++ ys).any (fun p => interface p.1) || known H Δ ks))) = true ↔ _
  rw [any_fixed, demands_append]
  have un := any_unknown (a ++ b)
  rw [demands_append] at un
  change ∀ u m, (u, m) ∈ demands a ↔ Demands H Δ n s u m at left
  change ∀ u m, (u, m) ∈ demands b ↔ Demands H Δ n t u m at right
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, serves_iff wf, left, right,
    Bool.not_eq_true', un, FixedSide, OpenName, trigger, ← noFixed]
  constructor
  · rintro ⟨⟨l, r⟩, o⟩
    refine ⟨l, r, ?_⟩
    rintro ⟨x, y, i⟩ nf
    refine ⟨ks, (oneFor_iff wf Δ ks).mp ?_, all⟩
    rcases o with (fx | unknown) | ((empty | empty) | off) | ok
    · rw [nf] at fx; cases fx
    · exact .inl unknown
    · exact (x empty).elim
    · exact (y empty).elim
    · rw [i] at off; cases off
    · exact .inr ok
  · rintro ⟨l, r, c⟩
    refine ⟨⟨l, r⟩, ?_⟩
    by_cases x : xs = []
    · exact .inr (.inl (.inl (.inl x)))
    by_cases y : ys = []
    · exact .inr (.inl (.inl (.inr y)))
    cases i : (xs ++ ys).any (fun p => interface p.1) with
    | false => exact .inr (.inl (.inr rfl))
    | true =>
      cases f : (xs ++ ys).any (fun p => fixed p.1 p.2) with
      | true => exact .inl (.inl rfl)
      | false =>
        obtain ⟨us, o, e⟩ := c ⟨x, y, i⟩ f
        rcases (oneFor_iff wf Δ ks).mpr (o.set fun q => (e q).trans (all q).symm) with unk | ok
        · exact .inl (.inr unk)
        · exact .inr (.inr ok)

private theorem members_iff (wf : Shaped H) (s t : Ty) (base : BasesAndRootsMeet H Δ s t) :
    members H Δ (above H Δ s) (above H Δ t) = true ↔ Compatible H Δ s t := by
  simp only [members, List.all_eq_true, List.mem_eraseDups, List.mem_append, atName_iff wf]
  constructor
  · intro h
    refine ⟨base, ?_, ?_⟩
    · rintro n u m i as k (⟨a, b⟩ | ⟨a, b⟩) f
      · exact (h n (.inr (name_covered wf b a ⟨_, _, rfl⟩))).1 u m a f i as k b
      · exact (h n (.inl (name_covered wf b a ⟨_, _, rfl⟩))).2.1 u m a f i as k b
    · intro n u m v k a b i
      have joint : Joint H Δ n s t := ⟨_, _, _, _, a, b, i⟩
      rcases i with i | i
      · exact (h n (.inl (name_covered wf a b i))).2.2 joint
      · exact (h n (.inr (name_covered wf b a i))).2.2 joint
  · intro c n _
    refine ⟨fun u m a f i as k b => c.fixed n u m i as k (.inl ⟨a, b⟩) f,
      fun u m a f i as k b => c.fixed n u m i as k (.inr ⟨a, b⟩) f, ?_⟩
    rintro ⟨u, m, v, k, a, b, i⟩
    exact c.open_ n u m v k a b i

end Meet

open Meet in
theorem canMeet_iff (wf : Shaped H) (Δ : Env) (s t : Ty) :
    canMeet H Δ s t = true ↔ CanMeet H Δ s t := by
  simp only [canMeet, Bool.or_eq_true, sub_iff wf, CanMeet, or_assoc, Bool.and_eq_true,
    bases_iff wf, roots_iff wf]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  change (BasesAndRootsMeet H Δ s t ∧ _) ↔ _
  exact ⟨fun ⟨b, m⟩ => (members_iff wf s t b).mp m, fun h => ⟨h.bases, (members_iff wf s t h.bases).mpr h⟩⟩

end Types
