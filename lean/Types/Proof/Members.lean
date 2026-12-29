module

public import Types.Proof.Dec.Order
import all Types.Normal
import all Types.Spec.Cap
import all Types.Spec.Assign
import all Types.Spec.Meet

public section

/-
An error in one member never makes two types exclude each other
(`CanMeet.hide`). The front end gives a member whose own types or constraints
have an error as `unknown`.
-/

namespace Types

/-- The project with the members of `bad` unknown. -/
def Hier.hide (H : Hier) (bad : OwnerRef → NameId → Bool) : Hier :=
  { H with member? := fun o n => (H.member? o n).map fun m =>
      if bad o n then { m with kind := .unknown } else m }

/-! ## Members matter to no relation on types -/

section
variable {H : Hier} {f : OwnerRef → NameId → Option Member} {Δ : Env}

/-- The project with other members. -/
abbrev Hier.with (H : Hier) (f : OwnerRef → NameId → Option Member) : Hier := { H with member? := f }

theorem Sub.with {s t : Ty} (h : Sub H Δ s t) : Sub (H.with f) Δ s t := by
  induction h with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | base e l b => exact Sub.base (H := H.with f) e l b
  | implements e l i => exact Sub.implements (H := H.with f) e l i
  | parent e l j => exact Sub.parent (H := H.with f) e l j
  | object e l => exact Sub.object (H := H.with f) e l
  | scene _ a => exact .scene a
  | bareScene t => exact Sub.bareScene (H := H.with f) t
  | param e m => exact .param e m

theorem sub_with {s t : Ty} : Sub (H.with f) Δ s t ↔ Sub H Δ s t :=
  ⟨fun h => Sub.with (H := H.with f) (f := H.member?) h, Sub.with⟩

theorem Keeps.with {s t : Ty} (h : Keeps H Δ s t) : Keeps (H.with f) Δ s t := by
  induction h with
  | sub h => exact .sub h.with
  | option _ a => exact .option a
  | result _ _ a b => exact .result a b
  | task _ a => exact .task a
  | settled _ a => exact .settled a
  | func a _ _ b c => exact .func a b c

theorem Needs.with {P : Facet} {t : Ty} {r : Need} (h : Needs H P t r) : Needs (H.with f) P t r := by
  have asks (P : Facet) (t : Ty) : (H.with f).asks P t = H.asks P t := by
    cases P <;> cases t <;> rfl
  induction h with
  | never a => exact .never ((asks _ _).trans a)
  | param => exact .param _ _
  | part a m _ ih => exact .part ((asks _ _).trans a) m ih
  | field a m _ ih => exact .field ((asks _ _).trans a) m ih
  | arg a m _ _ i j => exact .arg ((asks _ _).trans a) m i j

theorem Has.with {P : Facet} {t : Ty} (h : Has H Δ P t) : Has (H.with f) Δ P t :=
  fun r n => h r (Needs.with (H := H.with f) (f := H.member?) n)

theorem Finite.with {Φ : TypeParamId → Prop} {t : Ty} (h : Finite H Φ t) : Finite (H.with f) Φ t := by
  induction h with
  | leaf l => exact .leaf l
  | param h => exact .param h
  | ok _ a => exact .ok a
  | err _ a => exact .err a
  | record _ a => exact .record a
  | struct_ e _ a => exact Finite.struct_ (H := H.with f) e a
  | plain e => exact Finite.plain (H := H.with f) e
  | case e m _ a => exact Finite.case (H := H.with f) e m a

theorem Satisfies.with {ps : List TypeParam} {as : List Ty} (h : Satisfies H Δ ps as) :
    Satisfies (H.with f) Δ ps as :=
  ⟨h.1, fun p a m => ⟨fun u hu => ((h.2 p a m).1 u hu).with, fun c hc => ((h.2 p a m).2.1 c hc).with,
    fun d => ((h.2 p a m).2.2 d).with⟩⟩

theorem ShapedTy.with {t : Ty} (h : ShapedTy H Δ t) : ShapedTy (H.with f) Δ t := by
  induction h with
  | variant => exact .variant
  | builtin b => exact .builtin b
  | cls e l _ a => exact .cls (H := H.with f) e l a
  | iface e l _ a => exact .iface (H := H.with f) e l a
  | struct_ e l _ a => exact .struct_ (H := H.with f) e l a
  | enum_ e l _ a => exact .enum_ (H := H.with f) e l a
  | engineEnum e => exact .engineEnum (H := H.with f) e
  | packedScene _ a => exact .packedScene a
  | option _ a => exact .option a
  | array _ a => exact .array a
  | dict _ _ a b => exact .dict a b
  | result _ _ a b => exact .result a b
  | task _ a => exact .task a
  | settled _ a => exact .settled a
  | func _ _ _ _ n a b c d => exact .func a b c d n
  | signal _ a => exact .signal a
  | record l m n _ a => exact .record l m n a
  | param e => exact .param e

theorem ShapedEnv.with (h : ShapedEnv H Δ) : ShapedEnv (H.with f) Δ :=
  ⟨h.ids, fun p a u b => (h.uppers p a u b).with⟩

/-- `Shaped` says nothing of members. -/
theorem Shaped.with (h : Shaped H) : Shaped (H.with f) where
  classes c e i :=
    let k := h.classes c e i
    ⟨k.params.with, k.root, fun b a => (k.base b a).imp_left ShapedTy.with,
      fun b a => (k.ifaces b a).imp_left ShapedTy.with, k.engine⟩
  ifaces i e a :=
    let k := h.ifaces i e a
    ⟨k.params.with, fun b a => (k.parents b a).imp_left ShapedTy.with⟩
  structs s e a :=
    let k := h.structs s e a
    ⟨k.params.with, fun b a => (k.fields b a).imp fun _ => And.imp_right ShapedTy.with⟩
  enums d e a :=
    let k := h.enums d e a
    ⟨k.params.with, fun cs a c b g m => (k.fields cs a c b g m).with⟩
  object := h.object
  refCounted := h.refCounted.with
  resource := h.resource.with
  scene := h.scene.with
  node := h.node.with
  conversionError := h.conversionError
  cancelReason := h.cancelReason
  count := h.count

theorem BasesMeet.with {s t : Ty} (h : BasesMeet H Δ s t) : BasesMeet (H.with f) Δ s t := by
  simp only [BasesMeet, OnOneChain, sub_with] at h ⊢
  exact h

theorem BasesAndRootsMeet.with {s t : Ty} (h : BasesAndRootsMeet H Δ s t) :
    BasesAndRootsMeet (H.with f) Δ s t :=
  ⟨h.1.with, fun r q a b => (h.2 r q a b).with⟩

mutual
theorem HasUpper.with {ts : List Ty} : HasUpper H Δ ts → HasUpper (H.with f) Δ ts
  | .same t h => .same t h
  | .objects h => .objects h
  | .option h => .option h.with
  | .task h => .task h.with
  | .settled h => .settled h.with
  | .result a b => .result a.with b.with
  | .func a n h r p => .func a n h r.with fun i l => (p i l).with

theorem HasLower.with {ts : List Ty} : HasLower H Δ ts → HasLower (H.with f) Δ ts
  | .same t h => .same t h
  | .objects h b => .objects h fun s hs t ht => (b s hs t ht).with
  | .option h => .option h.with
  | .task h => .task h.with
  | .settled h => .settled h.with
  | .result a b => .result a.with b.with
  | .func a h r p => .func a h r.with fun i => (p i).with
end

theorem Conv.with {o : Origin} {s t : Ty} {k : ConvKind} (h : Conv H Δ o s t k) : Conv (H.with f) Δ o s t k := by
  have not {s t : Ty} (n : ¬ Keeps H Δ s t) : ¬ Keeps (H.with f) Δ s t := fun k => n (k.with (H := H.with f) (f := H.member?))
  have host {o : Origin} {t : Ty} (h : ToHost H Δ o t) : ToHost (H.with f) Δ o t := by
    cases h with
    | native h => exact .native h.with
    | signal e h => exact .signal e fun p m => (h p m).with
    | nullable e h => exact .nullable e fun p m => (h p m).with
  induction h with
  | same n => exact .same n
  | upcast v n k => exact .upcast v n k.with
  | widen free w => exact .widen free (by cases w <;> constructor <;> assumption)
  | option a b p r n _ ih => exact .option a b p (r.imp_right fun v => ⟨v.1, v.2.1, v.2.2.with⟩) (not n) ih
  | result n _ _ i j => exact .result (not n) i j
  | settled n _ i => exact .settled (not n) i
  | toVariant n h => exact .toVariant n (host h)
  | toArray h => exact .toArray h.with
  | toDict h => exact .toDict h.with
  | toCallable h => exact .toCallable h.with
  | toSignal h => exact .toSignal (host h)

theorem Enters.with {s t : Ty} (h : Enters H Δ s t) : Enters (H.with f) Δ s t :=
  h.imp (·.with) fun ⟨⟨k, c⟩, a, b, e⟩ => ⟨⟨k, c.with⟩, a.with, b.with, e⟩

theorem Stands.with {F G : FuncSig} (h : Stands H Δ F G) : Stands (H.with f) Δ F G :=
  ⟨h.1, h.2.1, fun i p' p a b => (h.2.2.1 i p' p a b).with, h.2.2.2.with⟩

theorem OneEntry.with {fs : List FuncSig} (h : OneEntry H Δ fs) : OneEntry (H.with f) Δ fs :=
  ⟨h.1, h.2.1.imp (·.with) fun ⟨k, l⟩ => ⟨k, l.with⟩, fun i => (h.2.2 i).imp (·.with) fun h t m => (h t m).with⟩

theorem Fulfils.with {m r : MemberKind} (h : Fulfils H Δ m r) : Fulfils (H.with f) Δ m r := by
  unfold Fulfils at h ⊢
  split at h
  · exact ⟨h.1.with, h.2.with⟩
  · exact h.with
  · obtain ⟨a, v, e, b⟩ := h; exact ⟨a.with, v, e, b.with⟩
  · exact h
  all_goals first | trivial | exact h.elim

theorem Shares.with {ms : List MethodSig} {n : Nat} {Γ : List TypeParam} (h : Shares H Δ ms n Γ) :
    Shares (H.with f) Δ ms n Γ := by
  simp only [Shares, sub_with] at h ⊢
  exact h

theorem OneFor.with {ks : List MemberKind} (h : OneFor H Δ ks) : OneFor (H.with f) Δ ks := by
  cases h with
  | unknown h => exact .unknown h
  | signal ps h => exact .signal ps h
  | writable t e h =>
    exact .writable t e fun k m => by obtain ⟨r, w, e, a, b⟩ := h k m; exact ⟨r, w, e, a.with, b⟩
  | readonly rs e h => exact .readonly rs e h.with
  | method ms n Γ e l s h => exact .method ms n Γ e l s.with h.with

end

/-! ## Finitely many types lie above one -/

theorem above_finite {H : Hier} (wf : Shaped H) (Δ : Env) (s : Ty) : ∃ L : List Ty, ∀ t, Sub H Δ s t ↔ t ∈ L := by
  have go (us : List Ty) (h : ∀ u ∈ us, ∃ L : List Ty, ∀ t, Sub H Δ u t ↔ t ∈ L) :
      ∃ L : List Ty, ∀ t, (∃ u ∈ us, Sub H Δ u t) ↔ t ∈ L := by
    induction us with
    | nil => exact ⟨[], by simp⟩
    | cons u us ih =>
      obtain ⟨L, hL⟩ := h u (.head _)
      obtain ⟨M, hM⟩ := ih fun u m => h u (.tail _ m)
      exact ⟨L ++ M, fun t => by simp [hL, ← hM]⟩
  induction s using (Lower.wf H).induction with
  | _ s ih =>
    obtain ⟨L, hL⟩ := go (upsOf H Δ s) fun u m => ih u ((mem_ups.mp m).lower wf)
    have roots : ∃ M : List Ty, ∀ t, (∃ a b, s = .packedScene a ∧ t = .packedScene b ∧ Sub H Δ a b) ↔ t ∈ M := by
      cases s with
      | packedScene a =>
        obtain ⟨M, hM⟩ := ih a (.inl (by simp [Ty.wraps]))
        refine ⟨M.map .packedScene, fun t => ?_⟩
        simp only [List.mem_map, ← hM]
        constructor
        · rintro ⟨_, b, ⟨⟩, rfl, h⟩; exact ⟨b, h, rfl⟩
        · rintro ⟨b, h, rfl⟩; exact ⟨_, b, rfl, rfl, h⟩
      | _ => exact ⟨[], by simp⟩
    obtain ⟨M, hM⟩ := roots
    exact ⟨s :: (L ++ M), fun t => by rw [Sub.step, hL, hM]; simp [eq_comm]⟩

/-- So a type asks for finitely many things under one name. -/
theorem demands_finite {H : Hier} (wf : Shaped H) (Δ : Env) (n : NameId) (s : Ty) :
    ∃ ks : List MemberKind, ∀ q, q ∈ ks ↔ ∃ w j, Demands H Δ n s w j ∧ q = j.kind := by
  obtain ⟨L, hL⟩ := above_finite wf Δ s
  have one (w : Ty) : ∃ ks : List MemberKind, ∀ q, q ∈ ks ↔ ∃ j, Demands H Δ n s w j ∧ q = j.kind := by
    by_cases h : ∃ j, Demands H Δ n s w j
    · obtain ⟨j, d⟩ := h
      refine ⟨[j.kind], fun q => ?_⟩
      have u : ∀ j', Demands H Δ n s w j' → j' = j := fun j' d' => by
        have a := d.2
        have b := d'.2
        cases a with
        | cls e _ m => cases b with
          | cls e' _ m' => cases e.symm.trans e'; cases m.symm.trans m'; rfl
        | iface e _ m => cases b with
          | iface e' _ m' => cases e.symm.trans e'; cases m.symm.trans m'; rfl
      rw [List.mem_singleton]
      exact ⟨fun e => ⟨j, d, e⟩, fun ⟨j', d', e⟩ => by rw [e, u j' d']⟩
    · exact ⟨[], fun q => by simpa using fun j d _ => h ⟨j, d⟩⟩
  have all : ∀ L : List Ty, ∃ ks : List MemberKind, ∀ q, q ∈ ks ↔
      ∃ w ∈ L, ∃ j, Demands H Δ n s w j ∧ q = j.kind := by
    intro L
    induction L with
    | nil => exact ⟨[], by simp⟩
    | cons w L ih =>
      obtain ⟨a, ha⟩ := one w
      obtain ⟨b, hb⟩ := ih
      exact ⟨a ++ b, fun q => by simp [ha, hb]⟩
  obtain ⟨ks, h⟩ := all L
  refine ⟨ks, fun q => (h q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, _, j, d, e⟩; exact ⟨w, j, d, e⟩
  · rintro ⟨w, j, d, e⟩; exact ⟨w, (hL w).mp d.1.1, j, d, e⟩

/-! ## Hiding members -/

/-- What a project with hidden members asks for is what the whole project does,
or `unknown`. -/
theorem Demands.hidden {H : Hier} {bad : OwnerRef → NameId → Bool} {Δ : Env} {n : NameId} {s u : Ty}
    {m : Member} (h : Demands (H.hide bad) Δ n s u m) :
    ∃ m', Demands H Δ n s u m' ∧ m.pub = m'.pub ∧ (m.kind = .unknown ∨ m = m') := by
  obtain ⟨⟨a, b⟩, d⟩ := h
  have asks : Asks H Δ s u := ⟨sub_with.mp a, b.imp id fun ⟨c, as, x, y⟩ => ⟨c, as, sub_with.mp x, sub_with.mp y⟩⟩
  have split {o : OwnerRef} {m : Member} (e : (H.hide bad).member? o n = some m) :
      ∃ m', H.member? o n = some m' ∧ m.pub = m'.pub ∧ (m.kind = .unknown ∨ m = m') := by
    obtain ⟨m', e', rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨m', e', ?_⟩
    split <;> simp
  cases d with
  | cls e nm em =>
    obtain ⟨m', e', p, k⟩ := split em
    refine ⟨_, ⟨asks, .cls e nm e'⟩, p, k.imp (fun k => ?_) fun k => by rw [k]⟩
    simp [k, MemberKind.subst]
  | iface e nm em =>
    obtain ⟨m', e', p, k⟩ := split em
    refine ⟨_, ⟨asks, .iface e nm e'⟩, p, k.imp (fun k => ?_) fun k => by rw [k]⟩
    simp [k, MemberKind.subst]

theorem Demands.hide {H : Hier} (bad : OwnerRef → NameId → Bool) {Δ : Env} {n : NameId} {s u : Ty}
    {m' : Member} (h : Demands H Δ n s u m') :
    ∃ m, Demands (H.hide bad) Δ n s u m ∧ (m.kind = .unknown ∨ m = m') := by
  obtain ⟨⟨a, b⟩, d⟩ := h
  have asks : Asks (H.hide bad) Δ s u :=
    ⟨sub_with.mpr a, b.imp id fun ⟨c, as, x, y⟩ => ⟨c, as, sub_with.mpr x, sub_with.mpr y⟩⟩
  have hid {o : OwnerRef} {m : Member} (e : H.member? o n = some m) :
      ∃ m', (H.hide bad).member? o n = some m' ∧ (m'.kind = .unknown ∨ m' = m) := by
    refine ⟨_, Option.map_eq_some_iff.mpr ⟨m, e, rfl⟩, ?_⟩
    split <;> simp
  cases d with
  | cls e nm em =>
    obtain ⟨m', e', k⟩ := hid em
    refine ⟨_, ⟨asks, .cls (H := H.hide bad) e nm e'⟩, k.imp (fun k => ?_) fun k => by rw [k]⟩
    simp [k, MemberKind.subst]
  | iface e nm em =>
    obtain ⟨m', e', k⟩ := hid em
    refine ⟨_, ⟨asks, .iface (H := H.hide bad) e nm e'⟩, k.imp (fun k => ?_) fun k => by rw [k]⟩
    simp [k, MemberKind.subst]

/-- Two types that can hold of one object still can when members are hidden: an
error in a member brings no second error that the types exclude each other. -/
theorem CanMeet.hide {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} (h : CanMeet H Δ s t)
    (bad : OwnerRef → NameId → Bool) : CanMeet (H.hide bad) Δ s t := by
  rcases h with h | h | h
  · exact .inl h.with
  · exact .inr (.inl h.with)
  refine .inr (.inr ⟨h.bases.with, ?_, ?_⟩)
  · intro n u m i as k hd fx
    have go {x y : Ty} (a : Demands (H.hide bad) Δ n x u m)
        (b : Demands (H.hide bad) Δ n y (.iface i as) k)
        (use : ∀ m k, Demands H Δ n x u m → Demands H Δ n y (.iface i as) k → IsFixed u m →
          m.pub = true ∧ Fulfils H Δ m.kind k.kind) :
        m.pub = true ∧ Fulfils (H.hide bad) Δ m.kind k.kind := by
      obtain ⟨m', a', _, em⟩ := a.hidden
      obtain ⟨k', b', _, ek⟩ := b.hidden
      cases em.resolve_left fx.2.1
      obtain ⟨p, q⟩ := use _ _ a' b' fx
      refine ⟨p, ?_⟩
      rcases ek with ek | rfl
      · rw [ek]; unfold Fulfils; split <;> simp_all
      · exact q.with
    rcases hd with ⟨a, b⟩ | ⟨a, b⟩
    · exact go a b fun _ _ a b => h.fixed _ _ _ _ _ _ (.inl ⟨a, b⟩)
    · exact go a b fun _ _ a b => h.fixed _ _ _ _ _ _ (.inr ⟨a, b⟩)
  · intro n u m v k a b i nf
    obtain ⟨as, ha⟩ := demands_finite (H := H.hide bad) wf.with Δ n s
    obtain ⟨bs, hb⟩ := demands_finite (H := H.hide bad) wf.with Δ n t
    have all : ∀ q, q ∈ as ++ bs ↔ ∃ w j, (Demands (H.hide bad) Δ n s w j ∨
        Demands (H.hide bad) Δ n t w j) ∧ q = j.kind := fun q => by
      rw [List.mem_append, ha, hb]
      constructor
      · rintro (⟨w, j, d, e⟩ | ⟨w, j, d, e⟩)
        · exact ⟨w, j, .inl d, e⟩
        · exact ⟨w, j, .inr d, e⟩
      · rintro ⟨w, j, d | d, e⟩
        · exact .inl ⟨w, j, d, e⟩
        · exact .inr ⟨w, j, d, e⟩
    by_cases un : .unknown ∈ as ++ bs
    · exact ⟨_, .unknown un, all⟩
    -- Nothing that counts here is hidden, so the whole project says the same.
    have back {x w j} (hx : x = s ∨ x = t) (d : Demands (H.hide bad) Δ n x w j) : Demands H Δ n x w j := by
      obtain ⟨j', d', _, e⟩ := d.hidden
      rcases e with e | rfl
      · refine absurd ((all _).mpr ⟨w, j, ?_, e.symm⟩) un
        rcases hx with rfl | rfl
        · exact .inl d
        · exact .inr d
      · exact d'
    have forth {x w j} (hx : x = s ∨ x = t) (d : Demands H Δ n x w j) : Demands (H.hide bad) Δ n x w j := by
      obtain ⟨j', d', e⟩ := d.hide bad
      rcases e with e | rfl
      · refine absurd ((all _).mpr ⟨w, j', ?_, e.symm⟩) un
        rcases hx with rfl | rfl
        · exact .inl d'
        · exact .inr d'
      · exact d'
    obtain ⟨ks, one, hk⟩ := h.open_ n u m v k (back (.inl rfl) a) (back (.inr rfl) b) i
      fun w j d => nf w j (d.imp (forth (.inl rfl)) (forth (.inr rfl)))
    refine ⟨ks, one.with, fun q => (hk q).trans ?_⟩
    constructor
    · rintro ⟨w, j, d, e⟩; exact ⟨w, j, d.imp (forth (.inl rfl)) (forth (.inr rfl)), e⟩
    · rintro ⟨w, j, d, e⟩; exact ⟨w, j, d.imp (back (.inl rfl)) (back (.inr rfl)), e⟩

end Types
