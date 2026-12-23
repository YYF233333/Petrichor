import Front.Proof.Reads
import Types.Proof.Dec.Order

/-
What the other relations between types rest on, over the relations themselves:
the functions that decide them are not written yet, and have theorems that say
they do.
-/

namespace Front
open Types
variable {v w : DeclView}

/-! ## Two hierarchies that agree -/

/-- `H` and `H'` agree on the types that `Free` allows, for everything that a
conversion asks of them. -/
structure Agree (H H' : Hier) (Δ : Env) (low high : Ty → Prop) : Prop where
  keeps : ∀ s t, low s → high t → (Keeps H Δ s t ↔ Keeps H' Δ s t)
  has : ∀ P t, P = .native ∨ P = .notNil → (Has H Δ P t ↔ Has H' Δ P t)
  plain : ∀ e, H.isPlainEnum e = H'.isPlainEnum e

theorem Agree.symm {H H' : Hier} {Δ : Env} {low high : Ty → Prop} (a : Agree H H' Δ low high) :
    Agree H' H Δ low high :=
  ⟨fun s t l u => (a.keeps s t l u).symm, fun P t o => (a.has P t o).symm, fun e => (a.plain e).symm⟩

theorem sub_rel (h : v.Mends w) {Δ : Env} {s : Ty} (t : Ty) (o : Free v (lows v.own Δ true s)) :
    Sub v.hier Δ s t ↔ Sub w.hier Δ s t := by
  rw [← sub_iff h.shaped.1, ← sub_iff h.shaped.2, sub_same h Δ t s o]

theorem keeps_rel (h : v.Mends w) {Δ : Env} {s t : Ty} (o : Free v (lows v.own Δ true s))
    (p : Free v (lows v.own Δ false t)) : Keeps v.hier Δ s t ↔ Keeps w.hier Δ s t := by
  rw [← keeps_iff h.shaped.1, ← keeps_iff h.shaped.2, (keeps_same_all h Δ).1 s t o p]

/-- What crosses to the host as it is asks for nothing in a struct or an enum
with fields. -/
def ForHost (P : Facet) : Prop := P ≠ .default ∧ P ≠ .ord ∧ P ≠ .data

theorem asks_host (h : v.Mends w) {P : Facet} (o : ForHost P) (t : Ty) :
    v.hier.asks P t = w.hier.asks P t ∧ (∀ ps, v.hier.asks P t = .parts ps → ∀ q ∈ ps, ForHost q.1) ∧
    ∀ ps args tys, v.hier.asks P t ≠ .fields ps args tys := by
  have plain := plainEnum_same h
  obtain ⟨a, b, c⟩ := o
  have none (Q : Prop) (ps : List (Facet × Ty)) (e : yes = .parts ps) : ∀ q ∈ ps, Q := by cases e; simp
  have func (ps qs : List Ty) (r : Option Ty) (t : Ty) (q : Facet × Ty) (m : q ∈ funcParts ps qs r t) :
      ForHost q.1 := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp m
    simp [ForHost]
  cases P <;> try contradiction
  all_goals cases t
  case native.func x _ _ _ _ | elem.func x _ _ _ _ | key.func x _ _ _ _ =>
    cases x
    · exact ⟨rfl, fun ps e => by cases e; exact func _ _ _ _, fun _ _ _ e => by cases e⟩
    · exact ⟨rfl, fun ps e => (by cases e), fun _ _ _ e => by cases e⟩
  all_goals
    simp only [Hier.asks, plain, ask, yes]
    refine ⟨trivial, fun ps e => ?_, fun ps args tys e => ?_⟩
    · first
        | (cases e; done)
        | (split at e <;> cases e <;> simp; done)
        | (cases e; simp [ForHost]; done)
    · first | (cases e; done) | (split at e <;> cases e; done)

theorem needs_host (h : v.Mends w) {P : Facet} {t : Ty} {r : Need} (o : ForHost P) :
    Needs v.hier P t r ↔ Needs w.hier P t r := by
  constructor <;> intro n <;> induction n with
  | param P p => exact .param P p
  | never a =>
    obtain ⟨e, _⟩ := asks_host h o _
    first | exact .never (e ▸ a) | exact .never (e.symm ▸ a)
  | part a m _ i =>
    obtain ⟨e, q, _⟩ := asks_host h o _
    first
      | exact .part (e ▸ a) m (i (q _ a _ m))
      | exact .part (e.symm ▸ a) m (i (q _ (e.symm ▸ a) _ m))
  | field a _ _ _ | arg a _ _ _ _ _ =>
    obtain ⟨e, _, f⟩ := asks_host h o _
    first | exact (f _ _ _ a).elim | exact (f _ _ _ (e.symm ▸ a)).elim

theorem agree (h : v.Mends w) (Δ : Env) : Agree v.hier w.hier Δ (fun s => Free v (lows v.own Δ true s))
    (fun t => Free v (lows v.own Δ false t)) where
  keeps _ _ o p := keeps_rel h o p
  has P t o := by
    have o : ForHost P := by rcases o with rfl | rfl <;> simp [ForHost]
    exact ⟨fun k r n => k r ((needs_host h o).mpr n), fun k r n => k r ((needs_host h o).mp n)⟩
  plain e := (plainEnum_same h e).symm

/-! ## `Conv` -/

theorem lows_options (own : DeclId → Bool) (Δ : Env) (low : Bool) (n : Nat) (t : Ty) :
    lows own Δ low (Ty.options n t) = lows own Δ low t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Ty.options, lows, ih]

theorem toHost_go {H H' : Hier} {Δ : Env} {low high : Ty → Prop} (a : Agree H H' Δ low high) {o : Origin} {t : Ty}
    (c : ToHost H Δ o t) : ToHost H' Δ o t := by
  cases c with
  | native k => exact .native ((a.has _ _ (.inl rfl)).mp k)
  | signal e k => exact .signal e fun p m => (a.has _ _ (.inl rfl)).mp (k p m)
  | nullable e k => exact .nullable e fun p m => (a.has _ _ (.inl rfl)).mp (k p m)

theorem widens_go {H H' : Hier} (e : ∀ e, H.isPlainEnum e = H'.isPlainEnum e) {s t : Ty} (c : Widens H s t) :
    Widens H' s t := by
  cases c with
  | enumInt k => exact .enumInt (e _ ▸ k)
  | enumFloat k => exact .enumFloat (e _ ▸ k)
  | int => exact .int
  | vector2 => exact .vector2
  | vector3 => exact .vector3
  | vector4 => exact .vector4
  | rect2 => exact .rect2
  | toName => exact .toName
  | ofName => exact .ofName
  | toPath => exact .toPath
  | ofPath => exact .ofPath
  | boolInt => exact .boolInt
  | boolFloat => exact .boolFloat
  | basis => exact .basis
  | plane => exact .plane
  | space => exact .space

theorem conv_go {H H' : Hier} {Δ : Env} {own : DeclId → Bool} {ok : List Item → Prop}
    (split : ∀ a b, ok (a ++ b) → ok a ∧ ok b)
    (a : Agree H H' Δ (fun s => ok (lows own Δ true s)) (fun t => ok (lows own Δ false t)))
    {o : Origin} {s t : Ty} {k : ConvKind} (c : Conv H Δ o s t k) :
    ok (lows own Δ true s) → ok (lows own Δ false t) → Conv H' Δ o s t k := by
  induction c with
  | same n => exact fun _ _ => .same n
  | upcast n m k => exact fun l u => .upcast n m ((a.keeps _ _ l u).mp k)
  | widen k => exact fun _ _ => .widen (widens_go a.plain k)
  | @option o s t n m j p q r x e k _ i =>
    intro l u
    refine .option (k := j) p q r x (fun y z => (e y z).imp (a.has _ _ (.inr rfl)).mp id) (fun j => k ((a.keeps _ _ l u).mpr j)) ?_
    rw [lows_options] at l u
    exact i l u
  | @result _ _ _ _ _ k' l' n _ _ i j =>
    intro l u
    refine .result (k := k') (l := l') (fun x => n ((a.keeps _ _ l u).mpr x)) ?_ ?_
    · simp only [lows] at l u
      exact i (split _ _ l).1 (split _ _ u).1
    · simp only [lows] at l u
      exact j (split _ _ l).2 (split _ _ u).2
  | @settled _ _ _ k' n _ i =>
    intro l u
    refine .settled (k := k') (fun x => n ((a.keeps _ _ l u).mpr x)) ?_
    simp only [lows] at l u
    exact i l u
  | toVariant n k => exact fun _ _ => .toVariant n (toHost_go a k)
  | toArray k => exact fun _ _ => .toArray ((a.has _ _ (.inl rfl)).mp k)
  | toDict k => exact fun _ _ => .toDict ((a.has _ _ (.inl rfl)).mp k)
  | toCallable k => exact fun _ _ => .toCallable ((a.has _ _ (.inl rfl)).mp k)
  | toSignal k => exact fun _ _ => .toSignal (toHost_go a k)

/-- `s ⇒ t` rests on the headers that `s ⊑ t` rests on. -/
theorem conv_same (h : v.Mends w) {Δ : Env} {o : Origin} {s t : Ty} {k : ConvKind}
    (l : Free v (lows v.own Δ true s)) (u : Free v (lows v.own Δ false t)) :
    Conv v.hier Δ o s t k ↔ Conv w.hier Δ o s t k :=
  ⟨fun c => conv_go (fun _ _ => Free.append.mp) (agree h Δ) c l u,
   fun c => conv_go (fun _ _ => Free.append.mp) (agree h Δ).symm c l u⟩

/-! ## `==` and `<` -/

theorem isNumeric_same (h : v.Mends w) (t : Ty) : v.hier.isNumeric t = w.hier.isNumeric t := by
  unfold Hier.isNumeric
  split
  · exact (plainEnum_same h _).symm
  · rfl

theorem goesBare_go {H H' : Hier} {Δ : Env} {low high : Ty → Prop} (a : Agree H H' Δ low high) {s t : Ty}
    (c : GoesBare H Δ s t) : GoesBare H' Δ s t := by
  cases c with
  | array k => exact .array ((a.has _ _ (.inl rfl)).mp k)
  | dict k => exact .dict ((a.has _ _ (.inl rfl)).mp k)

theorem eqInner_go {H H' : Hier} {Δ : Env} {low high : Ty → Prop} (a : Agree H H' Δ low high)
    (n : ∀ t, H.isNumeric t = H'.isNumeric t) {o o' : Origin} {s t : Ty} (c : EqInner H Δ o o' s t) :
    EqInner H' Δ o o' s t := by
  cases c with
  | same k => exact .same k
  | numbers k l m => exact .numbers (n _ ▸ k) (n _ ▸ l) m
  | texts k l => exact .texts k l
  | objects k l => exact .objects k l
  | variantLeft k => exact .variantLeft (toHost_go a k)
  | variantRight k => exact .variantRight (toHost_go a k)
  | bareLeft k => exact .bareLeft (goesBare_go a k)
  | bareRight k => exact .bareRight (goesBare_go a k)

/-- `==` rests on no item. -/
theorem eqable_same (h : v.Mends w) {Δ : Env} {o o' : Origin} {s t : Ty} :
    Eqable v.hier Δ o o' s t ↔ Eqable w.hier Δ o o' s t :=
  ⟨eqInner_go (agree h Δ) (isNumeric_same h), eqInner_go (agree h Δ).symm fun t => (isNumeric_same h t).symm⟩

/-- `<` goes through fields, so it is for `Judge.demand`. -/
theorem orderable_back (h : v.Mends w) {Δ : Env} {s t : Ty} (c : Orderable w.hier Δ s t) :
    Orderable v.hier Δ s t := by
  cases c with
  | same k => exact .same (has_back h k)
  | numbers k l m => exact .numbers (isNumeric_same h _ ▸ k) (isNumeric_same h _ ▸ l) m
  | texts k l => exact .texts k l

theorem encodes_back (h : v.Mends w) {Δ : Env} {o : Origin} {t : Ty} (c : Encodes w.hier Δ o t) :
    Encodes v.hier Δ o t := ⟨has_back h c.1, c.2⟩

/-! ## Constraints

They rest on the headers above the type arguments, and go through fields: so a
demand, made once these headers are known to have no fault. -/

theorem satisfies_back (h : v.Mends w) {Δ : Env} {ps : List TypeParam} {args : List Ty}
    (o : ∀ a ∈ args, Free v (lows v.own Δ true a)) (c : Satisfies w.hier Δ ps args) :
    Satisfies v.hier Δ ps args := by
  refine ⟨c.1, fun p a m => ?_⟩
  obtain ⟨x, y, z⟩ := c.2 p a m
  exact ⟨fun u k => (sub_rel h _ (o a (List.of_mem_zip m).2)).mpr (x u k), fun k n => has_back h (y k n),
    fun n => finite_back h (z n)⟩

/-- The constraints around `d` have no error. -/
def Bounded (v : DeclView) (d : DeclId) : Prop :=
  ∀ a ∈ v.around d, v.arity a ≠ 0 → (v.item (.params a)).fault = false

theorem bounded_iff {d : DeclId} : v.bounded d = true ↔ Bounded v d := by
  simp only [DeclView.bounded, List.all_eq_true, Bounded, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
  exact forall_congr' fun a => forall_congr' fun _ => ⟨fun k n => k.resolve_left n, fun k => by
    by_cases n : v.arity a = 0
    · exact .inl n
    · exact .inr (k n)⟩

theorem env_same (h : v.Mends w) {d : DeclId} (o : Bounded v d) : v.env d = w.env d := by
  unfold DeclView.env
  rw [← around_same h.facts]
  refine congrArg List.flatten (List.map_congr_left fun a m => ?_)
  unfold DeclView.ownParams
  rw [← arity_same h.facts]
  split
  · rfl
  · rename_i n
    rw [item_same h (i := .params a) (o a (List.mem_reverse.mp m) n)]

/-- What the type `u` has to meet at its own type arguments has no error. -/
def Checked (v : DeclView) (Δ : Env) (u : Ty) : Prop :=
  Free v (lows v.own Δ true u) ∧ (∀ a ∈ u.children, Free v (lows v.own Δ true a)) ∧
  match u with
  | .cls (.script d) _ | .iface d _ | .struct_ d _ | .enum_ (.script d) _ => Bounded v d
  | _ => True

theorem wfTy_back (h : v.Mends w) {Δ : Env} {t : Ty} (o : ∀ u, Occurs u t → Checked v Δ u)
    (c : WfTy w.hier Δ t) : WfTy v.hier Δ t := by
  refine ⟨shape_same h.facts.symm c.shaped, fun u m => ?_⟩
  have k := c.args u m
  obtain ⟨o₁, o₂, o₃⟩ := o u m
  cases u with
  | packedScene r =>
    have e : v.hier.node = w.hier.node := by simp [Hier.node, DeclView.hier, name_same h.facts]
    show Sub v.hier Δ r v.hier.node
    rw [e]
    exact (sub_rel h _ (o₂ r (by simp [TyN.children]))).mpr k
  | cls c args =>
    intro x hx
    have hx : v.cls? c = some x := hx
    refine satisfies_back h o₂ ?_
    cases c with
    | engine n => exact k x (by simpa only [DeclView.hier, DeclView.cls?, h.facts] using hx)
    | script d =>
      simp only [DeclView.cls?] at hx
      split at hx
      · rename_i y hy
        split at hx <;> cases hx
        rw [show v.env d = w.env d from env_same h o₃]
        have : ∃ y, w.hier.cls? (.script d) = some y ∧ y.typeParams = w.env d :=
          ⟨_, by simp only [DeclView.hier, DeclView.cls?, ← decl_same h.facts, *, ite_true]; rfl, rfl⟩
        obtain ⟨y', hy', e⟩ := this
        exact e ▸ k y' hy'
      · exact k x (by simp only [DeclView.hier, DeclView.cls?, ← decl_same h.facts, *, ← h.facts])
  | iface d args =>
    intro x hx
    have hx : v.iface? d = some x := hx
    refine satisfies_back h o₂ ?_
    simp only [DeclView.iface?] at hx
    split at hx <;> try cases hx
    split at hx <;> cases hx
    rw [show v.env d = w.env d from env_same h o₃]
    have : ∃ y, w.hier.iface? d = some y ∧ y.typeParams = w.env d :=
      ⟨_, by simp only [DeclView.hier, DeclView.iface?, ← decl_same h.facts, *, ite_true]; rfl, rfl⟩
    obtain ⟨y', hy', e⟩ := this
    exact e ▸ k y' hy'
  | struct_ d args =>
    intro x hx
    have hx : v.struct? d = some x := hx
    refine satisfies_back h o₂ ?_
    simp only [DeclView.struct?] at hx
    split at hx <;> try cases hx
    split at hx <;> cases hx
    rw [show v.env d = w.env d from env_same h o₃]
    have : ∃ y, w.hier.struct? d = some y ∧ y.typeParams = w.env d :=
      ⟨_, by simp only [DeclView.hier, DeclView.struct?, ← decl_same h.facts, *, ite_true]; rfl, rfl⟩
    obtain ⟨y', hy', e⟩ := this
    exact e ▸ k y' hy'
  | enum_ e args =>
    cases e with
    | engine n m => trivial
    | script d =>
      intro x hx
      have hx : v.enum? d = some x := hx
      refine satisfies_back h o₂ ?_
      simp only [DeclView.enum?] at hx
      split at hx <;> try cases hx
      split at hx <;> cases hx
      rw [show v.env d = w.env d from env_same h o₃]
      have : ∃ y, w.hier.enum? d = some y ∧ y.typeParams = w.env d :=
        ⟨_, by simp only [DeclView.hier, DeclView.enum?, ← decl_same h.facts, *, ite_true]; rfl, rfl⟩
      obtain ⟨y', hy', e⟩ := this
      exact e ▸ k y' hy'
  | _ => trivial

/-! ## Members -/

/-- `F` may stand for `G` under the constraints of `G`'s own type parameters. -/
theorem replaces_back (h : v.Mends w) {Δ : Env} {F G : MethodSig}
    (a : ∀ p ∈ G.typeParams, Free v (lows v.own (G.typeParams ++ Δ) true p.ty))
    (l : Free v (lows v.own (G.typeParams ++ Δ) true (F.at G.typeParams).ty))
    (u : Free v (lows v.own (G.typeParams ++ Δ) false G.sig.ty)) (c : Replaces w.hier Δ F G) :
    Replaces v.hier Δ F G := by
  refine ⟨satisfies_back h (fun x m => ?_) c.1, (keeps_rel h l u).mpr c.2⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
  exact a p hp

/-! ## `is` and `as` -/

/-- Beside two types of objects, whose members are compared, `is` rests on what
`s ⊑ t` rests on. -/
theorem testable_back (h : v.Mends w) {Δ : Env} {s t : Ty} (l : Free v (lows v.own Δ true s))
    (u : Free v (lows v.own Δ false t)) (meet : CanMeet w.hier Δ s t → CanMeet v.hier Δ s t)
    (c : Testable w.hier Δ s t) : Testable v.hier Δ s t := by
  have a := agree h Δ
  have labels {t : Ty} (k : Labels w.hier t) : Labels v.hier t := by
    cases k with
    | variant => exact .variant
    | builtin b => exact .builtin b
    | cls c => exact .cls c
    | nullable c => exact .nullable c
    | engineEnum k => exact .engineEnum (a.plain _ ▸ k)
  cases c with
  | keeps k => exact .keeps ((keeps_rel h l u).mpr k)
  | objects x y k => exact .objects x y (meet k)
  | builtin b => exact .builtin b
  | object x => exact .object x
  | engineEnum k => exact .engineEnum (a.plain _ ▸ k)
  | array x k => exact .array x (labels k)
  | dict x k k' n => exact .dict x (labels k) (labels k') ((a.has _ _ (.inl rfl)).mpr n)
  | func x => exact .func x
  | signal x n => exact .signal x fun p m => (a.has _ _ (.inl rfl)).mpr (n p m)

/-! ## Above a type without a fault -/

theorem ifaces_free {is : List IfaceApp} (f : v.ifacesFault is = []) :
    ∀ i ∈ is, (Item.iface i.iface).failed (v.item (.iface i.iface)) = false := ifacesFault_mem f

theorem class_free {c : ClassRef} (f : v.classFault c = []) : Free v (clsRead v.own c) := by
  intro i m
  cases c with
  | engine n => cases m
  | script d =>
    simp only [clsRead] at m
    split at m
    · rename_i k
      cases List.mem_singleton.mp m
      simp only [DeclView.classFault, show (v.decl? d).isSome = true from k, Bool.true_and] at f
      split at f
      · cases f
      · rename_i n; simpa [Item.failed] using n
    · cases m

/-- All that lies above a type whose headers have no fault has none. -/
theorem sub_free (h : v.Mends w) {Δ : Env} {s u : Ty} (k : Sub v.hier Δ s u)
    (o : Free v (lows v.own Δ true s)) : Free v (lows v.own Δ true u) := by
  induction k with
  | refl => exact o
  | trans _ _ i j => exact j (i o)
  | @base c e args b hc _ hb =>
    have f := read_sound (v := v) (c := c) o
    rcases cls_same h c f with ⟨n, _⟩ | ⟨x, y, hx, _, k⟩
    · cases n.symm.trans hc
    · cases hx.symm.trans hc
      exact class_free (k.baseSound b hb)
  | @implements c e args i hc _ hi =>
    have f := read_sound (v := v) (c := c) o
    rcases cls_same h c f with ⟨n, _⟩ | ⟨x, y, hx, _, k⟩
    · cases n.symm.trans hc
    · cases hx.symm.trans hc
      intro x m
      cases List.mem_singleton.mp m
      exact ifaces_free k.implementsSound i hi
  | @parent i e args j hc _ hj =>
    rcases iface_up h i (o _ (.head _)) with ⟨n, _⟩ | ⟨x, y, hx, _, _, _, _, k⟩
    · cases n.symm.trans hc
    · cases hx.symm.trans hc
      intro x m
      cases List.mem_singleton.mp m
      exact ifaces_free k j hj
  | object _ _ => simp [Hier.object, lows, clsRead, Free]
  | scene _ i => simp only [lows] at o ⊢; exact i o
  | bareScene => simp [Hier.scene, lows, clsRead, Free]
  | @param p b u hb hu =>
    have o : Free v (b.uppers.flatMap (upperRead v.own)) := by simpa only [lows, hb, ite_true, Option.elim_some] using o
    intro i m
    refine o i (List.mem_flatMap.mpr ⟨u, hu, ?_⟩)
    cases u <;> exact m

end Front
