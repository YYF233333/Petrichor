module

public import Types.Normal
public import Types.Spec
import all Types.Normal
import all Types.Spec.Cap
import all Types.Spec.Meet

public section

/-
What a generic body establishes about its type parameters holds for every
choice of type arguments that meets the constraints (02:315). This is what
lets a body be checked once.
-/

namespace Types

theorem subst_eq (σ : Subst Unit) (t : Ty) : t.subst σ = TyN.replace Ty.mkFunc σ t := by rfl

@[simp] theorem subst_void (σ : Subst Unit) : Ty.subst σ .void = .void := by rfl
@[simp] theorem subst_variant (σ : Subst Unit) : Ty.subst σ .variant = .variant := by rfl
@[simp] theorem subst_builtin (σ : Subst Unit) (b : Builtin) : Ty.subst σ (.builtin b) = .builtin b := by rfl
@[simp] theorem subst_param (σ : Subst Unit) (p : TypeParamId) : Ty.subst σ (.param p) = σ.get p := by rfl
@[simp] theorem subst_cls (σ : Subst Unit) (c : ClassRef) (as : List Ty) :
    Ty.subst σ (.cls c as) = .cls c (as.map (Ty.subst σ)) := by
  simp [Ty.subst, TyN.replace, TyN.replaces_eq_map]
@[simp] theorem subst_iface (σ : Subst Unit) (i : DeclId) (as : List Ty) :
    Ty.subst σ (.iface i as) = .iface i (as.map (Ty.subst σ)) := by
  simp [Ty.subst, TyN.replace, TyN.replaces_eq_map]
@[simp] theorem subst_struct (σ : Subst Unit) (s : DeclId) (as : List Ty) :
    Ty.subst σ (.struct_ s as) = .struct_ s (as.map (Ty.subst σ)) := by
  simp [Ty.subst, TyN.replace, TyN.replaces_eq_map]
@[simp] theorem subst_enum (σ : Subst Unit) (e : EnumRef) (as : List Ty) :
    Ty.subst σ (.enum_ e as) = .enum_ e (as.map (Ty.subst σ)) := by
  simp [Ty.subst, TyN.replace, TyN.replaces_eq_map]
@[simp] theorem subst_scene (σ : Subst Unit) (t : Ty) :
    Ty.subst σ (.packedScene t) = .packedScene (t.subst σ) := by rfl
@[simp] theorem subst_option (σ : Subst Unit) (t : Ty) :
    Ty.subst σ (.option t) = .option (t.subst σ) := by rfl
@[simp] theorem subst_array (σ : Subst Unit) (t : Ty) :
    Ty.subst σ (.array t) = .array (t.subst σ) := by rfl
@[simp] theorem subst_task (σ : Subst Unit) (t : Ty) :
    Ty.subst σ (.task t) = .task (t.subst σ) := by rfl
@[simp] theorem subst_settled (σ : Subst Unit) (t : Ty) :
    Ty.subst σ (.settled t) = .settled (t.subst σ) := by rfl
@[simp] theorem subst_dict (σ : Subst Unit) (s t : Ty) :
    Ty.subst σ (.dict s t) = .dict (s.subst σ) (t.subst σ) := by rfl
@[simp] theorem subst_result (σ : Subst Unit) (s t : Ty) :
    Ty.subst σ (.result s t) = .result (s.subst σ) (t.subst σ) := by rfl
@[simp] theorem subst_signal (σ : Subst Unit) (n : Unit) (ps : List Ty) :
    Ty.subst σ (.signal n ps) = .signal n (ps.map (Ty.subst σ)) := by
  simp [Ty.subst, TyN.replace, TyN.replaces_eq_map]
@[simp] theorem subst_record (σ : Subst Unit) (ns : List NameId) (ts : List Ty) :
    Ty.subst σ (.record ns ts) = .record ns (ts.map (Ty.subst σ)) := by
  simp [Ty.subst, TyN.replace, TyN.replaces_eq_map]
theorem subst_mkFunc (σ : Subst Unit) (a : Bool) (ps qs : List Ty) (r : Option Ty) (t : Ty) :
    Ty.subst σ (Ty.mkFunc a ps qs r t) =
      Ty.mkFunc a (ps.map (Ty.subst σ)) (qs.map (Ty.subst σ)) (r.map (Ty.subst σ)) (t.subst σ) :=
  replace_mkFunc σ a ps qs r t
theorem subst_func (σ : Subst Unit) (a : Bool) (ps qs : List Ty) (r : Option Ty) (t : Ty) :
    Ty.subst σ (.func a ps qs r t) =
      Ty.mkFunc a (ps.map (Ty.subst σ)) (qs.map (Ty.subst σ)) (r.map (Ty.subst σ)) (t.subst σ) := by
  cases r <;> simp [Ty.subst, TyN.replace, TyN.replaces_eq_map, TyN.replace?] <;> rfl

/-! ## One substitution after another -/

theorem get_of_map (ps : List TypeParam) (args : List Ty) (f : Ty → Ty) (p : TypeParamId)
    (h : args.length = ps.length) (m : p ∈ ps.map (·.id)) :
    (Subst.of ps (args.map f)).get p = f ((Subst.of ps args).get p) := by
  induction ps generalizing args with
  | nil => simp at m
  | cons q ps ih =>
    cases args with
    | nil => simp at h
    | cons a args =>
      simp only [Subst.get, Subst.of, List.map_cons, List.zip_cons_cons, List.lookup_cons] at ih ⊢
      cases e : p == q.id with
      | true => rfl
      | false =>
        refine ih args (by simpa using h) ?_
        rcases List.mem_cons.mp m with e' | m
        · simp [e'] at e
        · exact m

theorem bound_mem {Δ : Env} {p : TypeParamId} {b : Bound} (h : Δ.bound? p = some b) :
    ⟨p, b⟩ ∈ Δ := by
  simp only [Env.bound?, Option.map_eq_some_iff] at h
  obtain ⟨q, m, rfl⟩ := h
  have := List.find?_some m
  have e : q.id = p := by simpa using this
  subst e
  exact List.mem_of_find?_eq_some m

/-- Arguments first, then `σ`: the same as the arguments after `σ`. -/
theorem subst_subst {H : Hier} {ps : List TypeParam} {t : Ty} (w : ShapedTy H ps t) (args : List Ty)
    (h : args.length = ps.length) (σ : Subst Unit) :
    (t.subst (.of ps args)).subst σ = t.subst (.of ps (args.map (Ty.subst σ))) := by
  have void_or {s : Ty} (ih : s ≠ .void →
      (s.subst (.of ps args)).subst σ = s.subst (.of ps (args.map (Ty.subst σ)))) :
      (s.subst (.of ps args)).subst σ = s.subst (.of ps (args.map (Ty.subst σ))) := by
    by_cases e : s = .void
    · subst e; rfl
    · exact ih e
  induction w with
  | func _ _ _ _ _ h₁ h₂ h₃ h₄ =>
    rename_i r _ _ _ _ _ _
    simp only [subst_func, subst_mkFunc, List.map_map, void_or h₄]
    congr 1
    · exact List.map_congr_left h₁
    · exact List.map_congr_left h₂
    · cases r with
      | none => rfl
      | some r => simp [h₃ r rfl]
  | param b =>
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp b
    exact (get_of_map ps args _ _ h (List.mem_map.mpr ⟨_, bound_mem e, rfl⟩)).symm
  | task _ ih | settled _ ih => simp [void_or ih]
  | _ => simp_all

theorem get_mem {ps : List TypeParam} {args : List Ty} (h : args.length = ps.length)
    {p : TypeParamId} (m : p ∈ ps.map (·.id)) : (Subst.of ps args).get p ∈ args := by
  induction ps generalizing args with
  | nil => simp at m
  | cons q ps ih =>
    cases args with
    | nil => simp at h
    | cons a args =>
      simp only [Subst.get, Subst.of, List.map_cons, List.zip_cons_cons, List.lookup_cons] at ih ⊢
      cases e : p == q.id with
      | true => simp
      | false =>
        refine List.mem_cons_of_mem _ (ih (by simpa using h) ?_)
        rcases List.mem_cons.mp m with e' | m
        · simp [e'] at e
        · exact m

/-- `σ` gives every parameter of `Δ` a type with a legal shape in `Δ'`. -/
def Fills (H : Hier) (Δ Δ' : Env) (σ : Subst Unit) : Prop :=
  ∀ p, (Δ.bound? p).isSome = true → ShapedTy H Δ' (σ.get p)

theorem shaped_mkFunc {H : Hier} {Δ : Env} {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty}
    (h₁ : ∀ p ∈ ps, ShapedTy H Δ p) (h₂ : ∀ q ∈ qs, ShapedTy H Δ q)
    (h₃ : ∀ u, r = some u → ShapedTy H Δ u) (h₄ : t ≠ .void → ShapedTy H Δ t) :
    ShapedTy H Δ (Ty.mkFunc a ps qs r t) := by
  cases r with
  | none => exact .func h₁ h₂ h₃ h₄ (by simp)
  | some r =>
    refine .func h₁ (fun q m => h₂ q ?_) h₃ h₄ fun _ => dropTail_getLast r qs
    obtain ⟨n, e⟩ := dropTail_append r qs
    rw [e]
    exact List.mem_append_left _ m

/-- A substitution keeps the shape, whatever the constraints. -/
theorem ShapedTy.subst {H : Hier} {Δ Δ' : Env} {σ : Subst Unit} {t : Ty} (w : ShapedTy H Δ t)
    (hσ : Fills H Δ Δ' σ) : ShapedTy H Δ' (t.subst σ) := by
  have all {ts : List Ty} (h : ∀ t ∈ ts, ShapedTy H Δ' (t.subst σ)) :
      ∀ t ∈ ts.map (Ty.subst σ), ShapedTy H Δ' t := fun t m => by
    obtain ⟨u, mu, rfl⟩ := List.mem_map.mp m
    exact h u mu
  have void_or {t : Ty} (h : t ≠ .void → ShapedTy H Δ' (t.subst σ)) (n : t.subst σ ≠ .void) :
      ShapedTy H Δ' (t.subst σ) := h (by rintro rfl; exact n rfl)
  induction w with
  | variant => exact .variant
  | builtin b => exact .builtin b
  | cls e l _ ih => rw [subst_cls]; exact .cls e (by simpa using l) (all ih)
  | iface e l _ ih => rw [subst_iface]; exact .iface e (by simpa using l) (all ih)
  | struct_ e l _ ih => rw [subst_struct]; exact .struct_ e (by simpa using l) (all ih)
  | enum_ e l _ ih => rw [subst_enum]; exact .enum_ e (by simpa using l) (all ih)
  | engineEnum e => rw [subst_enum]; exact .engineEnum e
  | packedScene _ ih => exact .packedScene ih
  | option _ ih => exact .option ih
  | array _ ih => exact .array ih
  | dict _ _ ih₁ ih₂ => exact .dict ih₁ ih₂
  | result _ _ ih₁ ih₂ => exact .result ih₁ ih₂
  | task _ ih => exact .task (void_or ih)
  | settled _ ih => exact .settled (void_or ih)
  | func _ _ _ _ _ h₁ h₂ h₃ h₄ =>
    rw [subst_func]
    refine shaped_mkFunc (all h₁) (all h₂) (fun u e => ?_) (void_or h₄)
    obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.mp e
    exact h₃ v ev
  | signal _ ih => rw [subst_signal]; exact .signal (all ih)
  | record l n d _ ih => rw [subst_record]; exact .record (by simpa using l) (by simpa using n) d (all ih)
  | param b => exact hσ _ b

theorem bound_ids {Δ : Env} {p : TypeParamId} (h : (Δ.bound? p).isSome = true) :
    p ∈ Δ.map (·.id) := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp h
  exact List.mem_map.mpr ⟨_, bound_mem e, rfl⟩

theorem of_shaped {H : Hier} {Δ : Env} {ps : List TypeParam} {args : List Ty}
    (l : args.length = ps.length) (h : ∀ a ∈ args, ShapedTy H Δ a) :
    Fills H ps Δ (.of ps args) := fun _ b => h _ (get_mem l (bound_ids b))

/-! ## The nominal order and the upcast -/

/-- `σ` gives every parameter of `Δ` a type that meets its constraints
in `Δ'`. -/
@[expose] def Meets (H : Hier) (Δ Δ' : Env) (σ : Subst Unit) : Prop :=
  ∀ p b, Δ.bound? p = some b →
    (∀ u ∈ b.uppers, Sub H Δ' (σ.get p) (u.ty.subst σ)) ∧
    ∀ c ∈ b.caps, Has H Δ' c.facet (σ.get p)

theorem Sub.subst {H : Hier} {Δ Δ' : Env} {σ : Subst Unit} (wf : Shaped H) (hσ : Meets H Δ Δ' σ)
    {s t : Ty} (h : Sub H Δ s t) : Sub H Δ' (s.subst σ) (t.subst σ) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | base e l b =>
    rw [subst_subst ((wf.classes _ _ e).base _ b).1 _ l, subst_cls]
    exact .base e (by simpa using l) b
  | implements e l i =>
    rw [subst_subst ((wf.classes _ _ e).ifaces _ i).1 _ l, subst_cls]
    exact .implements e (by simpa using l) i
  | parent e l i =>
    rw [subst_subst ((wf.ifaces _ _ e).parents _ i).1 _ l, subst_iface]
    exact .parent e (by simpa using l) i
  | object e l => rw [subst_iface]; exact .object e (by simpa using l)
  | scene _ h => exact .scene h
  | bareScene t => exact .bareScene _
  | param e m => exact (hσ _ _ e).1 _ m

theorem FuncSig.subst_accepts (σ : Subst Unit) (s : FuncSig) (n : Nat) :
    (s.subst σ).Accepts n ↔ s.Accepts n := by
  simp [FuncSig.Accepts, FuncSig.subst]

theorem FuncSig.subst_at (σ : Subst Unit) (s : FuncSig) (i : Nat) :
    (s.subst σ).at i = (s.at i).map (Ty.subst σ) := by
  simp only [FuncSig.at, FuncSig.subst, ← List.map_append, List.getElem?_map]
  cases (s.req ++ s.opt)[i]? <;> rfl

theorem FuncSig.ty_eq_raw (s : FuncSig) : s.ty = s.norm.raw := by
  unfold FuncSig.ty FuncSig.norm FuncSig.raw Ty.mkFunc
  split <;> simp_all

/-- The rule for functions, on signatures that need not be in normal form. -/
theorem Keeps.sig {H : Hier} {Δ : Env} {F G : FuncSig} (a : F.async = G.async)
    (n : ∀ n, G.Accepts n → F.Accepts n)
    (p : ∀ i p' p, G.at i = some p' → F.at i = some p → Keeps H Δ p' p)
    (r : Keeps H Δ F.ret G.ret) : Keeps H Δ F.ty G.ty := by
  rw [F.ty_eq_raw, G.ty_eq_raw]
  have hr (s : FuncSig) : s.norm.ret = s.ret := by unfold FuncSig.norm; split <;> rfl
  have ha (s : FuncSig) : s.norm.async = s.async := by unfold FuncSig.norm; split <;> rfl
  unfold FuncSig.raw
  rw [ha, ha, a]
  refine .func (fun k h => ?_) (fun i q p' h h' => ?_) (by rw [hr, hr]; exact r)
  · exact (F.norm_accepts k).mpr (n k ((G.norm_accepts k).mp h))
  · refine p i p' q ?_ ?_
    · rw [← G.norm_at i]; exact h
    · rw [← F.norm_at i]; exact h'

theorem Keeps.subst {H : Hier} {Δ Δ' : Env} {σ : Subst Unit} (wf : Shaped H)
    (hσ : Meets H Δ Δ' σ) {s t : Ty} (h : Keeps H Δ s t) :
    Keeps H Δ' (s.subst σ) (t.subst σ) := by
  induction h with
  | sub h => exact .sub (h.subst wf hσ)
  | option _ h => exact .option h
  | result _ _ h₁ h₂ => exact .result h₁ h₂
  | task _ h => exact .task h
  | settled _ h => exact .settled h
  | @func a ps qs ps' qs' r r' t t' n _ _ hp hr =>
    rw [subst_func, subst_func]
    refine Keeps.sig (F := (FuncSig.mk a ps qs r t).subst σ)
      (G := (FuncSig.mk a ps' qs' r' t').subst σ) rfl (fun k h => ?_) (fun i p' p h h' => ?_) hr
    · exact (FuncSig.subst_accepts σ _ k).mpr (n k ((FuncSig.subst_accepts σ _ k).mp h))
    · rw [FuncSig.subst_at, Option.map_eq_some_iff] at h h'
      obtain ⟨_, e, rfl⟩ := h
      obtain ⟨_, e', rfl⟩ := h'
      exact hp i _ _ e e'

/-! ## Capabilities -/

theorem IsObject.has {H : Hier} {Δ : Env} {t : Ty} (h : IsObject Δ t) {P : Facet}
    (hP : P ≠ .default ∧ P ≠ .ord) : Has H Δ P t := by
  intro r n
  cases t <;> simp only [IsObject] at h
  case param p =>
    obtain ⟨b, e, u⟩ := h
    cases n with
    | never a => simp [Hier.asks, yes] at a
    | param => exact ⟨b, e, by cases P <;> simp_all [Bound.Grants]⟩
    | part a m => simp only [Hier.asks, yes, Ask.parts.injEq] at a; subst a; simp at m
    | field a | arg a => simp [Hier.asks, yes] at a
  all_goals
    cases P <;> simp at hP <;>
    cases n with
    | never a => simp [Hier.asks, yes] at a
    | part a m => simp only [Hier.asks, yes, Ask.parts.injEq] at a; subst a; simp at m
    | field a | arg a => simp [Hier.asks, yes] at a

/-- What lies below a class or an interface is an object. -/
theorem Sub.object_of {H : Hier} {Δ : Env} {s t : Ty} (h : Sub H Δ s t) (o : IsObject Δ t) :
    IsObject Δ s := by
  induction h with
  | refl => exact o
  | trans _ _ h₁ h₂ => exact h₁ (h₂ o)
  | param e m => exact ⟨_, e, List.ne_nil_of_mem m⟩
  | _ => trivial

theorem has_part {H : Hier} {Δ : Env} {P Q : Facet} {t u : Ty} {ps : List (Facet × Ty)}
    (h : Has H Δ P t) (a : H.asks P t = .parts ps) (m : (Q, u) ∈ ps) : Has H Δ Q u :=
  fun r n => h r (.part a m n)

theorem has_of_parts {H : Hier} {Δ : Env} {P : Facet} {t : Ty} {ps : List (Facet × Ty)}
    (np : ∀ p, t ≠ .param p) (a : H.asks P t = .parts ps)
    (h : ∀ Q u, (Q, u) ∈ ps → Has H Δ Q u) : Has H Δ P t := by
  intro r n
  cases n with
  | never a' => rw [a] at a'; cases a'
  | param => exact absurd rfl (np _)
  | part a' m n => rw [a] at a'; cases a'; exact h _ _ m _ n
  | field a' | arg a' => rw [a] at a'; cases a'

theorem not_has_no {H : Hier} {Δ : Env} {P : Facet} {t : Ty} (a : H.asks P t = .no) :
    ¬ Has H Δ P t := fun h => h _ (.never a)

theorem Has.object {H : Hier} {Δ : Env} {t : Ty} (h : Has H Δ .object t) : IsObject Δ t := by
  cases t
  case param p =>
    obtain ⟨b, e, g⟩ := h _ (.param _ p)
    exact ⟨b, e, g⟩
  case func a _ _ _ _ => exact absurd h (not_has_no rfl)
  all_goals first | trivial | exact absurd h (not_has_no rfl)

theorem has_param {H : Hier} {Δ : Env} {P : Facet} {p : TypeParamId} :
    Has H Δ P (.param p) ↔ ∃ b, Δ.bound? p = some b ∧ b.Grants P := by
  refine ⟨fun h => h _ (.param _ p), fun g r n => ?_⟩
  cases n with
  | never a => cases P <;> simp [Hier.asks, yes] at a
  | param => exact g
  | part a m => cases P <;> (simp only [Hier.asks, yes, Ask.parts.injEq] at a; subst a; simp at m)
  | field a | arg a => cases P <;> simp [Hier.asks, yes] at a

theorem has_yes {H : Hier} {Δ : Env} {P : Facet} {t : Ty} (np : ∀ p, t ≠ .param p)
    (a : H.asks P t = yes) : Has H Δ P t :=
  has_of_parts np a (fun _ _ m => by simp at m)

theorem has_one {H : Hier} {Δ : Env} {P Q : Facet} {t u : Ty} (np : ∀ p, t ≠ .param p)
    (a : H.asks P t = .parts [(Q, u)]) (h : Has H Δ Q u) : Has H Δ P t :=
  has_of_parts np a fun Q' u' m => by
    obtain ⟨rfl, rfl⟩ : Q' = Q ∧ u' = u := by simpa using m
    exact h

theorem has_two {H : Hier} {Δ : Env} {P Q R : Facet} {t u v : Ty} (np : ∀ p, t ≠ .param p)
    (a : H.asks P t = .parts [(Q, u), (R, v)]) (h : Has H Δ Q u) (h' : Has H Δ R v) :
    Has H Δ P t :=
  has_of_parts np a fun Q' u' m => by
    rcases (by simpa using m : Q' = Q ∧ u' = u ∨ Q' = R ∧ u' = v) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h'

/-- What `Bound.Grants` takes for granted: a key is an element and crosses,
what crosses can be encoded, and so can an element. -/
theorem has_implies {H : Hier} {Δ : Env} (t : Ty) :
    (Has H Δ .native t → Has H Δ .data t) ∧ (Has H Δ .elem t → Has H Δ .data t) ∧
    (Has H Δ .key t → Has H Δ .elem t ∧ Has H Δ .native t) := by
  have obj {u : Ty} (h : Has H Δ .object u) {P : Facet} (hP : P ≠ .default ∧ P ≠ .ord) :
      Has H Δ P u := h.object.has hP
  induction t using TyN.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | nil | cons | none | some => trivial
  | param p =>
    simp only [has_param]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, e, g⟩; exact ⟨b, e, .inr g⟩
    · rintro ⟨b, e, g⟩; exact ⟨b, e, .inr (.inr g)⟩
    · rintro ⟨b, e, g⟩; exact ⟨⟨b, e, g⟩, b, e, .inr g⟩
  | void | struct_ | record | result | task | settled | signal =>
    refine ⟨fun h => absurd h (not_has_no rfl), fun h => absurd h (not_has_no rfl),
      fun h => absurd h (not_has_no rfl)⟩
  | variant =>
    exact ⟨fun _ => has_yes (by simp) rfl, fun _ => has_yes (by simp) rfl,
      fun h => absurd h (not_has_no rfl)⟩
  | builtin | cls | iface | packedScene =>
    exact ⟨fun _ => has_yes (by simp) rfl, fun _ => has_yes (by simp) rfl,
      fun _ => ⟨has_yes (by simp) rfl, has_yes (by simp) rfl⟩⟩
  | enum_ e as =>
    by_cases c : H.isPlainEnum e
    · have y {P : Facet} (a : H.asks P (.enum_ e as) = yes) : Has H Δ P (.enum_ e as) :=
        has_yes (by simp) a
      exact ⟨fun _ => y (by simp [Hier.asks, c]), fun _ => y (by simp [Hier.asks, c]),
        fun _ => ⟨y (by simp [Hier.asks, c, ask]), y (by simp [Hier.asks, c, ask])⟩⟩
    · refine ⟨fun h => absurd h (not_has_no ?_), fun h => absurd h (not_has_no ?_),
        fun h => absurd h (not_has_no ?_)⟩ <;> simp [Hier.asks, c, ask]
  | option u ih =>
    refine ⟨fun h => has_one (by simp) rfl (ih.1 (has_part h rfl (.head _))),
      fun h => has_one (by simp) rfl (obj (has_part h rfl (.head _)) (by simp)), fun h => ?_⟩
    have o := has_part (Q := .object) h rfl (.head _)
    exact ⟨has_one (by simp) rfl o,
      has_two (by simp) rfl (obj o (P := .native) (by simp)) (obj o (P := .notNil) (by simp))⟩
  | array u ih =>
    have d (h : Has H Δ .elem u) : Has H Δ .data (.array u) := has_one (by simp) rfl (ih.2.1 h)
    exact ⟨fun h => d (has_part h rfl (.head _)), fun h => d (has_part h rfl (.head _)),
      fun h => absurd h (not_has_no rfl)⟩
  | dict k v ihk ihv =>
    have d (hk : Has H Δ .elem k) (hv : Has H Δ .elem v) : Has H Δ .data (.dict k v) :=
      has_two (by simp) rfl (ihk.2.1 hk) (ihv.2.1 hv)
    exact ⟨fun h => d (has_part h rfl (.head _)) (has_part h rfl (.tail _ (.head _))),
      fun h => d (has_part h rfl (.head _)) (has_part h rfl (.tail _ (.head _))),
      fun h => absurd h (not_has_no rfl)⟩
  | func a ps qs r t =>
    cases a with
    | true =>
      exact ⟨fun h => absurd h (not_has_no rfl), fun h => absurd h (not_has_no rfl),
        fun h => absurd h (not_has_no rfl)⟩
    | false =>
      exact ⟨fun h => has_of_parts (by simp) rfl fun _ _ m => has_part h rfl m,
        fun h => has_of_parts (by simp) rfl fun _ _ m => has_part h rfl m,
        fun h => ⟨has_of_parts (by simp) rfl fun _ _ m => has_part h rfl m,
          has_of_parts (by simp) rfl fun _ _ m => has_part h rfl m⟩⟩

/-- Every capability that a constraint grants, the type argument has. -/
theorem Bound.Grants.has {H : Hier} {Δ : Env} {b : Bound} {P : Facet} {a : Ty} (g : b.Grants P)
    (hc : ∀ c ∈ b.caps, Has H Δ c.facet a) (hu : b.uppers ≠ [] → IsObject Δ a) : Has H Δ P a := by
  have o (h : b.uppers ≠ []) (hP : P ≠ .default ∧ P ≠ .ord) : Has H Δ P a := (hu h).has hP
  have i := has_implies (H := H) (Δ := Δ) a
  cases P with
  | default => exact hc _ g
  | ord => exact hc _ g
  | native =>
    rcases g with g | g | g
    · exact hc _ g
    · exact (i.2.2 (hc _ g)).2
    · exact o g (by simp)
  | data =>
    rcases g with g | g | g | g
    · exact hc _ g
    · exact i.1 (hc _ g)
    · exact i.1 (i.2.2 (hc _ g)).2
    · exact o g (by simp)
  | key =>
    rcases g with g | g
    · exact hc _ g
    · exact o g (by simp)
  | elem =>
    rcases g with g | g
    · exact (i.2.2 (hc _ g)).1
    · exact o g (by simp)
  | object | notNil => exact o g (by simp)

theorem wf_part {H : Hier} {Δ : Env} {P Q : Facet} {t u : Ty} {ps : List (Facet × Ty)}
    (w : ShapedTy H Δ t) (a : H.asks P t = .parts ps) (m : (Q, u) ∈ ps) : ShapedTy H Δ u := by
  have fn {xs ys : List Ty} {r : Option Ty} {t : Ty} (h : (Q, u) ∈ funcParts xs ys r t)
      (h₁ : ∀ p ∈ xs, ShapedTy H Δ p) (h₂ : ∀ p ∈ ys, ShapedTy H Δ p) (h₃ : ∀ p, r = some p → ShapedTy H Δ p)
      (h₄ : t ≠ .void → ShapedTy H Δ t) : ShapedTy H Δ u := by
    simp only [funcParts, List.mem_map, List.mem_append, Option.mem_toList, Prod.mk.injEq] at h
    obtain ⟨v, ((h | h) | h) | h, _, rfl⟩ := h
    · exact h₁ _ h
    · exact h₂ _ h
    · exact h₃ _ h
    · split at h
      · cases h
      · rename_i n; rw [List.mem_singleton.mp h]; exact h₄ n
  have ask_yes {b : Bool} (h : ask b = .parts ps) : ps = [] := by
    unfold ask yes at h; split at h <;> cases h; rfl
  have enum_yes {e : EnumRef} {as : List Ty}
      (h : (if H.isPlainEnum e = true then yes else H.askFields (.enum_ e as)) = .parts ps) :
      ps = [] := by
    unfold yes Hier.askFields at h
    split at h
    · cases h; rfl
    · split at h <;> first | cases h | (split at h <;> cases h)
  cases w with
  | @func isAsync xs ys r t h₁ h₂ h₃ h₄ _ =>
    cases isAsync <;> cases P <;> simp only [Hier.asks, yes, Ask.parts.injEq, reduceCtorEq] at a <;>
      subst a <;> first | exact fn m h₁ h₂ h₃ h₄ | cases m
  | enum_ | engineEnum =>
    cases P <;> simp only [Hier.asks, yes, Ask.parts.injEq, reduceCtorEq] at a <;>
      first
      | (rw [ask_yes a] at m; cases m)
      | (rw [enum_yes a] at m; cases m)
      | (subst a; cases m)
  | struct_ =>
    cases P <;> simp only [Hier.asks, Hier.askFields, yes, Ask.parts.injEq, reduceCtorEq] at a <;>
      first
      | (rw [ask_yes a] at m; cases m)
      | (split at a <;> cases a)
      | (subst a; cases m)
  | builtin =>
    cases P <;> simp only [Hier.asks, yes, Ask.parts.injEq, reduceCtorEq] at a <;>
      first
      | (rw [ask_yes a] at m; cases m)
      | (subst a; cases m)
  | _ =>
    cases P <;> simp only [Hier.asks, yes, Ask.parts.injEq, reduceCtorEq] at a <;>
      subst a <;> simp at m <;> grind

theorem wf_fields {H : Hier} {Δ : Env} {P : Facet} {t : Ty} {ps : List TypeParam} {args : List Ty}
    {tys : List (Unit → Ty)} (wf : Shaped H) (w : ShapedTy H Δ t) (a : H.asks P t = .fields ps args tys) :
    args.length = ps.length ∧ (∀ a ∈ args, ShapedTy H Δ a) ∧ ∀ f ∈ tys, ShapedTy H ps (f ()) := by
  have ask_no {b : Bool} (h : ask b = .fields ps args tys) : False := by
    unfold ask yes at h; split at h <;> cases h
  have key (h : H.askFields t = .fields ps args tys) :
      args.length = ps.length ∧ (∀ a ∈ args, ShapedTy H Δ a) ∧ ∀ f ∈ tys, ShapedTy H ps (f ()) := by
    cases w with
    | struct_ e s h' =>
      simp only [Hier.askFields, e, Ask.fields.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨s, h', fun f m => ?_⟩
      obtain ⟨g, mg, rfl⟩ := List.mem_map.mp m
      obtain ⟨t, e', w⟩ := (wf.structs _ _ e).fields g mg
      simpa [Hier.fieldTy, e'] using w
    | enum_ e s h' =>
      rename_i d en _
      obtain ⟨qs, cs⟩ := en
      cases cs with
      | plain cs => simp [Hier.askFields, e] at h
      | payload cs =>
        simp only [Hier.askFields, e, Ask.fields.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨s, h', fun f m => ?_⟩
        obtain ⟨c, mc, m⟩ := List.mem_flatMap.mp m
        obtain ⟨g, mg, rfl⟩ := List.mem_map.mp m
        exact (wf.enums _ _ e).fields cs rfl c mc g mg
    | _ => simp [Hier.askFields] at h
  cases w with
  | enum_ | engineEnum =>
    cases P <;> simp only [Hier.asks, yes, reduceCtorEq] at a <;>
      first | exact (ask_no a).elim | (split at a <;> first | cases a | exact key a)
  | struct_ =>
    cases P <;> simp only [Hier.asks, yes, reduceCtorEq] at a <;>
      first | exact (ask_no a).elim | exact key a
  | @func isAsync => cases isAsync <;> cases P <;> simp [Hier.asks, yes] at a
  | builtin =>
    cases P <;> simp only [Hier.asks, yes, reduceCtorEq] at a <;> exact (ask_no a).elim
  | _ => cases P <;> simp [Hier.asks, yes] at a

/-- A type needs capabilities only of parameters in scope. -/
theorem needs_scope {H : Hier} (wf : Shaped H) {P : Facet} {t : Ty} {r : Need}
    (n : Needs H P t r) : ∀ {Δ : Env}, ShapedTy H Δ t → ∀ p Q, r = .of p Q → p ∈ Δ.map (·.id) := by
  induction n with
  | never => intro _ _ _ _ e; cases e
  | field => intro _ _ _ _ e; cases e
  | param P p =>
    intro Δ w p' Q e
    cases e
    cases w with
    | param b =>
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp b
      exact List.mem_map.mpr ⟨_, bound_mem e, rfl⟩
  | part a m _ ih => intro Δ w; exact ih (wf_part w a m)
  | arg a m _ _ ih₁ ih₂ =>
    intro Δ w
    obtain ⟨l, ws, fs⟩ := wf_fields wf w a
    exact ih₂ (ws _ (get_mem l (ih₁ (fs _ m) _ _ rfl)))

theorem funcParts_subst (σ : Subst Unit) (xs ys : List Ty) (r : Option Ty) (t : Ty) {Q : Facet}
    {u : Ty} (m : (Q, u) ∈ funcParts (xs.map (Ty.subst σ)) (ys.map (Ty.subst σ))
      (r.map (Ty.subst σ)) (t.subst σ)) :
    ∃ v, (Q, v) ∈ funcParts xs ys r t ∧ u = v.subst σ := by
  simp only [funcParts, List.mem_map, List.mem_append, Option.mem_toList, Prod.mk.injEq] at m ⊢
  obtain ⟨v, m, rfl, rfl⟩ := m
  rcases m with ((⟨w, m, rfl⟩ | ⟨w, m, rfl⟩) | m) | m
  · exact ⟨w, ⟨w, .inl (.inl (.inl m)), rfl, rfl⟩, rfl⟩
  · exact ⟨w, ⟨w, .inl (.inl (.inr m)), rfl, rfl⟩, rfl⟩
  · obtain ⟨w, mw, rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨w, ⟨w, .inl (.inr mw), rfl, rfl⟩, rfl⟩
  · split at m
    · cases m
    · rename_i n
      rw [List.mem_singleton.mp m]
      have n' : t ≠ .void := by rintro rfl; exact n rfl
      exact ⟨t, ⟨t, .inr (by simp [n']), rfl, rfl⟩, rfl⟩

theorem mkFunc_parts {a : Bool} {xs ys : List Ty} {r : Option Ty} {t : Ty} {P : Facet}
    {ps : List (Facet × Ty)} {H : Hier} (h : H.asks P (Ty.mkFunc a xs ys r t) = .parts ps)
    {Q : Facet} {u : Ty} (m : (Q, u) ∈ ps) : (Q, u) ∈ funcParts xs ys r t := by
  have sub {ys' : List Ty} (hs : ∀ y ∈ ys', y ∈ ys) (m : (Q, u) ∈ funcParts xs ys' r t) :
      (Q, u) ∈ funcParts xs ys r t := by
    simp only [funcParts, List.mem_map, List.mem_append] at m ⊢
    obtain ⟨v, m, e⟩ := m
    refine ⟨v, ?_, e⟩
    rcases m with ((m | m) | m) | m
    · exact .inl (.inl (.inl m))
    · exact .inl (.inl (.inr (hs _ m)))
    · exact .inl (.inr m)
    · exact .inr m
  have go {ys' : List Ty} (hs : ∀ y ∈ ys', y ∈ ys)
      (h : H.asks P (.func a xs ys' r t) = .parts ps) : (Q, u) ∈ funcParts xs ys r t := by
    cases a <;> cases P <;> simp only [Hier.asks, yes, Ask.parts.injEq, reduceCtorEq] at h <;>
      subst h <;> first | exact sub hs m | cases m
  cases r with
  | none => exact go (fun _ => id) h
  | some r =>
    refine go (fun y my => ?_) h
    obtain ⟨n, e⟩ := dropTail_append r ys
    rw [e]
    exact List.mem_append_left _ my

theorem asks_func (H : Hier) (P : Facet) (a : Bool) :
    (∀ xs ys r t, H.asks P (.func a xs ys r t) = .no) ∨
    (∀ xs ys r t, H.asks P (.func a xs ys r t) = yes) ∨
    ∀ xs ys r t, H.asks P (.func a xs ys r t) = .parts (funcParts xs ys r t) := by
  cases a <;> cases P <;> simp [Hier.asks, yes]

theorem mkFunc_eq (a : Bool) (xs ys : List Ty) (r : Option Ty) (t : Ty) :
    ∃ zs, Ty.mkFunc a xs ys r t = .func a xs zs r t := by
  cases r <;> exact ⟨_, rfl⟩

/-- What a type asks for after a substitution, it asked for before. -/
theorem asks_subst {H : Hier} (σ : Subst Unit) {P : Facet} {t : Ty} (np : ∀ p, t ≠ .param p) :
    (H.asks P (t.subst σ) = .no → H.asks P t = .no) ∧
    (∀ ps, H.asks P (t.subst σ) = .parts ps →
      ∃ qs, H.asks P t = .parts qs ∧ ∀ Q u, (Q, u) ∈ ps → ∃ v, (Q, v) ∈ qs ∧ u = v.subst σ) ∧
    (∀ ps args tys, H.asks P (t.subst σ) = .fields ps args tys →
      ∃ as, H.asks P t = .fields ps as tys ∧ args = as.map (Ty.subst σ)) := by
  have no_asks (e : EnumRef) (as : List Ty) :
      (H.askFields (.enum_ e (as.map (Ty.subst σ))) = .no → H.askFields (.enum_ e as) = .no) ∧
      (∀ ps, H.askFields (.enum_ e (as.map (Ty.subst σ))) ≠ .parts ps) ∧
      ∀ ps args tys, H.askFields (.enum_ e (as.map (Ty.subst σ))) = .fields ps args tys →
        ∃ bs, H.askFields (.enum_ e as) = .fields ps bs tys ∧ args = bs.map (Ty.subst σ) := by
    unfold Hier.askFields
    cases e with
    | engine => simp
    | script d =>
      dsimp only
      split <;> simp_all
  cases t with
  | param p => exact absurd rfl (np p)
  | func a xs ys r t =>
    rw [subst_func]
    obtain ⟨zs, z⟩ := mkFunc_eq a (xs.map (Ty.subst σ)) (ys.map (Ty.subst σ))
      (r.map (Ty.subst σ)) (Ty.subst σ t)
    rcases asks_func H P a with h | h | h
    · simp [z, h]
    · simp [z, h, yes]
    · refine ⟨by simp [z, h], fun ps e => ⟨_, h .., fun Q u m => ?_⟩, by simp [z, h]⟩
      exact funcParts_subst σ xs ys r t (mkFunc_parts e m)
  | enum_ e as =>
    have n := no_asks e as
    simp only [subst_enum]
    cases P <;> simp only [Hier.asks] <;>
      first
      | (split <;> first | exact ⟨n.1, fun ps h => absurd h (n.2.1 ps), n.2.2⟩ | simp [yes])
      | (unfold ask yes; split <;> simp)
      | simp [yes]
  | struct_ s as =>
    simp only [subst_struct]
    cases P <;> simp only [Hier.asks, Hier.askFields] <;>
      first
      | (unfold ask yes; split <;> simp)
      | (split <;> simp)
      | simp [yes]
  | builtin b => cases P <;> simp [Hier.asks, ask, yes] <;> split <;> simp
  | signal n ps => cases n; simp only [subst_signal]; cases P <;> simp [Hier.asks, yes]; grind
  | _ =>
    cases P <;> simp [Hier.asks, yes] <;> grind

theorem needs_subst {H : Hier} (wf : Shaped H) {σ : Subst Unit} {P : Facet} {s : Ty} {r : Need}
    (n : Needs H P s r) : ∀ {Δ : Env} {t : Ty}, ShapedTy H Δ t → s = t.subst σ →
      Needs H P t .never ∨ ∃ p Q, Needs H P t (.of p Q) ∧ Needs H Q (σ.get p) r := by
  have start {P : Facet} {s : Ty} {r : Need} (n : Needs H P s r) {t : Ty} (e : s = t.subst σ)
      (go : (∀ p, t ≠ .param p) →
        Needs H P t .never ∨ ∃ p Q, Needs H P t (.of p Q) ∧ Needs H Q (σ.get p) r) :
      Needs H P t .never ∨ ∃ p Q, Needs H P t (.of p Q) ∧ Needs H Q (σ.get p) r := by
    by_cases c : ∃ p, t = .param p
    · obtain ⟨p, rfl⟩ := c
      exact .inr ⟨p, P, .param P p, by subst e; exact n⟩
    · exact go fun p h => c ⟨p, h⟩
  induction n with
  | never a =>
    intro Δ t w e
    refine start (.never a) e fun np => .inl (.never ((asks_subst σ np).1 (e ▸ a)))
  | param P p =>
    intro Δ t w e
    refine start (.param P p) e fun np => ?_
    cases t <;> simp at e np
    rw [subst_func] at e
    obtain ⟨_, z⟩ := mkFunc_eq _ _ _ _ _
    rw [z] at e
    cases e
  | part a m n ih =>
    intro Δ t w e
    refine start (.part a m n) e fun np => ?_
    obtain ⟨qs, a', h⟩ := (asks_subst σ np).2.1 _ (e ▸ a)
    obtain ⟨v, m', e'⟩ := h _ _ m
    rcases ih (wf_part w a' m') e' with n | ⟨p, Q, n, n'⟩
    · exact .inl (.part a' m' n)
    · exact .inr ⟨p, Q, .part a' m' n, n'⟩
  | field a m n _ =>
    intro Δ t w e
    refine start (.field a m n) e fun np => ?_
    obtain ⟨as, a', _⟩ := (asks_subst σ np).2.2 _ _ _ (e ▸ a)
    exact .inl (.field a' m n)
  | arg a m n₁ n₂ _ ih =>
    intro Δ t w e
    refine start (.arg a m n₁ n₂) e fun np => ?_
    obtain ⟨as, a', rfl⟩ := (asks_subst σ np).2.2 _ _ _ (e ▸ a)
    obtain ⟨l, ws, fs⟩ := wf_fields wf w a'
    have mp := needs_scope wf n₁ (fs _ m) _ _ rfl
    rcases ih (ws _ (get_mem l mp)) (get_of_map _ _ _ _ l mp) with n | ⟨p, Q, n, n'⟩
    · exact .inl (.arg a' m n₁ n)
    · exact .inr ⟨p, Q, .arg a' m n₁ n, n'⟩

/-- A capability proved in a generic body holds for every instance. -/
theorem Has.subst {H : Hier} {Δ Δ' : Env} {σ : Subst Unit} (wf : Shaped H) (hσ : Meets H Δ Δ' σ)
    {P : Facet} {t : Ty} (w : ShapedTy H Δ t) (h : Has H Δ P t) : Has H Δ' P (t.subst σ) := by
  intro r n
  rcases needs_subst wf n w rfl with n | ⟨p, Q, n, n'⟩
  · exact (h _ n).elim
  · obtain ⟨b, e, g⟩ := h _ n
    refine g.has (hσ _ _ e).2 (fun u => ?_) _ n'
    obtain ⟨u, m⟩ := List.exists_mem_of_ne_nil _ u
    refine ((hσ _ _ e).1 u m).object_of ?_
    cases u <;> simp [Upper.ty, ClassApp.ty, IfaceApp.ty, IsObject]

/-! ## Finite values -/

theorem fieldTy_eq {H : Hier} {s : DeclId} {f : NameId} {t : Ty} (h : H.fieldTy? s f = some t) :
    H.fieldTy s f = t := by simp [Hier.fieldTy, h]

theorem Finite.mono {H : Hier} {Φ Ψ : TypeParamId → Prop} (h : ∀ p, Φ p → Ψ p) {t : Ty}
    (f : Finite H Φ t) : Finite H Ψ t := by
  induction f with
  | leaf l => exact .leaf l
  | param p => exact .param (h _ p)
  | ok _ ih => exact .ok ih
  | err _ ih => exact .err ih
  | record _ ih => exact .record ih
  | struct_ e _ ih => exact .struct_ e ih
  | plain e => exact .plain e
  | case e m _ ih => exact .case e m ih

theorem isLeaf_mkFunc (a : Bool) (ps qs : List Ty) (r : Option Ty) (t : Ty) :
    (Ty.mkFunc a ps qs r t).isLeaf = true := by cases r <;> rfl

/-- A type that only becomes `s` through its shape: a parameter, or the shape
of `s` itself. -/
theorem subst_isLeaf (σ : Subst Unit) {t : Ty} (np : ∀ p, t ≠ .param p) :
    (t.subst σ).isLeaf = t.isLeaf := by
  cases t with
  | param p => exact absurd rfl (np p)
  | func a ps qs r t => rw [subst_func]; exact isLeaf_mkFunc ..
  | _ => simp [Ty.isLeaf]

theorem finite_of_subst {H : Hier} (wf : Shaped H) {Φ : TypeParamId → Prop} {σ : Subst Unit}
    {s : Ty} (f : Finite H Φ s) : ∀ {Δ : Env} {t : Ty}, ShapedTy H Δ t → s = t.subst σ →
      Finite H (fun p => Finite H Φ (σ.get p)) t := by
  have start {s t : Ty} (f : Finite H Φ s) (e : s = t.subst σ)
      (go : (∀ p, t ≠ .param p) → s.isLeaf = t.isLeaf →
        Finite H (fun p => Finite H Φ (σ.get p)) t) :
      Finite H (fun p => Finite H Φ (σ.get p)) t := by
    by_cases c : ∃ p, t = .param p
    · obtain ⟨p, rfl⟩ := c
      exact .param (by subst e; exact f)
    · have np : ∀ p, t ≠ .param p := fun p h => c ⟨p, h⟩
      exact go np (by rw [e, subst_isLeaf σ np])
  induction f with
  | leaf l => intro Δ t w e; exact start (.leaf l) e fun _ h => .leaf (h ▸ l)
  | param h =>
    intro Δ t w e
    refine start (.param h) e fun np l => ?_
    cases t <;> simp [Ty.isLeaf] at e np l
  | ok h ih =>
    intro Δ t w e
    refine start (.ok h) e fun np l => ?_
    cases t <;> simp [Ty.isLeaf] at e np l
    cases w with | result w _ => exact .ok (ih w e.1)
  | err h ih =>
    intro Δ t w e
    refine start (.err h) e fun np l => ?_
    cases t <;> simp [Ty.isLeaf] at e np l
    cases w with | result _ w => exact .err (ih w e.2)
  | record h ih =>
    intro Δ t w e
    refine start (.record h) e fun np l => ?_
    cases t <;> simp [Ty.isLeaf] at e np l
    obtain ⟨rfl, rfl⟩ := e
    cases w with
    | record _ _ _ w =>
      exact .record fun t m => ih _ (List.mem_map.mpr ⟨t, m, rfl⟩) (w t m) rfl
  | struct_ e' h ih =>
    intro Δ t w e
    refine start (.struct_ e' h) e fun np l => ?_
    cases t <;> simp [Ty.isLeaf] at e np l
    obtain ⟨rfl, rfl⟩ := e
    cases w with
    | struct_ e'' s ws =>
      cases e''.symm.trans e'
      refine .struct_ e' fun f m => ?_
      obtain ⟨u, eu, wu⟩ := (wf.structs _ _ e').fields f m
      have hf := fieldTy_eq eu
      refine ih f m (Δ := Δ) ?_ (by rw [hf]; exact (subst_subst wu _ s σ).symm)
      rw [hf]; exact wu.subst (of_shaped s ws)
  | plain e' =>
    intro Δ t w e
    refine start (.plain e') e fun np l => ?_
    cases t <;> simp [Ty.isLeaf] at e np l
    obtain ⟨rfl, rfl⟩ := e
    exact .plain e'
  | case e' m h ih =>
    intro Δ t w e
    refine start (.case e' m h) e fun np l => ?_
    cases t <;> simp [Ty.isLeaf] at e np l
    obtain ⟨rfl, rfl⟩ := e
    cases w with
    | enum_ e'' s ws =>
      cases e''.symm.trans e'
      refine .case e' m fun f mf => ?_
      have wu := (wf.enums _ _ e').fields _ rfl _ m f mf
      exact ih f mf (Δ := Δ) (wu.subst (of_shaped s ws)) (subst_subst wu _ s σ).symm

theorem finite_subst {H : Hier} (wf : Shaped H) {Φ : TypeParamId → Prop} {σ : Subst Unit}
    {t : Ty} (f : Finite H (fun p => Finite H Φ (σ.get p)) t) :
    ∀ {Δ : Env}, ShapedTy H Δ t → Finite H Φ (t.subst σ) := by
  induction f with
  | @leaf t l =>
    intro Δ _
    refine .leaf ?_
    rw [subst_isLeaf σ (by rintro p rfl; simp [Ty.isLeaf] at l)]
    exact l
  | param h => intro _ _; exact h
  | ok _ ih => intro _ w; cases w with | result w _ => exact .ok (ih w)
  | err _ ih => intro _ w; cases w with | result _ w => exact .err (ih w)
  | record _ ih =>
    intro _ w
    cases w with
    | record _ _ _ w =>
      rw [subst_record]
      refine .record fun t m => ?_
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp m
      exact ih u mu (w u mu)
  | struct_ e _ ih =>
    intro Δ w
    rw [subst_struct]
    cases w with
    | struct_ e'' s ws =>
      cases e''.symm.trans e
      refine .struct_ e fun f m => ?_
      obtain ⟨u, eu, wu⟩ := (wf.structs _ _ e).fields f m
      have hf := fieldTy_eq eu
      have := ih f m (Δ := Δ) (by rw [hf]; exact wu.subst (of_shaped s ws))
      rwa [hf, subst_subst wu _ s σ, ← hf] at this
  | plain e => intro _ _; rw [subst_enum]; exact .plain e
  | case e m _ ih =>
    intro Δ w
    rw [subst_enum]
    cases w with
    | enum_ e'' s ws =>
      cases e''.symm.trans e
      refine .case e m fun f mf => ?_
      have wu := (wf.enums _ _ e).fields _ rfl _ m f mf
      have := ih f mf (Δ := Δ) (wu.subst (of_shaped s ws))
      rwa [subst_subst wu _ s σ] at this

/-- Whether an instance is finite depends only on which type arguments are.
A decision can therefore run over declarations with one truth value per
parameter, of which there are finitely many. -/
theorem finite_subst_iff {H : Hier} (wf : Shaped H) {Φ : TypeParamId → Prop} {σ : Subst Unit}
    {Δ : Env} {t : Ty} (w : ShapedTy H Δ t) :
    Finite H Φ (t.subst σ) ↔ Finite H (fun p => Finite H Φ (σ.get p)) t :=
  ⟨fun f => finite_of_subst wf f w rfl, fun f => finite_subst wf f w⟩

/-! ## What a constraint says of finite values (03:315) -/

/-- What crosses to the host, and has no type parameter, has a value that can be
built. -/
theorem Has.finite {H : Hier} {Φ : TypeParamId → Prop} {t : Ty} (h : Has H [] .native t) :
    Finite H Φ t := by
  cases t with
  | enum_ e args =>
    cases c : H.isPlainEnum e with
    | true => exact .plain c
    | false => exact absurd h (not_has_no (by simp [Hier.asks, ask, c]))
  | param p => obtain ⟨_, e, _⟩ := has_param.mp h; cases e
  | void | struct_ | record | result => exact absurd h (not_has_no rfl)
  | _ => exact .leaf rfl

/-- A type without type parameters that meets the constraints of `p` has a value
that can be built, if `p` counts as such by `Env.builds`. -/
theorem Satisfies.builds {H : Hier} {Φ : TypeParamId → Prop} {ps : List TypeParam} {args : List Ty}
    (h : Satisfies H [] ps args) {p : TypeParam} {a : Ty} (m : (p, a) ∈ ps.zip args)
    (b : p.bound.uppers ≠ [] ∨ .default ∈ p.bound.caps ∨ .native ∈ p.bound.caps ∨ .nativeKey ∈ p.bound.caps) :
    Finite H Φ a := by
  obtain ⟨u, c, d⟩ := h.2 p a m
  have mono {t : Ty} (f : Finite H (Env.builds []) t) : Finite H Φ t :=
    f.mono fun q ⟨_, e, _⟩ => by cases e
  rcases b with b | b | b | b
  · obtain ⟨x, mx⟩ := List.exists_mem_of_ne_nil _ b
    have o : IsObject [] a := (u x mx).object_of (by
      cases x <;> simp [Upper.ty, ClassApp.ty, IfaceApp.ty, IsObject])
    cases a <;> first | exact o.elim | exact .leaf rfl | (obtain ⟨_, e, _⟩ := o; cases e)
  · exact mono (d b)
  · exact (c _ b).finite
  · exact ((has_implies a).2.2 (c _ b)).2.finite

end Types
