import Basis.Upcast
import Basis.EngineTypes
import Types.Proof.Dec.Conv

/-
One method for another (02 §2.6.3 item 2): `⊑`, or an assignment after which the host has the same value.
-/

namespace Basis
open Types Godot

variable {H : Hier} {Δ Δ' : Env} {σ : Subst Unit}

/-! ## Generic methods -/

theorem kind_subst (hσ : Meets H Δ Δ' σ) (t : Ty) :
    (∀ p, Δ.hostKind t = .param p → Δ'.hostKind (Ty.subst σ t) = Δ'.hostKind (σ.get p)) ∧
    ((∀ p, Δ.hostKind t ≠ .param p) → Δ'.hostKind (Ty.subst σ t) = Δ.hostKind t) := by
  match t with
  | .option t => exact kind_subst hσ t
  | .param p =>
    simp only [Env.hostKind, subst_param]
    split
    · rename_i o
      refine ⟨nofun, fun _ => object_kind ?_⟩
      obtain ⟨b, e, n⟩ := (Option.any_eq_true _ _).mp o
      obtain ⟨u, m⟩ := List.exists_mem_of_ne_nil b.uppers (by simpa using n)
      exact ((hσ _ _ e).1 u m).object_of (by cases u <;> simp [Upper.ty, ClassApp.ty, IfaceApp.ty, IsObject])
    · exact ⟨fun q e => by cases e; rfl, fun n => (n p rfl).elim⟩
  | .func a ps qs r t =>
    rw [subst_func]
    obtain ⟨_, e⟩ := mkFunc_eq a (ps.map (Ty.subst σ)) (qs.map (Ty.subst σ)) (r.map (Ty.subst σ)) (Ty.subst σ t)
    rw [e]
    exact ⟨nofun, fun _ => rfl⟩
  | .void | .variant | .builtin _ | .enum_ _ _ | .cls _ _ | .iface _ _ | .packedScene _ | .array _ | .dict _ _ | .signal _ _
  | .struct_ _ _ | .result _ _ | .task _ | .settled _ | .record _ _ => simp [Env.hostKind]

theorem has_value {t : Ty} (n : Has H Δ .native t) : t ≠ .void := by rintro rfl; exact not_has_no rfl n

theorem _root_.Types.Enters.subst (wf : Shaped H) (hσ : Meets H Δ Δ' σ) (fill : Fills H Δ Δ' σ) {s t : Ty} (ws : s ≠ .void → ShapedTy H Δ s)
    (wt : t ≠ .void → ShapedTy H Δ t) (h : Enters H Δ s t) : Enters H Δ' (s.subst σ) (t.subst σ) := by
  refine h.imp (·.subst wf hσ) fun ⟨⟨_, c⟩, ns, nt, e⟩ => ?_
  refine ⟨c.subst wf hσ fill (ws (has_value ns)), ns.subst wf hσ (ws (has_value ns)), nt.subst wf hσ (wt (has_value nt)), ?_⟩
  have ks := kind_subst hσ s
  have kt := kind_subst hσ t
  rcases e with e | e
  · exact .inl ((kt.2 (by simp [e])).trans e)
  · by_cases p : ∃ p, Δ.hostKind t = .param p
    · obtain ⟨p, ep⟩ := p
      exact .inr ((ks.1 p (e.trans ep)).trans (kt.1 p ep).symm)
    · have n : ∀ p, Δ.hostKind t ≠ .param p := fun q e => p ⟨q, e⟩
      exact .inr ((ks.2 (e ▸ n)).trans (e.trans (kt.2 n).symm))

/-- What was proved of a generic method that stands for another holds for all type arguments that the other takes (02 §2.6.3
items 1 and 2): the signatures fit, and the bounds that it asks for are met. -/
theorem generic_stands (wf : Shaped H) {F G : MethodSig} (r : Replaces H Δ F G) (hσ : Meets H (G.typeParams ++ Δ) Δ' σ)
    (fill : Fills H (G.typeParams ++ Δ) Δ' σ) (wF : ShapedTy H (G.typeParams ++ Δ) (F.at G.typeParams).raw) (wG : ShapedTy H (G.typeParams ++ Δ) G.sig.raw) :
    Stands H Δ' ((F.at G.typeParams).subst σ) (G.sig.subst σ) ∧
    ∀ p a, (p, a) ∈ F.typeParams.zip (G.typeParams.map TypeParam.ty) → ∀ u ∈ p.bound.uppers,
      Sub H Δ' (a.subst σ) ((u.ty.subst (.of F.typeParams (G.typeParams.map TypeParam.ty))).subst σ) := by
  have ret {f : FuncSig} (w : ShapedTy H (G.typeParams ++ Δ) f.raw) : f.ret ≠ .void → ShapedTy H (G.typeParams ++ Δ) f.ret := by
    cases w with | func _ _ _ h _ => exact h
  obtain ⟨a, n, ps, q⟩ := r.2
  refine ⟨⟨a, fun k h => ?_, fun i p' p e' e => ?_, q.subst wf hσ fill (ret wF) (ret wG)⟩, fun p a m u mu => ((r.1.2 p a m).1 u mu).subst wf hσ⟩
  · simp only [FuncSig.Accepts, FuncSig.subst, List.length_map, Option.isSome_map] at h ⊢
    exact n k h
  · rw [FuncSig.subst_at, Option.map_eq_some_iff] at e e'
    obtain ⟨p, e, rfl⟩ := e
    obtain ⟨p', e', rfl⟩ := e'
    exact (ps i p' p e' e).subst wf hσ fill (fun _ => shaped_at wG e') (fun _ => shaped_at wF e)

def plainMethod : MethodSig := ⟨[], ⟨false, [], [], none, .void⟩⟩

theorem plain_shaped : ShapedTy SpecAudit.H [] plainMethod.sig.raw := .func nofun nofun nofun nofun nofun

theorem generic_met : Stands SpecAudit.H [] ((plainMethod.at []).subst []) (plainMethod.sig.subst []) :=
  (generic_stands (Δ := []) (Δ' := []) (σ := []) (F := plainMethod) (G := plainMethod) SpecAudit.shaped
    ⟨⟨rfl, nofun⟩, rfl, fun _ => id, nofun, .inl (.refl _)⟩ nofun nofun plain_shaped plain_shaped).1
met generic_stands by generic_met

/-! ## Against Godot

`Stays` names no pair of types. For those of GDScript it gives the pairs that Godot takes, except where only a look at the value says
whether it is a `t`: those are no assignments. -/

def Tried.ty : Tried → Ty
  | .own b => .builtin b | .variant => .variant | .enum b => if b then SpecAudit.Err else SpecAudit.Dir | .array b => .array (.builtin b)
  | .dict => .dict (.builtin .int) (.builtin .int) | .node => SpecAudit.Node | .node2D => SpecAudit.Node2D

theorem tried_native (t : Tried) : Has SpecAudit.H [] .native t.ty ∧ ∀ u, t.ty ≠ .option u := by
  cases t with
  | own | variant | node | node2D => exact ⟨has_yes (by simp [Tried.ty, SpecAudit.eng]) rfl, by simp [Tried.ty, SpecAudit.eng]⟩
  | enum b => cases b <;> exact ⟨has_yes (by simp [Tried.ty]) rfl, by simp [Tried.ty]⟩
  | array b => exact ⟨has_of_parts (by simp [Tried.ty]) rfl (by simp; exact has_yes (by simp) rfl), by simp [Tried.ty]⟩
  | dict =>
    refine ⟨has_of_parts (by simp [Tried.ty]) rfl ?_, by simp [Tried.ty]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact has_yes (by simp) rfl

/-- What gets through the entry of a method, for types without a layer that cross. -/
theorem enters_kind (wf : Shaped H) {s t : Ty} (ns : Has H Δ .native s) (nt : Has H Δ .native t) (fs : ∀ u, s ≠ .option u) (ft : ∀ u, t ≠ .option u) :
    Enters H Δ s t ↔ t = .variant ∨ (∃ b, t = .builtin b ∧ Δ.hostKind s = .kind b) ∨ Keeps H Δ s t := by
  have is := inside_flat fs
  have it := inside_flat ft
  constructor
  · rintro (k | s)
    · exact .inr (.inr k)
    · have e := s.2.2.2
      rcases s.within with v | ⟨b, eb⟩ | k
      · exact .inl v
      · rw [it] at eb
        subst eb
        exact .inr (.inl ⟨b, rfl, e.resolve_left nofun⟩)
      · rw [is, it] at k; exact .inr (.inr k)
  · have through (h : stays H Δ s t = true) : Enters H Δ s t := .inr ((stays_iff wf Δ s t).mp h)
    have a := (hasForm_iff H Δ (P := .native) trivial s).mpr ns
    have b := (hasForm_iff H Δ (P := .native) trivial t).mpr nt
    rintro (rfl | ⟨b, rfl, e⟩ | k)
    · exact through (by simp [stays, a, b])
    · exact through (by simp [stays, a, hasForm, Hier.asks, yes, is]; exact beq_iff_eq.mpr e)
    · exact .inl k

/-- The rule gives just the pairs under which Godot sees the same value. -/
theorem enters_tried (s t : Tried) : Enters SpecAudit.H [] s.ty t.ty ↔ s.same t = true := by
  rw [enters_kind SpecAudit.shaped (tried_native s).1 (tried_native t).1 (tried_native s).2 (tried_native t).2]
  have down : ¬ Keeps SpecAudit.H [] SpecAudit.Node SpecAudit.Node2D := fun k => by
    cases k with
    | sub k =>
      rcases k.first with e | ⟨v, s, k⟩ | ⟨_, _, e, _⟩
      · simp [SpecAudit.eng] at e
      · cases s with
        | base hc _ hb => cases hc; cases hb; have := object_top SpecAudit.shaped k; simp [SpecAudit.eng, Hier.object, SpecAudit.H] at this
        | implements hc _ hi => cases hc; cases hi
      · cases e
  have up : Keeps SpecAudit.H [] SpecAudit.Node2D SpecAudit.Node :=
    .sub (.base (c := .engine 5) (args := []) (e := { base := some ⟨.engine 4, []⟩, depth := 2 }) (b := ⟨.engine 4, []⟩) rfl rfl rfl)
  have left {a b : Ty} (f : a.isFixed = true) : Keeps SpecAudit.H [] a b ↔ a = b := ⟨fun k => (fixed_left f k).symm, fun e => e ▸ .refl _⟩
  have right {a b : Ty} (f : b.isFixed = true) : Keeps SpecAudit.H [] a b ↔ a = b := ⟨fixed_right f, fun e => e ▸ .refl _⟩
  have object {n : NameId} {t : Ty} (f : t.isFixed = true) (ne : SpecAudit.eng n ≠ t) : ¬ Keeps SpecAudit.H [] (SpecAudit.eng n) t :=
    fun k => ne (fixed_right f k)
  have fixed (s : Tried) (n : s ≠ .node) (n' : s ≠ .node2D) : s.ty.isFixed = true := by
    cases s with
    | enum b => cases b <;> rfl
    | node => exact (n rfl).elim
    | node2D => exact (n' rfl).elim
    | _ => rfl
  cases s with
  | node =>
    cases t with
    | variant => simp [Tried.ty, Tried.same]
    | node => simp [Tried.ty, Tried.same, Keeps.refl]
    | node2D => simp [Tried.ty, Tried.same, down]; simp [SpecAudit.eng]
    | enum b => cases b <;> simp [Tried.ty, Tried.same, SpecAudit.eng, Env.hostKind] <;> exact object rfl (by simp [SpecAudit.eng])
    | _ => simp [Tried.ty, Tried.same, SpecAudit.eng, Env.hostKind]; exact object rfl (by simp [SpecAudit.eng])
  | node2D =>
    cases t with
    | variant => simp [Tried.ty, Tried.same]
    | node => simp [Tried.ty, Tried.same, up]
    | node2D => simp [Tried.ty, Tried.same, Keeps.refl]
    | enum b => cases b <;> simp [Tried.ty, Tried.same, SpecAudit.eng, Env.hostKind] <;> exact object rfl (by simp [SpecAudit.eng])
    | _ => simp [Tried.ty, Tried.same, SpecAudit.eng, Env.hostKind]; exact object rfl (by simp [SpecAudit.eng])
  | enum a =>
    rw [left (fixed _ (by simp) (by simp))]
    cases t with
    | enum b => cases a <;> cases b <;> simp [Tried.ty, Tried.same]
    | own b => cases a <;> cases b <;> simp [Tried.ty, Tried.same, Env.hostKind]
    | _ => cases a <;> simp [Tried.ty, Tried.same, SpecAudit.eng]
  | own a =>
    rw [left (fixed _ (by simp) (by simp))]
    cases t with
    | enum b => cases b <;> cases a <;> simp [Tried.ty, Tried.same]
    | _ => simp [Tried.ty, Tried.same, SpecAudit.eng, Env.hostKind] <;> grind
  | array a =>
    rw [left (fixed _ (by simp) (by simp))]
    cases t with
    | enum b => cases b <;> simp [Tried.ty, Tried.same]
    | own b => cases b <;> simp [Tried.ty, Tried.same, Env.hostKind]
    | _ => simp [Tried.ty, Tried.same, SpecAudit.eng]
  | dict =>
    rw [left (fixed _ (by simp) (by simp))]
    cases t with
    | enum b => cases b <;> simp [Tried.ty, Tried.same]
    | own b => cases b <;> simp [Tried.ty, Tried.same, Env.hostKind]
    | _ => simp [Tried.ty, Tried.same, SpecAudit.eng]
  | variant =>
    rw [left (fixed _ (by simp) (by simp))]
    cases t with
    | enum b => cases b <;> simp [Tried.ty, Tried.same]
    | _ => simp [Tried.ty, Tried.same, SpecAudit.eng, Env.hostKind]

theorem assigned {s t : Ty} (n : Has H Δ .native s) (h : Enters H Δ s t) : ∃ k, Types.Conv H Δ {} s t k := by
  rcases h with k | s
  · by_cases e : s = t
    · subst e; exact ⟨_, .same (has_value n)⟩
    · exact ⟨_, .upcast (has_value n) e k⟩
  · exact s.1

/-- To a type that is neither nullable, a `Variant` nor one of the engine's own, nothing is assigned but what goes up. -/
theorem assigned_up {o : Origin} {s t : Ty} {k : ConvKind} (c : Types.Conv H Δ o s t k) (f : s.isFixed = true) (nt : ∀ u, t ≠ .option u)
    (nv : t ≠ .variant) (nb : ∀ b, t ≠ .builtin b) : s = t := by
  cases c with
  | same => rfl
  | upcast _ _ k => exact (fixed_left f k).symm
  | widen _ w => cases w <;> exact (nb _ rfl).elim
  | @option _ _ _ _ m _ _ _ pos => cases m with
    | zero => omega
    | succ => exact (nt _ rfl).elim
  | result | settled => cases f
  | toVariant => exact (nv rfl).elim
  | _ => exact (nb _ rfl).elim

/-- Of the pairs that Godot takes, the rule leaves out those that are no assignment: a number for an enum, and a bare container for a
typed one. There only a look at the value says whether it is one. -/
theorem stands_derived {gives : Question → String} (over : OverPairs gives) (p : Tried × Tried) (m : p ∈ triedPairs) :
    Enters SpecAudit.H [] p.1.ty p.2.ty ↔
      gives (.stands p.1 p.2) = "compiles" ∧ ∃ k, Types.Conv SpecAudit.H [] {} p.1.ty p.2.ty k := by
  have answer := over.says p m
  have rule := enters_tried p.1 p.2
  constructor
  · intro h
    exact ⟨by rw [answer, rule.mp h]; rfl, assigned (tried_native p.1).1 h⟩
  · rintro ⟨g, k, c⟩
    rw [answer] at g
    by_cases same : p.1.same p.2 = true
    · exact rule.mpr same
    have un : p.1.unproved p.2 = true := by
      by_cases u : p.1.unproved p.2 = true
      · exact u
      · simp [same, u] at g
    obtain ⟨s, t⟩ := p
    simp only [Tried.unproved] at un
    split at un
    · rename_i b
      cases b <;> cases assigned_up c rfl (by simp [Tried.ty]) (by simp [Tried.ty]) (by simp [Tried.ty])
    · cases assigned_up c rfl (by simp [Tried.ty]) (by simp [Tried.ty]) (by simp [Tried.ty])
    · cases assigned_up c rfl (by simp [Tried.ty]) (by simp [Tried.ty]) (by simp [Tried.ty])
    · cases un

theorem enters_kind_met : Enters SpecAudit.H [] (Tried.enum false).ty (Tried.own .int).ty :=
  (enters_kind SpecAudit.shaped (tried_native _).1 (tried_native _).1 (tried_native _).2 (tried_native _).2).mpr (.inr (.inl ⟨.int, rfl, rfl⟩))
met enters_kind by enters_kind_met

/-- What crosses can be given for a `Variant`. -/
theorem enters_variant (wf : Shaped H) {s : Ty} (n : Has H Δ .native s) : Enters H Δ s .variant :=
  .inr ((stays_iff wf Δ s .variant).mp (by simp [stays, (hasForm_iff H Δ (P := .native) trivial s).mpr n, hasForm, Hier.asks, yes]))

theorem enters_variant_met : Enters SpecAudit.H [] SpecAudit.int .variant := enters_variant SpecAudit.shaped (has_yes (by simp) rfl)
met enters_variant by enters_variant_met

/-- Whatever can stand for each of some methods, the test between them is not refused (03 §3.1.3 item 1). -/
theorem one_for_all (wf : Shaped H) (hΔ : ShapedEnv H Δ) (ok : BasesOk H Δ) {F : FuncSig} (w : ShapedTy H Δ F.raw) {fs : List FuncSig}
    (h : ∀ G ∈ fs, Stands H Δ F G) : OneEntry H Δ fs := OneEntry.of wf hΔ ok w h

theorem one_for_all_met : OneEntry SpecAudit.H [] [plainMethod.sig, plainMethod.sig] :=
  one_for_all SpecAudit.shaped ⟨by simp, fun _ h => by cases h⟩ (fun _ _ h => by cases h) (F := plainMethod.sig) plain_shaped (by simp; exact ⟨rfl, fun _ => id, nofun, .inl (.refl _)⟩)
met one_for_all by one_for_all_met

/-- Whether one member can stand for all is decided by a function, so the search through the places of `...xs` has an end. -/
theorem one_decided (wf : Shaped H) (Δ : Env) (ks : List MemberKind) : (.unknown ∈ ks ∨ Meet.known H Δ ks = true) ↔ OneFor H Δ ks :=
  Meet.oneFor_iff wf Δ ks

theorem one_decided_met : (.unknown ∈ ([] : List MemberKind) ∨ Meet.known SpecAudit.H [] [] = true) ↔ OneFor SpecAudit.H [] [] :=
  one_decided SpecAudit.shaped _ _
met one_decided by one_decided_met

end Basis
