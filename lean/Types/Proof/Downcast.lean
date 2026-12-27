module

public import Types.Proof.Bounds
public import Types.Proof.Dec.Meet
import all Types.Spec.Assign
import all Types.Spec.Meet
import all Types.Dec.Meet

public section

/-
`Compatible` is not too strict: a class whose members meet its obligations
(02:66, 02:209-220) is compatible with every type above it. `CanMeet` settles
that case without looking at members, so nothing rests on this theorem; it
checks the rules of 03:42-46 against the rules for overriding.
-/

namespace Types

theorem subst_nil {H : Hier} {Δ : Env} {t : Ty} (w : ShapedTy H Δ t) : t.subst [] = t := by
  have all {ts : List Ty} (h : ∀ t ∈ ts, t.subst [] = t) : ts.map (Ty.subst []) = ts :=
    (List.map_congr_left h).trans (List.map_id _)
  have void_or {t : Ty} (h : t ≠ .void → t.subst [] = t) : t.subst [] = t := by
    by_cases e : t = .void
    · subst e; rfl
    · exact h e
  induction w with
  | func _ _ _ _ n h₁ h₂ h₃ h₄ =>
    rename_i r _ _ _ _ _
    rw [subst_func, all h₁, all h₂, void_or h₄]
    cases r with
    | none => rfl
    | some r =>
      simp only [Option.map_some, h₃ r rfl, Ty.mkFunc]
      rw [dropTail_of_getLast r _ (n rfl)]
  | task _ h | settled _ h => simp [void_or h]
  | param => rfl
  | _ => simp_all

theorem sig_ty_of_shaped {H : Hier} {Δ : Env} {s : FuncSig} (w : ShapedTy H Δ s.raw) :
    s.ty = s.raw := by
  obtain ⟨a, ps, qs, r, t⟩ := s
  unfold FuncSig.raw at w
  cases w with
  | func _ _ _ _ n =>
    cases r with
    | none => rfl
    | some r => simp only [FuncSig.ty, FuncSig.raw, Ty.mkFunc, dropTail_of_getLast r _ (n rfl)]

theorem sig_subst_nil {H : Hier} {Δ : Env} {s : FuncSig} (w : ShapedTy H Δ s.raw) :
    (s.subst []).ty = s.raw := by
  have h := subst_nil w
  unfold FuncSig.raw at h ⊢
  rwa [subst_func] at h

theorem sig_nil {H : Hier} {Δ : Env} {s : FuncSig} (w : ShapedTy H Δ s.raw) : s.subst [] = s := by
  obtain ⟨a, ps, qs, r, t⟩ := s
  have all {ts : List Ty} (h : ∀ t ∈ ts, ShapedTy H Δ t) : ts.map (Ty.subst []) = ts :=
    (List.map_congr_left fun t m => subst_nil (h t m)).trans (List.map_id _)
  cases w with
  | func h₁ h₂ h₃ h₄ =>
    have rest : r.map (Ty.subst []) = r := by
      cases r with
      | none => rfl
      | some r => exact congrArg some (subst_nil (h₃ r rfl))
    have ret : t.subst [] = t := by
      by_cases e : t = .void
      · subst e; rfl
      · exact subst_nil (h₄ e)
    simp only [FuncSig.subst, all h₁, all h₂, rest, ret]

/-- What the declaration checks establish of the members above a type `t`,
for names whose methods have no type parameters of their own. `one` is the
member that a class at or below `t` has for a name that `t` leaves open. -/
structure Overrides (H : Hier) (Δ : Env) (t : Ty) : Prop where
  /-- Nothing below redeclares a fixed member, and it serves the interfaces. -/
  fixed : ∀ n u m i as k, Demands H Δ n t u m → Demands H Δ n t (.iface i as) k → IsFixed u m →
    m.pub = true ∧ Fulfils H Δ m.kind k.kind
  one : ∀ n, (∀ w j, Demands H Δ n t w j → ¬ IsFixed w j) →
    (∃ F f, F.typeParams = [] ∧ ShapedTy H Δ F.sig.raw ∧ ∀ w j, Demands H Δ n t w j → Fulfils H Δ (.method F f) j.kind) ∨
    (∃ v, ShapedTy H Δ v ∧ ∀ w j, Demands H Δ n t w j → Fulfils H Δ (.prop v (some v)) j.kind) ∨
    ∃ ps, ∀ w j, Demands H Δ n t w j → Fulfils H Δ (.signal ps) j.kind
  /-- Members have a legal shape, and an interface's writable property is
  written as it is read. -/
  method : ∀ n u m G f, Demands H Δ n t u m → m.kind = .method G f →
    G.typeParams = [] ∧ ShapedTy H Δ G.sig.raw
  prop : ∀ n u m r v, Demands H Δ n t u m → m.kind = .prop r (some v) → ¬ IsFixed u m →
    r = v ∧ ShapedTy H Δ r
  /-- Finitely many declarations lie above `t`. -/
  finite : ∀ n, ∃ ks : List MemberKind, ∀ q, q ∈ ks ↔ ∃ w j, Demands H Δ n t w j ∧ q = j.kind

/-- A method that stands for each of some signatures shows that one can. -/
theorem OneEntry.of {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ) (ok : BasesOk H Δ) {F : FuncSig}
    (w : ShapedTy H Δ F.raw) {fs : List FuncSig} (h : ∀ G ∈ fs, Stands H Δ F G) : OneEntry H Δ fs := by
  classical
  have within {t : Ty} (w : t ≠ .void → ShapedTy H Δ t) : t.inside ≠ .void → ShapedTy H Δ t.inside := by
    intro v
    cases t <;> first | exact w v | (cases w (by simp); assumption)
  refine ⟨⟨F.async, fun G m => (h G m).1.symm⟩, ?_, fun i => ?_⟩
  · have ret : F.ret ≠ .void → ShapedTy H Δ F.ret := by cases w with | func _ _ _ h _ => exact h
    have each : ∀ t ∈ fs.map (·.ret), Enters H Δ F.ret t := by
      intro t m
      obtain ⟨G, mG, rfl⟩ := List.mem_map.mp m
      exact (h G mG).2.2.2
    generalize fs.map (·.ret) = ts at each
    by_cases all : ∀ t ∈ ts, Keeps H Δ F.ret t
    · refine .inl ((bounds_complete wf hΔ ok _ _ (within ret)).1 fun u m => ?_)
      obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
      exact (all t mt).inside
    · obtain ⟨t, m, n⟩ : ∃ t ∈ ts, ¬ Keeps H Δ F.ret t := by simpa using all
      have native := ((each t m).resolve_left n).2.1
      refine .inr ⟨⟨Δ.hostKind F.ret, ?_, fun u m => ?_⟩, (bounds_complete wf hΔ ok _ _ (within ret)).1 fun u m => ?_⟩
      · intro e
        have flat : ∀ {t : Ty}, Has H Δ .native t → (∀ u, t ≠ .option u) → Δ.hostKind t ≠ .nothing := by
          intro t h f e
          cases t <;> first | exact not_has_no rfl h | exact f _ rfl | (cases e; done) | (simp only [Env.hostKind] at e; split at e <;> cases e)
        obtain ⟨a, b, _⟩ := crosses_inside native
        refine flat a b ?_
        rw [← e]
        cases F.ret <;> rfl
      · rcases each u m with k | s
        · exact .inr k.kind.symm
        · exact s.2.2.2.imp id Eq.symm
      · obtain ⟨m, k⟩ := List.mem_filter.mp m
        obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
        rcases each t mt with e | s
        · exact e.inside
        · rcases s.within with rfl | ⟨b, e⟩ | e
          · cases k
          · rw [e] at k; cases k
          · exact e
  · by_cases some_ : ∃ p, F.at i = some p
    · obtain ⟨p, e⟩ := some_
      have each {t : Ty} (m : t ∈ fs.filterMap (·.at i)) : Enters H Δ t p := by
        obtain ⟨G, m, e'⟩ := List.mem_filterMap.mp m
        exact (h G m).2.2.1 i t p e' e
      by_cases all : ∀ t ∈ fs.filterMap (·.at i), Has H Δ .native t
      · exact .inr all
      obtain ⟨t₀, m₀, n₀⟩ : ∃ t ∈ fs.filterMap (·.at i), ¬ Has H Δ .native t :=
        Classical.byContradiction fun n => all fun t m => Classical.byContradiction fun nt => n ⟨t, m, nt⟩
      have k₀ : Keeps H Δ t₀ p := (each m₀).resolve_right fun s => n₀ s.2.1
      refine .inl ((bounds_complete wf hΔ ok _ _ (within fun _ => shaped_at w e)).2 fun u m => ?_)
      obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
      rcases each mt with k | s
      · exact k.inside
      · rcases s.within with rfl | ⟨b, eb⟩ | k
        · exact (n₀ (fixed_right rfl k₀ ▸ has_yes (by simp) rfl)).elim
        · -- What goes up to one of the engine's own types is that type, and crosses.
          have same : t₀ = p := by
            by_cases o : ∃ v, p = .option v
            · obtain ⟨v, rfl⟩ := o
              obtain ⟨u, rfl, k⟩ := option_right k₀
              cases (show v = .builtin b from eb)
              rw [fixed_right rfl k]
            · rw [inside_flat fun v e => o ⟨v, e⟩] at eb
              subst eb
              exact fixed_right rfl k₀
          exact (n₀ (same ▸ s.2.2.1)).elim
        · exact k
    · have none_ : fs.filterMap (·.at i) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro G m
        cases e : G.at i with
        | none => rfl
        | some p =>
          obtain ⟨n, l, a⟩ := (FuncSig.at_isSome_iff G i).mp (by rw [e]; rfl)
          exact absurd (Option.isSome_iff_exists.mp ((FuncSig.at_isSome_iff F i).mpr ⟨n, l, (h G m).2.1 n a⟩)) some_
      rw [none_]
      exact .inr nofun

theorem compatible_of_sub {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ)
    (ok : BasesOk H Δ) {s t : Ty} (w : ShapedTy H Δ t) (h : Sub H Δ t s)
    (L : Overrides H Δ t) : Compatible H Δ s t := by
  have down {n u m} (d : Demands H Δ n s u m) : Demands H Δ n t u m :=
    ⟨⟨h.trans d.1.1, d.1.2.imp id fun ⟨c, as, a, b⟩ => ⟨c, as, h.trans a, b⟩⟩, d.2⟩
  refine ⟨⟨.of_sub wf hΔ ok w h, ?_⟩, ?_, ?_⟩
  · rintro r q rfl rfl
    obtain ⟨a, e, k⟩ := below_scene h r rfl
    cases e
    cases w with | packedScene w => exact .of_sub wf hΔ ok w k
  · intro n u m i as k hd
    rcases hd with ⟨a, b⟩ | ⟨a, b⟩
    · exact L.fixed n u m i as k (down a) b
    · exact L.fixed n u m i as k a (down b)
  · intro n u m v k _ _ _ nf
    obtain ⟨ks, hks⟩ := L.finite n
    have nf : ∀ w j, Demands H Δ n t w j → ¬ IsFixed w j := fun w j d => nf w j (.inr d)
    refine ⟨ks, ?_, fun q => (hks q).trans ?_⟩
    · by_cases un : .unknown ∈ ks
      · exact .unknown un
      have each {q : MemberKind} (m : q ∈ ks) : ∃ w j, Demands H Δ n t w j ∧ q = j.kind := (hks q).mp m
      rcases L.one n nf with ⟨F, f, hF, wF, a⟩ | ⟨v, wv, a⟩ | ⟨ps, a⟩
      · have isM : ∀ q ∈ ks, ∃ G, q.method? = some G ∧ G.typeParams = [] ∧
            ShapedTy H Δ G.sig.raw ∧ Replaces H Δ F G := fun q m => by
          obtain ⟨w, j, d, rfl⟩ := each m
          have := a w j d
          cases e : j.kind with
          | method G g =>
            rw [e] at this
            exact ⟨G, rfl, (L.method n w j G g d e).1, (L.method n w j G g d e).2, this⟩
          | unknown => exact absurd (e ▸ m) un
          | _ => rw [e] at this; exact this.elim
        obtain ⟨ms, e, hm⟩ : ∃ ms : List MethodSig, ks.map MemberKind.method? = ms.map some ∧
            ∀ G ∈ ms, G.typeParams = [] ∧ ShapedTy H Δ G.sig.raw ∧ Replaces H Δ F G := by
          clear hks each un
          induction ks with
          | nil => exact ⟨[], rfl, by simp⟩
          | cons q ks ih =>
            obtain ⟨G, e, p⟩ := isM q (.head _)
            obtain ⟨ms, e', p'⟩ := ih fun q m => isM q (.tail _ m)
            exact ⟨G :: ms, by simp [e, e'], by simpa using ⟨p, p'⟩⟩
        refine .method ms 0 [] e (fun G m => by simp [(hm G m).1]) ⟨rfl, by simp⟩ ?_
        rw [List.nil_append]
        have same {M : MethodSig} (e : M.typeParams = []) (w : ShapedTy H Δ M.sig.raw) : M.at [] = M.sig := by
          unfold MethodSig.at
          rw [e]
          exact sig_nil w
        refine .of wf hΔ ok (F := F.at []) (by rw [same hF wF]; exact wF) fun u mu => ?_
        obtain ⟨G, m, rfl⟩ := List.mem_map.mp mu
        obtain ⟨g, sh, r⟩ := hm G m
        have k := r.2
        rw [g, List.nil_append] at k
        rwa [same g sh]
      · refine .prop wf hΔ ok (fun _ => wv) fun q m => ?_
        obtain ⟨w, j, d, rfl⟩ := each m
        have := a w j d
        cases e : j.kind with
        | prop r x =>
          rw [e] at this
          cases x with
          | none => exact ⟨r, none, rfl, this, by simp⟩
          | some x =>
            obtain ⟨k, _, ⟨⟩, k'⟩ := this
            obtain ⟨rfl, wr⟩ := L.prop n w j r x d e (nf w j d)
            have e := k.antisymm wf wv wr k'
            exact ⟨r, some r, rfl, k, by rintro _ ⟨⟩; exact ⟨e.symm, e.symm⟩⟩
        | unknown => exact absurd (e ▸ m) un
        | _ => rw [e] at this; exact this.elim
      · refine .signal ps fun q m => ?_
        obtain ⟨w, j, d, rfl⟩ := each m
        have := a w j d
        cases e : j.kind with
        | signal qs => rw [e] at this; exact congrArg _ this.symm
        | unknown => exact absurd (e ▸ m) un
        | _ => rw [e] at this; exact this.elim
    · constructor
      · rintro ⟨w, j, d, e⟩; exact ⟨w, j, .inr d, e⟩
      · rintro ⟨w, j, d | d, e⟩
        · exact ⟨w, j, down d, e⟩
        · exact ⟨w, j, d, e⟩

end Types
