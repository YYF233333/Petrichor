import Types.Proof.Bounds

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
        have at_nil {M : MethodSig} (e : M.typeParams = []) (w : ShapedTy H Δ M.sig.raw) :
            (M.at []).ty = M.sig.raw := by
          unfold MethodSig.at
          rw [e]
          exact sig_subst_nil w
        refine (bounds_complete wf hΔ ok F.sig.raw _ fun _ => wF).1 fun u mu => ?_
        obtain ⟨G, m, rfl⟩ := List.mem_map.mp mu
        obtain ⟨g, sh, r⟩ := hm G m
        have k := r.2
        rw [g, List.nil_append, at_nil hF wF, sig_ty_of_shaped sh] at k
        rwa [at_nil g sh]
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
