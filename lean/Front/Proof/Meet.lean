import Front.Proof.Common
import Types.Proof.Members
import Types.Proof.Dec.Meet

/-
When two types of objects exclude each other, no repair of an error elsewhere
makes them meet (`canMeet_back`), so the checker may demand that they do.

An error can stand in the way of a comparison of two members in two places. Where
it is in the member itself, the view gives the member as `unknown`
(`DeclView.scriptMember?`), and `CanMeet.hide` says that this takes nothing away.
Where it is above a type argument that has come into the member's types, as
`Broken` in `Box[Broken]`, the comparison is not made (`Front.meetOpen`).

Nor is it made where two classes in a constraint of the scope exclude each other
(`Front.scopeMeets`, which also says what this leaves open).
-/

namespace Front
open Types
variable {v w : DeclView}

/-- No header that `t` is compared by has a fault, whichever side it is on. -/
def Clean (v : DeclView) (Δ : Env) (t : Ty) : Prop :=
  Free v (lows v.own Δ true t) ∧ Free v (lows v.own Δ false t)

/-- The bounds in the scope have none. -/
def CleanEnv (v : DeclView) (Δ : Env) : Prop := ∀ p, Clean v Δ (.param p)

/-! ## Type arguments put in -/

theorem free_sub {a b : List Item} (s : ∀ i ∈ a, i ∈ b) (f : Free v b) : Free v a := fun i m => f i (s i m)

theorem lowsAll_mem {own : DeclId → Bool} {Δ : Env} {low : Bool} {ts : List Ty} {i : Item} :
    i ∈ lowsAll own Δ low ts ↔ ∃ t ∈ ts, i ∈ lows own Δ low t := by
  induction ts with
  | nil => simp [lowsAll]
  | cons t ts ih => simp [lowsAll, ih]

theorem dropTail_mem {r : Ty} {qs : List Ty} : ∀ q ∈ dropTail r qs, q ∈ qs := by
  induction qs with
  | nil => simp [dropTail]
  | cons t ts ih =>
    intro q m
    unfold dropTail at m
    split at m
    · split at m
      · cases m
      · cases List.mem_singleton.mp m; exact .head _
    · rename_i e
      rcases List.mem_cons.mp m with rfl | m
      · exact .head _
      · exact .tail _ (ih q (e ▸ m))

theorem lows_mkFunc {own : DeclId → Bool} {Δ : Env} {low : Bool} {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty} :
    ∀ i ∈ lows own Δ low (Ty.mkFunc a ps qs r t), i ∈ lows own Δ low (.func a ps qs r t) := by
  intro i m
  cases r with
  | none => exact m
  | some r =>
    simp only [Ty.mkFunc, lows, List.mem_append, lowsAll_mem] at m ⊢
    exact m.imp (·.imp (·.imp id fun ⟨t, h, k⟩ => ⟨t, dropTail_mem t h, k⟩) id) id

mutual

theorem subst_free {Δ₁ Δ₂ : Env} {σ : Subst Unit} (hσ : ∀ p, Clean v Δ₂ (σ.get p)) (low : Bool) :
    ∀ t : Ty, Free v (lows v.own Δ₁ low t) → Free v (lows v.own Δ₂ low (t.subst σ))
  | .param p, _ => by cases low; exact (hσ p).2; exact (hσ p).1
  | .cls c as, f | .iface c as, f => by simpa only [subst_cls, subst_iface, lows] using f
  | .option t, f => by
    rw [subst_option]; simp only [lows] at f ⊢; exact subst_free hσ low t f
  | .task t, f => by
    rw [subst_task]; simp only [lows] at f ⊢; exact subst_free hσ low t f
  | .settled t, f => by
    rw [subst_settled]; simp only [lows] at f ⊢; exact subst_free hσ low t f
  | .packedScene t, f => by
    rw [subst_scene]; simp only [lows] at f ⊢; exact subst_free hσ low t f
  | .result s t, f => by
    rw [subst_result]; simp only [lows, Free.append] at f ⊢
    exact ⟨subst_free hσ low s f.1, subst_free hσ low t f.2⟩
  | .func a ps qs r t, f => by
    refine free_sub lows_mkFunc ?_
    simp only [lows, Free.append] at f ⊢
    exact ⟨⟨⟨substs_free hσ _ ps f.1.1.1, substs_free hσ _ qs f.1.1.2⟩, substRest_free hσ _ r f.1.2⟩,
      subst_free hσ low t f.2⟩
  | .void, _ | .variant, _ | .builtin _, _ => nofun
  | .struct_ .., _ | .enum_ .., _ | .array _, _ | .dict .., _ | .signal .., _ | .record .., _ => nofun

theorem substs_free {Δ₁ Δ₂ : Env} {σ : Subst Unit} (hσ : ∀ p, Clean v Δ₂ (σ.get p)) (low : Bool) :
    ∀ ts : List Ty, Free v (lowsAll v.own Δ₁ low ts) → Free v (lowsAll v.own Δ₂ low (TyN.replaces Ty.mkFunc σ ts))
  | [], _ => nofun
  | t :: ts, f => by
    simp only [TyN.replaces, lowsAll, Free.append] at f ⊢
    exact ⟨subst_free hσ low t f.1, substs_free hσ low ts f.2⟩

theorem substRest_free {Δ₁ Δ₂ : Env} {σ : Subst Unit} (hσ : ∀ p, Clean v Δ₂ (σ.get p)) (low : Bool) :
    ∀ r : Option Ty, Free v (lowsRest v.own Δ₁ low r) → Free v (lowsRest v.own Δ₂ low (TyN.replace? Ty.mkFunc σ r))
  | none, _ => nofun
  | some t, f => by
    simp only [TyN.replace?, lowsRest] at f ⊢
    exact subst_free hσ low t f

end

theorem Clean.subst {Δ₁ Δ₂ : Env} {σ : Subst Unit} (hσ : ∀ p, Clean v Δ₂ (σ.get p)) {t : Ty} (c : Clean v Δ₁ t) :
    Clean v Δ₂ (t.subst σ) := ⟨subst_free hσ _ t c.1, subst_free hσ _ t c.2⟩

theorem get_clean {Δ : Env} (e : CleanEnv v Δ) {σ : Subst Unit} (a : ∀ x ∈ σ, Clean v Δ x.2) (p : TypeParamId) :
    Clean v Δ (σ.get p) := by
  unfold Subst.get
  split
  · rename_i t k
    obtain ⟨l₁, l₂, q, _⟩ := List.lookup_eq_some_iff.mp k
    exact a (p, t) (by rw [q]; simp)
  · exact e p

theorem of_clean {Δ : Env} {ps : List TypeParam} {args : List Ty} (a : ∀ t ∈ args, Clean v Δ t) :
    ∀ x ∈ Subst.of ps args, Clean v Δ x.2 := fun _ m => a _ (List.of_mem_zip m).2

/-! ### In another scope -/

mutual

theorem scope_free {Δ₁ Δ₂ : Env} (e : CleanEnv v Δ₂) (low : Bool) :
    ∀ t : Ty, Free v (lows v.own Δ₁ low t) → Free v (lows v.own Δ₂ low t)
  | .param p, _ => by cases low; exact (e p).2; exact (e p).1
  | .cls c as, f | .iface c as, f => by simpa only [lows] using f
  | .option t, f | .task t, f | .settled t, f | .packedScene t, f => by
    simp only [lows] at f ⊢; exact scope_free e low t f
  | .result s t, f => by
    simp only [lows, Free.append] at f ⊢
    exact ⟨scope_free e low s f.1, scope_free e low t f.2⟩
  | .func a ps qs r t, f => by
    simp only [lows, Free.append] at f ⊢
    exact ⟨⟨⟨scopes_free e _ ps f.1.1.1, scopes_free e _ qs f.1.1.2⟩, scopeRest_free e _ r f.1.2⟩,
      scope_free e low t f.2⟩
  | .void, _ | .variant, _ | .builtin _, _ => nofun
  | .struct_ .., _ | .enum_ .., _ | .array _, _ | .dict .., _ | .signal .., _ | .record .., _ => nofun

theorem scopes_free {Δ₁ Δ₂ : Env} (e : CleanEnv v Δ₂) (low : Bool) :
    ∀ ts : List Ty, Free v (lowsAll v.own Δ₁ low ts) → Free v (lowsAll v.own Δ₂ low ts)
  | [], _ => nofun
  | t :: ts, f => by
    simp only [lowsAll, Free.append] at f ⊢
    exact ⟨scope_free e low t f.1, scopes_free e low ts f.2⟩

theorem scopeRest_free {Δ₁ Δ₂ : Env} (e : CleanEnv v Δ₂) (low : Bool) :
    ∀ r : Option Ty, Free v (lowsRest v.own Δ₁ low r) → Free v (lowsRest v.own Δ₂ low r)
  | none, _ => nofun
  | some t, f => by simp only [lowsRest] at f ⊢; exact scope_free e low t f

end

theorem Clean.scope {Δ₁ Δ₂ : Env} {t : Ty} (c : Clean v Δ₁ t) (e : CleanEnv v Δ₂) : Clean v Δ₂ t :=
  ⟨scope_free e _ t c.1, scope_free e _ t c.2⟩

/-- `Γ` in front of a scope. -/
theorem cleanEnv_append {Γ : List TypeParam} {Δ : Env} (e : CleanEnv v Δ)
    (b : ∀ p ∈ Γ, ∀ u ∈ p.bound.uppers, Free v (upperRead v.own u)) : CleanEnv v (Γ ++ Δ) := by
  intro p
  refine ⟨?_, by simp only [lows]; exact nofun⟩
  simp only [lows, ite_true]
  cases k : Env.bound? (Γ ++ Δ) p with
  | none => exact nofun
  | some x =>
    simp only [Option.elim_some]
    intro i m
    obtain ⟨u, hu, m'⟩ := List.mem_flatMap.mp m
    simp only [Env.bound?, List.find?_append] at k
    cases f : List.find? (fun q => q.id == p) Γ with
    | some q =>
      rw [f] at k
      cases k
      exact b q (List.mem_of_find?_eq_some f) u hu i m'
    | none =>
      rw [f] at k
      have := (e p).1
      simp only [lows, ite_true, Env.bound?, show Option.map _ (List.find? _ Δ) = some x from k, Option.elim_some] at this
      exact this i (List.mem_flatMap.mpr ⟨u, hu, m'⟩)

/-! ## Functions and members -/

def SigClean (v : DeclView) (Δ : Env) (s : FuncSig) : Prop :=
  (∀ t ∈ s.req, Clean v Δ t) ∧ (∀ t ∈ s.opt, Clean v Δ t) ∧ (∀ t, s.rest = some t → Clean v Δ t) ∧ Clean v Δ s.ret

theorem clean_all {Δ : Env} {ts : List Ty} (c : ∀ t ∈ ts, Clean v Δ t) :
    Free v (lowsAll v.own Δ true ts) ∧ Free v (lowsAll v.own Δ false ts) :=
  ⟨fun i m => by obtain ⟨t, h, m⟩ := lowsAll_mem.mp m; exact (c t h).1 i m,
   fun i m => by obtain ⟨t, h, m⟩ := lowsAll_mem.mp m; exact (c t h).2 i m⟩

theorem clean_rest {Δ : Env} {r : Option Ty} (c : ∀ t, r = some t → Clean v Δ t) :
    Free v (lowsRest v.own Δ true r) ∧ Free v (lowsRest v.own Δ false r) := by
  cases r with
  | none => exact ⟨nofun, nofun⟩
  | some t => exact c t rfl

theorem SigClean.raw {Δ : Env} {s : FuncSig} (c : SigClean v Δ s) : Clean v Δ s.raw := by
  have a := clean_all c.1
  have b := clean_all c.2.1
  have r := clean_rest c.2.2.1
  simp only [Clean, FuncSig.raw, lows, Free.append, Bool.not_true, Bool.not_false]
  exact ⟨⟨⟨⟨a.2, b.2⟩, r.2⟩, c.2.2.2.1⟩, ⟨⟨a.1, b.1⟩, r.1⟩, c.2.2.2.2⟩

theorem SigClean.ty {Δ : Env} {s : FuncSig} (c : SigClean v Δ s) : Clean v Δ s.ty :=
  ⟨free_sub lows_mkFunc c.raw.1, free_sub lows_mkFunc c.raw.2⟩

theorem sigClean_of_raw {Δ : Env} {s : FuncSig} (c : Clean v Δ s.raw) : SigClean v Δ s := by
  simp only [Clean, FuncSig.raw, lows, Free.append, Bool.not_true, Bool.not_false] at c
  obtain ⟨⟨⟨⟨a₂, b₂⟩, r₂⟩, t₁⟩, ⟨⟨a₁, b₁⟩, r₁⟩, t₂⟩ := c
  exact ⟨fun t h => ⟨fun i m => a₁ i (lowsAll_mem.mpr ⟨t, h, m⟩), fun i m => a₂ i (lowsAll_mem.mpr ⟨t, h, m⟩)⟩,
    fun t h => ⟨fun i m => b₁ i (lowsAll_mem.mpr ⟨t, h, m⟩), fun i m => b₂ i (lowsAll_mem.mpr ⟨t, h, m⟩)⟩,
    fun t h => by rw [h] at r₁ r₂; exact ⟨r₁, r₂⟩, t₁, t₂⟩

theorem SigClean.at {Δ : Env} {s : FuncSig} (c : SigClean v Δ s) {i : Nat} {t : Ty} (h : s.at i = some t) :
    Clean v Δ t := by
  unfold FuncSig.at at h
  split at h
  · rename_i u e
    cases h
    exact (List.mem_append.mp (List.mem_of_getElem? e)).elim (c.1 t) (c.2.1 t)
  · exact c.2.2.1 t h

theorem SigClean.subst {Δ₁ Δ₂ : Env} {σ : Subst Unit} (hσ : ∀ p, Clean v Δ₂ (σ.get p)) {s : FuncSig}
    (c : SigClean v Δ₁ s) : SigClean v Δ₂ (s.subst σ) := by
  refine ⟨fun t m => ?_, fun t m => ?_, fun t m => ?_, c.2.2.2.subst hσ⟩
  · obtain ⟨u, h, rfl⟩ := List.mem_map.mp m; exact (c.1 u h).subst hσ
  · obtain ⟨u, h, rfl⟩ := List.mem_map.mp m; exact (c.2.1 u h).subst hσ
  · obtain ⟨u, h, rfl⟩ := Option.map_eq_some_iff.mp m; exact (c.2.2.1 u h).subst hσ

/-- A method whose types and constraints have no fault, whatever stands for the
parameters around it. -/
def MethodClean (v : DeclView) (m : MethodSig) : Prop :=
  (∀ p ∈ m.typeParams, ∀ u ∈ p.bound.uppers, Free v (upperRead v.own u)) ∧ ∃ Δ, SigClean v Δ m.sig

def KindClean (v : DeclView) (Δ : Env) : MemberKind → Prop
  | .method m _ => MethodClean v m
  | .prop r w => Clean v Δ r ∧ ∀ t, w = some t → Clean v Δ t
  | .signal _ | .other | .unknown => True

theorem SigClean.scope {Δ₁ Δ₂ : Env} {s : FuncSig} (c : SigClean v Δ₁ s) (e : CleanEnv v Δ₂) : SigClean v Δ₂ s :=
  ⟨fun t m => (c.1 t m).scope e, fun t m => (c.2.1 t m).scope e, fun t m => (c.2.2.1 t m).scope e, c.2.2.2.scope e⟩

theorem MethodClean.at {m : MethodSig} (c : MethodClean v m) {Γ : List TypeParam} {Δ : Env}
    (e : CleanEnv v (Γ ++ Δ)) : SigClean v (Γ ++ Δ) (m.at Γ) := by
  obtain ⟨_, _, c⟩ := c
  refine c.subst fun p => get_clean e (of_clean fun t m => ?_) p
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp m
  exact e q.id

theorem upper_free {Δ : Env} {u : Upper} : Free v (lows v.own Δ true u.ty) ↔ Free v (upperRead v.own u) := by
  cases u <;> exact Iff.rfl

theorem upper_subst_read (σ : Subst Unit) (u : Upper) : upperRead v.own (u.subst σ) = upperRead v.own u := by
  cases u <;> rfl

/-! ## The relations, from the repaired view back -/

section
variable (h : v.Mends w)
include h

theorem basesMeet_back {Δ : Env} {s t : Ty} (cs : Clean v Δ s) (ct : Clean v Δ t) (b : BasesMeet w.hier Δ s t) :
    BasesMeet v.hier Δ s t := by
  refine ⟨fun m as n bs x y => ?_, fun c as d bs x y => ?_⟩
  · have fx := sub_free h x cs.1
    have fy := sub_free h y ct.1
    exact (b.1 m as n bs ((sub_rel h _ cs.1).mp x) ((sub_rel h _ ct.1).mp y)).imp (sub_rel h _ fx).mpr (sub_rel h _ fy).mpr
  · have fx := sub_free h x cs.1
    have fy := sub_free h y ct.1
    exact (b.2 c as d bs ((sub_rel h _ cs.1).mp x) ((sub_rel h _ ct.1).mp y)).imp (sub_rel h _ fx).mpr (sub_rel h _ fy).mpr

theorem rootsMeet_back {Δ : Env} {s t : Ty} (cs : Clean v Δ s) (ct : Clean v Δ t)
    (b : BasesAndRootsMeet w.hier Δ s t) : BasesAndRootsMeet v.hier Δ s t :=
  ⟨basesMeet_back h cs ct b.1, fun r q e f => by
    subst e f
    exact basesMeet_back h (by simpa only [Clean, lows] using cs) (by simpa only [Clean, lows] using ct) (b.2 r q rfl rfl)⟩

end

mutual

theorem hasUpper_back {v w : DeclView} (h : v.Mends w) {Δ : Env} {ts : List Ty} (c : ∀ t ∈ ts, Clean v Δ t) : HasUpper w.hier Δ ts → HasUpper v.hier Δ ts
  | .same t k => .same t k
  | .objects k => .objects k
  | .option k => .option (hasUpper_back h (fun t m => by simpa only [Clean, lows] using c _ (List.mem_map_of_mem m)) k)
  | .task k => .task (hasUpper_back h (fun t m => by simpa only [Clean, lows] using c _ (List.mem_map_of_mem m)) k)
  | .settled k => .settled (hasUpper_back h (fun t m => by simpa only [Clean, lows] using c _ (List.mem_map_of_mem m)) k)
  | .result a b => .result
      (hasUpper_back h (fun t m => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
        have := c _ (List.mem_map_of_mem hx)
        simp only [Clean, lows, Free.append] at this
        exact ⟨this.1.1, this.2.1⟩) a)
      (hasUpper_back h (fun t m => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
        have := c _ (List.mem_map_of_mem hx)
        simp only [Clean, lows, Free.append] at this
        exact ⟨this.1.2, this.2.2⟩) b)
  | .func a n k r p => .func a n k
      (hasUpper_back h (fun t m => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp m
        exact (sigClean_of_raw (c _ (List.mem_map_of_mem hf))).2.2.2) r)
      fun i l => hasLower_back h (fun t m => by
        obtain ⟨f, hf, e⟩ := List.mem_filterMap.mp m
        exact (sigClean_of_raw (c _ (List.mem_map_of_mem hf))).at e) (p i l)

theorem hasLower_back {v w : DeclView} (h : v.Mends w) {Δ : Env} {ts : List Ty} (c : ∀ t ∈ ts, Clean v Δ t) : HasLower w.hier Δ ts → HasLower v.hier Δ ts
  | .same t k => .same t k
  | .objects k b => .objects k fun s hs t ht => rootsMeet_back h (c s hs) (c t ht) (b s hs t ht)
  | .option k => .option (hasLower_back h (fun t m => by simpa only [Clean, lows] using c _ (List.mem_map_of_mem m)) k)
  | .task k => .task (hasLower_back h (fun t m => by simpa only [Clean, lows] using c _ (List.mem_map_of_mem m)) k)
  | .settled k => .settled (hasLower_back h (fun t m => by simpa only [Clean, lows] using c _ (List.mem_map_of_mem m)) k)
  | .result a b => .result
      (hasLower_back h (fun t m => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
        have := c _ (List.mem_map_of_mem hx)
        simp only [Clean, lows, Free.append] at this
        exact ⟨this.1.1, this.2.1⟩) a)
      (hasLower_back h (fun t m => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
        have := c _ (List.mem_map_of_mem hx)
        simp only [Clean, lows, Free.append] at this
        exact ⟨this.1.2, this.2.2⟩) b)
  | .func a k r p => .func a k
      (hasLower_back h (fun t m => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp m
        exact (sigClean_of_raw (c _ (List.mem_map_of_mem hf))).2.2.2) r)
      fun i => hasUpper_back h (fun t m => by
        obtain ⟨f, hf, e⟩ := List.mem_filterMap.mp m
        exact (sigClean_of_raw (c _ (List.mem_map_of_mem hf))).at e) (p i)

end

section
variable (h : v.Mends w)
include h

theorem shares_back {Δ : Env} {ms : List MethodSig} {n : Nat} {Γ : List TypeParam} (c : ∀ m ∈ ms, MethodClean v m)
    (k : Shares w.hier Δ ms n Γ) : Shares v.hier Δ ms n Γ := by
  refine ⟨k.1, fun i q e => ⟨(k.2 i q e).1, fun u => ((k.2 i q e).2 u).trans ?_⟩⟩
  refine or_congr (by rw [hier_object (v := v) (w := w)]) (forall_congr' fun m => forall_congr' fun hm => ?_)
  refine exists_congr fun p => exists_congr fun x => and_congr_right fun hp => and_congr_right fun hx => ?_
  refine (sub_rel h _ ?_).symm
  have := (c m hm).1 p (List.mem_of_getElem? hp) x hx
  cases x <;> exact this

theorem shares_clean {Δ : Env} {ms : List MethodSig} {n : Nat} {Γ : List TypeParam} (c : ∀ m ∈ ms, MethodClean v m)
    (ne : ms ≠ []) (k : Shares v.hier Δ ms n Γ) : ∀ p ∈ Γ, ∀ u ∈ p.bound.uppers, Free v (upperRead v.own u) := by
  intro p hp u hu
  obtain ⟨i, e⟩ := List.getElem?_of_mem hp
  rcases ((k.2 i p e).2 u).mp hu with ⟨o, _⟩ | all
  · rw [← upper_free (Δ := Δ), o]; exact nofun
  · obtain ⟨m, ms', rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨q, x, hq, hx, s⟩ := all m (.head _)
    have f := (c m (.head _)).1 q (List.mem_of_getElem? hq) x hx
    rw [← upper_free (Δ := Γ ++ Δ)]
    refine sub_free h s ?_
    cases x <;> exact f

theorem oneFor_back {Δ : Env} (e : CleanEnv v Δ) {ks : List MemberKind} (ne : ks ≠ []) (c : ∀ k ∈ ks, KindClean v Δ k)
    (o : OneFor w.hier Δ ks) : OneFor v.hier Δ ks := by
  cases o with
  | unknown k => exact .unknown k
  | signal ps k => exact .signal ps k
  | writable t x k =>
    obtain ⟨r, y, m⟩ := x
    obtain ⟨_, _, a, _, q⟩ := k _ m
    cases a
    obtain ⟨rfl, rfl⟩ := q y rfl
    refine .writable y ⟨y, y, m⟩ fun k' m' => ?_
    obtain ⟨r', x', rfl, a, b⟩ := k k' m'
    exact ⟨r', x', rfl, (keeps_rel h (c _ m).1.1 (c _ m').1.2).mpr a, b⟩
  | readonly rs k l =>
    subst k
    exact .readonly rs rfl (hasLower_back h (fun t m => (c _ (List.mem_map_of_mem m)).1) l)
  | method ms n Γ k l s b =>
    have cm : ∀ m ∈ ms, MethodClean v m := by
      intro m hm
      have : some m ∈ ks.map MemberKind.method? := k ▸ List.mem_map_of_mem hm
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp this
      cases x <;> cases ex
      exact c _ hx
    have s' := shares_back h cm s
    have nm : ms ≠ [] := by rintro rfl; exact ne (by simpa using k)
    have e' := cleanEnv_append e (shares_clean h cm nm s')
    have at_ : ∀ F ∈ ms.map (·.at Γ), SigClean v (Γ ++ Δ) F := by
      intro F m
      obtain ⟨m', hm, rfl⟩ := List.mem_map.mp m
      exact (cm m' hm).at e'
    have inside {t : Ty} (c : Clean v (Γ ++ Δ) t) : Clean v (Γ ++ Δ) t.inside := by cases t <;> exact c
    have rets : ∀ t ∈ ((ms.map (·.at Γ)).map (·.ret)).map (·.inside), Clean v (Γ ++ Δ) t := by
      intro t m
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp m
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp mu
      exact inside (at_ F hF).2.2.2
    refine .method ms n Γ k l s' ⟨b.1, b.2.1.imp (hasLower_back h rets) fun q => ⟨q.1, hasLower_back h (fun t m => rets t (List.mem_filter.mp m).1) q.2⟩,
      fun i => (b.2.2 i).imp (hasUpper_back h fun t m => ?_) fun q t m => ((agree h (Γ ++ Δ)).has _ _ (.inl rfl)).mpr (q t m)⟩
    obtain ⟨u, mu, rfl⟩ := List.mem_map.mp m
    obtain ⟨F, hF, x⟩ := List.mem_filterMap.mp mu
    exact inside ((at_ F hF).at x)

theorem fulfils_back {Δ : Env} (e : CleanEnv v Δ) {m r : MemberKind} (cm : KindClean v Δ m) (cr : KindClean v Δ r)
    (f : Fulfils w.hier Δ m r) : Fulfils v.hier Δ m r := by
  unfold Fulfils at f ⊢
  split at f
  · rename_i F _ G _
    have e' := cleanEnv_append e cr.1
    obtain ⟨_, _, cg⟩ := cr
    have cF := cm.at e'
    have cG := cg.scope e'
    have a := agree h (G.typeParams ++ Δ)
    have back {s t : Ty} (cs : Clean v (G.typeParams ++ Δ) s) (ct : Clean v (G.typeParams ++ Δ) t)
        (k : Enters w.hier (G.typeParams ++ Δ) s t) : Enters v.hier (G.typeParams ++ Δ) s t :=
      k.imp (a.keeps _ _ cs.1 ct.2).mpr fun ⟨⟨_, c⟩, m, n, e⟩ =>
        ⟨⟨_, (conv_same h cs.1 ct.2).mpr c⟩, (a.has _ _ (.inl rfl)).mpr m, (a.has _ _ (.inl rfl)).mpr n, e⟩
    refine ⟨satisfies_back h (fun x m => ?_) f.1, f.2.1, f.2.2.1, fun i p' p x y => back (cG.at x) (cF.at y) (f.2.2.2.1 i p' p x y),
      back cF.2.2.2 cG.2.2.2 f.2.2.2.2⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp m
    exact (e' p.id).1
  · exact (keeps_rel h cm.1.1 cr.1.2).mpr f
  · obtain ⟨a, x, hx, b⟩ := f
    exact ⟨(keeps_rel h cm.1.1 cr.1.2).mpr a, x, hx, (keeps_rel h (cr.2 _ rfl).1 (cm.2 x hx).2).mpr b⟩
  · exact f
  all_goals first | trivial | exact f.elim

/-! ## Members of a script -/

omit h in
theorem mapM_same {α β : Type} {f g : α → Option β} (k : ∀ x y, f x = some y → g x = some y) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → l.mapM g = some ys
  | [], ys, e => by simpa using e
  | x :: l, ys, e => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨y, hy, zs, hz, e⟩ := e
    exact ⟨y, k x y hy, zs, mapM_same k l zs hz, e⟩

theorem type_same {d : DeclId} {q : Part} {t : View} (e : v.item (.type d q) = some t) :
    w.item (.type d q) = some t := by
  rw [← item_same h (i := .type d q) (by simp [Item.failed, e]), e]

theorem paramViews_same {m : DeclId} {e : Decl} {ps} (k : v.paramViews m e = some ps) : w.paramViews m e = some ps := by
  refine mapM_same (fun x y hy => ?_) _ _ k
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hy
  simp [type_same h ht]

theorem sigView_same {m : DeclId} {s : SigView} (k : v.sigView? m = some s) : w.sigView? m = some s := by
  unfold DeclView.sigView? at k ⊢
  rw [← decl_same h.facts]
  cases e : v.decl? m with
  | none => rw [e] at k; cases k
  | some x =>
    rw [e] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k ⊢
    obtain ⟨ps, hp, r, hr, k⟩ := k
    exact ⟨ps, paramViews_same h hp, r, type_same h hr, k⟩

theorem ownParams_same {m : DeclId} (k : Bounded v m) (o : m ∈ v.around m) : v.ownParams m = w.ownParams m := by
  unfold DeclView.ownParams
  rw [← arity_same h.facts]
  split
  · rfl
  · rename_i n
    rw [item_same h (i := .params m) (k m o n)]

theorem publicAbove_same (n : NameId) : ∀ k d, v.classFault (.script d) = [] → (v.decl? d).isSome = true →
    v.publicAbove n k d = w.publicAbove n k d
  | 0, _, _, _ => rfl
  | k + 1, d, f, o => by
    have nf : (v.item (.cls d)).fault = false := by simpa [DeclView.classFault, o] using f
    have s : v.item (.cls d) = w.item (.cls d) := item_same h (i := .cls d) nf
    have up := (h.above.cls d nf).1
    unfold DeclView.publicAbove
    simp only [← h.facts, ← decl_same h.facts, ← s]
    congr 1
    split
    · rename_i b e
      rw [e] at up
      by_cases ob : (v.decl? b).isSome = true
      · rw [publicAbove_same n k b up ob]
      · simp [ob]
    · rfl

omit h in
/-- The types of a member that is known, in some scope. -/
def KnownClean (v : DeclView) : MemberKind → Prop
  | .method m _ => MethodClean v m
  | .prop r w => ∃ Δ, Clean v Δ r ∧ ∀ t, w = some t → Clean v Δ t
  | _ => True

omit h in
theorem compared_clean {Δ : Env} {k : MemberKind} (c : ∀ t ∈ k.compared, Clean v Δ t) : KnownClean v k := by
  cases k with
  | method m f =>
    have at_ {t : Ty} (k : (t ∈ m.sig.req ∨ t ∈ m.sig.opt) ∨ t ∈ m.sig.rest.toList) : Clean v Δ t :=
      c t (.tail _ (List.mem_append_left _ (List.mem_append.mpr (k.imp List.mem_append.mpr id))))
    refine ⟨fun p hp u hu => ?_, Δ, fun t ht => at_ (.inl (.inl ht)), fun t ht => at_ (.inl (.inr ht)),
      fun t ht => at_ (.inr (Option.mem_toList.mpr ht)), c _ (.head _)⟩
    refine (upper_free (Δ := Δ)).mp (c _ (.tail _ (List.mem_append_right _ ?_))).1
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem hu⟩
  | prop r w => exact ⟨Δ, c r (.head _), fun t ht => c t (.tail _ (Option.mem_toList.mpr ht))⟩
  | _ => trivial

/-- What `v` says of a kind of member, against what `w` says. -/
theorem known_same (Δ : Env) (k : MemberKind) :
    v.known Δ k = .unknown ∨ v.known Δ k = k ∧ w.known Δ k = k ∧ KnownClean v k := by
  unfold DeclView.known
  simp only [show (fun d => (w.decl? d).isSome) = fun d => (v.decl? d).isSome by simp only [decl_same h.facts]]
  split
  · rename_i c
    have c := List.all_eq_true.mp c
    refine .inr ⟨rfl, ?_, compared_clean (Δ := Δ) fun t ht => ⟨fun i m => ?_, fun i m => ?_⟩⟩
    · rw [ite_eq_left_iff]
      refine fun n => absurd (List.all_eq_true.mpr fun i m => ?_) n
      have f : i.failed (v.item i) = false := by simpa using c i m
      have firm : Out.firm i = true := by
        rcases List.mem_append.mp m with m | m
        · rcases lowsAll_header _ _ _ _ i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl
        · rcases lowsAll_header _ _ _ _ i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl
      rw [← item_same h f firm, f]
      rfl
    · simpa using c i (List.mem_append_left _ (lowsAll_mem.mpr ⟨t, ht, m⟩))
    · simpa using c i (List.mem_append_right _ (lowsAll_mem.mpr ⟨t, ht, m⟩))
  · exact .inl rfl

omit h in
/-- What `v` says of a member, against what `w` says. -/
def MemberSame (x y : Option Member) : Prop :=
  match x, y with
  | none, none => True
  | some x, some y => x.pub = y.pub ∧ (x.kind = .unknown ∨ x = y)
  | _, _ => False

omit h in
/-- Two members that differ at most by an error, with what is known of the first. -/
theorem memberSame_of {p q : Bool} {a b : MemberKind} (e : p = q) (k : a = .unknown ∨ a = b ∧ KnownClean v a) :
    MemberSame (some ⟨p, a⟩) (some ⟨q, b⟩) ∧ ∀ x, some (⟨p, a⟩ : Member) = some x → KnownClean v x.kind := by
  subst e
  rcases k with rfl | ⟨rfl, c⟩
  · exact ⟨⟨rfl, .inl rfl⟩, fun x hx => by cases hx; trivial⟩
  · exact ⟨⟨rfl, .inr rfl⟩, fun x hx => by cases hx; exact c⟩

theorem bounded_same {d : DeclId} (b : v.bounded d = true) : w.bounded d = true := by
  have bv := bounded_iff.mp b
  refine bounded_iff.mpr fun a m n => ?_
  have m : a ∈ v.around _ := around_same h.facts _ ▸ m
  have n : v.arity a ≠ 0 := arity_same h.facts a ▸ n
  rw [← item_same h (i := .params a) (bv a m n)]
  exact bv a m n

/-- The kind of a member of a script. -/
theorem kind_same {m : DeclId} {a b : Option MemberKind} (e : ∀ k, a = some k → Bounded v m → b = some k) :
    let kind (v : DeclView) (k : Option MemberKind) : MemberKind := match k with
      | some k => if v.bounded m then v.known (v.env m) k else .unknown
      | none => .unknown
    kind v a = .unknown ∨ kind v a = kind w b ∧ KnownClean v (kind v a) := by
  cases a with
  | none => exact .inl rfl
  | some k =>
    simp only
    by_cases c : v.bounded m = true
    · have bv := bounded_iff.mp c
      have bw : w.bounded m = true := bounded_same h c
      simp only [c, ite_true, e k rfl bv, bw, ← env_same h bv]
      rcases known_same h (v.env m) k with u | ⟨x, y, z⟩
      · exact .inl u
      · exact .inr ⟨x.trans y.symm, by rw [x]; exact z⟩
    · exact .inl (by simp only [c]; rfl)

/-- What a member of a script is, whether or not the header around it has a fault. -/
theorem scriptKind_same (d m : DeclId) (e : Decl) :
    let kind (v : DeclView) := (v.scriptMember? d m e).elim MemberKind.unknown (·.kind)
    kind v = .unknown ∨ kind v = kind w ∧ KnownClean v (kind v) := by
  have iface : (v.decl? d).any (·.kind == .iface) = (w.decl? d).any (·.kind == .iface) := by rw [decl_same h.facts]
  unfold DeclView.scriptMember?
  simp only [← iface]
  split
  · by_cases st : e.static = true
    · simp only [st, ite_true, Option.elim_some]; exact .inr ⟨trivial, trivial⟩
    · simp only [st, Bool.false_eq_true, ite_false, Option.elim_some]
      refine kind_same h fun k hk _ => ?_
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [type_same h ht]; rfl
  · by_cases st : e.static = true
    · simp only [st, ite_true, Option.elim_some]; exact .inr ⟨trivial, trivial⟩
    · simp only [st, Bool.false_eq_true, ite_false, Option.elim_some]
      refine kind_same h fun k hk b => ?_
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [sigView_same h hx, ← ownParams_same h b (around_self m)]; rfl
  · simp only [Option.elim_some]
    refine kind_same h fun k hk _ => ?_
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [paramViews_same h hx]; rfl
  · exact .inr ⟨rfl, trivial⟩

theorem scriptMember_same {d m : DeclId} {e : Decl}
    (o : (v.decl? d).any (·.kind == .iface) = true ∨ v.classFault (.script d) = [] ∧ (v.decl? d).isSome = true) :
    MemberSame (v.scriptMember? d m e) (w.scriptMember? d m e) ∧
      ∀ x, v.scriptMember? d m e = some x → KnownClean v x.kind := by
  have iface : (v.decl? d).any (·.kind == .iface) = (w.decl? d).any (·.kind == .iface) := by rw [decl_same h.facts]
  have other (p : Bool) : MemberSame (some ⟨p, .other⟩) (some ⟨p, .other⟩) ∧
      ∀ x, some (⟨p, .other⟩ : Member) = some x → KnownClean v x.kind := memberSame_of rfl (.inr ⟨rfl, trivial⟩)
  unfold DeclView.scriptMember?
  simp only [← iface]
  split
  · by_cases st : e.static = true
    · simp only [st, ite_true]; exact other _
    · simp only [st, Bool.false_eq_true, ite_false]
      refine memberSame_of rfl (kind_same h fun k hk _ => ?_)
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [type_same h ht]; rfl
  · by_cases st : e.static = true
    · simp only [st, ite_true]; exact other _
    · simp only [st, Bool.false_eq_true, ite_false]
      refine memberSame_of ?_ (kind_same h fun k hk b => ?_)
      · rcases o with o | ⟨o, own⟩
        · simp only [o, Bool.true_or]
        · congr 1
          split
          · rw [← (above_same h _ o).1, publicAbove_same h _ _ _ o own]
          · rfl
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
        rw [sigView_same h hx, ← ownParams_same h b (around_self m)]; rfl
  · refine memberSame_of rfl (kind_same h fun k hk _ => ?_)
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [paramViews_same h hx]; rfl
  · exact other _

/-! ## What a type asks for under a name -/

omit h in
def OwnerSound (v : DeclView) : OwnerRef → Prop
  | .iface i => (v.item (.iface i)).fault = false ∧ (v.decl? i).any (·.kind == .iface) = true
  | .cls c => v.classFault c = []

theorem memberNames_same (o : OwnerRef) : v.memberNames o = w.memberNames o := by
  have script (d : DeclId) : v.scriptNames d = w.scriptNames d := by
    simp only [DeclView.scriptNames, ← h.facts, ← decl_same h.facts, ← membersOf_same h]
  unfold DeclView.memberNames
  simp only [script, ← h.facts, ← decl_same h.facts]

theorem member_same {o : OwnerRef} (s : OwnerSound v o) (n : NameId) :
    MemberSame (v.member? o n) (w.member? o n) ∧ ∀ x, v.member? o n = some x → KnownClean v x.kind := by
  have none_ : MemberSame none none ∧ ∀ x, (none : Option Member) = some x → KnownClean v x.kind :=
    ⟨trivial, fun x hx => by cases hx⟩
  have host (c : ClassRef) : MemberSame (v.hostMember? c n) (w.hostMember? c n) ∧
      ∀ x, v.hostMember? c n = some x → KnownClean v x.kind := by
    unfold DeclView.hostMember?
    simp only [← h.facts]
    split
    · split
      · refine memberSame_of rfl ?_
        rcases known_same h [] (DeclView.hostMember _).kind with u | ⟨x, y, z⟩
        · exact .inl u
        · exact .inr ⟨x.trans y.symm, by rw [x]; exact z⟩
      · exact none_
    · exact none_
  have script (d : DeclId)
      (k : (v.decl? d).any (·.kind == .iface) = true ∨ v.classFault (.script d) = [] ∧ (v.decl? d).isSome = true) :
      MemberSame (match v.fact (.named d n) with
        | m :: _ => (v.decl? m).bind (v.scriptMember? d m)
        | [] => none) (match v.fact (.named d n) with
        | m :: _ => (v.decl? m).bind (w.scriptMember? d m)
        | [] => none) ∧ ∀ x, (match v.fact (.named d n) with
        | m :: _ => (v.decl? m).bind (v.scriptMember? d m)
        | [] => none) = some x → KnownClean v x.kind := by
    split
    · rename_i m _ _
      cases v.decl? m with
      | none => exact none_
      | some e => exact scriptMember_same h k
    · exact none_
  unfold DeclView.member?
  simp only [← h.facts, ← decl_same h.facts]
  cases o with
  | iface i => exact script i (.inl s.2)
  | cls c =>
    cases c with
    | engine e => exact host _
    | script d =>
      by_cases k : (v.decl? d).isSome = true
      · simp only [k, ite_true]; exact script d (.inr ⟨s, k⟩)
      · simp only [k]; exact host _

omit h in
theorem known_subst {Δ : Env} (e : CleanEnv v Δ) {σ : Subst Unit} (a : ∀ x ∈ σ, Clean v Δ x.2) {k : MemberKind}
    (c : KnownClean v k) : KindClean v Δ (k.subst σ) := by
  cases k with
  | prop r w =>
    obtain ⟨_, c, d⟩ := c
    refine ⟨c.subst (get_clean e a), fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact (d u hu).subst (get_clean e a)
  | method m f =>
    obtain ⟨b, _, c⟩ := c
    refine ⟨fun p hp u hu => ?_, Δ, c.subst (get_clean e fun x hx => ?_)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      rw [upper_subst_read]
      exact b q.1 (List.fst_mem_of_mem_zipIdx hq) u' hu'
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact e _
      · exact a x hx
  | _ => trivial

omit h in
/-- The hierarchy `w` with the members unknown that `v` does not know. -/
def seen (v w : DeclView) : Hier := w.hier.hide fun o n => (v.member? o n).any (·.kind == .unknown)

omit h in
/-- Neither above `x` nor in the type arguments there is a fault. -/
def Open (v : DeclView) (Δ : Env) (x : Ty) : Prop :=
  Clean v Δ x ∧ ∀ u, Sub v.hier Δ x u → ∀ a ∈ u.children, Clean v Δ a

theorem seen_member {o : OwnerRef} (s : OwnerSound v o) (n : NameId) : (seen v w).member? o n = v.member? o n := by
  have k := (member_same h s n).1
  show (w.member? o n).map (fun m => if (v.member? o n).any (·.kind == .unknown) then { m with kind := .unknown } else m) = _
  cases a : v.member? o n with
  | none => cases b : w.member? o n with
    | none => rfl
    | some y => rw [a, b] at k; exact k.elim
  | some x => cases b : w.member? o n with
    | none => rw [a, b] at k; exact k.elim
    | some y =>
      rw [a, b] at k
      obtain ⟨p, q⟩ := k
      simp only [Option.map_some, Option.any_some, beq_iff_eq, Option.some.injEq]
      obtain ⟨xp, xk⟩ := x
      obtain ⟨yp, yk⟩ := y
      simp only at p q ⊢
      subst p
      split
      · rename_i e; rw [e]
      · rename_i e; exact (q.resolve_left e).symm

theorem sub_seen {Δ : Env} {x : Ty} (f : Free v (lows v.own Δ true x)) (u : Ty) :
    Sub v.hier Δ x u ↔ Sub (seen v w) Δ x u := (sub_rel h u f).trans sub_with.symm

omit h in
theorem of_ids {ps qs : List TypeParam} (e : ps.map (·.id) = qs.map (·.id)) {args : List Ty} :
    Subst.of ps args = Subst.of qs args := by simp only [Subst.of, e]

theorem declares_iff {Δ : Env} {u : Ty} (f : Free v (lows v.own Δ true u)) {n : NameId} {m : Member} :
    Declares v.hier n u m ↔ Declares (seen v w) n u m := by
  have names (o : OwnerRef) : n ∈ v.hier.memberNames o ↔ n ∈ (seen v w).memberNames o :=
    iff_of_eq (congrArg (n ∈ ·) (memberNames_same h o))
  cases u with
  | cls c args =>
    have k := cls_same h c (read_sound (v := v) (c := c) f)
    have own : OwnerSound v (.cls c) := read_sound (v := v) (c := c) f
    constructor
    · rintro (⟨e, hn, hm⟩ | _)
      rcases k with ⟨a, _⟩ | ⟨x, y, a, b, k⟩
      · cases a.symm.trans e
      · cases a.symm.trans e
        rw [of_ids k.ids]
        exact .cls (H := seen v w) b ((names _).mp hn) ((seen_member h own n).trans hm)
    · rintro (⟨e, hn, hm⟩ | _)
      rcases k with ⟨_, b⟩ | ⟨x, y, a, b, k⟩
      · cases b.symm.trans e
      · cases b.symm.trans e
        rw [← of_ids k.ids]
        exact .cls (H := v.hier) a ((names _).mpr hn) ((seen_member h own n).symm.trans hm)
  | iface i args =>
    have nf : (v.item (.iface i)).fault = false := f _ (.head _)
    have k := iface_up h i nf
    have own {e} (a : v.iface? i = some e) : OwnerSound v (.iface i) := by
      refine ⟨nf, ?_⟩
      unfold DeclView.iface? at a
      split at a
      · rename_i y hy
        split at a
        · rename_i q; rw [hy]; exact q
        · cases a
      · cases a
    constructor
    · rintro (_ | ⟨e, hn, hm⟩)
      rcases k with ⟨a, _⟩ | ⟨x, y, a, b, k, _⟩
      · cases a.symm.trans e
      · cases a.symm.trans e
        rw [of_ids k]
        exact .iface (H := seen v w) b ((names _).mp hn) ((seen_member h (own a) n).trans hm)
    · rintro (_ | ⟨e, hn, hm⟩)
      rcases k with ⟨_, b⟩ | ⟨x, y, a, b, k, _⟩
      · cases b.symm.trans e
      · cases b.symm.trans e
        rw [← of_ids k]
        exact .iface (H := v.hier) a ((names _).mpr hn) ((seen_member h (own a) n).symm.trans hm)
  | _ => constructor <;> (intro d; cases d)

theorem demands_iff {Δ : Env} {x : Ty} (o : Open v Δ x) {n : NameId} {u : Ty} {m : Member} :
    Demands v.hier Δ n x u m ↔ Demands (seen v w) Δ n x u m := by
  have s := sub_seen h o.1.1
  have asks : Asks v.hier Δ x u ↔ Asks (seen v w) Δ x u := by
    refine and_congr (s u) (or_congr Iff.rfl (exists_congr fun c => exists_congr fun as => ?_))
    constructor
    · rintro ⟨a, b⟩
      exact ⟨(s _).mp a, (sub_seen h (sub_free h a o.1.1) u).mp b⟩
    · rintro ⟨a, b⟩
      have a := (s _).mpr a
      exact ⟨a, (sub_seen h (sub_free h a o.1.1) u).mpr b⟩
  constructor
  · rintro ⟨a, b⟩
    exact ⟨asks.mp a, (declares_iff h (sub_free h a.1 o.1.1)).mp b⟩
  · rintro ⟨a, b⟩
    have a := asks.mpr a
    exact ⟨a, (declares_iff h (sub_free h a.1 o.1.1)).mpr b⟩

theorem demands_clean {Δ : Env} (e : CleanEnv v Δ) {x : Ty} (o : Open v Δ x) {n : NameId} {u : Ty} {m : Member}
    (d : Demands v.hier Δ n x u m) : KindClean v Δ m.kind := by
  have f := sub_free h d.1.1 o.1.1
  have a := o.2 u d.1.1
  cases d.2 with
  | @cls c y args m' _ _ hm =>
    exact known_subst e (of_clean a) ((member_same h (o := .cls c) (read_sound (v := v) (c := c) f) n).2 _ hm)
  | @iface i y args m' e' _ hm =>
    refine known_subst e (of_clean a) ((member_same h (o := .iface i) ⟨f _ (.head _), ?_⟩ n).2 _ hm)
    have e' : v.iface? i = some y := e'
    unfold DeclView.iface? at e'
    split at e'
    · rename_i z hz
      split at e'
      · rename_i q; rw [hz]; exact q
      · cases e'
    · cases e'

/-- **Two types that exclude each other still do after any repair.** -/
theorem canMeet_back {Δ : Env} (e : CleanEnv v Δ) {s t : Ty} (os : Open v Δ s) (ot : Open v Δ t)
    (c : CanMeet w.hier Δ s t) : CanMeet v.hier Δ s t := by
  have c : CanMeet (seen v w) Δ s t := c.hide h.shaped.2 _
  rcases c with c | c | c
  · exact .inl ((sub_rel h _ os.1.1).mpr (sub_with.mp c))
  · exact .inr (.inl ((sub_rel h _ ot.1.1).mpr (sub_with.mp c)))
  have un {a b : Ty} (k : BasesAndRootsMeet (seen v w) Δ a b) : BasesAndRootsMeet w.hier Δ a b :=
    k.with (H := seen v w) (f := w.hier.member?)
  refine .inr (.inr ⟨rootsMeet_back h os.1 ot.1 (un c.bases), fun n u m i as k d fx => ?_, fun n u m x k a b i nf => ?_⟩)
  · have fulfils {m k : Member} (cm : KindClean v Δ m.kind) (ck : KindClean v Δ k.kind)
        (q : m.pub = true ∧ Fulfils (seen v w) Δ m.kind k.kind) : m.pub = true ∧ Fulfils v.hier Δ m.kind k.kind :=
      ⟨q.1, fulfils_back h e cm ck (q.2.with (H := seen v w) (f := w.hier.member?))⟩
    rcases d with ⟨a, b⟩ | ⟨a, b⟩
    · exact fulfils (demands_clean h e os a) (demands_clean h e ot b)
        (c.fixed n u m i as k (.inl ⟨(demands_iff h os).mp a, (demands_iff h ot).mp b⟩) fx)
    · exact fulfils (demands_clean h e ot a) (demands_clean h e os b)
        (c.fixed n u m i as k (.inr ⟨(demands_iff h ot).mp a, (demands_iff h os).mp b⟩) fx)
  · have all {y j} : (Demands v.hier Δ n s y j ∨ Demands v.hier Δ n t y j) ↔
        (Demands (seen v w) Δ n s y j ∨ Demands (seen v w) Δ n t y j) := or_congr (demands_iff h os) (demands_iff h ot)
    obtain ⟨ks, one, hk⟩ := c.open_ n u m x k ((demands_iff h os).mp a) ((demands_iff h ot).mp b) i
      fun y j d => nf y j (all.mpr d)
    have hk : ∀ q, q ∈ ks ↔ ∃ y j, (Demands v.hier Δ n s y j ∨ Demands v.hier Δ n t y j) ∧ q = j.kind := fun q =>
      (hk q).trans (exists_congr fun y => exists_congr fun j => and_congr_left fun _ => all.symm)
    refine ⟨ks, oneFor_back h e (List.ne_nil_of_mem ((hk m.kind).mpr ⟨u, m, .inl a, rfl⟩)) (fun q hq => ?_)
      (one.with (H := seen v w) (f := w.hier.member?)), hk⟩
    obtain ⟨y, j, d, rfl⟩ := (hk q).mp hq
    exact d.elim (demands_clean h e os) (demands_clean h e ot)

/-! ## Asked beforehand -/

omit h in
theorem clean_iff {Δ : Env} {t : Ty} : clean Δ t v = true ↔ Clean v Δ t := by
  simp only [clean, List.all_eq_true, List.mem_append, Bool.not_eq_true']
  exact ⟨fun k => ⟨fun i m => k i (.inl m), fun i m => k i (.inr m)⟩, fun k i m => m.elim (k.1 i) (k.2 i)⟩

theorem clean_same {Δ : Env} {t : Ty} (c : Clean v Δ t) : Clean w Δ t := by
  have own : w.own = v.own := funext fun d => by simp only [DeclView.own, decl_same h.facts]
  have go {low : Bool} (f : Free v (lows v.own Δ low t)) : Free w (lows w.own Δ low t) := by
    rw [own]
    intro i m
    have firm : Out.firm i = true := by rcases lows_header _ _ _ _ i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl
    rw [← item_same h (f i m) firm]
    exact f i m
  exact ⟨go c.1, go c.2⟩

omit h in
theorem cleanEnv_iff {Δ : Env} : cleanEnv Δ v = true ↔ ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, Free v (upperRead v.own u) := by
  simp only [cleanEnv, List.all_eq_true, Bool.not_eq_true', Free]

omit h in
theorem cleanEnv_sound {Δ : Env} (c : cleanEnv Δ v = true) : CleanEnv v Δ := by
  have e : CleanEnv v [] := fun p => ⟨by simp only [lows, Env.bound?]; exact nofun, by simp only [lows]; exact nofun⟩
  simpa using cleanEnv_append e (cleanEnv_iff.mp c)

theorem cleanEnv_same {Δ : Env} (c : cleanEnv Δ v = true) : cleanEnv Δ w = true := by
  refine cleanEnv_iff.mpr fun p hp u hu => ?_
  have := (clean_same h (Δ := Δ) (t := u.ty) ⟨upper_free.mpr (cleanEnv_iff.mp c p hp u hu), ?_⟩).1
  · exact upper_free.mp this
  · cases u <;> simp only [Upper.ty, ClassApp.ty, IfaceApp.ty, lows] <;> exact nofun

omit h in
theorem clean_low {Δ : Env} {x : Ty} (c : Clean v Δ x) : Low v Δ x := lows_low c.1

theorem openUp_sound {Δ : Env} : ∀ n x, openUp Δ n x v = true → Open v Δ x
  | 0, _, k => by cases k
  | n + 1, x, k => by
    simp only [openUp, Bool.and_eq_true, List.all_eq_true] at k
    obtain ⟨⟨c, a⟩, up⟩ := k
    have c := clean_iff.mp c
    refine ⟨c, fun u s => ?_⟩
    rcases Sub.step.mp s with rfl | ⟨y, hy, s⟩ | ⟨p, q, rfl, rfl, s'⟩
    · exact fun b m => clean_iff.mp (a b m)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (openUp_sound n _ (up z hz)).2 u s
    · intro b m
      simp only [TyN.children, List.mem_singleton] at m
      have c' : Clean v Δ p := by simpa only [Clean, lows] using c
      rw [m]
      exact ⟨sub_free h s' c'.1, sub_free_both h s' c'.1 c'.2⟩

/-- So is that of `is`. -/
theorem testable_open {Δ : Env} (e : CleanEnv v Δ) {s t : Ty} (os : Open v Δ s) (ot : Open v Δ t) :
    Testable w.hier Δ s t → Testable v.hier Δ s t :=
  testable_back h os.1.1 ot.1.2 (canMeet_back h e os ot)

theorem openUp_same {Δ : Env} : ∀ n x, openUp Δ n x v = true → openUp Δ n x w = true
  | 0, _, k => by cases k
  | n + 1, x, k => by
    simp only [openUp, Bool.and_eq_true, List.all_eq_true] at k ⊢
    obtain ⟨⟨c, a⟩, up⟩ := k
    rw [← (low_parents h Δ x (clean_low (clean_iff.mp c))).1]
    exact ⟨⟨clean_iff.mpr (clean_same h (clean_iff.mp c)), fun b m => clean_iff.mpr (clean_same h (clean_iff.mp (a b m)))⟩,
      fun u m => openUp_same n _ (up u m)⟩

theorem steps_same {Δ : Env} {x : Ty} (o : Low v Δ x) : steps v.hier Δ x = steps w.hier Δ x := by
  obtain ⟨e, s⟩ := low_parents h Δ x o
  unfold steps
  rw [← e]
  congr 2
  exact List.map_congr_left fun u m => by rw [(parents_same h Δ (u ()) (s u m)).1]

/-! ### The bases of the constraints -/

omit h in
theorem mapM_congr {α β : Type} {f g : α → Option β} : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, k => by
    simp only [List.mapM_cons, k x (.head _), mapM_congr l fun y m => k y (.tail _ m)]

omit h in
theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ (l : List α) (ys : List β), l.mapM f = some ys →
    (∀ y ∈ ys, ∃ x ∈ l, f x = some y) ∧ ∀ x ∈ l, ∃ y ∈ ys, f x = some y
  | [], ys, e => by cases (by simpa using e : ys = []); simp
  | x :: l, ys, e => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, hy, zs, hz, e⟩ := e
    cases e
    obtain ⟨a, b⟩ := mapM_mem l zs hz
    refine ⟨fun z m => ?_, fun z m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨x, .head _, hy⟩
      · obtain ⟨u, hu, k⟩ := a z m; exact ⟨u, .tail _ hu, k⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨y, .head _, hy⟩
      · obtain ⟨u, hu, k⟩ := b z m; exact ⟨u, .tail _ hu, k⟩

theorem allUp_same {Δ : Env} : ∀ n x, Low v Δ x → allUp v.hier Δ n x = allUp w.hier Δ n x
  | 0, _, _ => rfl
  | n + 1, x, o => by
    obtain ⟨e, s⟩ := low_parents h Δ x o
    unfold allUp
    rw [← e]
    congr 1
    exact mapM_congr _ fun u m => allUp_same n _ (.inl (s u m))

omit h in
theorem allUp_sub {H : Hier} {Δ : Env} : ∀ n x l, allUp H Δ n x = some l → ∀ a ∈ l, Sub H Δ x a
  | 0, _, _, k => by cases k
  | n + 1, x, l, k => by
    obtain ⟨ls, e, rfl⟩ := Option.map_eq_some_iff.mp k
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact .refl _
    · obtain ⟨l, hl, m⟩ := List.mem_flatten.mp m
      obtain ⟨u, hu, e⟩ := (mapM_mem _ _ e).1 l hl
      exact (mem_ups.mp (List.mem_map_of_mem hu)).sub.trans (allUp_sub n _ l e a m)

omit h in
theorem allUp_mem {H : Hier} {Δ : Env} {c : ClassRef} {as : List Ty} : ∀ n x l, allUp H Δ n x = some l →
    Sub H Δ x (.cls c as) → .cls c as ∈ l
  | 0, _, _, k => by cases k
  | n + 1, x, l, k => by
    obtain ⟨ls, e, rfl⟩ := Option.map_eq_some_iff.mp k
    intro s
    rcases Sub.step.mp s with rfl | ⟨y, hy, s⟩ | ⟨_, _, _, e, _⟩
    · exact .head _
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      obtain ⟨l, hl, e⟩ := (mapM_mem _ _ e).2 u hu
      exact .tail _ (List.mem_flatten.mpr ⟨l, hl, allUp_mem n _ l e s⟩)
    · cases e

omit h in
theorem basesMeet_sound {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} (k : basesMeet H Δ s t = true) :
    BasesMeet H Δ s t := by
  unfold basesMeet at k
  split at k
  · rename_i as bs ha hb
    simp only [List.all_eq_true, Bool.not_eq_true'] at k
    refine ⟨fun m xs n ys a b => ?_, fun m xs n ys a b => ?_⟩ <;>
    · have := k _ (allUp_mem _ _ _ ha a) _ (allUp_mem _ _ _ hb b)
      simp only [apart, Bool.and_eq_false_iff, Bool.not_eq_false', sub_iff wf] at this
      exact this
  · cases k

omit h in
/-- So where a demand is made, a type that all of `ks` allow is one that a member
can have (`OneFor.prop`). -/
theorem scopeMeets_sound (wf : Shaped v.hier) {Δ : Env} (k : scopeMeets Δ v = true) : BasesOk v.hier Δ := by
  intro p b hb u hu u' hu'
  obtain ⟨q, f, rfl⟩ := Option.map_eq_some_iff.mp hb
  simp only [scopeMeets, List.all_eq_true] at k
  exact basesMeet_sound wf (k q (List.mem_of_find?_eq_some f) u hu u' hu')

theorem basesMeet_same {Δ : Env} {s t : Ty} (a : Free v (lows v.own Δ true s)) (b : Free v (lows v.own Δ true t)) :
    basesMeet v.hier Δ s t = basesMeet w.hier Δ s t := by
  unfold basesMeet
  rw [← steps_same h (lows_low a), ← steps_same h (lows_low b), ← allUp_same h _ _ (lows_low a),
    ← allUp_same h _ _ (lows_low b)]
  have subs {x y : Ty} (f : Free v (lows v.own Δ true x)) : sub v.hier Δ x y = sub w.hier Δ x y :=
    Bool.eq_iff_iff.mpr ((sub_iff h.shaped.1 Δ x y).trans ((sub_rel h y f).trans (sub_iff h.shaped.2 Δ x y).symm))
  split
  · rename_i as bs ha hb
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true]
    refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun y => forall_congr' fun hy => ?_
    refine iff_of_eq (congrArg (· = true) ?_)
    have fx := sub_free h (allUp_sub _ _ _ ha x hx) a
    have fy := sub_free h (allUp_sub _ _ _ hb y hy) b
    unfold apart
    split <;> first | rfl | rw [subs fx, subs fy]
  · rfl

theorem scopeMeets_same {Δ : Env} (e : cleanEnv Δ v = true) (k : scopeMeets Δ v = true) : scopeMeets Δ w = true := by
  simp only [scopeMeets, List.all_eq_true] at k ⊢
  intro p hp u hu u' hu'
  have f {u} (hu : u ∈ p.bound.uppers) := upper_free (Δ := Δ).mpr (cleanEnv_iff.mp e p hp u hu)
  rw [← basesMeet_same h (f hu) (f hu')]
  exact k p hp u hu u' hu'

/-- For `Judge.demand`: where nothing stands in the way, a no stays a no. -/
theorem mayMeet_no {Δ : Env} {s t : Ty} (n : mayMeet Δ s t v = false) : mayMeet Δ s t w = false := by
  simp only [mayMeet, meetOpen, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at n ⊢
  obtain ⟨⟨⟨⟨e, m⟩, a⟩, b⟩, n⟩ := n
  have oa := openUp_sound h _ _ a
  have ob := openUp_sound h _ _ b
  refine ⟨⟨⟨⟨cleanEnv_same h e, scopeMeets_same h e m⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [← steps_same h (clean_low oa.1)]; exact openUp_same h _ _ a
  · rw [← steps_same h (clean_low ob.1)]; exact openUp_same h _ _ b
  · refine Bool.eq_false_iff.mpr fun c => Bool.eq_false_iff.mp n ?_
    exact (canMeet_iff h.shaped.1 _ _ _).mpr
      (canMeet_back h (cleanEnv_sound e) oa ob ((canMeet_iff h.shaped.2 _ _ _).mp c))

end

/-! ## A project without errors -/

/-! ### The steps up are enough -/

theorem height_step {H : Hier} {Δ : Env} {s t : Ty} (up : Up H Δ s t) :
    H.height t ≤ (Sub.parents H Δ t).1 + 1 ∧ Ty.wraps t = 0 := by
  have cls (c : ClassRef) (as : List Ty) : H.height (.cls c as) ≤ (Sub.parents H Δ (.cls c as)).1 + 1 := by
    cases e : H.cls? c <;> simp [Hier.height, Sub.parents, e, Option.elim] <;> split <;> omega
  have iface (i : DeclId) (as : List Ty) : H.height (.iface i as) ≤ (Sub.parents H Δ (.iface i as)).1 + 1 := by
    cases e : H.iface? i <;> simp [Hier.height, Sub.parents, e, Option.elim]
  cases up with
  | base | object | bareScene => exact ⟨cls _ _, rfl⟩
  | implements | parent => exact ⟨iface _ _, rfl⟩
  | @param _ _ u _ _ =>
    cases u
    · exact ⟨cls _ _, rfl⟩
    · exact ⟨iface _ _, rfl⟩

theorem max_mem {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.foldr max 0
  | m :: l, k => by
    rcases List.mem_cons.mp k with rfl | k
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (max_mem k) (Nat.le_max_right ..)

/-- Whatever holds of a type once it holds of those right above it, with a step
less, holds within `steps`. -/
theorem steps_enough {H : Hier} (wf : Shaped H) {Δ : Env} {P : Nat → Ty → Prop}
    (next : ∀ n x, (∀ u ∈ (Sub.parents H Δ x).2, P n (u ())) → P (n + 1) x) (x : Ty) : P (steps H Δ x) x := by
  have climb : ∀ n x, Ty.wraps x = 0 → H.height x < n → P n x := by
    intro n
    induction n with
    | zero => intro _ _ l; omega
    | succ n ih =>
      refine fun x w l => next n x fun u m => ?_
      have up := mem_ups.mp (List.mem_map_of_mem (f := (· ())) m)
      have lower := up.lower wf
      have w' := (height_step up).2
      unfold Hier.Lower at lower
      exact ih _ w' (by omega)
  refine next _ x fun u m => ?_
  obtain ⟨l, w⟩ := height_step (mem_ups.mp (List.mem_map_of_mem (f := (· ())) m))
  have := max_mem (List.mem_map_of_mem (f := fun u => (Sub.parents H Δ (u ())).1) m)
  exact climb _ _ w (by omega)

theorem allUp_some {H : Hier} (wf : Shaped H) (Δ : Env) (x : Ty) : ∃ l, allUp H Δ (steps H Δ x) x = some l := by
  refine steps_enough (P := fun n x => ∃ l, allUp H Δ n x = some l) wf (fun n x k => ?_) x
  have all : ∀ us : List (Unit → Ty), (∀ u ∈ us, ∃ l, allUp H Δ n (u ()) = some l) →
      ∃ ls, us.mapM (fun u => allUp H Δ n (u ())) = some ls := by
    intro us
    induction us with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons u us ih =>
      intro k
      obtain ⟨l, e⟩ := k u (.head _)
      obtain ⟨ls, f⟩ := ih fun u m => k u (.tail _ m)
      exact ⟨l :: ls, by simp [List.mapM_cons, e, f]⟩
  obtain ⟨ls, e⟩ := all _ k
  exact ⟨_, by unfold allUp; rw [e]; rfl⟩

theorem basesMeet_iff {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} :
    basesMeet H Δ s t = true ↔ BasesMeet H Δ s t := by
  refine ⟨basesMeet_sound wf, fun k => ?_⟩
  obtain ⟨as, ha⟩ := allUp_some wf Δ s
  obtain ⟨bs, hb⟩ := allUp_some wf Δ t
  simp only [basesMeet, ha, hb, List.all_eq_true]
  intro a ma b mb
  have x := allUp_sub _ _ _ ha a ma
  have y := allUp_sub _ _ _ hb b mb
  unfold apart
  split
  · simpa [← sub_iff wf, OnOneChain] using k.1 _ _ _ _ x y
  · simpa [← sub_iff wf, OnOneChain] using k.2 _ _ _ _ x y
  · rfl

/-- There the question is always asked, so nothing that excludes is passed
over. -/
theorem mayMeet_full (ok : ∀ i : Item, i.failed (v.item i) = false) (wf : Shaped v.hier) {Δ : Env}
    (m : ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, ∀ u' ∈ p.bound.uppers, BasesMeet v.hier Δ u.ty u'.ty) (s t : Ty) :
    mayMeet Δ s t v = canMeet v.hier Δ s t := by
  have cl (t : Ty) : clean Δ t v = true := clean_iff.mpr ⟨fun i _ => ok i, fun i _ => ok i⟩
  have up (x : Ty) : openUp Δ (steps v.hier Δ x) x v = true :=
    steps_enough (P := fun n x => openUp Δ n x v = true) wf (fun n x k => by
      simp only [openUp, cl, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      exact ⟨fun _ _ => trivial, k⟩) x
  have e : cleanEnv Δ v = true := cleanEnv_iff.mpr fun _ _ _ _ i _ => ok i
  have b : scopeMeets Δ v = true := by
    simp only [scopeMeets, List.all_eq_true]
    exact fun p hp u hu u' hu' => (basesMeet_iff wf).mpr (m p hp u hu u' hu')
  simp [mayMeet, meetOpen, e, b, up]

/-! ### Its members -/

/-- It has no `unknown` member, so none hides a refusal there. -/
theorem member_known (ok : ∀ i : Item, i.failed (v.item i) = false) {o : OwnerRef} {n : NameId} {m : Member}
    (e : v.member? o n = some m) : m.kind ≠ .unknown := by
  have known (Δ : Env) (k : MemberKind) : v.known Δ k = k := by
    unfold DeclView.known
    exact ite_eq_left (List.all_eq_true.mpr fun i _ => by simp [ok i])
  have bounded (d : DeclId) : v.bounded d = true := by
    refine List.all_eq_true.mpr fun a _ => ?_
    have : (v.item (.params a)).fault = false := ok (.params a)
    simp [this]
  have type (d : DeclId) (q : Part) : ∃ t, v.item (.type d q) = some t := by
    have := ok (.type d q)
    exact Option.isSome_iff_exists.mp (by simpa [Item.failed, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using this)
  have params (d : DeclId) (e : Decl) : ∃ ps, v.paramViews d e = some ps := by
    unfold DeclView.paramViews
    induction e.params.zipIdx with
    | nil => exact ⟨[], rfl⟩
    | cons x l ih =>
      obtain ⟨ps, k⟩ := ih
      obtain ⟨t, ht⟩ := type d (.param x.2)
      exact ⟨(x.1, t) :: ps, by simp [List.mapM_cons, ht, k]⟩
  have host (c : ClassRef) (k : v.hostMember? c n = some m) : m.kind ≠ .unknown := by
    unfold DeclView.hostMember? at k
    split at k
    · split at k
      · cases k
        rw [known]
        unfold DeclView.hostMember
        repeat' split
        all_goals simp
      · cases k
    · cases k
  have script (d : DeclId) (k : (match v.fact (.named d n) with
      | m :: _ => (v.decl? m).bind (v.scriptMember? d m)
      | [] => none) = some m) : m.kind ≠ .unknown := by
    split at k
    · rename_i a _ _
      obtain ⟨y, he, k⟩ := Option.bind_eq_some_iff.mp k
      unfold DeclView.scriptMember? at k
      simp only [bounded, known, ite_true] at k
      split at k
      · split at k <;> cases k
        · simp
        · obtain ⟨t, ht⟩ := type a .value
          simp [ht]
      · split at k <;> cases k
        · simp
        · obtain ⟨ps, hp⟩ := params a y
          obtain ⟨t, ht⟩ := type a .result
          simp [DeclView.sigView?, he, hp, ht]
      · cases k
        obtain ⟨ps, hp⟩ := params a y
        simp [hp]
      · cases k; simp
    · cases k
  unfold DeclView.member? at e
  cases o with
  | iface i => exact script i e
  | cls c =>
    cases c with
    | engine _ => exact host _ e
    | script d =>
      simp only at e
      split at e
      · exact script d e
      · exact host _ e

end Front
