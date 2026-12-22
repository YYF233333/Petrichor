import Front.Reads
import Front.Proof.Hier
import Front.Proof.Quiet

/-
`≤` and `⊑` rest on what `Front.Reads` says, so the checker can use them through
`Judge.rests`.
-/

namespace Front
open Types
variable {v w : DeclView}

abbrev DeclView.own (v : DeclView) (d : DeclId) : Bool := (v.decl? d).isSome

/-- `DeclView.Upwards.host` is a promise about facts. -/
theorem FactsOk.host_above (ok : FactsOk v) (c : ClassRef) (e : HostClass) (b : ClassRef)
    (hc : v.fact (.hostClass c) = some e) (hb : e.base = some b) : v.classFault b = [] := by
  obtain ⟨g, hg, _⟩ := ok.hostUp c e b hc hb
  cases b with
  | engine n => rfl
  | script d => simp [DeclView.classFault, ok.hostScript d (by simp [hg])]

/-! ## One step up -/

/-- Nothing above `t` is only a substitute. A parameter has none of its own: what
is above it follows from its bounds. -/
def Sound (v : DeclView) : Ty → Prop
  | .cls c _ => v.classFault c = []
  | .iface i _ => (v.item (.iface i)).fault = false
  | .param _ => False
  | _ => True

theorem hier_object (f : v.fact = w.fact) : v.hier.object = w.hier.object := by
  simp [Hier.object, DeclView.hier, name_same f]

theorem canStep_same (f : v.fact = w.fact) (s t : Ty) : Sub.canStep v.hier s t = Sub.canStep w.hier s t := by
  unfold Sub.canStep
  simp only [hier_object f, show v.hier.objectId = w.hier.objectId from name_same f _]

theorem env_ids (f : v.fact = w.fact) (d : DeclId) : (v.env d).map (·.id) = (w.env d).map (·.id) := by
  simp only [DeclView.env, List.map_flatMap, ownParams_ids, around_same f, arity_same f]

theorem env_length (f : v.fact = w.fact) (d : DeclId) : (v.env d).length = (w.env d).length := by
  simpa using congrArg List.length (env_ids f d)

theorem envSubst_same (f : v.fact = w.fact) (d : DeclId) (as : List Ty) :
    Subst.of (v.env d) as = Subst.of (w.env d) as := by simp only [Subst.of, env_ids f]

theorem ifacesFault_mem {is : List IfaceApp} (f : v.ifacesFault is = []) :
    ∀ i ∈ is, (v.item (.iface i.iface)).fault = false := by
  simpa [DeclView.ifacesFault] using f

theorem app_sound {b : ClassApp} (f : v.classFault b.cls = []) (σ : Subst Unit) : Sound v (b.ty.subst σ) := f

section
variable (h : v.Mends w)
include h

theorem item_same {i : Item} (o : i.failed (v.item i) = false) (f : Out.firm i = true := by rfl) :
    v.item i = w.item i := by
  have e := Out.answers_mono h i (v.item i) f (by simp [DeclView.answers, o])
  simp only [DeclView.answers] at e
  split at e
  · cases e
  · exact (Except.ok.inj e).symm

omit h in
/-- The entries of a class in both views: below the same ones, which are sound. -/
structure ClassSame (v : DeclView) (e e' : ClassEntry) : Prop where
  ids : e.typeParams.map (·.id) = e'.typeParams.map (·.id)
  base : e.base = e'.base
  implements : e.implements = e'.implements
  depth : e.depth = e'.depth
  baseSound : ∀ b, e.base = some b → v.classFault b.cls = []
  implementsSound : v.ifacesFault e.implements = []

theorem cls_same (c : ClassRef) (o : v.classFault c = []) :
    (v.cls? c = none ∧ w.cls? c = none) ∨
    ∃ e e', v.cls? c = some e ∧ w.cls? c = some e' ∧ ClassSame v e e' := by
  have host (hv : v.cls? c = (v.fact (.hostClass c)).map (·.entry))
      (hw : w.cls? c = (v.fact (.hostClass c)).map (·.entry)) :
      (v.cls? c = none ∧ w.cls? c = none) ∨
      ∃ e e', v.cls? c = some e ∧ w.cls? c = some e' ∧ ClassSame v e e' := by
    rw [hv, hw]
    cases k : v.fact (.hostClass c) with
    | none => exact .inl ⟨rfl, rfl⟩
    | some g =>
      refine .inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun b hb => ?_, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact h.above.host c g x k hx
  cases c with
  | engine n => exact host rfl (by simp only [DeclView.cls?, h.facts])
  | script d =>
    cases k : v.decl? d with
    | none =>
      have k' := decl_same h.facts d ▸ k
      exact host (by simp only [DeclView.cls?, k]) (by simp only [DeclView.cls?, k', h.facts])
    | some x =>
      have k' := decl_same h.facts d ▸ k
      have nf : (v.item (.cls d)).fault = false := by simpa [DeclView.classFault, k] using o
      have s : v.item (.cls d) = w.item (.cls d) := item_same h (i := .cls d) nf
      have up := h.above.cls d nf
      simp only [DeclView.cls?, k, k', ← s]
      split
      · exact .inr ⟨_, _, rfl, rfl, env_ids h.facts d, rfl, rfl, rfl, fun b hb => by cases hb; exact up.1, up.2⟩
      · exact .inl ⟨rfl, rfl⟩

theorem iface_up (i : DeclId) (o : (v.item (.iface i)).fault = false) :
    (v.iface? i = none ∧ w.iface? i = none) ∨
    ∃ e e', v.iface? i = some e ∧ w.iface? i = some e' ∧
      e.typeParams.map (·.id) = e'.typeParams.map (·.id) ∧ e.parents = e'.parents ∧ e.depth = e'.depth ∧
      v.ifacesFault e.parents = [] := by
  have s := iface_same h o
  simp only [DeclView.iface?, ← decl_same h.facts, ← s]
  split
  · split
    · exact .inr ⟨_, _, rfl, rfl, env_ids h.facts i, rfl, rfl, h.above.iface i o⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-- From a sound type both views go up to the same types, and these are sound. -/
theorem parents_same (Δ : Env) (t : Ty) (o : Sound v t) :
    Sub.parents v.hier Δ t = Sub.parents w.hier Δ t ∧
    ∀ u ∈ (Sub.parents v.hier Δ t).2, Sound v (u ()) := by
  cases t with
  | cls c as =>
    simp only [Sub.parents, show v.hier.cls? = v.cls? from rfl, show w.hier.cls? = w.cls? from rfl]
    rcases cls_same h c o with ⟨e, e'⟩ | ⟨e, e', hv, hw, ids, hb, hi, hd, ob, oi⟩
    · simp [e, e']
    · have len := congrArg List.length ids
      simp only [List.length_map] at len
      simp only [hv, hw, len, ← hb, ← hi, hd, Subst.of, ids, true_and]
      intro u m
      split at m
      · rcases List.mem_append.mp m with m | m
        · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp m
          exact ob b (by simpa using hb')
        · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp m
          exact ifacesFault_mem oi i hi'
      · cases m
  | iface i as =>
    simp only [Sub.parents, show v.hier.iface? = v.iface? from rfl, show w.hier.iface? = w.iface? from rfl]
    rcases iface_up h i o with ⟨e, e'⟩ | ⟨e, e', hv, hw, ids, hp, hd, oi⟩
    · simp [e, e']
    · have len := congrArg List.length ids
      simp only [List.length_map] at len
      simp only [hv, hw, len, ← hp, hd, Subst.of, ids, hier_object h.facts, true_and]
      intro u m
      split at m
      · rcases List.mem_cons.mp m with rfl | m
        · rfl
        · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp m
          exact ifacesFault_mem oi i hi'
      · cases m
  | packedScene t =>
    refine ⟨by simp only [Sub.parents, scene_same h.facts], fun u m => ?_⟩
    cases List.mem_singleton.mp m
    rfl
  | param p => exact o.elim
  | _ => exact ⟨rfl, by simp [Sub.parents]⟩

/-! ## The climb -/

theorem walk_same {f g : Ty → List Ty → Option (List Ty)} (t : Ty) (us : List (Unit → Ty))
    (n : ∀ u ∈ us, ∀ seen, f (u ()) seen = g (u ()) seen) :
    ∀ seen, Sub.walk v.hier t f us seen = Sub.walk w.hier t g us seen := by
  unfold Sub.walk
  induction us with
  | nil => exact fun _ => rfl
  | cons u us ih =>
    intro seen
    have e : Sub.visit v.hier t f seen (u ()) = Sub.visit w.hier t g seen (u ()) := by
      simp only [Sub.visit, canStep_same h.facts, n u (.head _)]
    simp only [List.foldlM_cons, e]
    cases Sub.visit w.hier t g seen (u ()) with
    | none => rfl
    | some s => exact ih (fun x m => n x (.tail _ m)) s

theorem climb_same (Δ : Env) (t : Ty) :
    ∀ n s, Sound v s → ∀ seen, Sub.climb v.hier Δ t n s seen = Sub.climb w.hier Δ t n s seen
  | 0, _, _, _ => rfl
  | n + 1, s, o, seen => by
    obtain ⟨e, os⟩ := parents_same h Δ s o
    unfold Sub.climb
    rw [← e]
    exact walk_same h t _ (fun u m => climb_same Δ t n (u ()) (os u m)) seen

theorem start_same (Δ : Env) (t u : Ty) (o : Sound v u) (seen : List Ty) :
    Sub.start v.hier Δ t u seen = Sub.start w.hier Δ t u seen := by
  obtain ⟨e, os⟩ := parents_same h Δ u o
  unfold Sub.start
  simp only [← e]
  exact walk_same h t _ (fun x m => climb_same h Δ t _ (x ()) (os x m)) seen

/-! ## What `lows` names -/

omit h in
/-- What stands above a parameter is sound if its bounds are. -/
def Low (v : DeclView) (Δ : Env) (s : Ty) : Prop :=
  Sound v s ∨ ∃ p, s = .param p ∧ ∀ b, Δ.bound? p = some b → ∀ u ∈ b.uppers, Sound v u.ty

omit h in
theorem read_sound {c : ClassRef} (o : ∀ i ∈ clsRead v.own c, i.failed (v.item i) = false) : v.classFault c = [] := by
  cases c with
  | engine n => rfl
  | script d =>
    simp only [clsRead, DeclView.classFault] at o ⊢
    split at o
    · rename_i k
      have := o _ (.head _)
      simp only [Item.failed] at this
      simp [this]
    · rename_i k
      simp [k]

omit h in
theorem lows_low {Δ : Env} {s : Ty} (o : ∀ i ∈ lows v.own Δ true s, i.failed (v.item i) = false) : Low v Δ s := by
  cases s with
  | cls c as => exact .inl (read_sound (by simpa [lows] using o))
  | iface i as => exact .inl (by simpa [lows, Item.failed, Sound] using o)
  | param p =>
    refine .inr ⟨p, rfl, fun b hb u hu => ?_⟩
    have o : ∀ i ∈ upperRead v.own u, i.failed (v.item i) = false := fun i m =>
      o i (by simp only [lows, hb, ite_true, Option.elim_some]; exact List.mem_flatMap.mpr ⟨u, hu, m⟩)
    cases u with
    | cls a => exact read_sound o
    | iface a => simpa [upperRead, Item.failed, Sound, Upper.ty, IfaceApp.ty] using o
  | _ => exact .inl trivial

theorem low_parents (Δ : Env) (s : Ty) (o : Low v Δ s) :
    Sub.parents v.hier Δ s = Sub.parents w.hier Δ s ∧ ∀ u ∈ (Sub.parents v.hier Δ s).2, Sound v (u ()) := by
  rcases o with o | ⟨p, rfl, o⟩
  · exact parents_same h Δ s o
  · refine ⟨rfl, fun u m => ?_⟩
    simp only [Sub.parents] at m
    split at m
    · rename_i b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
      exact o b hb x hx
    · cases m

theorem reachable_same (Δ : Env) (s t : Ty) (o : Low v Δ s) :
    Sub.reachable v.hier Δ s t = Sub.reachable w.hier Δ s t := by
  obtain ⟨e, os⟩ := low_parents h Δ s o
  unfold Sub.reachable Sub.visit
  simp only [canStep_same h.facts, ← e, walk_same h t _ (fun u m => start_same h Δ t (u ()) (os u m))]

theorem toObject_same (Δ : Env) (s : Ty) (o : Low v Δ s) : Sub.toObject v.hier Δ s = Sub.toObject w.hier Δ s := by
  obtain ⟨e, os⟩ := low_parents h Δ s o
  unfold Sub.toObject
  simp only [← hier_object h.facts]
  split
  · simp only [upsOf, ← e, List.any_map]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun u => and_congr_right fun m => ?_
    simp only [Function.comp, (parents_same h Δ (u ()) (os u m)).1]
  · rw [e]

/-! ## `≤` and `⊑` -/

omit h in
/-- None of the items has failed. -/
def Free (v : DeclView) (is : List Item) : Prop := ∀ i ∈ is, i.failed (v.item i) = false

omit h in
theorem Free.append {a b : List Item} : Free v (a ++ b) ↔ Free v a ∧ Free v b := by
  simp only [Free, List.mem_append]
  exact ⟨fun k => ⟨fun i m => k i (.inl m), fun i m => k i (.inr m)⟩, fun k i m => m.elim (k.1 i) (k.2 i)⟩

theorem sub_same (Δ : Env) : ∀ t s, Free v (lows v.own Δ true s) → sub v.hier Δ s t = sub w.hier Δ s t
  | .packedScene b, s, o => by
    unfold sub
    cases s
    case packedScene a => exact sub_same Δ b a (by simpa only [lows] using o)
    all_goals rfl
  | .cls c as, s, o => by
    unfold sub
    simp only [← hier_object h.facts, reachable_same h Δ s _ (lows_low o), toObject_same h Δ s (lows_low o)]
  | .iface i as, s, o => by
    unfold sub
    exact reachable_same h Δ s _ (lows_low o)
  | .void, _, _ | .variant, _, _ | .builtin _, _, _ | .struct_ .., _, _ | .enum_ .., _, _ | .option _, _, _
  | .result .., _, _ | .task _, _, _ | .settled _, _, _ | .array _, _, _ | .dict .., _, _ | .func .., _, _
  | .signal .., _, _ | .record .., _, _ | .param _, _, _ => by unfold sub; rfl

omit h in
theorem lowsAll_append (Δ : Env) (low : Bool) (ps qs : List Ty) :
    lowsAll v.own Δ low (ps ++ qs) = lowsAll v.own Δ low ps ++ lowsAll v.own Δ low qs := by
  induction ps with
  | nil => simp [lowsAll]
  | cons p ps ih => simp [lowsAll, ih]

theorem keeps_same_all (Δ : Env) :
    (∀ s t, Free v (lows v.own Δ true s) → Free v (lows v.own Δ false t) → keeps v.hier Δ s t = keeps w.hier Δ s t) ∧
    ∀ ps qs r r', Free v (lowsAll v.own Δ false ps) → Free v (lowsAll v.own Δ true qs) →
      Free v (lowsRest v.own Δ false r) → Free v (lowsRest v.own Δ true r') →
      keepsParams v.hier Δ ps qs r r' = keepsParams w.hier Δ ps qs r r' := by
  apply keeps.mutual_induct
  case case1 | case2 | case3 =>
    intro a b ih s t
    simp only [lows] at s t
    rw [keeps, keeps, ih s t]
  case case4 =>
    intro a e b f i j s t
    simp only [lows, Free.append] at s t
    rw [keeps, keeps, i s.1 t.1, j s.2 t.2]
  case case5 =>
    intro a ps qs r u a' ps' qs' r' u' i j s t
    simp only [lows, Free.append, Bool.not_true, Bool.not_false] at s t
    rw [keeps, keeps, j s.2 t.2, i (by simpa [lowsAll_append, Free.append] using s.1.1)
      (by simpa [lowsAll_append, Free.append] using t.1.1) s.1.2 t.1.2]
  case case6 =>
    intro s t n1 n2 n3 n4 n5 o _
    rw [keeps.eq_def, keeps.eq_def]
    split <;> first
      | exact absurd rfl (n1 _ _ rfl)
      | exact absurd rfl (n2 _ _ rfl)
      | exact absurd rfl (n3 _ _ rfl)
      | exact absurd rfl (n4 _ _ _ _ rfl)
      | exact absurd rfl (n5 _ _ _ _ _ _ _ _ _ _ rfl)
      | exact sub_same h Δ _ _ o
  case case7 =>
    intro r r' p ps q qs i j ps qs r r'
    simp only [lowsAll, Free.append] at ps qs
    rw [keepsParams, keepsParams, i qs.1 ps.1, j ps.2 qs.2 r r']
  case case8 =>
    intro r p ps q i j ps qs r r'
    simp only [lowsAll, Free.append] at ps
    rw [keepsParams, keepsParams, i r' ps.1, j ps.2 qs r r']
  case case9 => intros; rw [keepsParams, keepsParams]
  case case10 =>
    intro r' q qs p i j ps qs r r'
    simp only [lowsAll, Free.append] at qs
    rw [keepsParams, keepsParams, i qs.1 r, j ps qs.2 r r']
  case case11 => intros; rw [keepsParams, keepsParams]
  case case12 =>
    intro p q i _ _ r r'
    rw [keepsParams, keepsParams, i r' r]
  case case13 =>
    intro r r' n _ _ _ _
    rw [keepsParams.eq_def, keepsParams.eq_def]
    cases r <;> cases r' <;> first | rfl | exact absurd rfl (n _ _ rfl)

/-! ## For `Judge.rests` -/

omit h in
theorem sub_refl (H : Hier) (Δ : Env) : ∀ t : Ty, sub H Δ t t = true
  | .packedScene t => by unfold sub; exact sub_refl H Δ t
  | .cls c as => by
    unfold sub
    by_cases e : (TyN.cls c as : Ty) = H.object
    · simp [e, Sub.toObject, Hier.object]
    · simp [e, Sub.reachable, Sub.visit]
  | .iface i as => by simp [sub, Sub.reachable, Sub.visit]
  | .void | .variant | .builtin _ | .struct_ .. | .enum_ .. | .option _ | .result .. | .task _ | .settled _
  | .array _ | .dict .. | .func .. | .signal .. | .record .. | .param _ => by simp [sub]

omit h in
theorem keeps_refl_all (H : Hier) (Δ : Env) :
    (∀ s t : Ty, s = t → keeps H Δ s t = true) ∧
    ∀ (ps qs : List Ty) (r r' : Option Ty), ps = qs → r = r' → keepsParams H Δ ps qs r r' = true := by
  apply keeps.mutual_induct
  case case6 =>
    intro s t n1 n2 n3 n4 n5 e
    subst e
    rw [keeps.eq_6 _ _ _ _ n1 n2 n3 n4 n5]
    exact sub_refl H Δ s
  case case5 =>
    intro a ps qs r u a' ps' qs' r' u' i j e
    cases e
    rw [keeps, i rfl rfl, j rfl]
    cases r <;> simp [FuncSig.covers]
  all_goals intros; simp_all [keeps, keepsParams]

end

/-- A header: of stratum 2, and one whose answer can only change if it failed. -/
def IsHeader (i : Item) : Prop := (∃ d, i = .cls d) ∨ ∃ d, i = .iface d

section
variable (own : DeclId → Bool) (Δ : Env)

theorem clsRead_header {c : ClassRef} : ∀ i ∈ clsRead own c, IsHeader i := by
  intro i m
  cases c with
  | engine n => cases m
  | script d =>
    simp only [clsRead] at m
    split at m <;> cases m
    · exact .inl ⟨d, rfl⟩
    · contradiction

theorem upperRead_header {u : Upper} : ∀ i ∈ upperRead own u, IsHeader i := by
  intro i m
  cases u with
  | cls a => exact clsRead_header own i m
  | iface a => exact .inr ⟨a.iface, List.mem_singleton.mp m⟩

mutual

theorem lows_header (low : Bool) : ∀ t, ∀ i ∈ lows own Δ low t, IsHeader i
  | .cls c as, i, m => by
    simp only [lows] at m
    split at m
    · exact clsRead_header own i m
    · cases m
  | .iface j as, i, m => by
    simp only [lows] at m
    split at m
    · exact .inr ⟨j, List.mem_singleton.mp m⟩
    · cases m
  | .param p, i, m => by
    simp only [lows] at m
    split at m
    · cases b : Δ.bound? p with
      | none => simp [b] at m
      | some b' =>
        simp only [b, Option.elim_some] at m
        obtain ⟨u, _, m⟩ := List.mem_flatMap.mp m
        exact upperRead_header own i m
    · cases m
  | .option t, i, m | .task t, i, m | .settled t, i, m | .packedScene t, i, m => by
    simp only [lows] at m
    exact lows_header low t i m
  | .result t e, i, m => by
    simp only [lows, List.mem_append] at m
    exact m.elim (lows_header low t i) (lows_header low e i)
  | .func _ ps qs r t, i, m => by
    simp only [lows, List.mem_append] at m
    rcases m with ((m | m) | m) | m
    · exact lowsAll_header _ ps i m
    · exact lowsAll_header _ qs i m
    · exact lowsRest_header _ r i m
    · exact lows_header low t i m
  | .void, _, m | .variant, _, m | .builtin _, _, m | .struct_ .., _, m | .enum_ .., _, m | .array _, _, m
  | .dict .., _, m | .signal .., _, m | .record .., _, m => by simp [lows] at m

theorem lowsAll_header (low : Bool) : ∀ ts, ∀ i ∈ lowsAll own Δ low ts, IsHeader i
  | [], _, m => by simp [lowsAll] at m
  | t :: ts, i, m => by
    simp only [lowsAll, List.mem_append] at m
    exact m.elim (lows_header low t i) (lowsAll_header low ts i)

theorem lowsRest_header (low : Bool) : ∀ r, ∀ i ∈ lowsRest own Δ low r, IsHeader i
  | none, _, m => by simp [lowsRest] at m
  | some t, i, m => by
    simp only [lowsRest] at m
    exact lows_header low t i m

end
end

theorem orderReads_header {Δ : Env} {s t : Ty} : ∀ i ∈ orderReads Δ s t v, IsHeader i := by
  intro i m
  unfold orderReads at m
  split at m
  · cases m
  · exact (List.mem_append.mp m).elim (lows_header _ _ _ _ i) (lows_header _ _ _ _ i)

/-- So whoever works for an item of a higher stratum closes no circle with them. -/
theorem orderReads_stratum {Δ : Env} {s t : Ty} : ∀ i ∈ orderReads Δ s t v, v.stratum i = 2 := by
  intro i m
  rcases orderReads_header i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl

/-- `f` compares `s` with `t` by going up. -/
theorem reads_order {α : Type} {Δ : Env} {s t : Ty} {f : DeclView → α} (refl : s = t → ∀ v w, f v = f w)
    (same : ∀ {v w}, v.Mends w → Free v (lows v.own Δ true s) → Free v (lows v.own Δ false t) → f v = f w) :
    Out.ReadsOnly (orderReads Δ s t) f where
  firm v i m := by rcases orderReads_header i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl
  same {v w} h o := by
    have e : v.own = w.own := funext fun d => by simp only [DeclView.own, decl_same h.facts]
    refine ⟨by unfold orderReads; rw [show (fun d => (v.decl? d).isSome) = fun d => (w.decl? d).isSome from e], ?_⟩
    by_cases k : s = t
    · exact refl k v w
    · have o : Free v (lows v.own Δ true s ++ lows v.own Δ false t) := by
        simpa only [orderReads, k, ite_false, Free] using o
      exact same h (Free.append.mp o).1 (Free.append.mp o).2

theorem sub_reads (Δ : Env) (s t : Ty) : Out.ReadsOnly (orderReads Δ s t) fun v => sub v.hier Δ s t :=
  reads_order (fun e v w => by subst e; simp only [sub_refl]) fun h o _ => sub_same h Δ t s o

theorem keeps_reads (Δ : Env) (s t : Ty) : Out.ReadsOnly (orderReads Δ s t) fun v => keeps v.hier Δ s t :=
  reads_order (fun e v w => by simp only [(keeps_refl_all _ Δ).1 s t e]) fun h o p => (keeps_same_all h Δ).1 s t o p

end Front
