import Front.Reads
import Front.Proof.Hier
import Front.Proof.Quiet
import Types.Proof.Dec.Cap
import Types.Proof.Dec.Finite
import Types.Proof.Dec.Shape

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

/-! ## Demands through fields (§3.6.1, §3.6.2)

`Has` and `Finite` go through the fields of structs and enums. A field whose type
has an error stands there with `int`, which has everything they ask of a field
(`DeclView.partTy`). So a no is certain. -/

/-- The types of the parts of two hierarchies: the same, or `int` in the first. -/
def Doubt (a b : Ty) : Prop := a = b ∨ a = .builtin .int

section
variable (h : v.Mends w)
include h

theorem partTy_doubt (d : DeclId) (p : Part) : Doubt (v.partTy d p) (w.partTy d p) := by
  unfold DeclView.partTy
  cases e : v.item (.type d p) with
  | none => exact .inr rfl
  | some t => rw [← item_same h (i := .type d p) (by simp [Item.failed, e]), e]; exact .inl rfl

theorem membersOf_same (d : DeclId) (k : DeclKind) : v.membersOf d k = w.membersOf d k := by
  simp only [DeclView.membersOf, ← h.facts, decl_same h.facts]

theorem firstOf_same (k : DeclKind) (ds : List DeclId) : v.firstOf k ds = w.firstOf k ds := by
  simp only [DeclView.firstOf, decl_same h.facts]

theorem struct_same (s : DeclId) :
    (v.struct? s = none ∧ w.struct? s = none) ∨ ∃ e e', v.struct? s = some e ∧ w.struct? s = some e' ∧
      e.typeParams.map (·.id) = e'.typeParams.map (·.id) ∧ e.fields = e'.fields := by
  simp only [DeclView.struct?, ← decl_same h.facts, ← membersOf_same h]
  split
  · split
    · exact .inr ⟨_, _, rfl, rfl, env_ids h.facts s, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem fieldTy_doubt (s : DeclId) (n : NameId) : Doubt (v.hier.fieldTy s n) (w.hier.fieldTy s n) := by
  simp only [Hier.fieldTy, DeclView.hier, DeclView.fieldTy?, ← firstOf_same h, ← h.facts]
  cases v.firstOf .field (v.fact (.named s n)) with
  | none => exact .inl rfl
  | some f => exact partTy_doubt h f .value

omit h in
/-- The cases of a payload enum as `v` has them, from those that the facts list. -/
def payloadOf (v : DeclView) (L : List (NameId × List (NameId × DeclId))) : List (NameId × List (NameId × Ty)) :=
  L.map fun c => (c.1, c.2.map fun f => (f.1, v.partTy f.2 .value))

theorem enum_same (d : DeclId) :
    (v.enum? d = none ∧ w.enum? d = none) ∨ ∃ ps ps', ps.map (·.id) = ps'.map (·.id) ∧
      ((∃ cs, v.enum? d = some ⟨ps, .plain cs⟩ ∧ w.enum? d = some ⟨ps', .plain cs⟩) ∨
       ∃ L, v.enum? d = some ⟨ps, .payload (payloadOf v L)⟩ ∧ w.enum? d = some ⟨ps', .payload (payloadOf w L)⟩) := by
  simp only [DeclView.enum?, ← decl_same h.facts, ← membersOf_same h]
  split
  · split
    · refine .inr ⟨_, _, env_ids h.facts d, ?_⟩
      split
      · exact .inr ⟨(v.membersOf d .case).map fun c => (c.1, v.membersOf c.2 .field),
          by simp [payloadOf], by simp [payloadOf]⟩
      · exact .inl ⟨_, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem payload_doubt {L : List (NameId × List (NameId × DeclId))} {c : NameId × List (NameId × Ty)}
    (m : c ∈ payloadOf w L) : ∃ c' ∈ payloadOf v L, ∀ f' ∈ c'.2, ∃ f ∈ c.2, Doubt f'.2 f.2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
  refine ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, fun f' m' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp m'
  exact ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, partTy_doubt h y.2 .value⟩

omit h in
theorem Doubt.subst {a b : Ty} (d : Doubt a b) (σ : Subst Unit) : Doubt (a.subst σ) (b.subst σ) := by
  rcases d with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem plainEnum_same (e : EnumRef) : w.hier.isPlainEnum e = v.hier.isPlainEnum e := by
  cases e with
  | engine o n => simp only [Hier.isPlainEnum, DeclView.hier, h.facts]
  | script d =>
    simp only [Hier.isPlainEnum, show v.hier.enum? = v.enum? from rfl, show w.hier.enum? = w.enum? from rfl]
    rcases enum_same h d with ⟨a, b⟩ | ⟨_, _, _, ⟨_, a, b⟩ | ⟨_, a, b⟩⟩ <;> rw [a, b] <;> rfl

/-- A number that has an error counts as 0. -/
theorem enumHasZero_back (e : EnumRef) (z : w.hier.enumHasZero e = true) : v.hier.enumHasZero e = true := by
  cases e with
  | engine o n => simpa only [Hier.enumHasZero, DeclView.hier, h.facts] using z
  | script d =>
    simp only [Hier.enumHasZero, show v.hier.enum? = v.enum? from rfl, show w.hier.enum? = w.enum? from rfl] at z ⊢
    rcases enum_same h d with ⟨a, b⟩ | ⟨_, _, _, ⟨cs, a, b⟩ | ⟨_, a, b⟩⟩
    · rw [b] at z; cases z
    · rw [b] at z
      rw [a]
      simp only [List.any_eq_true] at z ⊢
      obtain ⟨c, m, k⟩ := z
      refine ⟨c, m, ?_⟩
      simp only [show v.hier.caseNumber? = v.caseNumber? from rfl, show w.hier.caseNumber? = w.caseNumber? from rfl,
        DeclView.caseNumber?, ← h.facts, ← firstOf_same h] at k ⊢
      cases f : v.firstOf .case (v.fact (.named d c)) with
      | none => simp [f] at k
      | some x =>
        simp only [f, Option.map_some] at k ⊢
        by_cases g : (Item.const x).failed (v.item (.const x)) = false
        · rw [item_same h g]; exact k
        · cases e : v.item (.const x) with
          | failed => rfl
          | value y => simp [Item.failed, e] at g
    · rw [b] at z; cases z

/-! ### `Finite` -/

omit h in
theorem Doubt.finite {H : Hier} {Φ : TypeParamId → Prop} {a b : Ty} (d : Doubt a b) (f : Finite H Φ b) :
    Finite H Φ a := by
  rcases d with rfl | rfl
  · exact f
  · exact .leaf rfl

theorem finite_back {Φ : TypeParamId → Prop} {t : Ty} (f : Finite w.hier Φ t) : Finite v.hier Φ t := by
  induction f with
  | leaf l => exact .leaf l
  | param p => exact .param p
  | ok _ i => exact .ok i
  | err _ i => exact .err i
  | record _ i => exact .record i
  | @struct_ s args e he _ i =>
    rcases struct_same h s with ⟨_, n⟩ | ⟨x, y, hx, hy, ids, fs⟩
    · cases n.symm.trans he
    · cases hy.symm.trans he
      refine .struct_ hx fun f m => ?_
      rw [show Subst.of x.typeParams args = Subst.of e.typeParams args by simp only [Subst.of, ids]]
      exact ((fieldTy_doubt h s f.name).subst _).finite (i f (fs ▸ m))
  | plain p => exact .plain (plainEnum_same h _ ▸ p)
  | @case d args ps cs c he m _ i =>
    rcases enum_same h d with ⟨_, n⟩ | ⟨qs, qs', ids, ⟨cs', _, k⟩ | ⟨L, hv, k⟩⟩
    · cases n.symm.trans he
    · cases k.symm.trans he
    · cases k.symm.trans he
      obtain ⟨c', m', k'⟩ := payload_doubt h m
      refine .case hv m' fun f' mf => ?_
      obtain ⟨f, hf, df⟩ := k' f' mf
      rw [show Subst.of qs args = Subst.of ps args by simp only [Subst.of, ids]]
      exact (df.subst _).finite (i f hf)

/-! ### `Has` -/

omit h in
/-- What `v` asks of a type, against what `w` asks: nothing more. -/
inductive Milder (P : Facet) : Ask → Ask → Prop where
  | no : Milder P .no .no
  | yes (b : Ask) : Milder P yes b
  | parts (ps : List (Facet × Ty)) : Milder P (.parts ps) (.parts ps)
  | fields {ps ps' : List TypeParam} {args : List Ty} {tys tys' : List (Unit → Ty)} :
      P = .ord ∨ P = .data → ps.map (·.id) = ps'.map (·.id) →
      (∀ f ∈ tys, ∃ f' ∈ tys', Doubt (f ()) (f' ())) → Milder P (.fields ps args tys) (.fields ps' args tys')

theorem askFields_milder {P : Facet} (o : P = .ord ∨ P = .data) (t : Ty) :
    Milder P (v.hier.askFields t) (w.hier.askFields t) := by
  unfold Hier.askFields
  split
  · rename_i s args
    simp only [show v.hier.struct? = v.struct? from rfl, show w.hier.struct? = w.struct? from rfl]
    rcases struct_same h s with ⟨a, b⟩ | ⟨x, y, a, b, ids, fs⟩ <;> rw [a, b]
    · exact .no
    · refine .fields o ids fun f m => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp m
      exact ⟨_, List.mem_map.mpr ⟨g, fs ▸ hg, rfl⟩, fieldTy_doubt h s g.name⟩
  · rename_i d args
    simp only [show v.hier.enum? = v.enum? from rfl, show w.hier.enum? = w.enum? from rfl]
    rcases enum_same h d with ⟨a, b⟩ | ⟨_, _, ids, ⟨_, a, b⟩ | ⟨L, a, b⟩⟩ <;> rw [a, b]
    · exact .no
    · exact .no
    · refine .fields o ids fun f m => ?_
      obtain ⟨c, hc, m⟩ := List.mem_flatMap.mp m
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp m
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
      exact ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩,
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩⟩, partTy_doubt h y.2 .value⟩
  · exact .no

omit h in
theorem ask_milder {P : Facet} {a b : Bool} (k : b = true → a = true) : Milder P (ask a) (ask b) := by
  cases a <;> cases b
  · exact .no
  · cases k rfl
  · exact .yes _
  · exact .yes _

theorem asks_milder (P : Facet) (t : Ty) : Milder P (v.hier.asks P t) (w.hier.asks P t) := by
  have plain (o : P = .ord ∨ P = .data) (e : EnumRef) (args : List Ty) :
      Milder P (if v.hier.isPlainEnum e then yes else v.hier.askFields (.enum_ e args))
        (if w.hier.isPlainEnum e then yes else w.hier.askFields (.enum_ e args)) := by
    rw [plainEnum_same h]
    split
    · exact .yes _
    · exact askFields_milder h o _
  cases P <;> cases t
  case default.enum_ e args => exact ask_milder (enumHasZero_back h e)
  case default.struct_ s args =>
    refine ask_milder fun k => ?_
    simp only [show v.hier.struct? = v.struct? from rfl, show w.hier.struct? = w.struct? from rfl] at k ⊢
    rcases struct_same h s with ⟨a, b⟩ | ⟨x, y, a, b, _, fs⟩ <;> rw [b] at k <;> rw [a]
    · exact k
    · simpa only [Option.any_some, fs] using k
  case ord.enum_ e args => exact plain (.inl rfl) e args
  case data.enum_ e args => exact plain (.inr rfl) e args
  case ord.struct_ s args => exact askFields_milder h (.inl rfl) (.struct_ s args)
  case data.struct_ s args => exact askFields_milder h (.inr rfl) (.struct_ s args)
  case native.enum_ e _ | elem.enum_ e _ | key.enum_ e _ => exact ask_milder fun k => plainEnum_same h e ▸ k
  case native.func a _ _ _ _ | elem.func a _ _ _ _ | key.func a _ _ _ _ | data.func a _ _ _ _ =>
    cases a
    · exact .parts _
    · exact .no
  all_goals first | exact .no | exact .yes _ | exact .parts _ | exact ask_milder fun k => k

/-- What `v` needs of the parameters, `w` needs too. -/
theorem needs_grow {P : Facet} {t : Ty} {r : Need} (n : Needs v.hier P t r) : Needs w.hier P t r := by
  have int {P : Facet} (o : P = .ord ∨ P = .data) {r : Need} (n : Needs v.hier P (.builtin .int) r) : False := by
    have y : v.hier.asks P (.builtin .int) = .parts [] := by rcases o with rfl | rfl <;> rfl
    cases n with
    | never a => cases y.symm.trans a
    | part a m _ => cases y.symm.trans a; cases m
    | field a _ _ => cases y.symm.trans a
    | arg a _ _ _ => cases y.symm.trans a
  induction n with
  | @never P t a =>
    have k := asks_milder h P t
    rw [a] at k
    generalize e : w.hier.asks P t = b at k
    cases k
    exact .never e
  | param P p => exact .param P p
  | @part P Q t u ps r a m _ i =>
    have k := asks_milder h P t
    rw [a] at k
    generalize e : w.hier.asks P t = b at k
    cases k with
    | yes => cases m
    | parts => exact .part e m i
  | @field P t ps args tys f a m n i =>
    have k := asks_milder h P t
    rw [a] at k
    generalize e : w.hier.asks P t = b at k
    cases k with
    | fields o ids k =>
      obtain ⟨f', m', d⟩ := k f m
      rcases d with d | d
      · exact .field e m' (d ▸ i)
      · exact (int o (d ▸ n)).elim
  | @arg P Q t ps args tys f p r a m n _ i j =>
    have k := asks_milder h P t
    rw [a] at k
    generalize e : w.hier.asks P t = b at k
    cases k with
    | fields o ids k =>
      obtain ⟨f', m', d⟩ := k f m
      rcases d with d | d
      · exact .arg e m' (d ▸ i) (by rw [Subst.of, ← ids]; exact j)
      · exact (int o (d ▸ n)).elim

theorem has_back {Δ : Env} {P : Facet} {t : Ty} (k : Has w.hier Δ P t) : Has v.hier Δ P t :=
  fun r n => k r (needs_grow h n)

/-! ### For `Judge.demand` -/

omit h

/-- Whether a type has a shape, the facts alone decide. -/
theorem shape_same (f : v.fact = w.fact) {Δ : Env} {t : Ty} (s : ShapedTy v.hier Δ t) : ShapedTy w.hier Δ t := by
  have dec := decl_same f
  have len := env_length f
  induction s with
  | variant => exact .variant
  | builtin b => exact .builtin b
  | @cls c e args a l _ i =>
    have : ∃ e', w.cls? c = some e' ∧ e'.typeParams.length = e.typeParams.length := by
      have a : v.cls? c = some e := a
      cases c with
      | engine n => exact ⟨e, by simpa only [DeclView.cls?, f] using a, rfl⟩
      | script d =>
        simp only [DeclView.cls?, dec, f] at a ⊢
        split at a
        · split at a <;> cases a
          exact ⟨_, by simp only [*, ite_true]; rfl, (len d).symm⟩
        · exact ⟨e, by simp only [*], rfl⟩
    obtain ⟨e', a', l'⟩ := this
    exact .cls a' (l.trans l'.symm) i
  | @iface d e args a l _ i =>
    have a : v.iface? d = some e := a
    simp only [DeclView.iface?, dec] at a
    split at a
    · split at a <;> cases a
      exact .iface (e := _) (by simp only [DeclView.hier, DeclView.iface?, *, ite_true]; rfl) (l.trans (len d)) i
    · cases a
  | @struct_ d e args a l _ i =>
    have a : v.struct? d = some e := a
    simp only [DeclView.struct?, dec] at a
    split at a
    · split at a <;> cases a
      exact .struct_ (e := _) (by simp only [DeclView.hier, DeclView.struct?, *, ite_true]; rfl) (l.trans (len d)) i
    · cases a
  | @enum_ d e args a l _ i =>
    have a : v.enum? d = some e := a
    simp only [DeclView.enum?, dec] at a
    split at a
    · split at a <;> cases a
      exact .enum_ (e := _) (by simp only [DeclView.hier, DeclView.enum?, *, ite_true]; rfl) (l.trans (len d)) i
    · cases a
  | engineEnum a => exact .engineEnum (by simpa only [DeclView.hier, f] using a)
  | packedScene _ i => exact .packedScene i
  | option _ i => exact .option i
  | array _ i => exact .array i
  | dict _ _ i j => exact .dict i j
  | result _ _ i j => exact .result i j
  | task _ i => exact .task i
  | settled _ i => exact .settled i
  | func _ _ _ _ n a b c d => exact .func a b c d n
  | signal _ i => exact .signal i
  | record a b c _ i => exact .record a b c i
  | param a => exact .param a

theorem mayHave_no {Δ : Env} {P : Facet} {t : Ty} (h : v.Mends w) (n : mayHave Δ P t v = false) :
    mayHave Δ P t w = false := by
  simp only [mayHave, Bool.or_eq_false_iff, Bool.not_eq_false'] at n ⊢
  have s := (shapedTy_iff ..).mp n.1
  have s' := shape_same h.facts s
  refine ⟨(shapedTy_iff ..).mpr s', Bool.eq_false_iff.mpr fun k => ?_⟩
  exact Bool.eq_false_iff.mp n.2 ((has_iff h.shaped.1 s).mpr (has_back h ((has_iff h.shaped.2 s').mp k)))

theorem mayBuild_no {Δ : Env} {Φ : TypeParamId → Bool} {t : Ty} (h : v.Mends w)
    (n : mayBuild Δ Φ t v = false) : mayBuild Δ Φ t w = false := by
  simp only [mayBuild, Bool.or_eq_false_iff, Bool.not_eq_false'] at n ⊢
  have s := (shapedTy_iff ..).mp n.1
  have s' := shape_same h.facts s
  refine ⟨(shapedTy_iff ..).mpr s', Bool.eq_false_iff.mpr fun k => ?_⟩
  exact Bool.eq_false_iff.mp n.2
    ((finite_iff _ h.shaped.1 _ _ _ s).mpr (finite_back h ((finite_iff _ h.shaped.2 _ _ _ s').mp k)))

end
end Front
