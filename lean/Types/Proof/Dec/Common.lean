module

public import Types.Dec.Common
public import Types.Proof.Common
public import Types.Proof.Dec.Conv
import all Types.Spec.Sub
import all Types.Spec.Conv
import all Types.Spec.Common
import all Types.Dec.Meet
import all Types.Dec.Conv
import all Types.Dec.Common

public section

/-! Correctness of target checking and common type inference (§3.2). -/

namespace Types
namespace Common

variable {H : Hier} {Δ : Env} {gs : List Src} {g : Src} {t : Ty} {n : Nat}
    {next : List Src → Option Ty}

private def Inputs (H : Hier) (Δ : Env) (n : Nat) (gs : List Src) : Prop :=
  ∀ g ∈ gs, ShapedSrc H Δ g ∧ depth g ≤ n

private def Computes (H : Hier) (Δ : Env) (n : Nat) (next : List Src → Option Ty) : Prop :=
  ∀ {gs}, Inputs H Δ n gs → ∀ {t}, (next gs = some t ↔ Common H Δ gs t) ∧
    (Common H Δ gs t → ShapedTy H Δ t)

private theorem depths_le : depths gs ≤ n ↔ ∀ g ∈ gs, depth g ≤ n := by
  induction gs <;> simp [depths, Nat.max_le, *]

private theorem singleton_layer (i : Inside H Δ ([g].filterMap (·.peel.2)) t) :
    Ty.atDepth (g.peel.1 + 1) t = .option (Ty.atDepth g.peel.1 t) := by
  suffices t.ownLayer ≤ g.peel.1 by
    rw [Ty.atDepth, Ty.atDepth, show g.peel.1 + 1 - t.ownLayer = g.peel.1 - t.ownLayer + 1 by omega, Ty.options]
  have src {o} (e : g.peel.2 = some (.val o .variant)) : 1 ≤ g.peel.1 := by
    cases g with
    | val =>
      have h := (Src.val.inj (Option.some.inj e)).2
      simp [Src.peel, TyN.layerCount, h, TyN.ownLayer]
    | some => simp [Src.peel]
    | _ => cases e
  by_cases v : t = .variant
  · rw [v]
    generalize eq : [g].filterMap (·.peel.2) = gs at i
    suffices ∃ o, .val o .variant ∈ gs by
      obtain ⟨o, m⟩ := this
      subst gs
      exact src (by simpa using List.mem_filterMap.mp m)
    have single {ts} (h : Src.types gs ts) : SameType ts := by
      have l := congrArg List.length h
      rw [List.length_map, List.length_map, ← eq] at l
      have b := List.length_filterMap_le (f := fun g : Src => g.peel.2) [g]
      rw [l] at b
      match ts with
      | [] => exact ⟨.void, by simp⟩
      | x :: [] => exact ⟨x, by simp⟩
      | _ :: _ :: _ => simp at b
    cases i with
    | same ne h =>
      obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ ne
      have b := h x m
      rw [v] at b
      cases x <;> simp [Src.ty?] at b
      subst b
      exact ⟨_, m⟩
    | arrayLike _ h | dictLike _ h => rwa [← v]
    | variant h => exact h
    | numbers h n | vectors h n | texts h n | classes h n | nominal h n | funcs h n => exact (n (single h)).elim
    | _ => cases v
  · cases t <;> first | exact Nat.zero_le _ | contradiction

private theorem singleton {u : Ty} :
    Common H Δ [.some g] u ↔ ∃ s, u = .option s ∧ Common H Δ [g] s := by
  constructor
  · intro h
    cases h with
    | @mk _ t m _ ex i f =>
      have e : g.peel.1 + 1 = m := by simpa [Src.peel] using ex
      subst m
      have a := f _ (.head _)
      have j : Inside H Δ ([g].filterMap (·.peel.2)) t := by simpa only [List.filterMap_cons, Src.peel] using i
      rw [singleton_layer j] at a ⊢
      refine ⟨_, rfl, .mk (by simp) (by simp) j ?_⟩
      simp only [List.forall_mem_singleton]
      cases a with
      | some h => exact h
      | someAlone no => exact absurd rfl (no _)
      | inside e => cases e
  · rintro ⟨s, rfl, h⟩
    cases h with
    | @mk _ t m _ ex i f =>
      have e : g.peel.1 = m := by simpa using ex
      subst m
      rw [← singleton_layer i]
      exact .mk (n := g.peel.1 + 1) (by simp [Src.peel]) (by simp [Src.peel])
        (by simpa only [List.filterMap_cons, Src.peel] using i)
        (List.forall_mem_singleton.mpr (by rw [singleton_layer i]; exact .some (f _ (.head _))))

private theorem fit_peel (a : g.isNew = true) : Fits H Δ g t ↔ Fits H Δ g t.peel.2 := by
  induction t using TyN.peel.induct with
  | case1 t ih =>
    rw [TyN.peel]
    refine Iff.trans ?_ ih
    refine ⟨fun h => ?_, Fits.inside a⟩
    cases h with
    | inside _ f => exact f
    | bareArray e | bareDict e => rcases e with e | e <;> cases e
    | _ => cases a
  | case2 t h => rw [TyN.peel.eq_2 t h]

private theorem array_fit {es : List Src} :
    Fits H Δ (.array es) t ↔ ∃ u, arrayTarget t.peel.2 = some u ∧ ∀ e ∈ es, Fits H Δ e u := by
  rw [fit_peel rfl]
  have flat := (options_of_peel t).2
  generalize t.peel.2 = v at flat ⊢
  constructor
  · intro f
    cases f with
    | inside => exact absurd rfl (flat _)
    | array h => exact ⟨_, rfl, h⟩
    | bareArray e h => rcases e with rfl | rfl <;> exact ⟨_, rfl, h⟩
    | @packed _ b c e h =>
      have nb : b ≠ .bareArray := by rintro rfl; cases e
      exact ⟨_, by rw [arrayTarget.eq_4 _ nb, e]; rfl, h⟩
  · rintro ⟨u, hu, f⟩
    cases v using arrayTarget.fun_cases <;> simp only [arrayTarget, Option.some.injEq,
      Option.map_eq_some_iff, reduceCtorEq] at hu
    · subst u; exact .array f
    · subst u; exact .bareArray (.inl rfl) f
    · subst u; exact .bareArray (.inr rfl) f
    · obtain ⟨_, e, rfl⟩ := hu; exact .packed e f

private theorem dict_fit {ks vs : List Src} :
    Fits H Δ (.dict ks vs) t ↔ ∃ p, dictTarget t.peel.2 = some p ∧
      (∀ e ∈ ks, Fits H Δ e p.1) ∧ ∀ e ∈ vs, Fits H Δ e p.2 := by
  rw [fit_peel rfl]
  have flat := (options_of_peel t).2
  generalize t.peel.2 = v at flat ⊢
  constructor
  · intro f
    cases f with
    | inside => exact absurd rfl (flat _)
    | dict a b => exact ⟨_, rfl, a, b⟩
    | bareDict e a b => rcases e with rfl | rfl <;> exact ⟨_, rfl, a, b⟩
  · rintro ⟨p, hp, a, b⟩
    cases v using dictTarget.fun_cases <;> simp only [dictTarget, Option.some.injEq, reduceCtorEq] at hp
    · subst p; exact .dict a b
    · subst p; exact .bareDict (.inl rfl) a b
    · subst p; exact .bareDict (.inr rfl) a b

private theorem ok_fit : Fits H Δ (.ok g) t ↔
    ∃ p, Meet.arms t.peel.2 = some p ∧ Fits H Δ g p.1 := by
  rw [fit_peel rfl]
  have flat := (options_of_peel t).2
  generalize t.peel.2 = v at flat ⊢
  constructor
  · intro f
    cases f with
    | inside => exact absurd rfl (flat _)
    | ok a => exact ⟨_, rfl, a⟩
  · rintro ⟨p, hp, a⟩
    cases v <;> simp [Meet.arms] at hp
    subst p; exact .ok a

private theorem err_fit : Fits H Δ (.err g) t ↔
    ∃ p, Meet.arms t.peel.2 = some p ∧ Fits H Δ g p.2 := by
  rw [fit_peel rfl]
  have flat := (options_of_peel t).2
  generalize t.peel.2 = v at flat ⊢
  constructor
  · intro f
    cases f with
    | inside => exact absurd rfl (flat _)
    | err a => exact ⟨_, rfl, a⟩
  · rintro ⟨p, hp, a⟩
    cases v <;> simp [Meet.arms] at hp
    subst p; exact .err a

private theorem every {es : List Src} :
    checkAll H Δ next es t = true ↔ ∀ e ∈ es, check H Δ next e t = true := by
  induction es <;> simp [checkAll, *]

private theorem option_destination {s : Ty} {o : Origin} {k : ConvKind}
    (no : ∀ u, t ≠ .option u) (c : Conv H Δ o (.option s) t k) : t = .variant := by
  generalize e : TyN.option s = u at c
  cases c with
  | same => exact absurd e.symm (no _)
  | upcast _ _ h =>
    subst u
    obtain ⟨v, hv, _⟩ := option_left h
    exact absurd hv (no v)
  | widen _ w => cases w <;> cases e
  | @option _ _ _ _ m _ _ _ pos =>
    cases m with
    | zero => omega
    | succ m => exact absurd rfl (no (Ty.options m _))
  | toVariant => rfl
  | _ => cases e

private theorem check_iff (wf : Shaped H) (ih : Computes H Δ n next)
    (w : ShapedSrc H Δ g) (d : depth g ≤ n + 1) :
    check H Δ next g t = true ↔ Fits H Δ g t := by
  induction w generalizing t with
  | @val o s w =>
    rw [check, Option.isSome_iff_exists]
    simp only [conv_iff wf _ _ _ _ _ w]
    exact ⟨fun ⟨_, h⟩ => .val h, fun h => by cases h with
      | val h => exact ⟨_, h⟩
      | inside e => cases e⟩
  | none =>
    rw [check, Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists]
    constructor
    · rintro (rfl | ⟨u, h⟩)
      · exact .noneVariant
      · cases t <;> simp [Meet.payload] at h
        exact .noneOption _
    · intro h
      cases h with
      | noneOption => exact .inr ⟨_, rfl⟩
      | noneVariant => exact .inl rfl
      | inside e => cases e
  | @some g w rec =>
    simp only [depth, Nat.succ_le_succ_iff] at d
    by_cases opt : ∃ u, t = .option u
    · obtain ⟨u, rfl⟩ := opt
      rw [check, rec (Nat.le.step d)]
      refine ⟨Fits.some, fun h => ?_⟩
      cases h with
      | some f => exact f
      | someAlone no => exact absurd rfl (no _)
      | inside e => cases e
    · have no : ∀ u, t ≠ .option u := fun u e => opt ⟨u, e⟩
      have ok : Inputs H Δ n [g] := by simpa [Inputs] using And.intro w d
      rw [check.eq_4 _ _ _ _ _ no, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true]
      constructor
      · rintro ⟨_, s, e, c⟩
        have a := (ih ok).1.mp e
        obtain ⟨k, ck⟩ := Option.isSome_iff_exists.mp c
        exact .someAlone no (singleton.mpr ⟨s, rfl, a⟩)
          ((conv_iff wf _ _ _ _ k (fun _ => .option ((ih ok).2 a))).mp ck)
      · intro h
        cases h with
        | some => exact absurd rfl (no _)
        | inside e => cases e
        | someAlone _ a c =>
          obtain ⟨s, rfl, ca⟩ := singleton.mp a
          exact ⟨option_destination no c, s, (ih ok).1.mpr ca, Option.isSome_iff_exists.mpr
            ⟨_, (conv_iff wf _ _ _ _ _ (fun _ => .option ((ih ok).2 ca))).mpr c⟩⟩
  | array _ rec =>
    simp only [depth, Nat.succ_le_succ_iff, depths_le] at d
    simp only [check, array_fit, Option.any_eq_true, every]
    exact exists_congr fun u => and_congr_right fun _ =>
      forall_congr' fun e => forall_congr' fun m => rec e m (Nat.le.step (d e m))
  | dict _ _ keys vals =>
    simp only [depth, Nat.succ_le_succ_iff, Nat.max_le, depths_le] at d
    simp only [check, dict_fit, Option.any_eq_true, Bool.and_eq_true, every]
    exact exists_congr fun p => and_congr_right fun _ => and_congr
      (forall_congr' fun e => forall_congr' fun m => keys e m (Nat.le.step (d.1 e m)))
      (forall_congr' fun e => forall_congr' fun m => vals e m (Nat.le.step (d.2 e m)))
  | ok _ rec =>
    simp only [depth, Nat.succ_le_succ_iff] at d
    simp only [check, Option.any_eq_true, ok_fit, rec (Nat.le.step d)]
  | err _ rec =>
    simp only [depth, Nat.succ_le_succ_iff] at d
    simp only [check, Option.any_eq_true, err_fit, rec (Nat.le.step d)]

/-! ## Candidates for the nominal least upper bound -/

private theorem sub_target {s : Ty} (h : Sub H Δ s t) :
    s = t ∨ (∃ u : Upper, t = u.ty) ∨ ∃ r, t = .packedScene r := by
  have cls (c : ClassRef) (args : List Ty) : ∃ u : Upper, TyN.cls c args = u.ty :=
    ⟨.cls ⟨c, args⟩, rfl⟩
  have iface (i : DeclId) (args : List Ty) : ∃ u : Upper, TyN.iface i args = u.ty :=
    ⟨.iface ⟨i, args⟩, rfl⟩
  induction h with
  | refl => exact .inl rfl
  | trans _ _ a b =>
    rcases b with rfl | b
    · exact a
    · exact .inr b
  | base => rw [subst_class_app]; exact .inr (.inl (cls _ _))
  | parent | implements => rw [subst_iface_app]; exact .inr (.inl (iface _ _))
  | bareScene | object => exact .inr (.inl (cls _ _))
  | scene => exact .inr (.inr ⟨_, rfl⟩)
  | param => exact .inr (.inl ⟨_, rfl⟩)

private theorem base_step (wf : Shaped H) {s : Ty} {c : ClassRef} {args : List Ty}
    (h : Sub H Δ s (.cls c args)) (ne : s ≠ .cls c args) (no : TyN.cls c args ≠ H.object) :
    ∃ u ∈ bases H Δ s, H.Lower u s ∧ Ty.wraps u = 0 ∧ Sub H Δ u (.cls c args) := by
  rcases h.first with eq | ⟨u, step, k⟩ | ⟨_, _, _, eq, _⟩
  · exact absurd eq ne
  · have low := step.lower wf
    have excl {i as} (e : u = .iface i as) : False := no (above_iface wf _ ⟨_, _, e⟩ k)
    cases step with
    | base hc _ hb =>
      exact ⟨_, by simp [bases, hc, hb], low, by rw [subst_class_app]; rfl, k⟩
    | implements | parent => exact (excl (subst_iface_app _ _)).elim
    | object => exact absurd (object_top wf k) no
    | bareScene => exact ⟨_, .head _, low, rfl, k⟩
    | @param p b v hp m =>
      have mem := mem_ups.mpr (Up.param (H := H) hp m)
      cases v with
      | cls => exact ⟨_, List.mem_filter.mpr ⟨mem, rfl⟩, low, rfl, k⟩
      | iface => exact (excl rfl).elim
  · cases eq

private theorem lineage_mem (wf : Shaped H) {s : Ty} {c : ClassRef} {args : List Ty}
    (h : Sub H Δ s (.cls c args)) (no : TyN.cls c args ≠ H.object)
    (z : Ty.wraps s = 0) (height : H.height s ≤ n) : TyN.cls c args ∈ lineage H Δ n s := by
  induction n generalizing s with
  | zero =>
    have e : s = .cls c args := by
      rcases h.lower wf with e | l
      · exact e
      · unfold Hier.Lower at l; omega
    subst s; rw [lineage, ite_eq_right no]; exact .head _
  | succ n ih =>
    have neq : s ≠ H.object := by rintro rfl; exact no (object_top wf h)
    rw [lineage, ite_eq_right neq, List.mem_cons]
    by_cases e : s = .cls c args
    · exact .inl e.symm
    obtain ⟨u, m, l, zu, hu⟩ := base_step wf h e no
    unfold Hier.Lower at l
    exact .inr (List.mem_flatMap.mpr ⟨_, m, ih hu zu (by omega)⟩)

private theorem ancestor (wf : Shaped H) {s : Ty} {classes : Bool} (h : Sub H Δ s t)
    (ne : s ≠ t) (e : ∃ u : Upper, t = u.ty) (a : (!classes || t.isClass) = true) :
    t ∈ ancestors H Δ classes s := by
  obtain ⟨u, rfl⟩ := e
  cases classes with
  | false => exact List.mem_map.mpr ⟨u, (Meet.mem_above wf _ _).mpr h, rfl⟩
  | true =>
    cases u with
    | iface => cases a
    | cls b =>
      rw [ancestors, ite_eq_left rfl, List.mem_append, List.mem_singleton]
      by_cases eq : b.ty = H.object
      · exact .inr eq
      obtain ⟨u, m, _, z, k⟩ := base_step wf h ne eq
      exact .inl (List.mem_flatMap.mpr ⟨u, m, lineage_mem wf k eq z (Nat.le_refl _)⟩)

private theorem candidate (wf : Shaped H) {s : Ty} {classes : Bool} (h : Sub H Δ s t)
    (a : (!classes || t.isClass) = true) : t ∈ candidates H Δ classes s := by
  induction s using candidates.induct H Δ classes generalizing t with
  | case1 s ih =>
    rw [candidates, List.mem_append]
    rcases sub_target h with rfl | e | ⟨b, rfl⟩
    · exact .inl (List.mem_map.mpr ⟨s, ih (.refl _) a, rfl⟩)
    · refine .inr (ancestor wf h ?_ e a)
      obtain ⟨u, rfl⟩ := e
      cases u <;> intro eq <;> cases eq
    · obtain ⟨r, e, u⟩ := below_scene h b rfl
      cases e
      exact .inl (List.mem_map.mpr ⟨b, ih u a, rfl⟩)
  | case2 s no =>
    rw [candidates.eq_2 _ _ _ _ no, List.mem_cons]
    by_cases eq : s = t
    · exact .inl eq.symm
    rcases sub_target h with rfl | e | ⟨b, rfl⟩
    · contradiction
    · exact .inr (ancestor wf h eq e a)
    · obtain ⟨r, e, _⟩ := below_scene h b rfl
      exact absurd e (no r)

private theorem seed_mem {ts : List Ty} (ne : ts ≠ []) : ∃ s ∈ ts, seed ts = some s := by
  suffices ∀ p : Ty → Bool, ∃ s ∈ ts, (ts.find? p <|> ts.head?) = some s by
    exact this _
  intro p
  cases e : ts.find? p with
  | some s => exact ⟨s, List.mem_of_find?_eq_some e, rfl⟩
  | none =>
    cases ts with
    | nil => contradiction
    | cons s ts => exact ⟨s, .head _, rfl⟩

private theorem least_iff (wf : Shaped H) {ts : List Ty} (ne : ts ≠ []) (c : Bool) :
    least H Δ ts c = some t ↔
      IsLeast (Sub H Δ) (fun u => (!c || u.isClass) = true ∧ ∀ s ∈ ts, Sub H Δ s u) t := by
  let P := fun u : Ty => (!c || u.isClass) = true ∧ ∀ s ∈ ts, Sub H Δ s u
  obtain ⟨s, m, hs⟩ := seed_mem ne
  let ok := fun u : Ty => (!c || u.isClass) && ts.all (sub H Δ · u)
  have ok_iff (u : Ty) : ok u = true ↔ P u := by
    simp only [ok, P, Bool.and_eq_true, List.all_eq_true, sub_iff wf]
  let us := (candidates H Δ c s).filter ok
  rw [least]
  dsimp only
  rw [hs, Option.bind_some]
  by_cases a : ok s = true
  · rw [ite_eq_left a, Option.some.injEq]
    have l : IsLeast (Sub H Δ) P s := ⟨(ok_iff _).mp a, fun _ b => b.2 s m⟩
    exact ⟨fun eq => eq ▸ l, fun k => IsLeast.unique (fun x y => x.antisymm wf y) l k⟩
  rw [ite_eq_right a]
  have mem (u : Ty) : u ∈ us ↔ P u := by
    simp only [us, List.mem_filter, ok_iff]
    exact ⟨And.right, fun b => ⟨candidate wf (b.2 s m) b.1, b⟩⟩
  let good := fun u => us.all (sub H Δ u)
  have good_iff (u : Ty) : good u = true ↔ ∀ v, P v → Sub H Δ u v := by
    simp only [good, List.all_eq_true, mem, sub_iff wf]
  have sound {u} (h : us.find? good = some u) : IsLeast (Sub H Δ) P u :=
    ⟨(mem _).mp (List.mem_of_find?_eq_some h), (good_iff _).mp (List.find?_some h)⟩
  refine ⟨sound, fun h => ?_⟩
  have f : (us.find? good).isSome :=
    List.find?_isSome.mpr ⟨t, (mem _).mpr h.1, (good_iff _).mpr h.2⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp f
  have e := IsLeast.unique (fun a b => a.antisymm wf b) (sound hu) h
  exact e ▸ hu

/-! ## Reading the sources of a group -/

private theorem unpack {α β : Type} {f : α → Option β} {pack : β → α}
    (inv : ∀ x y, f x = some y ↔ x = pack y) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ xs = ys.map pack := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases ys <;> simp [Option.bind_eq_some_iff, inv, ih]

private theorem types_iff {ts : List Ty} : gs.mapM Src.ty? = some ts ↔ Src.types gs ts := by
  unfold Src.types
  induction gs generalizing ts with
  | nil => cases ts <;> simp
  | cons g gs ih =>
    rw [List.mapM_cons]
    cases ts <;> simp [Option.bind_eq_some_iff, ih]

private theorem elements_iff {ess : List (List Src)} :
    gs.mapM elements = some ess ↔ gs = ess.map Src.array :=
  unpack (by intro g es; cases g <;> simp [elements]) gs ess

private theorem entries_iff {ps : List (List Src × List Src)} :
    gs.mapM entries = some ps ↔ gs = ps.map fun p => .dict p.1 p.2 :=
  unpack (by intro g p; cases p; cases g <;> simp [entries]) gs ps

private theorem task_iff {ts rs : List Ty} :
    ts.mapM Meet.taskResult = some rs ↔ ts = rs.map TyN.task :=
  unpack (by intro t r; cases t <;> simp [Meet.taskResult]) ts rs

private theorem settled_iff {ts rs : List Ty} :
    ts.mapM Meet.settledResult = some rs ↔ ts = rs.map TyN.settled :=
  unpack (by intro t r; cases t <;> simp [Meet.settledResult]) ts rs

private theorem isResult_iff :
    isResult g = true ↔
    (∃ o a b, g = .val o (.result a b)) ∨ (∃ x, g = .ok x) ∨ ∃ x, g = .err x := by
  cases g <;> simp [isResult]
  rename_i o t
  cases t <;> simp

private theorem variant_iff :
    (gs.any fun x => x.ty? == some .variant) = true ↔ ∃ o, .val o .variant ∈ gs := by
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨g, m, e⟩
    cases g <;> simp [Src.ty?] at e
    subst e; exact ⟨_, m⟩
  · rintro ⟨o, m⟩; exact ⟨_, m, rfl⟩

private theorem fixed_iff : fixed gs = some t ↔
    (∃ o, .val o t ∈ gs) ∧ ∀ g ∈ gs, accepts t g = true := by
  have mem {u} (e : gs.findSome? Src.ty? = some u) : ∃ o, .val o u ∈ gs := by
    obtain ⟨xs, g, ys, rfl, a, _⟩ := List.findSome?_eq_some_iff.mp e
    cases g <;> simp [Src.ty?] at a
    subst a; exact ⟨_, List.mem_append.mpr (.inr (.head _))⟩
  rw [fixed, Option.filter_eq_some_iff, List.all_eq_true]
  refine ⟨fun h => ⟨mem h.1, h.2⟩, fun ⟨⟨o, m⟩, a⟩ => ⟨?_, a⟩⟩
  cases e : gs.findSome? Src.ty? with
  | none => cases List.findSome?_eq_none_iff.mp e _ m
  | some u =>
    obtain ⟨o', mo⟩ := mem e
    exact congrArg some (by simpa [accepts] using a _ mo)

private theorem fixed_same (ne : gs ≠ []) (a : ∀ g ∈ gs, g.ty? = some t) :
    fixed gs = some t := by
  refine fixed_iff.mpr ⟨?_, fun g m => ?_⟩
  · obtain ⟨g, m⟩ := List.exists_mem_of_ne_nil _ ne
    have h := a _ m
    cases g <;> simp [Src.ty?] at h
    subst h; exact ⟨_, m⟩
  · have h := a _ m
    cases g <;> simp [Src.ty?] at h
    exact beq_iff_eq.mpr h

private theorem fixed_sound (h : fixed gs = some t) : Inside H Δ gs t := by
  obtain ⟨v, a⟩ := fixed_iff.mp h
  have apart (x : t.isArrayLike = true) (y : t.isDictLike = true) : False := by
    have := (cat_arrayLike (H := H) (Δ := Δ) x).symm.trans (cat_dictLike y)
    cases this
  by_cases arr : ∃ es, .array es ∈ gs
  · have b : t.isArrayLike = true := a _ arr.choose_spec
    refine .arrayLike b v arr fun g m => ?_
    have ok := a _ m
    cases g <;> simp [accepts] at ok
    · subst ok; exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · exact (apart b ok).elim
  by_cases dict : ∃ ks vs, .dict ks vs ∈ gs
  · have b : t.isDictLike = true := a _ dict.choose_spec.choose_spec
    refine .dictLike b v dict fun g m => ?_
    have ok := a _ m
    cases g <;> simp [accepts] at ok
    · subst ok; exact .inl ⟨_, rfl⟩
    · exact (apart ok b).elim
    · exact .inr ⟨_, _, rfl⟩
  refine .same (List.ne_nil_of_mem v.choose_spec) fun g m => ?_
  have ok := a _ m
  cases g <;> simp [accepts] at ok
  · subst ok; rfl
  · exact absurd ⟨_, m⟩ arr
  · exact absurd ⟨_, _, m⟩ dict

private theorem mixed (ne : gs ≠ []) (miss : fixed gs = none)
    {ts : List Ty} (h : Src.types gs ts) : ¬ SameType ts := by
  rintro ⟨u, a⟩
  have e : fixed gs = some u := fixed_same ne fun g m => by
    obtain ⟨_, s, rfl, ms⟩ := typed_mem h m
    exact congrArg some (a s ms)
  simp [miss] at e

private theorem unique_inside (wf : Shaped H) (w : ∀ g ∈ gs, ShapedSrc H Δ g)
    {u} (i : Inside H Δ gs t) (j : Inside H Δ gs u) : t = u := by
  obtain ⟨ne, a⟩ := inside_is i
  obtain ⟨_, b⟩ := inside_is j
  rcases a with a | ⟨a, s, h⟩ <;> rcases b with b | ⟨b, r, k⟩
  · obtain ⟨g, m⟩ := List.exists_mem_of_ne_nil _ ne
    exact Option.some.inj ((a g m).symm.trans (b g m))
  · exact absurd ⟨_, a⟩ b
  · exact absurd ⟨_, b⟩ a
  · cases h.one ne k
    exact h.unique wf ne w (fun ws c d => Common.unique wf c ws _ d) k

/-! ## The smaller groups in steps 2 and 5 -/

private theorem Inputs.value (w : Inputs H Δ n gs) {o} (m : .val o t ∈ gs) (v : t ≠ .void) :
    ShapedTy H Δ t := by
  cases (w _ m).1 with | val a => exact a v

private theorem Inputs.typed (w : Inputs H Δ n gs) {ts : List Ty} (h : Src.types gs ts)
    (m : t ∈ ts) (v : t ≠ .void) : ShapedTy H Δ t :=
  w.value (mem_typed h m).choose_spec v

private theorem Inputs.task {rs : List Ty} (w : Inputs H Δ (n+1) gs)
    (h : Src.types gs (rs.map TyN.task)) : Inputs H Δ n (rs.map (.val {})) := by
  intro g m
  obtain ⟨r, mr, rfl⟩ := List.mem_map.mp m
  obtain ⟨o, mo⟩ := mem_typed h (List.mem_map.mpr ⟨r, mr, rfl⟩)
  have a := w.value mo (by simp)
  cases a with | task a => exact ⟨.val a, by simpa [depth, typeDepth] using (w _ mo).2⟩

private theorem Inputs.settled {rs : List Ty} (w : Inputs H Δ (n+1) gs)
    (h : Src.types gs (rs.map TyN.settled)) : Inputs H Δ n (rs.map (.val {})) := by
  intro g m
  obtain ⟨r, mr, rfl⟩ := List.mem_map.mp m
  obtain ⟨o, mo⟩ := mem_typed h (List.mem_map.mpr ⟨r, mr, rfl⟩)
  have a := w.value mo (by simp)
  cases a with | settled a => exact ⟨.val a, by simpa [depth, typeDepth] using (w _ mo).2⟩

private theorem Inputs.arrays {ess : List (List Src)} (w : Inputs H Δ (n+1) (ess.map .array)) :
    Inputs H Δ n ess.flatten := by
  intro g m
  obtain ⟨es, me, mg⟩ := List.mem_flatten.mp m
  obtain ⟨a, b⟩ := w _ (List.mem_map.mpr ⟨es, me, rfl⟩)
  simp only [depth, Nat.succ_le_succ_iff, depths_le] at b
  cases a with | array a => exact ⟨a _ mg, b _ mg⟩

private theorem Inputs.dicts {ps : List (List Src × List Src)}
    (w : Inputs H Δ (n+1) (ps.map fun p => .dict p.1 p.2)) :
    Inputs H Δ n (ps.map Prod.fst).flatten ∧ Inputs H Δ n (ps.map Prod.snd).flatten := by
  constructor <;> intro g m
  all_goals
    obtain ⟨es, me, mg⟩ := List.mem_flatten.mp m
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp me
    obtain ⟨a, b⟩ := w _ (List.mem_map.mpr ⟨p, mp, rfl⟩)
    simp only [depth, Nat.succ_le_succ_iff, Nat.max_le, depths_le] at b
    cases a with
    | dict ks vs => first | exact ⟨ks _ mg, b.1 _ mg⟩ | exact ⟨vs _ mg, b.2 _ mg⟩

private theorem Inputs.arms (w : Inputs H Δ (n+1) gs) (a : ∀ g ∈ gs, isResult g = true) :
    Inputs H Δ n (gs.filterMap success) ∧ Inputs H Δ n (gs.filterMap failure) := by
  constructor <;> intro g m
  all_goals
    obtain ⟨x, mx, e⟩ := List.mem_filterMap.mp m
    obtain ⟨sx, dx⟩ := w x mx
    rcases isResult_iff.mp (a x mx) with ⟨o, u, v, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
      simp only [success, failure, Option.some.injEq, reduceCtorEq] at e <;> subst e
    · have h := w.value mx (by simp)
      simp only [depth, typeDepth, Nat.succ_le_succ_iff, Nat.max_le] at dx
      cases h with
      | result u v => first | exact ⟨.val fun _ => u, dx.1⟩ | exact ⟨.val fun _ => v, dx.2⟩
    · simp only [depth, Nat.succ_le_succ_iff] at dx
      cases sx; exact ⟨by assumption, dx⟩

/-! ## What each successful step guarantees -/

private def Sound (H : Hier) (Δ : Env) (gs : List Src) (t : Ty) : Prop :=
  Inside H Δ gs t ∧ ((∀ o, Src.val o .void ∉ gs) → ShapedTy H Δ t)

private def Built (H : Hier) (Δ : Env) (gs : List Src) (t : Ty) : Prop :=
  t.ownLayer = 0 ∧ ∀ g ∈ gs, g.isNew = true → Fits H Δ g t

private theorem task_sound (wf : Shaped H) {pack : Ty → Ty} {rs : List Ty}
    (ih : Computes H Δ n next) (w : Inputs H Δ n (rs.map (.val {})))
    (e : tasks H Δ next pack rs = some t) :
    ∃ u, t = pack u ∧ Common H Δ (rs.map (.val {})) u ∧ ShapedTy H Δ u ∧
      ∀ r ∈ rs, Keeps H Δ r u := by
  simp only [tasks, Option.map_eq_some_iff, Option.filter_eq_some_iff, List.all_eq_true,
    keeps_iff wf] at e
  obtain ⟨u, ⟨c, k⟩, rfl⟩ := e
  have h := (ih w).1.mp c
  exact ⟨u, rfl, h, (ih w).2 h, k⟩

private theorem numeric_iff {ts : List Ty} :
    numeric H ts = true ↔ ∀ t ∈ ts, H.isNumeric t = true := by
  simp only [numeric, Bool.and_eq_true, List.all_eq_true]
  refine ⟨And.right, fun a => ⟨fun t m => ?_, a⟩⟩
  have h := a t m
  cases t <;> first | exact h | rfl

private theorem typed_sound (wf : Shaped H) (we : ShapedEnv H Δ) (ih : Computes H Δ n next)
    (w : Inputs H Δ (n+1) gs) {ts : List Ty} (h : Src.types gs ts) (diff : ¬ SameType ts)
    (e : typed H Δ next ts = some t) : Sound H Δ gs t := by
  have ne : ts ≠ [] := by rintro rfl; exact diff ⟨.void, by simp⟩
  have up (a : ∀ s ∈ ts, Sub H Δ s t) (v : ∀ o, Src.val o .void ∉ gs) : ShapedTy H Δ t := by
    obtain ⟨s, m⟩ := List.exists_mem_of_ne_nil _ ne
    apply (a s m).shaped wf we
    apply w.typed h m
    rintro rfl
    exact v _ (mem_typed h m).choose_spec
  have mapped {rs : List Ty} {f : Ty → Ty} (a : ¬ SameType (rs.map f)) : ¬ SameType rs := by
    rintro ⟨r, all⟩
    refine a ⟨f r, fun x m => ?_⟩
    obtain ⟨u, mu, rfl⟩ := List.mem_map.mp m
    exact congrArg f (all _ mu)
  simp only [typed, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_some_iff] at e
  rcases e with e | ⟨_, e⟩
  · split at e
    · rename_i cls
      have l := (least_iff wf ne true).mp e
      exact ⟨.classes h diff (List.all_eq_true.mp cls) l, up l.1.2⟩
    · rename_i nc
      split at e
      · rename_i obj
        simp only [List.all_eq_true, Meet.object_iff] at obj
        simp only [Bool.not_eq_true, List.all_eq_false] at nc
        have l := (least_iff wf ne false).mp e
        simp only [Bool.not_false, Bool.true_or, true_and] at l
        exact ⟨.nominal h diff obj nc l, up l.1⟩
      · cases e
  rcases e with e | ⟨_, e⟩
  · split at e
    · rename_i fn
      have m := List.mem_of_find?_eq_some e
      have a := List.find?_some e
      simp only [List.all_eq_true, keeps_iff wf] at a
      exact ⟨.funcs h diff (List.all_eq_true.mp fn) m a,
        fun v => w.typed h m (by rintro rfl; exact v _ (mem_typed h m).choose_spec)⟩
    · cases e
  rcases e with e | ⟨_, e⟩
  · obtain ⟨rs, er, a⟩ := Option.bind_eq_some_iff.mp e
    cases task_iff.mp er
    obtain ⟨u, rfl, c, wu, k⟩ := task_sound wf ih (w.task h) a
    exact ⟨.tasks h (mapped diff) c k, fun _ => .task fun _ => wu⟩
  rcases e with e | ⟨_, e⟩
  · obtain ⟨rs, er, a⟩ := Option.bind_eq_some_iff.mp e
    cases settled_iff.mp er
    obtain ⟨u, rfl, c, wu, k⟩ := task_sound wf ih (w.settled h) a
    exact ⟨.settled h (mapped diff) c k, fun _ => .settled fun _ => wu⟩
  rcases e with e | ⟨_, e⟩
  · split at e
    · rename_i txt; cases e
      exact ⟨.texts h diff (List.all_eq_true.mp txt), fun _ => .builtin _⟩
    · cases e
  rcases e with e | ⟨_, e⟩
  · obtain ⟨⟨i, f⟩, ef, rfl⟩ := Option.map_eq_some_iff.mp e
    have a := List.find?_some ef
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at a
    exact ⟨.vectors h diff (List.mem_of_find?_eq_some ef) a, fun _ => .builtin _⟩
  split at e
  · rename_i num; cases e
    refine ⟨.numbers h diff (numeric_iff.mp num), fun _ => ?_⟩
    split <;> exact .builtin _
  · cases e

private theorem combined {xs ys : List Src} {mk : Ty → Ty → Ty}
    (ih : Computes H Δ n next) (wx : Inputs H Δ n xs) (wy : Inputs H Δ n ys)
    (e : combine next mk xs ys = some t) :
    ∃ x y, t = mk x y ∧ Common H Δ xs x ∧ Common H Δ ys y ∧ ShapedTy H Δ x ∧ ShapedTy H Δ y := by
  simp only [combine, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨x, ex, y, ey, rfl⟩ := e
  have a := (ih wx).1.mp ex
  have b := (ih wy).1.mp ey
  exact ⟨x, y, rfl, a, b, (ih wx).2 a, (ih wy).2 b⟩

private theorem checked (c : Common H Δ gs t) : ∀ g ∈ gs, Fits H Δ g t := by
  cases c with | mk _ _ _ f => exact f

private theorem arrays_sound (ih : Computes H Δ n next) {ess : List (List Src)}
    (w : Inputs H Δ (n+1) (ess.map .array)) (ne : ess.map Src.array ≠ [])
    (e : next ess.flatten = some t) :
    Sound H Δ (ess.map .array) (.array t) ∧ Built H Δ (ess.map .array) (.array t) := by
  have c := (ih w.arrays).1.mp e
  refine ⟨⟨.arrays (by simpa using ne) c, fun _ => .array ((ih w.arrays).2 c)⟩, rfl, ?_⟩
  intro g m _
  obtain ⟨es, me, rfl⟩ := List.mem_map.mp m
  exact .array fun x mx => checked c x (List.mem_flatten.mpr ⟨es, me, mx⟩)

private theorem dicts_sound (ih : Computes H Δ n next) {ps : List (List Src × List Src)}
    (w : Inputs H Δ (n+1) (ps.map fun p => .dict p.1 p.2)) (ne : ps ≠ [])
    (e : combine next TyN.dict (ps.map Prod.fst).flatten (ps.map Prod.snd).flatten = some t) :
    Sound H Δ (ps.map fun p => .dict p.1 p.2) t ∧ Built H Δ (ps.map fun p => .dict p.1 p.2) t := by
  obtain ⟨k, v, rfl, ck, cv, wk, wv⟩ := combined ih w.dicts.1 w.dicts.2 e
  refine ⟨⟨.dicts ne ck cv, fun _ => .dict wk wv⟩, rfl, ?_⟩
  intro g m _
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m
  exact .dict
    (fun x mx => checked ck x (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, mp, rfl⟩, mx⟩))
    (fun x mx => checked cv x (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, mp, rfl⟩, mx⟩))

private theorem results_sound (ih : Computes H Δ n next) (w : Inputs H Δ (n+1) gs)
    (ne : gs ≠ []) (miss : fixed gs = none) (a : ∀ g ∈ gs, isResult g = true)
    (e : combine next TyN.result (gs.filterMap success) (gs.filterMap failure) = some t) :
    Sound H Δ gs t ∧ Built H Δ gs t := by
  obtain ⟨x, y, rfl, cx, cy, wx, wy⟩ := combined ih (w.arms a).1 (w.arms a).2 e
  have k := fun g m => isResult_iff.mp (a g m)
  refine ⟨⟨.results (fun ⟨_, ty, eq⟩ => mixed ne miss ty eq) k rfl rfl cx cy,
    fun _ => .result wx wy⟩, rfl, ?_⟩
  · intro g m new
    rcases k _ m with ⟨_, _, _, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · cases new
    · exact .ok (checked cx z (List.mem_filterMap.mpr ⟨_, m, rfl⟩))
    · exact .err (checked cy z (List.mem_filterMap.mpr ⟨_, m, rfl⟩))

private theorem inside_sound (wf : Shaped H) (we : ShapedEnv H Δ) (ih : Computes H Δ n next)
    (w : Inputs H Δ (n+1) gs) {b : Bool} (e : inside H Δ next gs = some (t, b)) :
    Sound H Δ gs t ∧ (b = true → Built H Δ gs t) := by
  unfold inside at e
  split at e
  · cases e
  rename_i ne
  simp only [List.isEmpty_iff] at ne
  split at e
  · rename_i u hu
    cases e
    obtain ⟨o, mo⟩ := (fixed_iff.mp hu).1
    exact ⟨⟨fixed_sound hu, fun v => w.value mo (by rintro rfl; exact v o mo)⟩, by simp⟩
  rename_i miss
  split at e
  · rename_i hv
    cases e
    refine ⟨⟨.variant (variant_iff.mp hv) ?_, fun _ => .variant⟩, by simp⟩
    apply Classical.byContradiction
    intro no
    have hit : fixed gs = some .variant := fixed_same ne fun g m => by
      apply Classical.byContradiction
      exact fun ng => no ⟨g, m, fun o e => ng (by rw [e]; rfl)⟩
    simp [miss] at hit
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff,
    Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at e
  rcases e with ⟨u, a, rfl, rfl⟩ | ⟨_, u, ⟨ts, ty, step⟩, rfl, rfl⟩
  · suffices Sound H Δ gs u ∧ Built H Δ gs u from ⟨this.1, fun _ => this.2⟩
    rcases a with ⟨ess, en, v, cv, rfl⟩ | ⟨_, ⟨ps, dn, d⟩ | ⟨_, r⟩⟩
    · cases elements_iff.mp en
      exact arrays_sound ih w ne cv
    · cases entries_iff.mp dn
      exact dicts_sound ih w (by simpa using ne) d
    · split at r
      · rename_i ar; exact results_sound ih w ne miss (List.all_eq_true.mp ar) r
      · cases r
  · have h := types_iff.mp ty
    exact ⟨typed_sound wf we ih w h (mixed ne miss h) step, by simp⟩

/-! ## Every applicable step is found -/

private theorem task_found (wf : Shaped H) {rs : List Ty} (pack : Ty → Ty)
    (ih : Computes H Δ n next) (w : Inputs H Δ n (rs.map (.val {})))
    (c : Common H Δ (rs.map (.val {})) t) (k : ∀ r ∈ rs, Keeps H Δ r t) :
    (tasks H Δ next pack rs).isSome := by
  have a : rs.all (keeps H Δ · t) := List.all_eq_true.mpr fun r m => (keeps_iff wf _ _ _).mpr (k _ m)
  simp [tasks, (ih w).1.mpr c, Option.filter_some, a]

private theorem combine_found {xs ys : List Src} {x y : Ty} (mk : Ty → Ty → Ty)
    (ih : Computes H Δ n next) (wx : Inputs H Δ n xs) (wy : Inputs H Δ n ys)
    (cx : Common H Δ xs x) (cy : Common H Δ ys y) : (combine next mk xs ys).isSome := by
  rw [combine, (ih wx).1.mpr cx, (ih wy).1.mpr cy]
  rfl

private theorem inside_found (wf : Shaped H) (ih : Computes H Δ n next)
    (w : Inputs H Δ (n+1) gs) (i : Inside H Δ gs t) : (inside H Δ next gs).isSome := by
  have ne := (inside_is i).1
  rw [inside, ite_eq_right (by simpa only [List.isEmpty_iff] using ne)]
  split
  · rfl
  rename_i miss
  split
  · rfl
  rename_i nv
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.isSome_or, Bool.or_eq_true,
    Option.isSome_map, Option.isSome_bind, Option.any_eq_true, types_iff, elements_iff, entries_iff]
  cases i
  case same _ a => have bad := fixed_same ne a; simp [miss] at bad
  case arrayLike lit c v a =>
    have e := fixed_iff.mpr ⟨v, fun g m => by
      rcases a g m with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [accepts]
      · exact c⟩
    simp [miss] at e
  case dictLike lit c v a =>
    have e := fixed_iff.mpr ⟨v, fun g m => by
      rcases a g m with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp [accepts]
      · exact c⟩
    simp [miss] at e
  case variant v _ => exact absurd (variant_iff.mpr v) nv
  case arrays _ c =>
    exact .inl (.inl ⟨_, rfl, Option.isSome_iff_exists.mpr ⟨_, (ih w.arrays).1.mpr c⟩⟩)
  case dicts _ a b =>
    exact .inl (.inr (.inl ⟨_, rfl, combine_found _ ih w.dicts.1 w.dicts.2 a b⟩))
  case results c d ns a e f =>
    subst e; subst f
    have ar := fun g m => isResult_iff.mpr (a g m)
    refine .inl (.inr (.inr ?_))
    rw [ite_eq_left (List.all_eq_true.mpr ar)]
    exact combine_found _ ih (w.arms ar).1 (w.arms ar).2 c d
  all_goals
    right
    apply Exists.intro
    apply And.intro
    · assumption
    simp only [typed, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.isSome_or,
      Bool.or_eq_true, Option.isSome_bind, Option.any_eq_true, task_iff, settled_iff,
      Option.isSome_map, List.find?_isSome]
  case numbers.h.right diff a h =>
    right; right; right; right; right; right
    rw [ite_eq_left (numeric_iff.mpr a)]
    rfl
  case vectors.h.right diff p a h =>
    right; right; right; right; right; left
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨_, p, a⟩
  case texts.h.right diff a h =>
    right; right; right; right; left
    rw [ite_eq_left (List.all_eq_true.mpr a)]
    rfl
  case classes.h.right ts diff a h l =>
    left
    rw [ite_eq_left (List.all_eq_true.mpr a)]
    have ne' : ts ≠ [] := by rintro rfl; exact diff ⟨.void, by simp⟩
    exact Option.isSome_iff_exists.mpr ⟨_, (least_iff wf ne' true).mpr l⟩
  case nominal.h.right ts diff a b h l =>
    left
    have ne' : ts ≠ [] := by rintro rfl; exact diff ⟨.void, by simp⟩
    have no : ts.all (Ty.classLike Δ) = false := by
      simpa only [List.all_eq_false, Bool.not_eq_true] using b
    have obj : ts.all (Meet.object Δ) := by simpa only [List.all_eq_true, Meet.object_iff] using a
    rw [ite_eq_right (by simp [no]), ite_eq_left obj]
    exact Option.isSome_iff_exists.mpr ⟨_, (least_iff wf ne' false).mpr
      (by simpa only [Bool.not_false, Bool.true_or, true_and] using l)⟩
  case tasks.h.right diff c k h =>
    exact .inr (.inr (.inl ⟨_, rfl, task_found wf _ ih (w.task h) c k⟩))
  case settled.h.right diff c k h =>
    exact .inr (.inr (.inr (.inl ⟨_, rfl, task_found wf _ ih (w.settled h) c k⟩)))
  case funcs.h.right diff a h m k =>
    right; left
    rw [ite_eq_left (List.all_eq_true.mpr a), List.find?_isSome]
    simp only [List.all_eq_true, keeps_iff wf]
    exact ⟨_, m, k⟩

/-! ## Removing and restoring nullable layers -/

private theorem depth_pos (g : Src) : 0 < depth g := by
  cases g <;> simp [depth]
  rename_i o t
  cases t <;> simp [typeDepth]

private theorem peel_depth (t : Ty) : typeDepth t.peel.2 ≤ typeDepth t := by
  induction t using TyN.peel.induct with
  | case1 t ih => exact Nat.le.step ih
  | case2 t h => rw [TyN.peel.eq_2 t h]; exact Nat.le_refl _

private theorem Inputs.peel (w : Inputs H Δ n gs) :
    Inputs H Δ n (gs.filterMap (·.peel.2)) := by
  intro x m
  obtain ⟨g, mg, e⟩ := List.mem_filterMap.mp m
  refine ⟨shaped_peel (w _ mg).1 x e, Nat.le_trans ?_ (w _ mg).2⟩
  have sh := (w _ mg).1
  clear mg
  induction sh with
  | val => cases e; exact peel_depth _
  | some _ ih => exact Nat.le.step (ih e)
  | none => cases e
  | _ => cases e; exact Nat.le_refl _

private theorem wrap_new (h : g.isNew = true) (f : Fits H Δ g t) (m : Nat) :
    Fits H Δ g (Ty.options m t) := by
  induction m with
  | zero => exact f
  | succ _ ih => exact .inside h ih

private theorem restore (w : ShapedSrc H Δ g) (le : g.peel.1 ≤ n) {x}
    (e : g.peel.2 = some x) (a : x.isNew = true) (f : Fits H Δ x t) :
    Fits H Δ g (Ty.options n t) := by
  induction w generalizing n with
  | val => cases e; cases a
  | none => cases e
  | some _ ih =>
    simp only [Src.peel] at le
    cases n with
    | zero => omega
    | succ n => exact .some (ih (Nat.le_of_succ_le_succ le) e)
  | _ => cases e; exact wrap_new a f n

private theorem source_value {o : Origin} {s : Ty} {k : ConvKind}
    (c : Conv H Δ o s t k) : s ≠ .void := by
  induction c with
  | same a | upcast a => exact a
  | widen _ a => cases a <;> simp
  | @option _ _ _ n _ _ _ _ _ _ _ _ ih =>
    cases n with | zero => exact ih | succ => simp [Ty.options]
  | toVariant _ a =>
    rintro rfl
    cases a with | native h => exact not_has_no rfl h
  | _ => simp

private theorem no_void (w : ShapedSrc H Δ g) (le : g.peel.1 ≤ n)
    (f : Fits H Δ g (Ty.options n t)) (o : Origin) : g.peel.2 ≠ some (.val o .void) := by
  induction w generalizing n with
  | @val p s w =>
    generalize Ty.options n t = u at f
    cases f with
    | inside e => cases e
    | val c =>
      have sh := w (source_value c)
      rw [(options_of_peel s).1] at sh
      have peel {m : Nat} {u : Ty} (a : ShapedTy H Δ (Ty.options m u)) : ShapedTy H Δ u := by
        induction m with
        | zero => exact a
        | succ _ ih => cases a with | option b => exact ih b
      have v := peel sh
      intro eq
      have e := (Src.val.inj (Option.some.inj eq)).2
      rw [e] at v
      cases v
  | some _ ih =>
    simp only [Src.peel] at le
    cases n with
    | zero => omega
    | succ n =>
      rw [Ty.options] at f
      cases f with
      | some f => exact ih (Nat.le_of_succ_le_succ le) f
      | someAlone a => exact absurd rfl (a _)
      | inside e => cases e
  | _ => simp [Src.peel]

private theorem attained {α : Type} (f : α → Nat) {xs : List α} (ne : xs ≠ []) :
    ∃ x ∈ xs, f x = Meet.largest f xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : Meet.largest f xs ≤ f x
    · exact ⟨x, .head _, (Nat.max_eq_left h).symm⟩
    have nn : xs ≠ [] := by rintro rfl; exact h (Nat.zero_le _)
    obtain ⟨y, m, e⟩ := ih nn
    exact ⟨y, .tail _ m, e.trans (Nat.max_eq_right (Nat.le_of_not_ge h)).symm⟩

private theorem options_shaped (w : ShapedTy H Δ t) (m : Nat) :
    ShapedTy H Δ (Ty.options m t) := by
  induction m with
  | zero => exact w
  | succ _ ih => exact .option ih

private theorem infer_sound (wf : Shaped H) (we : ShapedEnv H Δ)
    (ih : Computes H Δ n (infer H Δ n)) (w : Inputs H Δ (n+1) gs)
    (e : infer H Δ (n+1) gs = some t) : Common H Δ gs t ∧ ShapedTy H Δ t := by
  rw [infer] at e
  obtain ⟨⟨u, b⟩, found, pass⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨i, sh⟩, built⟩ := inside_sound wf we ih w.peel found
  dsimp only at pass
  split at pass
  · rename_i ok
    cases pass
    let layers := fun g : Src => g.peel.1
    have ne : gs ≠ [] := by
      rintro rfl
      exact (inside_is i).1 rfl
    have all : ∀ g ∈ gs, Fits H Δ g (Ty.atDepth (Meet.largest layers gs) u) := by
      intro x m
      obtain ⟨wx, dx⟩ := w x m
      have step := List.all_eq_true.mp ok x m
      simp only [Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true] at step
      rcases step with ⟨yes, y, e, new⟩ | test
      · rw [Ty.atDepth, (built yes).1, Nat.sub_zero]
        have f := (built yes).2 y (List.mem_filterMap.mpr ⟨x, m, e⟩) new
        exact restore wx (Meet.le_largest layers m) e new f
      · exact (check_iff wf ih wx dx).mp test
    refine ⟨.mk (fun _ m => Meet.le_largest layers m) (attained layers ne) i all,
      options_shaped ?_ _⟩
    by_cases vu : u = .variant
    · subst u; exact .variant
    have z : u.ownLayer = 0 := by cases u <;> first | rfl | contradiction
    apply sh
    intro o m
    obtain ⟨x, mx, ex⟩ := List.mem_filterMap.mp m
    exact no_void (t := u) (w x mx).1 (Meet.le_largest layers mx) (by simpa [Ty.atDepth, z] using all x mx) o ex
  · cases pass

private theorem infer_complete (wf : Shaped H) (we : ShapedEnv H Δ)
    (ih : Computes H Δ n (infer H Δ n)) (w : Inputs H Δ (n+1) gs)
    (c : Common H Δ gs t) : infer H Δ (n+1) gs = some t := by
  cases c with
  | @mk _ u m le ex i f =>
    let layers := fun g : Src => g.peel.1
    obtain ⟨x, mx, e⟩ := ex
    have eq : Meet.largest layers gs = m :=
      Nat.le_antisymm (Meet.largest_le.mpr le) (e ▸ Meet.le_largest layers mx)
    subst eq
    obtain ⟨⟨v, b⟩, found⟩ := Option.isSome_iff_exists.mp (inside_found wf ih w.peel i)
    have j := (inside_sound wf we ih w.peel found).1.1
    have vu := unique_inside wf (fun g m => (w.peel g m).1) j i
    subst v
    rw [infer]
    dsimp only
    rw [found, Option.bind_some]
    refine ite_eq_left ?_
    refine List.all_eq_true.mpr fun g m => ?_
    rw [Bool.or_eq_true]
    right
    exact (check_iff wf ih (w g m).1 (w g m).2).mpr (f g m)

private theorem computes (wf : Shaped H) (we : ShapedEnv H Δ) (m : Nat) :
    Computes H Δ m (infer H Δ m) := by
  induction m with
  | zero =>
    intro gs w t
    have nc : ¬ Common H Δ gs t := by
      intro c
      cases c with
      | mk _ ex =>
        obtain ⟨g, mg, _⟩ := ex
        exact Nat.not_le_of_lt (depth_pos g) (w g mg).2
    simp [infer, nc]
  | succ n ih =>
    intro gs w t
    have sound := fun e => infer_sound wf we ih w (t := t) e
    have complete := infer_complete wf we ih w (t := t)
    exact ⟨⟨fun e => (sound e).1, complete⟩, fun c => (sound (complete c)).2⟩

private theorem full (wf : Shaped H) (we : ShapedEnv H Δ) (w : ∀ g ∈ gs, ShapedSrc H Δ g) :
    (common H Δ gs = some t ↔ Common H Δ gs t) ∧ (Common H Δ gs t → ShapedTy H Δ t) :=
  computes wf we (depths gs) (fun g m => ⟨w g m, depths_le.mp (Nat.le_refl _) g m⟩)

end Common

theorem common_iff {H : Hier} (wf : Shaped H) (Δ : Env) (gs : List Src) (t : Ty)
    (we : ShapedEnv H Δ) (w : ∀ g ∈ gs, ShapedSrc H Δ g) :
    common H Δ gs = some t ↔ Common H Δ gs t :=
  (Common.full wf we w).1

theorem fits_iff {H : Hier} (wf : Shaped H) (Δ : Env) (g : Src) (t : Ty)
    (we : ShapedEnv H Δ) (w : ShapedSrc H Δ g) :
    fits H Δ g t = true ↔ Fits H Δ g t :=
  Common.check_iff (n := Common.depth g) wf
    (fun {_} ws {_} => Common.full wf we fun x m => (ws x m).1) w (Nat.le_succ _)

end Types
