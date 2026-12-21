import Problems.Goals
import CoreK.Proof.Edge

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply} {rq : Request}
  {r : UInt32} {l : String} {store : Store}

private theorem rel_of_getElem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (hlen : as.length = bs.length) (h : ∀ i (ha : i < as.length) (hb : i < bs.length), R as[i] bs[i]) :
    LRel R as bs := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => exact .nil
    | cons => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      exact .cons (h 0 (by simp) (by simp))
        (ih (by simpa using hlen) fun i ha hb => h (i + 1) (by simpa) (by simpa))

/-! ## Taking the operands -/

/-- Filtering out a tag removes just its one holding, even if other holdings
carry the same object id. -/
private theorem split_tag {held : List HoldE} {a : HoldE} (ha : a ∈ held)
    (hu : (held.map HoldE.tag).Nodup) : held.Perm (a :: held.filter (·.tag != a.tag)) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  have hp : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
  have hn := (List.nodup_cons.mp ((hp.map HoldE.tag).nodup hu)).1
  have hf : (l ++ r).filter (·.tag != a.tag) = l ++ r := by
    refine List.filter_eq_self.mpr fun b hb => bne_iff_ne.mpr fun e => ?_
    exact hn (List.mem_map.mpr ⟨b, hb, e⟩)
  rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), ← List.filter_append, hf]
  exact hp

private theorem held_result (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {a : HoldE} (ha : a ∈ st.held) {k : Nat} (hk : as[k]? = some (.var (σ a.tag))) :
    ∃ v, evs[k]? = some v ∧ v.tag = some a.tag ∧ v.v = a.val := by
  induction hv generalizing k with
  | nil => simp at hk
  | @cons v b _ _ hv _ ih =>
    cases k with
    | succ k => exact ih hk
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst b
      have hm := LRel.any_tag (t := a.tag) A.held (List.any_eq_true.mpr ⟨a, ha, by simp⟩)
      obtain ⟨t, ht, he, hh⟩ := hv.2.2 _ rfl hm
      obtain ⟨a', ha', rfl⟩ : ∃ a' ∈ st.held, a'.tag = t := by simpa [Match.ctx] using hh
      exact ⟨v, rfl, ht.trans (congrArg some (A.distinct a' ha' a ha he)),
        Option.some.inj (hv.1.symm.trans (A.vals a ha).1)⟩

/-- Follow the static takes in order. Each taken position contributes the
tokens of the holding removed at that step. -/
private theorem take_results (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {held : List HoldE} {hs rest : List (Nat × VarId)} {pos : List UInt32}
    (sub : held.Sublist st.held) (hr : LRel (HoldRel σ) held hs) (ht : takeS hs as pos = some rest) :
    ∃ rem, takeAt held evs pos = some rem ∧ rem.Sublist st.held ∧ LRel (HoldRel σ) rem rest ∧
      (held.flatMap (·.val.tokens)).Perm
        (pos.flatMap (fun k => ((evs.map EV.v)[k.toNat]?.map Value.tokens).getD []) ++
          rem.flatMap (·.val.tokens)) := by
  unfold takeS at ht
  unfold takeAt
  induction pos generalizing held hs with
  | nil =>
    simp at ht
    subst rest
    exact ⟨held, rfl, sub, hr, List.Perm.refl _⟩
  | cons k ks ih =>
    simp only [List.foldlM_cons] at ht ⊢
    match hk : as[k.toNat]? with
    | none | some (.lit _) => rw [hk] at ht; simp at ht
    | some (.var x) =>
      rw [hk] at ht
      by_cases hx : hs.any (·.2 == x)
      · simp only [hx, ite_true, Option.bind_eq_bind, Option.bind_some] at ht
        obtain ⟨a, ha, rfl⟩ := LRel.any_var hr hx
        obtain ⟨v, hvk, htag, hval⟩ := held_result A hv (sub.subset ha) hk
        have hm : held.any (·.tag == a.tag) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
        have hd : Distinct σ held := fun _ hi _ hj => A.distinct _ (sub.subset hi) _ (sub.subset hj)
        obtain ⟨rem, hrem, hsub, hrel, hp⟩ :=
          ih (List.filter_sublist.trans sub) (takeTag_rel hr hd hm) ht
        refine ⟨rem, ?_, hsub, hrel, ?_⟩
        · simpa only [hvk, Option.bind_some, htag, takeTag, hm, ite_true, Option.bind_eq_bind] using hrem
        · have split := split_tag ha (A.unique.sublist (sub.map HoldE.tag))
          apply (split.flatMap_right (·.val.tokens)).trans
          rw [List.flatMap_cons, List.flatMap_cons, List.getElem?_map, hvk, Option.map_some,
            hval, Option.map_some, Option.getD_some, List.append_assoc]
          exact hp.append_left _
      · simp [hx] at ht

private theorem live_tag (A : Agrees cx ke T W eid σ st c fr vs)
    {a : HoldE} (ha : a ∈ st.held) : σ a.tag ∈ c.live := by
  apply mem_live_held
  rw [← LRel.vars A.held]
  exact List.mem_map_of_mem (List.mem_map_of_mem ha)

/-- Writes of statement results, arm bindings and block parameters all
preserve the live variables and the entry's context input. -/
private theorem bind_fresh (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : ∀ todo n, c.ctl ≠ .clean todo n) {zs : List VarId} (hz : ∀ z ∈ zs, z ∉ c.live)
    (hin : ∀ b, ke.blocks[0]? = some b → ∀ z ∈ zs, z ∉ b.params.toList.map (·.1)) (ws : List Value) :
    let f := { fr with env := Env.bind fr.env zs ws }
    Agrees cx ke T W eid σ st c f vs ∧
      Keeps (Match.ctx σ st c fr) (Match.ctx σ st c f) c.live st.tags vs := by
  have keep := keeps_bindK (x := Match.ctx σ st c fr) (ws := ws) (n := st.tags) (vsE := vs) hz
    (fun x _ ev he t ht => A.envTags x.toNat ev t he ht)
  refine ⟨?_, keep⟩
  refine { A with
    agree := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => mem_live_gam ha)
    vals := ?_
    envSize := by simp [A.envSize]
    kont := ?_
    runCtx := ?_ }
  · intro a ha
    have hne : σ a.tag ∉ zs := fun hm => hz _ hm (live_tag A ha)
    simpa [evalAtom, Env.get_bind_not_mem hne] using A.vals a ha
  · have hk := A.kont
    unfold KontOk at hk ⊢
    cases e : c.ctl <;> rw [e] at hk
    case clean todo n => exact absurd e (hc todo n)
    all_goals
      obtain ⟨vf, hvf, kr⟩ := hk
      exact ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩
  · intro cv hcv
    obtain ⟨⟨b, hb, hm⟩, k, n, he, hv, hk⟩ := A.runCtx cv hcv
    have hne : cv ∉ zs := fun hmem => hin b hb _ hmem hm
    exact ⟨⟨b, hb, hm⟩, k, n, he, by simpa [evalAtom, Env.get_bind_not_mem hne] using hv, hk⟩

private theorem after_take (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.ask r) l as)
    {rem : List HoldE} {rest : List (Nat × VarId)} {ids : List UInt64}
    (sub : rem.Sublist st.held) (rel : LRel (HoldRel σ) rem rest)
    (hp : ids.Perm (rem.flatMap (·.val.tokens))) (s : Store) :
    Agrees cx ke T W eid σ { st with held := rem, store := s } { c with ctl := .ret [], held := rest }
      { fr with held := ids } vs ∧
    ∀ z ∈ ({ c with ctl := .ret [], held := rest } : Cfg).live, z ∈ c.live := by
  have keep : Keeps (Match.ctx σ st c fr) ⟨σ, rem, rest, st.env, fr.env⟩ c.live st.tags vs := by
    refine ⟨?_, fun _ _ => rfl, fun x _ ev he t ht => A.envTags x.toNat ev t he ht⟩
    intro ev a _ _ hv
    refine ⟨hv.1, fun t ht hm => hv.2.1 t ht ?_, fun x hx hm => ?_⟩
    · obtain ⟨b, hb, e⟩ := List.any_eq_true.mp hm
      exact List.any_eq_true.mpr ⟨b, sub.subset hb, e⟩
    · obtain ⟨b, hb, rfl⟩ := LRel.any_var rel hm
      have hmem := LRel.any_tag (t := b.tag) A.held (List.any_eq_true.mpr ⟨b, sub.subset hb, by simp⟩)
      obtain ⟨t, ht, he, ht'⟩ := hv.2.2 _ hx hmem
      obtain ⟨b', hb', rfl⟩ : ∃ b' ∈ st.held, b'.tag = t := by simpa [Match.ctx] using ht'
      have et := A.distinct b' hb' b (sub.subset hb) he
      exact ⟨_, ht, he, List.any_eq_true.mpr ⟨b, hb, by simp [et]⟩⟩
  have hk := A.kont
  simp only [KontOk, hc] at hk
  obtain ⟨vf, hvf, kr⟩ := hk
  refine ⟨{ A with
    agree := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => mem_live_gam ha)
    held := rel
    distinct := fun _ ha _ hb => A.distinct _ (sub.subset ha) _ (sub.subset hb)
    unique := A.unique.sublist (sub.map _)
    vals := fun _ ha => A.vals _ (sub.subset ha)
    ledger := hp
    tags := fun _ ha => A.tags _ (sub.subset ha)
    kont := ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩ }, ?_⟩
  have sub' : (rest.map Prod.snd).Sublist (c.held.map Prod.snd) := by
    rw [← LRel.vars rel, ← LRel.vars A.held]
    exact (sub.map _).map _
  simp only [Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars, atomVars, List.filterMap_nil,
    List.not_mem_nil, or_false]
  rintro z (((hz | hz) | hz) | hz)
  · exact .inl (.inl (.inl (.inl hz)))
  · exact .inl (.inl (.inl (.inr (sub'.subset hz))))
  · exact .inl (.inl (.inr hz))
  · exact .inl (.inr hz)

/-! ## Selecting an arm and binding the reply -/

private theorem tags_nodup {xs : List String} (h : firstDup xs = none) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [firstDup] at h
    split at h
    · contradiction
    · rename_i hn
      exact List.nodup_cons.mpr ⟨by simpa using hn, ih h⟩

/-- A fault or stop has exactly one payload position and cannot give a holding. -/
private theorem reply_facts {p : Program} {idx : Nat} (hs : checkSigma p = .ok ())
    (hr : p.requests[r.toNat]? = some rq) (hy : rq.replies[idx]? = some y) :
    (rq.replies.toList.map Reply.tag).Nodup ∧
    (y.kind ≠ .normal → y.payload.size = 1 ∧ p.ownPos y.payload = #[]) := by
  simp only [checkSigma, Except.bind_unit_ok] at hs
  obtain ⟨_, keys, _, _, _, _, _, _, marks⟩ := hs
  have hr' := (Array.getElem?_eq_some_iff.mp hr).choose
  have hi := (Array.getElem?_eq_some_iff.mp hy).choose
  constructor
  · simp only [checkKeys, Except.bind_unit_ok] at keys
    obtain ⟨_, _, _, _, _, _, _, _, reqs, _⟩ := keys
    have ht := forIdx_ok reqs _ hr'
    simp only [hr, Option.getD_some, reqKeys] at ht
    apply tags_nodup
    split at ht
    · contradiction
    · assumption
  · intro hk
    have hm := forIdx_ok marks _ hr'
    simp only [hr, Option.getD_some, Except.bind_unit_ok] at hm
    have hw := forIdx_ok hm.1 _ hi
    simp only [hy, Option.getD_some, req_ok] at hw
    have h : ∃ k, (k = Kind.fault ∨ k = Kind.reason) ∧ y.payload.map p.kindOf = #[k] := by
      cases e : y.kind with
      | normal => contradiction
      | fault => exact ⟨_, .inl rfl, by simpa [e] using hw⟩
      | stop => exact ⟨_, .inr rfl, by simpa [e] using hw⟩
    obtain ⟨k, hk', he⟩ := h
    have hsize : y.payload.size = 1 := by simpa using congrArg Array.size he
    have h0 : p.kindOf (y.payload[0]?.getD noRef) = k := by
      have e := congrArg (fun a => a[0]?) he
      simpa [Array.getElem?_eq_getElem (show 0 < y.payload.size by omega)] using e
    have ho : p.owns (y.payload[0]?.getD noRef) = false := by
      rcases hk' with rfl | rfl <;> simp [Program.owns, Program.className, relClass, h0]
    refine ⟨hsize, ?_⟩
    simp [Program.ownPos, hsize, List.range_succ]
    simpa [Array.getElem?_eq_getElem (show 0 < y.payload.size by omega)] using ho

private theorem find_reply {arms : List Arm} {ys : List Reply} {R : Arm → Reply → Prop}
    (hn : (ys.map Reply.tag).Nodup) (hl : arms.length = ys.length)
    (ht : ∀ ay ∈ arms.zip ys, ay.1.tag = ay.2.tag ∧ R ay.1 ay.2) (hy : y ∈ ys) :
    ∃ arm ∈ arms, findArm arms.toArray y.tag = some arm ∧ R arm y := by
  simp only [findArm, List.find?_toArray]
  induction ys generalizing arms with
  | nil => contradiction
  | cons a ys ih =>
    cases arms with
    | nil => simp at hl
    | cons b arms =>
      obtain ⟨hb, h⟩ := ht (b, a) (List.mem_cons_self ..)
      change b.tag = a.tag at hb
      rw [List.find?_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨b, List.mem_cons_self .., by simp [hb], h⟩
      · obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
        have hne : a.tag ≠ y.tag := fun e => hnot (List.mem_map.mpr ⟨y, hy, e.symm⟩)
        obtain ⟨arm, hm, hf, hr⟩ := ih hn (by simpa using hl)
          (fun ay hmem => ht ay (List.mem_cons_of_mem _ hmem)) hy
        exact ⟨arm, List.mem_cons_of_mem _ hm, by simpa [hb, beq_eq_false_iff_ne.mpr hne] using hf, hr⟩

private theorem eval_bound {env : Env} (hn : ps.Nodup) (hl : ps.length = vals.length)
    (hb : ∀ z ∈ ps, z.toNat < env.size) :
    evalAtoms (Env.bind env ps vals) (ps.map .var) = some vals := by
  have hget (i : Nat) (hi : i < ps.length) (hv : i < vals.length) :
      (Env.bind env ps vals).get ps[i] = some vals[i] :=
    Env.get_bind_at hi hv hb (fun _ _ e => hn.getElem_inj.mp e)
  obtain ⟨ws, hw⟩ := evalAtoms_of_get (env := Env.bind env ps vals) (as := ps.map .var)
    (fun i hi => by
      have hi' : i < ps.length := by simpa using hi
      rw [List.getElem_map]
      exact ⟨_, hget i hi' (by omega)⟩)
  obtain ⟨hlen, hg⟩ := evalAtoms_spec hw
  rw [List.length_map] at hlen
  rw [hw]
  congr 1
  apply List.ext_getElem (hlen.trans hl)
  intro i hi hv
  have hi' := hg i (by simp; omega) hi
  rw [List.getElem_map] at hi'
  exact Option.some.inj (hi'.symm.trans (hget i (by omega) hv))

private theorem reply_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec (.ask r) l as) (hb : ke.blocks[fr.block]? = some blk)
    {arm : Arm} {cb : List VarId → Cfg}
    (hzB : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmTo ke T W c.live arm y.tag y.payload.toList cb) (hlen : vals.length = y.payload.size)
    (ids acquired : List UInt64) :
    ∃ ps f, takeArm (kprog cx es) { fr with held := ids } arm vals acquired =
        .ok { f with held := ids ++ acquired } ∧
      f.pc = 0 ∧ W f.block = some (cb ps) ∧ Agrees cx ke T W eid σ st c f vs ∧
      evalAtoms f.env (ps.map .var) = some vals ∧ ps.Nodup ∧ (∀ p ∈ ps, p ∉ c.live) ∧
      (∀ yt ∈ ps.zip y.payload.toList, T yt.1 = yt.2) := by
  obtain ⟨zs, ps, _, hz, ha, hlz, hlp, hty, hzf, hpf, hzn, hpn, ⟨b, htb, hps⟩, hw⟩ := ha
  have hym (p) (hp : p ∈ ps) : (p, T p) ∈ b.params.toList := by rw [hps]; exact List.mem_map_of_mem hp
  have hzv : ∀ z ∈ zs, z.toNat < fr.env.size := by
    rw [A.envSize, ← hz]
    exact (S.lowered.binds _ _ hb).2.2 _ hzB
  have hpv : ∀ p ∈ ps, p.toNat < (Env.bind fr.env zs vals).size := by
    rw [Env.size_bind, A.envSize]
    exact fun p hp => (S.lowered.binds _ _ htb).1 _ (hym p hp)
  have hreg : ∀ todo n, c.ctl ≠ .clean todo n := by simp [hc]
  obtain ⟨Az, _⟩ := bind_fresh A hreg hzf (by
    rw [← hz]
    exact fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hzB) vals
  obtain ⟨Ap, _⟩ := bind_fresh Az hreg hpf (by
    intro b0 h0 p hp
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    exact (S.lowered.inputs _ _ _ htb h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ (hym p hp)) vals
  let f := { fr with block := arm.target.block.toNat, pc := 0, env := Env.bind (Env.bind fr.env zs vals) ps vals }
  have hev := eval_bound hzn (hlz.trans (Array.length_toList.trans hlen.symm)) hzv
  refine ⟨ps, f, ?_, rfl, hw, { Ap with }, eval_bound hpn (by simpa [hlen] using hlp) hpv, hpn, hpf, hty⟩
  simp [takeArm, goto, Program.entry, A.entry, S.entry, htb, hz, ha, hev, hps, Function.comp_def, f]

/-! ## Acquiring the owning positions of a normal reply -/

-- A distinct list of UInt32 variables has room for every parameter index.
private theorem param_bound {xs : List VarId} (hn : xs.Nodup) : xs.length ≤ 2 ^ 32 := by
  have nd : (xs.map UInt32.toNat).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (UInt32.toNat_inj.mp e)) hn)
  have sub : xs.map UInt32.toNat ⊆ List.range (2 ^ 32) := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (UInt32.toNat_lt x)
  simpa using nd.length_le_of_subset sub

private theorem give_positions {p : Program} (hn : ps.Nodup) (hl : ps.length = y.payload.size) :
    let js := (p.ownPos y.payload).toList.map UInt32.toNat
    js.Nodup ∧ ∀ j ∈ js, j < ps.length := by
  let js := (List.range y.payload.size).filter fun j => p.owns (y.payload[j]?.getD noRef)
  have lt (j) (hj : j ∈ js) := List.mem_range.mp (List.mem_filter.mp hj).1
  have eq : (p.ownPos y.payload).toList.map UInt32.toNat = js := by
    simp only [Program.ownPos, Array.toList_map, List.map_map]
    change js.map _ = js
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro j hj
    rw [Function.comp_apply, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := param_bound hn
      have := lt j hj
      omega)]
    rfl
  rw [eq]
  exact ⟨List.Pairwise.filter _ List.nodup_range, fun j hj => hl.symm ▸ lt j hj⟩

private def acquired (st : State) (y : Reply) (vals : List Value) (js : List Nat) : List HoldE :=
  js.zipIdx.map fun (j, i) =>
    { level := depth st.kont, tag := st.tags + i, val := vals.getD j default, ty := y.payload.getD j noRef }

private def givenVars (c : Cfg) (ps : List VarId) (js : List Nat) :=
  js.map fun j => (c.lvl, ps.getD j 0)

private def results (st : State) (vals : List Value) (js : List Nat) : List EV :=
  vals.zipIdx.map fun (v, j) => { v, tag := (js.idxOf? j).map (st.tags + ·) }

/-- New tags number the owning positions only. Recover the payload index
before looking up the corresponding block parameter. -/
private def extendTags (σ : Nat → VarId) (n : Nat) (ps : List VarId) (js : List Nat) (t : Nat) :=
  if t < n then σ t else ps.getD (js.getD (t - n) 0) 0

variable {js : List Nat}

private theorem acquired_info (hn : js.Nodup) (hl : ∀ j ∈ js, j < ps.length)
    {a : HoldE} (ha : a ∈ acquired st y vals js) :
    st.tags ≤ a.tag ∧ a.tag < st.tags + js.length ∧
    ∃ j, ∃ hj : j < ps.length, (js.idxOf? j).map (st.tags + ·) = some a.tag ∧
      extendTags σ st.tags ps js a.tag = ps[j] ∧
      a.val = vals.getD j default ∧ a.ty = y.payload.getD j noRef := by
  obtain ⟨⟨j, i⟩, hm, rfl⟩ := List.mem_map.mp ha
  have hj := hl j (List.fst_mem_of_mem_zipIdx hm)
  obtain ⟨hi, he⟩ := List.mem_zipIdx' hm
  have hx : js.idxOf? j = some i := List.idxOf?_eq_some_iff.mpr ⟨hi, he.symm,
    fun k hk h => Nat.ne_of_lt hk (hn.getElem_inj.mp (h.trans he))⟩
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _, j, hj, by simp [hx],
    by simp [extendTags, Nat.not_lt.mpr (Nat.le_add_right st.tags i), List.getD_eq_getElem?_getD, hi, ← he, hj], rfl, rfl⟩

private theorem acquired_ledger {gs : Array UInt32} (hl : ∀ j ∈ gs.toList.map UInt32.toNat, j < vals.length) :
    pickTokens vals gs = (acquired st y vals (gs.toList.map UInt32.toNat)).flatMap (·.val.tokens) := by
  let js := gs.toList.map UInt32.toNat
  let tok := fun j : Nat => (vals.getD j default).tokens
  calc
    _ = js.flatMap tok := by
      rw [pickTokens, List.flatMap_map]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro j hj
      have hlt := hl j.toNat (List.mem_map_of_mem hj)
      simp [tok, List.getD_eq_getElem?_getD, hlt]
    _ = _ := by
      conv => lhs; rw [← List.zipIdx_map_fst 0 js, List.flatMap_map]
      rw [acquired, List.flatMap_map]

private theorem held_append {xs : List HoldE} {ys : List (Nat × VarId)}
    (hr : LRel (HoldRel σ) xs ys) (hd : depth st.kont = c.lvl) (ht : ∀ a ∈ xs, a.tag < st.tags) :
    LRel (HoldRel (extendTags σ st.tags ps js))
      (xs ++ acquired st y vals js) (ys ++ givenVars c ps js) := by
  induction hr with
  | nil =>
    apply rel_of_getElem (by simp [acquired, givenVars])
    intro i hi _
    have h : i < js.length := by simpa [acquired] using hi
    simp only [List.nil_append, acquired, givenVars, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hd, by simp [extendTags, Nat.not_lt.mpr (Nat.le_add_right st.tags i), List.getD_eq_getElem?_getD, h]⟩
  | @cons a b _ _ hab _ ih =>
    exact .cons ⟨hab.1, by simpa [extendTags, ht a (by simp)] using hab.2⟩
      (ih (fun _ h => ht _ (List.mem_cons_of_mem _ h)))

private theorem results_agree (A : Agrees cx ke T W eid σ st c fr vs)
    (he : evalAtoms fr.env (ps.map .var) = some vals)
    (hn : ps.Nodup) (hf : ∀ p ∈ ps, p ∉ c.live) (hj : js.Nodup) (hl : ∀ j ∈ js, j < ps.length) :
    LRel (VAgree ⟨extendTags σ st.tags ps js, st.held ++ acquired st y vals js,
        c.held ++ givenVars c ps js, st.env, fr.env⟩) (results st vals js) (ps.map .var) ∧
    ∀ v ∈ results st vals js, v.Below (st.tags + js.length) := by
  constructor
  · obtain ⟨hlen, hg⟩ := evalAtoms_spec he
    apply rel_of_getElem (by simp [results, hlen])
    intro j hi hi'
    have hp : j < ps.length := by simpa using hi'
    have hv : j < vals.length := by simpa [results] using hi
    have hev := hg j hi' hv
    simp only [results, List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at hev ⊢
    refine ⟨hev, ?_, ?_⟩
    · intro t ht _
      obtain ⟨i, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨hlt, heq, _⟩ := List.idxOf?_eq_some_iff.mp hx
      simp [extendTags, Nat.not_lt.mpr (Nat.le_add_right st.tags i), List.getD_eq_getElem?_getD, hlt, heq, hp]
    · intro z hz hm
      cases hz
      obtain ⟨a, ha, eq⟩ := LRel.any_var (held_append A.held A.depth A.tags) hm
      refine ⟨a.tag, ?_, eq, List.any_eq_true.mpr ⟨a, ha, by simp⟩⟩
      rcases List.mem_append.mp ha with ha | ha
      · simp only [extendTags, A.tags a ha, ite_true] at eq
        exact absurd (eq ▸ live_tag A ha) (hf _ (List.getElem_mem hp))
      · obtain ⟨_, _, i, _, ht, hv', _, _⟩ := acquired_info (σ := σ) hj hl ha
        have hij := hn.getElem_inj.mp (hv'.symm.trans eq)
        subst i
        exact ht
  · intro v hv t ht
    obtain ⟨⟨w, j⟩, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact Nat.add_lt_add_left (List.idxOf?_eq_some_iff.mp hi).choose _

private theorem agree_forget {x : CoreE.Ctx} {gam : Array (Option Atom)} (h : Agree x gam vs)
    (ks : List VarId) : Agree x (forget gam ks) vs := by
  intro v hv a ha
  rw [forget, Array.getElem?_map] at ha
  obtain ⟨val, he, hv'⟩ := Option.map_eq_some_iff.mp ha
  apply h v hv a
  rw [he]
  cases val with
  | none => contradiction
  | some t =>
    cases t with
    | lit => exact congrArg some hv'
    | var z =>
      by_cases hz : z ∈ ks
      · simp [hz] at hv'
      · simpa [hz] using hv'

private theorem acquire_agrees (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret []) (he : evalAtoms fr.env (ps.map .var) = some vals)
    (hn : ps.Nodup) (hf : ∀ p ∈ ps, p ∉ c.live) (hlen : vals.length = y.payload.size)
    (hty : ∀ yt ∈ ps.zip y.payload.toList, T yt.1 = yt.2) (retired : List VarId) :
    let gs := cx.sig.ownPos y.payload
    let out := acquireAll st y gs vals
    let go := { c with ctl := .ret (ps.map .var), gam := forget c.gam retired,
                       held := c.held ++ gs.toList.map fun j => (c.lvl, ps.getD j.toNat 0) }
    let f := { fr with held := fr.held ++ pickTokens vals gs }
    ∃ σ', Agrees cx ke T W eid σ' out.1 go f vs ∧
      LRel (VAgree (Match.ctx σ' out.1 go f)) out.2 (ps.map .var) ∧
      ∀ v ∈ out.2, v.Below out.1.tags := by
  let gs := cx.sig.ownPos y.payload
  let js := gs.toList.map UInt32.toNat
  let σ' := extendTags σ st.tags ps js
  let new := acquired st y vals js
  let x : CoreE.Ctx := ⟨σ', st.held ++ new, c.held ++ givenVars c ps js, st.env, fr.env⟩
  have hps : ps.length = y.payload.size := by simpa [hlen] using (evalAtoms_spec he).1.symm
  obtain ⟨(hj : js.Nodup), (hl : ∀ j ∈ js, j < ps.length)⟩ := give_positions (p := cx.sig) hn hps
  have old (a) (ha : a ∈ st.held) : σ' a.tag = σ a.tag := ite_eq_left (A.tags a ha)
  have info (a) (ha : a ∈ new) := acquired_info (σ := σ) hj hl ha
  have fresh (a) (ha : a ∈ new) : σ' a.tag ∉ c.live := by
    obtain ⟨_, _, j, hi, _, e, _⟩ := info a ha
    rw [show σ' a.tag = _ from e]
    exact hf _ (List.getElem_mem hi)
  have rel : LRel (HoldRel σ') x.hE x.hS := held_append A.held A.depth A.tags
  have keep : Keeps (Match.ctx σ st c fr) x c.live st.tags vs := by
    refine ⟨?_, fun _ _ => rfl, fun v _ ev h t ht => A.envTags v.toNat ev t h ht⟩
    intro ev a hV hb hv
    refine ⟨hv.1, ?_, ?_⟩
    · intro t ht hm
      obtain ⟨b, ha, e⟩ := List.any_eq_true.mp hm
      have et := beq_iff_eq.mp e
      rcases List.mem_append.mp ha with ha | ha
      · rw [show x.σ t = σ t from ite_eq_left (hb _ ht)]
        exact hv.2.1 _ ht (List.any_eq_true.mpr ⟨b, ha, e⟩)
      · exact absurd (et ▸ hb _ ht : b.tag < st.tags) (Nat.not_lt.mpr (info _ ha).1)
    · intro z hz hm
      obtain ⟨b, ha, e⟩ := LRel.any_var rel hm
      rcases List.mem_append.mp ha with ha | ha
      · rw [old _ ha] at e
        have hm' := LRel.any_tag A.held (t := b.tag) (List.any_eq_true.mpr ⟨b, ha, by simp⟩)
        obtain ⟨t, ht, eq, ht'⟩ := hv.2.2 _ hz (e ▸ hm')
        exact ⟨t, ht, (ite_eq_left (hb _ ht) : σ' t = σ t).trans eq,
          by simp [x, List.any_append, show st.held.any (·.tag == t) = true from ht']⟩
      · exact absurd (e.symm ▸ hV _ hz) (fresh _ ha)
  have hk := A.kont
  simp only [KontOk, hc] at hk
  obtain ⟨vf, hvf, kr⟩ := hk
  have agre := Agree.keep keep A.agree (fun _ h => h) (fun _ _ _ hz => mem_live_gam hz)
  obtain ⟨hv, hb⟩ := results_agree (y := y) A he hn hf hj hl
  have tags : ∀ a ∈ st.held ++ new, a.tag < st.tags + js.length := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.lt_of_lt_of_le (A.tags a ha) (Nat.le_add_right ..)
    · exact (info a ha).2.1
  have hvars : gs.toList.map (fun j => (c.lvl, ps.getD j.toNat 0)) = givenVars c ps js := by
    simp [givenVars, js, Function.comp_def]
  dsimp only
  rw [show (cx.sig.ownPos y.payload).toList.map (fun j => (c.lvl, ps.getD j.toNat 0)) = _ from hvars]
  refine ⟨σ', ?_, hv, hb⟩
  refine { A with
    agree := agree_forget agre retired
    held := rel
    distinct := ?_
    unique := ?_
    vals := ?_
    ledger := ?_
    tags := tags
    envTags := fun v ev t h ht => Nat.lt_of_lt_of_le (A.envTags v ev t h ht) (Nat.le_add_right ..)
    kontTags := fun f ha ev hev t ht => Nat.lt_of_lt_of_le (A.kontTags f ha ev hev t ht) (Nat.le_add_right ..)
    kont := ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩ }
  · intro a ha b hb e
    change a ∈ st.held ++ new at ha
    change b ∈ st.held ++ new at hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · rw [old a ha, old b hb] at e
      exact A.distinct _ ha _ hb e
    · rw [old a ha] at e
      exact absurd (e ▸ live_tag A ha) (fresh _ hb)
    · rw [old b hb] at e
      exact absurd (e.symm ▸ live_tag A hb) (fresh _ ha)
    · obtain ⟨_, _, i, _, hi, ea, _⟩ := info a ha
      obtain ⟨_, _, j, _, hj, eb, _⟩ := info b hb
      have hij := hn.getElem_inj.mp (ea.symm.trans (e.trans eb))
      subst j
      exact Option.some.inj (hi.symm.trans hj)
  · change ((st.held ++ new).map HoldE.tag).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨A.unique, ?_, ?_⟩
    · change (new.map (·.tag)).Nodup
      have et : new.map HoldE.tag = (js.zipIdx.map Prod.snd).map (st.tags + ·) := by
        simp only [new, acquired, List.map_map, Function.comp_def]
      rw [et, List.zipIdx_map_snd]
      exact (List.nodup_range' 1).map _ (fun _ _ h e => h (Nat.add_left_cancel e))
    · intro i hi j hj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (A.tags a ha) (info _ hb).1)
  · intro a ha
    change a ∈ st.held ++ new at ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [old a ha]
      exact A.vals a ha
    obtain ⟨_, _, i, hi, _, e, hv', ht⟩ := info _ ha
    have hi' : i < y.payload.size := hps ▸ hi
    have hi'' : i < vals.length := hlen.symm ▸ hi'
    have hm := List.getElem_mem (l := ps.zip y.payload.toList) (n := i) (by simp; omega)
    have ty := hty _ hm
    have val := (evalAtoms_spec he).2 i (by simpa using hi) hi''
    rw [show σ' a.tag = _ from e, hv', ht]
    simp only [List.getElem_zip, Array.getElem_toList] at ty
    simp only [List.getElem_map] at val
    exact ⟨by simpa [List.getD_eq_getElem?_getD, hi''] using val, by simpa [Array.getD, hi'] using ty⟩
  · change (fr.held ++ pickTokens vals gs).Perm ((st.held ++ new).flatMap (·.val.tokens))
    rw [List.flatMap_append, acquired_ledger (st := st) (y := y) (gs := gs)
      (fun i hi => by rw [hlen, ← hps]; exact hl _ hi)]
    exact A.ledger.append_right _

/-! ## Exits and the stop self-check -/

private def single (store : Store) (fr : CoreK.Frame) : CoreK.State := ⟨[fr], store, .run⟩

/-- A reply can be followed by a silent context test. At that point the
request event is already in the trace. -/
private def AfterAsk (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (eid : Nat) (es : Array Entry) (h : THost) (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  SimRel cx ke T W eid x y ∨
    (obsY y = obsX x ∧ y.1.stack.length = 1 ∧ SimRel cx ke T W eid x (tK (kprog cx es) h y))

private theorem sim_ask {x : State × List Event} {k : CoreK.State × List Event}
    (hlen : k.1.stack.length = 1)
    (step : AfterAsk cx ke T W eid es h (tE cx.p cx.e h x) (tK (kprog cx es) h k)) :
    SimOne cx ke T W eid es h x k := by
  right
  rcases step with hr | ⟨ho, hl, hr⟩
  · refine ⟨0, hr, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨Or.inl rfl, fun _ => hlen⟩
  · refine ⟨1, hr, ?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact ⟨Or.inl rfl, fun _ => hlen⟩
    · exact ⟨Or.inr ho, fun _ => hl⟩

private theorem contract_eq (S : Setting cx ke T W eid es h) : contract cx.p cx.e = cx.c := by
  unfold contract
  rw [show cx.p.sigma.contractOf cx.e.name = some cx.c from S.contract]
  rfl

private theorem at_target (L : Lowered cx ke T W) (hw : W fr.block = some c) (hpc : fr.pc = 0) :
    ∃ b, ke.blocks[fr.block]? = some b ∧ Impl cx ke T W c (b.stmts.toList.drop fr.pc) b.edge := by
  rw [hpc]
  exact L.blocks _ _ hw

private theorem eval_held {held : List HoldE} {env : Env}
    (hv : ∀ a ∈ held, evalAtom env (.var (σ a.tag)) = some a.val) :
    evalAtoms env (((held.map (·.tag)).map σ).map Atom.var) = some (held.map (·.val)) := by
  induction held with
  | nil => rfl
  | cons a rest ih =>
    simp [evalAtoms, -List.map_map, hv a (by simp), ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))]

private theorem exit_reply (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) {v : Value} {k : ExitKind} (hk : k ≠ .ok)
    (hvals : evalAtoms fr.env as = some [v]) (hpc : fr.pc = 0)
    (hw : W fr.block = some (exitBy cx c k as c.held)) :
    SimRel cx ke T W eid (exitAll cx.p cx.e st k v, tr) (single st.store fr, tr) := by
  have code := at_target S.lowered hw hpc
  unfold exitBy at code
  unfold exitAll exitWith
  rw [contract_eq S]
  cases hf : cx.c.final <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at code ⊢
  · refine ⟨rfl, hs, rfl, fun _ =>
      ⟨exitCfg c (c.held.map (·.2)).reverse (.exit k as []), fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with
              agree := by intro _ _ _ ha; simp [exitCfg] at ha
              kont := trivial
              labels := List.nodup_nil }
            code := Or.inl code
            ctl := ⟨exitAll_rel A.held, rfl, hvals, by simp [hk], rfl⟩
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h; exact ⟨(todo_sublist A.unique (List.Sublist.refl _)).1, (todo_sublist A.unique (List.Sublist.refl _)).2, fun _ _ _ _ hn => by cases hn; dsimp only; rw [todo_tokens A.unique (List.Sublist.refl _)]; simpa using A.ledger⟩
            ctlTags := by simp [Ctl.evs] }
  · refine ⟨rfl, hs, rfl, fun _ => ⟨exitCfg c [] (.exit k as (c.held.map (·.2))), fr, rfl, Or.inr ?_⟩⟩
    refine ⟨A.entry, code, k, [v], [], _, as, c.held.map (·.2), rfl, rfl, hvals, by simp [hk], ?_, A.ledger⟩
    rw [← LRel.vars A.held, eval_held (fun a ha => (A.vals a ha).1)]
    simp [List.flatMap_map]

private theorem returned (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags)
    (hpc : fr.pc = 0) (hw : W fr.block = some c) :
    SimRel cx ke T W eid ({ st with ctl := .ret evs }, tr) (single st.store fr, tr) := by
  refine ⟨rfl, hs, rfl, fun _ => ⟨c, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with }
          code := Or.inl (at_target L hw hpc)
          ctl := by rw [hc]; exact hv
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := ht }

private theorem plan_cases (A : Agrees cx ke T W eid σ st c fr vs) :
    (planVar cx c = none ∧ planOf cx.p st = none) ∨
    ∃ cv s n, planVar cx c = some (cv, s) ∧
      ((planOf cx.p st = none ∧ evalAtom fr.env (.var cv) = some (.ctx .sync n)) ∨
       (planOf cx.p st = some (s, n) ∧ evalAtom fr.env (.var cv) = some (.ctx .run n))) := by
  cases hcv : c.ctxVar with
  | none => left; simp [planVar, hcv, planOf, A.noCtx hcv]
  | some cv =>
    obtain ⟨_, k, n, he, hv, hk⟩ := A.runCtx cv hcv
    cases hslot : cx.p.sigma.storageId? "rt.task_plan" with
    | none => left; simp [planVar, LCx.sig, planOf, hslot]
    | some i =>
      cases k with
      | run =>
        exact Or.inr ⟨cv, UInt32.ofNat i, n, by simp [planVar, LCx.sig, hslot, hcv, hk],
          Or.inr ⟨by simp [planOf, hslot, he], hv⟩⟩
      | sync =>
        have hno : planOf cx.p st = none := by simp [planOf, hslot, he]
        by_cases hr : ExecCtx.run ∈ cx.c.ctxs
        · exact Or.inr ⟨cv, UInt32.ofNat i, n, by simp [planVar, LCx.sig, hslot, hcv, hr], Or.inl ⟨hno, hv⟩⟩
        · exact Or.inl ⟨by simp [planVar, hr], hno⟩

private theorem impl_plan_ret {ss : List Stmt} {ed : Edge} {cv : VarId} {s : UInt32} {as : List Atom}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .plan cv s (.ret as)) :
    ss = [] ∧ ∃ i go t chk, ed = .case (.var cv)
      #[{ tag := "sync", binds := #[i], target := { block := go, args := #[] } },
        { tag := "run", binds := #[t], target := { block := chk, args := #[.var t] } }] ∧
      i ∉ c.live ∧ Params ke T go.toNat [] ∧ W go.toNat = some { c with ctl := .ret as } := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | plan he _ _ _ hi _ _ _ _ _ _ _ _ _ hp hw hgo _ _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, _, rfl, hi, hp, hw.trans (congrArg some hgo)⟩
  | _ => simp_all

/-- For sync(i) the generated case reaches the return block silently. -/
private theorem sync_return (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags)
    {cv : VarId} {s : UInt32} {n : Nat}
    (hw : W fr.block = some { c with ctl := .plan cv s (.ret as) })
    (hcv : evalAtom fr.env (.var cv) = some (.ctx .sync n)) :
    SimRel cx ke T W eid ({ st with ctl := .ret evs }, tr)
      (tK (kprog cx es) h (single st.store fr, tr)) := by
  obtain ⟨b, hb, himpl⟩ := S.lowered.blocks _ _ hw
  obtain ⟨hss, i, go, t, chk, hed, hi, ⟨bg, hg, hps⟩, hgo⟩ := impl_plan_ret himpl rfl
  have hi' : ∀ z ∈ [i], z ∉ c.live := by simpa [Cfg.live, hc, SCtl.vars, SPlanNext.vars] using hi
  have hib : #[i] ∈ b.edge.armBinds.toList := by simp [hed, Edge.armBinds]
  obtain ⟨Ai, keep⟩ := bind_fresh A (by simp [hc]) hi'
    (fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hib) [.int (Int64.ofNat n)]
  let f : CoreK.Frame :=
    { fr with block := go.toNat, pc := 0, env := Env.bind fr.env [i] [.int (Int64.ofNat n)] }
  have Af : Agrees cx ke T W eid σ st c f vs := { Ai with }
  have hv' : LRel (VAgree (Match.ctx σ st c f)) evs as := LRel.keep keep hv
    (fun z hz => by rw [Cfg.live, List.mem_eraseDups, hc]; exact List.mem_append_right _ hz) ht
  have hw' : W f.block = some c := by rw [← hc] at hgo; exact hgo
  have hblk : fr.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hsz : b.stmts.size = 0 := by simpa using congrArg List.length hss
  rw [tK_quiet (st := single st.store fr) rfl
    (by simp [single, eventK, hblk, hsz, hed]) (by simp [single, waitsK, hblk, hsz, hed])]
  have stepK : step (kprog cx es) (single st.store fr) (h tr) = single st.store f := by
    simp [single, step, hblk, hsz, execEdge, hed, hcv, caseTag, findArm, takeArm, goto, Program.entry,
      A.entry, S.entry, hg, hps, evalAtoms, Env.bind, f]
  rw [stepK]
  exact returned S.lowered Af hc hs hv' ht rfl hw'

private theorem checked_reply (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags) (hpc : fr.pc = 0)
    (hw : W fr.block = some (checkedCfg cx c (.ret as) c)) :
    AfterAsk cx ke T W eid es h (checked cx.p cx.e st (.ret evs), tr) (single st.store fr, tr) := by
  unfold checkedCfg at hw
  unfold checked
  rcases plan_cases A with ⟨hk, he⟩ | ⟨cv, s, n, hk, ⟨he, hcv⟩ | ⟨he, hcv⟩⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inl (returned S.lowered A hc hs hv ht hpc hw)
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inr ⟨Prod.ext hs.symm rfl, rfl, sync_return S A hc hs hv ht hw hcv⟩
  · simp only [hk] at hw
    simp only [he]
    have kont := A.kont
    simp only [KontOk, hc] at kont
    refine Or.inl ⟨rfl, hs, rfl, fun _ =>
      ⟨{ c with ctl := .plan cv s (.ret as) }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with kont := kont }
            code := Or.inl (at_target S.lowered hw hpc)
            ctl := ⟨rfl, hcv, hv⟩
            wellScoped := by intro _ e; cases e
            todo := fun _ _ h => by cases h
            ctlTags := ht }

/-! ## The request edge -/

-- Computing ownership follows base classes. Changing the entries leaves
-- every step of that search unchanged.
private theorem ownPos_entries (p : Program) (es : Array Entry) :
    { p with entries := es }.ownPos = p.ownPos := by
  have go (n : Nat) : Program.chain.go { p with entries := es } n = Program.chain.go p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext name
      simp only [Program.chain.go, ih]
      rfl
  funext tys
  simp only [Program.ownPos, Program.owns, Program.chain, go]
  rfl

variable {arms : List Arm} {rem : List HoldE} {rest : List (Nat × VarId)} {ids : List UInt64}

private def ReplyArms (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (as : List Atom) (rq : Request) (rest : List (Nat × VarId)) (arms : List Arm) : Prop :=
  arms.length = rq.replies.size ∧
  ∀ ay ∈ arms.zip rq.replies.toList, ArmTo ke T W c.live ay.1 ay.2.tag ay.2.payload.toList
    (replyCfg cx { c with gam := forget c.gam (movedVars c.held (picks as.toArray rq.take)) } rest ay.2)

private theorem op_ask {ss : List Stmt} {ed : Edge} (hi : OpImpl cx ke T W c [] ss ed)
    (hc : c.ctl = .exec (.ask r) l as) :
    ss = [] ∧ ∃ rq rest arms, cx.sig.requests[r.toNat]? = some rq ∧ takeS c.held as rq.take.toList = some rest ∧
      ReplyArms cx ke T W c as rq rest arms ∧ ed = .ask (opRef rq.name r) as.toArray l arms.toArray := by
  cases hi with
  | ask he hr ht hl ha _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, hr, ht, ⟨hl, ha⟩, rfl⟩
  | _ => simp_all

private theorem answered (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (hc : c.ctl = .exec (.ask r) l as) (hb : ke.blocks[fr.block]? = some blk)
    (hed : blk.edge = .ask (opRef rq.name r) as.toArray l arms.toArray)
    (hr : cx.sig.requests[r.toNat]? = some rq) (ha : ReplyArms cx ke T W c as rq rest arms)
    (ht : takeAt st.held evs rq.take.toList = some rem) (sub : rem.Sublist st.held)
    (rel : LRel (HoldRel σ) rem rest) (hp : ids.Perm (rem.flatMap (·.val.tokens)))
    {idx : Nat} (hy : rq.replies[idx]? = some y) (hlen : vals.length = y.payload.size) :
    ∃ arm f, findArm arms.toArray y.tag = some arm ∧
      takeArm (kprog cx es) { fr with held := ids } arm vals
        (pickTokens vals ((kprog cx es).ownPos y.payload)) = .ok f ∧
      AfterAsk cx ke T W eid es h (execE cx.p cx.e st (.reply idx vals store) (.ask r) evs, tr)
        (single store f, tr) := by
  obtain ⟨hn, hkind⟩ := reply_facts S.sigma hr hy
  let retired := movedVars c.held (picks as.toArray rq.take)
  let cb := replyCfg cx { c with gam := forget c.gam retired } rest
  obtain ⟨arm, hm, hfind, harm⟩ := find_reply
    (R := fun a y => ArmTo ke T W c.live a y.tag y.payload.toList (cb y))
    (arms := arms) hn (by simpa using ha.1)
    (fun ay hay => by
      have h := ha.2 ay hay
      exact ⟨by obtain ⟨_, _, tag, _⟩ := h; exact tag, h⟩)
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy))
  obtain ⟨fparams, f, htake, hpc, hw, Af, he, hnd, hf, hty⟩ := reply_arm S A hc hb
    (by simp [hed, Edge.armBinds]; exact ⟨arm, hm, rfl⟩)
    (by simp [hed, Edge.targets]; exact ⟨arm, hm, rfl⟩)
    harm hlen ids (pickTokens vals (cx.sig.ownPos y.payload))
  rw [ownPos_entries]
  refine ⟨arm, _, hfind, htake, ?_⟩
  obtain ⟨At, live⟩ := after_take Af hc sub rel hp store
  have hr' : cx.p.sigma.requests[r.toNat]? = some rq := hr
  simp only [execE, hr', ht, hy]
  cases hk : y.kind with
  | normal =>
    obtain ⟨σ', Ag, hv, tags⟩ := acquire_agrees At rfl he hnd
      (fun z hz hm => hf z hz (live z hm)) hlen hty retired
    simp only [cb, replyCfg, hk] at hw
    exact checked_reply S Ag rfl hs hv tags hpc hw
  | fault | stop =>
    obtain ⟨hsz, hno⟩ := hkind (by simp [hk])
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hsz)
    simp only [cb, replyCfg, hk] at hw
    simp only [hno, pickTokens, Array.toList_empty, List.flatMap_nil, List.append_nil]
    exact Or.inl (exit_reply S At hs (by simp) he hpc hw)

private theorem ask_step (S : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (he : st.ctl = .exec (.ask r) evs) (hc : c.ctl = .exec (.ask r) l as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c [] (blk.stmts.toList.drop fr.pc) blk.edge)
    (hpre : failedPre cx.p st (.ask r) evs = none) :
    SimOne cx ke T W eid es h (st, tr) (single st.store fr, tr) := by
  obtain ⟨hss, rq, rest, arms, hr, ht, ha, hed⟩ := op_ask hi hc
  have hv := M.ctl
  rw [he, hc] at hv
  have hag : LRel (VAgree (Match.ctx σ st c fr)) evs as := hv.2
  have hvals : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hag
  obtain ⟨rem, htE, sub, rel, hp⟩ := take_results M.toAgrees hag (List.Sublist.refl _) M.held ht
  obtain ⟨ids, htK, perm⟩ := eraseAll_perm (l := pickTokens (evs.map EV.v) rq.take) (M.ledger.trans hp)
  have hrE : cx.p.sigma.requests[r.toNat]? = some rq := hr
  have hall : rq.pres.all (·.holds (kprog cx es) st.store (evs.map EV.v)) = true := by
    change rq.pres.all (·.holds cx.p.sigma st.store (evs.map EV.v)) = true
    simpa [failedPre, hrE] using hpre
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
  have hpc : ¬fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hev : eventK (kprog cx es) (single st.store fr) = some (.ask r (evs.map EV.v)) := by
    simp [single, eventK, hblk, hpc, hed, hvals, opRef]
  have hw : waitsK (kprog cx es) (single st.store fr) = true := by
    simp [single, waitsK, hblk, hpc, hed]
  let pending := tr ++ [Event.ask r (evs.map EV.v)]
  apply sim_ask rfl
  suffices both : ∀ tr', AfterAsk cx ke T W eid es h (execE cx.p cx.e st (h pending) (.ask r) evs, tr')
      (execEdge (kprog cx es) (single st.store fr) fr [] (h pending), tr') by
    have hstep (inp : Input) : step (kprog cx es) (single st.store fr) inp =
        execEdge (kprog cx es) (single st.store fr) fr [] inp := by simp [step, single, hblk, hpc]
    have hrun : (single st.store fr).status = .run := rfl
    simp [tE, tK, tstep, traced, hs, hrun, he, eventE, waitsE, hev, hw, hstep, stepE, hpre]
    exact both _
  intro tr'
  have host := S.host pending r (evs.map EV.v) (by simp [pending])
  generalize h pending = inp at host ⊢
  simp only [execEdge, hblk, hed, opRef, single, hvals, hr, hall, htK,
    Bool.not_true, Bool.false_eq_true, ite_false]
  cases inp with
  | none =>
    simp only [execE, hrE, htE]
    exact Or.inl ⟨rfl, hs, rfl, fun _ => ⟨c, fr, rfl, Or.inl ⟨σ, vs, M⟩⟩⟩
  | resume | stop =>
    simp only [execE, hrE, htE]
    exact Or.inl ⟨rfl, rfl, rfl, fun h => by cases h⟩
  | reply idx vals store =>
    obtain ⟨y, hy, hlen⟩ := host
    simp only [hr, Option.bind_some] at hy
    obtain ⟨arm, f, hf, htake, hrel⟩ :=
      answered (tr := tr') (store := store) S M.toAgrees hs hc hb hed hr ha htE sub rel perm hy hlen
    simp only [hy, hf, htake]
    exact hrel

/-! ## The precondition checks -/

private theorem inst_vars {env : Env} (he : evalAtoms env as = some vals) (pr : Pre) :
    (pr.inst as.toArray).vars.all (fun z => (env.get z).isSome) = true := by
  let atom : PArg → Atom
    | .arg i => as.toArray[i]?.getD (.lit .none)
    | .lit l => .lit l
  have get (a : PArg) (z : VarId) (ha : atom a = .var z) : (env.get z).isSome = true := by
    cases a with
    | lit => contradiction
    | arg i =>
      obtain ⟨hl, hg⟩ := evalAtoms_spec he
      simp only [atom, List.getElem?_toArray] at ha
      cases hi : as[i]? with
      | none => simp [hi] at ha
      | some b =>
        simp only [hi, Option.getD_some] at ha
        subst b
        obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hi
        have hv := hg i hlt (by omega)
        rw [e] at hv
        exact Option.isSome_iff_exists.mpr ⟨_, hv⟩
  apply List.all_eq_true.mpr
  intro z hz
  rw [Fact.vars, List.mem_flatMap] at hz
  obtain ⟨a, hm, hz⟩ := hz
  simp only [Pre.inst, List.toList_toArray, List.mem_map] at hm
  obtain ⟨leaf, _, rfl⟩ := hm
  cases leaf with
  | val a =>
    change z ∈ (match CArg.ofAtom (atom a) with
      | .var x => [x]
      | .read _ ls => atomVars ls.toList
      | _ => []) at hz
    cases ha : atom a with
    | lit => simp [ha, CArg.ofAtom] at hz
    | var x =>
      simp [ha, CArg.ofAtom] at hz
      exact get a z (hz.symm ▸ ha)
  | read s ls =>
    change z ∈ atomVars (ls.map atom).toArray.toList at hz
    rw [mem_atomVars, List.toList_toArray, List.mem_map] at hz
    obtain ⟨a, _, ha⟩ := hz
    exact get a z ha

private theorem prepend_quiet {x : State × List Event} {f : CoreK.Frame}
    (hstep : tK (kprog cx es) h (single store fr, tr) = (single store f, tr))
    (next : SimOne cx ke T W eid es h x (single store f, tr)) :
    SimOne cx ke T W eid es h x (single store fr, tr) := by
  right
  rcases next with ⟨hr, _⟩ | ⟨k, hr, ho⟩
  · refine ⟨0, by simpa only [iter, hstep] using hr, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨Or.inl rfl, fun _ => rfl⟩
  · refine ⟨k + 1, ?_, ?_⟩
    · rw [iter, hstep]
      exact hr
    · intro i hi
      cases i with
      | zero => exact ⟨Or.inl rfl, fun _ => rfl⟩
      | succ i =>
        rw [iter, hstep]
        exact ho i (Nat.le_of_succ_le_succ hi)

private def checkArms (good bad : BlockId) : Array Arm :=
  #[{ tag := "false", binds := #[], target := { block := bad, args := #[] } },
    { tag := "true", binds := #[], target := { block := good, args := #[] } }]

private theorem check_case {s : CoreK.State} {p : Program} {ok : VarId} {good bad : BlockId} {b : Bool} {dest : Block}
    (hr : s.status = .run) (hs : s.stack = [fr]) (hb : fr.blk p = blk)
    (hend : blk.stmts.toList.drop fr.pc = [])
    (hedge : blk.edge = .case (.var ok) (checkArms good bad))
    (hv : fr.env.get ok = some (.bool b))
    (hdest : (p.entry fr.entry).blocks[(if b then good else bad).toNat]? = some dest) :
    tK p h (s, tr) = ({ s with stack := [{ fr with block := (if b then good else bad).toNat, pc := 0 }] }, tr) := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  have hfind : findArm (checkArms good bad) (if b then "true" else "false") =
      some { tag := if b then "true" else "false", binds := #[],
             target := { block := if b then good else bad, args := #[] } } := by
    cases b <;> rfl
  rw [tK_quiet hr (by simp [eventK, hr, hs, hb, hn, hedge]) (by simp [waitsK, hr, hs, hb, hn, hedge])]
  simp [step, hr, hs, hb, hn, execEdge, hedge, evalAtom, hv, caseTag, hfind, takeArm, goto, hdest,
    evalAtoms, Env.bind_nil_right]

private theorem check_steps (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec (.ask r) l as) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (htags : ∀ v ∈ evs, v.Below st.tags) (hb : ke.blocks[fr.block]? = some blk)
    {pr : Pre} {ok : VarId} {good bad : BlockId} {dest err : Block}
    (hss : blk.stmts.toList.drop fr.pc = [.check ok (cx.sig.findTy .bool) (pr.inst as.toArray)])
    (hedge : blk.edge = .case (.var ok) (checkArms good bad)) (hfresh : ok ∉ c.live)
    (hgood : ke.blocks[good.toNat]? = some dest) (hbad : ke.blocks[bad.toNat]? = some err) :
    ∃ f₁ f₂, tK (kprog cx es) h (single st.store fr, tr) = (single st.store f₁, tr) ∧
      tK (kprog cx es) h (single st.store f₁, tr) = (single st.store f₂, tr) ∧
      f₂.block = (if pr.holds cx.p.sigma st.store (evs.map EV.v) then good else bad).toNat ∧
      f₂.pc = 0 ∧ Agrees cx ke T W eid σ st c f₂ vs ∧ LRel (VAgree (Match.ctx σ st c f₂)) evs as := by
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  obtain ⟨hpc, hstmt, hend⟩ := stmt_at hss
  have hm : Stmt.check ok (cx.sig.findTy .bool) (pr.inst as.toArray) ∈ blk.stmts.toList :=
    hstmt ▸ Array.getElem_mem_toList hpc
  have hbound : ok.toNat < fr.env.size := by
    rw [A.envSize]; exact (S.lowered.binds _ _ hb).2.1 _ hm
  let b := pr.holds cx.p.sigma st.store (evs.map EV.v)
  let fr1 : CoreK.Frame := { fr with pc := fr.pc + 1, env := Env.bind fr.env [ok] [.bool b] }
  let fr2 : CoreK.Frame := { fr1 with block := (if b then good else bad).toNat, pc := 0 }
  have hev : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
  have ht : (pr.inst as.toArray).test (kprog cx es) st.store fr.env = b :=
    Pre.test_inst (as := as.toArray) hev pr (kprog cx es) _
  have hf : ∀ z ∈ [ok], z ∉ c.live := by simpa using hfresh
  obtain ⟨Af, keep⟩ := bind_fresh A (by simp [hc]) hf (by
    intro b0 h0 z hz
    obtain rfl := List.mem_singleton.mp hz
    exact (S.lowered.inputs _ _ _ hb h0).2.2.1 _ hm) [.bool b]
  refine ⟨fr1, fr2, ?_, ?_, rfl, rfl, { Af with }, LRel.keep keep hv ?_ htags⟩
  · rw [tK_quiet (st := single st.store fr) rfl
      (by simp only [single, eventK, hblk, hpc, dite_true, hstmt]) (by simp [single, waitsK, hblk, hpc])]
    simp only [single, step, hblk, hpc, dite_true, hstmt]
    simp [execStmt, inst_vars hev, ht, fr1]
  · refine check_case (s := single st.store fr1) (fr := fr1) (b := b)
      (dest := if b then dest else err) rfl rfl hblk hend hedge ?_ ?_
    · simp [fr1, Env.bind_one, Env.get_set_eq hbound]
    · simp [Program.entry, fr1, A.entry, S.entry]
      cases b
      · exact hbad
      · exact hgood
  · intro z hz
    rw [Cfg.live, List.mem_eraseDups, hc]
    exact List.mem_append_right _ hz

private theorem failed_check (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (he : st.ctl = .exec (.ask r) evs) (hc : c.ctl = .exec (.ask r) l as)
    {pr : Pre} {err : UInt32} (hp : failedPre cx.p st (.ask r) evs = some pr)
    (hr : cx.p.failOf pr.fault = some err) (hpc : fr.pc = 0)
    (hw : W fr.block = some { c with ctl := .exec (.ask err) l [.lit (.loc l)] }) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) (single st.store fr, tr) := by
  rw [tE_quiet hs (by simp [eventE, hs, he, hp]) (by simp [waitsE, hs, he, hp])]
  simp only [stepE, hs, he, hp, CoreE.raise, hr]
  refine ⟨rfl, rfl, rfl, fun _ =>
    ⟨{ c with ctl := .exec (.ask err) l [.lit (.loc l)] }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  have hk := A.kont
  simp only [KontOk, hc] at hk
  exact { toAgrees := { A with kont := hk }
          code := Or.inl (at_target S.lowered hw hpc)
          ctl := ⟨rfl, .cons ⟨rfl, by simp [ValRel]⟩ .nil⟩
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := by simp [Ctl.evs, EV.Below] }

/-- The initial frame has its original code. Every successful check enters
the next block at pc zero, so when the checks run out its ask is at the end
of the statement list, as required by WaitAt. -/
private theorem check_chain (S : Setting cx ke T W eid es h)
    (hs : st.status = .run) (he : st.ctl = .exec (.ask r) evs) (hc : c.ctl = .exec (.ask r) l as)
    (htags : ∀ v ∈ evs, v.Below st.tags) (pres : List Pre)
    (hp : failedPre cx.p st (.ask r) evs = pres.find? (!·.holds cx.p.sigma st.store (evs.map EV.v)))
    (A : Agrees cx ke T W eid σ st c fr vs) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (hb : ke.blocks[fr.block]? = some blk) (here : CodeAt cx ke T W st.store c fr ∨ fr.pc = 0)
    (hi : OpImpl cx ke T W c ((pres.map fun pr => (pr.inst as.toArray, pr.fault)).filter (!·.1.ground))
      (blk.stmts.toList.drop fr.pc) blk.edge) :
    SimOne cx ke T W eid es h (st, tr) (single st.store fr, tr) := by
  induction pres generalizing fr blk with
  | nil =>
    change failedPre cx.p st (.ask r) evs = none at hp
    change OpImpl cx ke T W c [] _ _ at hi
    have code : CodeAt cx ke T W st.store c fr := by
      rcases here with hcode | hpc
      · exact hcode
      obtain ⟨hss, rq, _, _, hr, _⟩ := op_ask hi hc
      have hrE : cx.p.sigma.requests[r.toNat]? = some rq := hr
      have hsz := congrArg List.length hss
      refine Or.inr ⟨blk, hb, by simpa [hpc, eq_comm] using hsz, Or.inl
        ⟨r, l, as, rq, evs.map EV.v, hc, hr, by rwa [hss] at hi, evalAtoms_of_lrel hv, ?_⟩⟩
      simpa [failedPre, hrE, LCx.sig] using hp
    exact ask_step S
      { toAgrees := A
        code := code
        ctl := by rw [he, hc]; exact ⟨rfl, hv⟩
        wellScoped := by simp [he]
        todo := by simp [he]
        ctlTags := by rw [he]; exact htags } hs he hc hb hi hp
  | cons pr pres ih =>
    rw [List.find?_cons] at hp
    simp only [List.map_cons, List.filter_cons] at hi
    cases hg : (pr.inst as.toArray).ground with
    | true =>
      have hval : evalAtoms fr.env as.toArray.toList = some (evs.map EV.v) := evalAtoms_of_lrel hv
      have ht : pr.holds cx.p.sigma st.store (evs.map EV.v) = true :=
        (Pre.test_inst hval pr _ _).symm.trans (Fact.ground_holds hg _ _ _)
      simp only [ht, Bool.not_true] at hp
      simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false] at hi
      exact ih hp A hv hb here hi
    | false =>
      simp only [hg, Bool.not_false, ite_true] at hi
      generalize hss : blk.stmts.toList.drop fr.pc = ss, hed : blk.edge = ed at hi
      cases hi with
      | @check _ _ _ _ _ _ _ err ok good bad dest hc' hfail _ _ hfresh _ hgood _ hnext hbad hw =>
        rw [hc] at hc'
        cases hc'
        obtain ⟨b, herr, _⟩ := hbad
        obtain ⟨f₁, f₂, h1, h2, hblock, hpc, Af, hv'⟩ :=
          check_steps (tr := tr) S A hc hv htags hb hss hed hfresh hgood herr
        apply prepend_quiet h1
        cases ht : pr.holds cx.p.sigma st.store (evs.map EV.v) with
        | false =>
          simp only [ht, Bool.not_false] at hp
          simp only [ht, Bool.false_eq_true, ite_false] at hblock
          right
          refine ⟨0, ?_, ?_⟩
          · simp only [iter, h2]
            exact failed_check S Af hs he hc hp hfail hpc (by rw [hblock]; exact hw)
          · intro i hi
            obtain rfl := Nat.eq_zero_of_le_zero hi
            exact ⟨Or.inl rfl, fun _ => rfl⟩
        | true =>
          simp only [ht, Bool.not_true] at hp
          simp only [ht, ite_true] at hblock
          apply prepend_quiet h2
          exact ih hp Af hv' (hblock.symm ▸ hgood) (Or.inr hpc) (by rw [hpc]; exact hnext)

private theorem impl_exec {ss : List Stmt} {ed : Edge} {o : Op}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .exec o l as) :
    OpImpl cx ke T W c (opChecks cx o as) ss ed := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | op hc' hop => rw [hc] at hc'; cases hc'; exact hop
  | _ => simp_all

theorem p20 : AskGoal := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨ks, tr'⟩ S ⟨htr, hst, hsto, hm⟩ hs ⟨r, evs, he⟩
  simp only at htr hst hsto hm hs he
  subst tr'
  obtain ⟨c, fr, hstack, hm⟩ := hm hs
  have hks : ks = single st.store fr := by
    rw [hsto, single, ← hstack, ← hs, hst]
  rw [hks]
  rcases hm with ⟨σ, vs, M⟩ | E
  case inr =>
    obtain ⟨_, _, _, _, _, _, hnext, _⟩ := E.next
    rw [he] at hnext
    cases hnext
  obtain ⟨l, as, hc, hv⟩ : ∃ l as, c.ctl = .exec (.ask r) l as ∧
      LRel (VAgree (Match.ctx σ st c fr)) evs as := by
    have rel := M.ctl
    rw [he] at rel
    cases e : c.ctl <;> rw [e] at rel <;> simp [CtlRel] at rel
    obtain ⟨rfl, hv⟩ := rel
    exact ⟨_, _, rfl, hv⟩
  rcases M.code with ⟨blk, hb, hi⟩ | ⟨blk, hb, hpc, wait⟩
  · have ht := M.ctlTags
    rw [he] at ht
    exact check_chain S hs he hc ht ((cx.sig.requests[r.toNat]?).map Request.pres |>.getD [])
      rfl M.toAgrees hv hb (Or.inl M.code) (impl_exec hi hc)
  · rcases wait with ⟨_, _, _, rq, vals, hc', hr, hi, hev, hp⟩ | ⟨_, _, _, _, _, _, _, _, _, hc', _⟩
    · rw [hc] at hc'
      cases hc'
      have hvals : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
      rw [hvals] at hev
      cases hev
      apply ask_step S M hs he hc hb
      · rw [List.drop_eq_nil_iff.mpr (by simp [hpc])]
        exact hi
      · simpa [failedPre, ← show cx.sig = cx.p.sigma from rfl, hr] using hp
    · rw [hc] at hc'
      cases hc'

end CoreE.Problems
