/-
Theorem 2, step 3: jumps to a merge block. Where Core-E returns from inside
a `case` to what follows it, Core-K first jumps to the case's merge block,
alone, with no event; a value returning to a `join` frame jumps to the
`join`'s merge block.
-/
import CoreE.Proof.Case

namespace CoreE
open CoreK

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {c co : Cfg} {sE : State} {fr : CoreK.Frame} {σ : Nat → VarId} {vs : List EVar}
  {b : BlockId} {live0 as args : List Atom} {ps V : List VarId}

/-- Where the merge block reads an atom of the arriving frame. Only held
atoms need a unique destination, but every destination has a unique source. -/
private inductive MergeAtom (V : List VarId) (args : List Atom) (ps : List VarId) : Atom → Atom → Prop
  | keep {a : Atom} : (∀ z, a = .var z → z ∈ V) → MergeAtom V args ps a a
  | param {a : Atom} {y : VarId} : (a, y) ∈ args.zip ps → MergeAtom V args ps a (.var y)

private theorem merge_source (fresh : ∀ y ∈ ps, y ∉ V) (nd : ps.Nodup) {a a' d : Atom}
    (h : MergeAtom V args ps a d) (h' : MergeAtom V args ps a' d) : a = a' := by
  cases h with
  | keep hk =>
    cases h' with
    | keep => rfl
    | param hp => exact absurd (hk _ rfl) (fresh _ (List.of_mem_zip hp).2)
  | param hp =>
    cases h' with
    | keep hk => exact absurd (hk _ rfl) (fresh _ (List.of_mem_zip hp).2)
    | param hp' =>
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hp'
      rw [List.getElem_zip, Prod.mk.injEq] at ei ej
      have e := nd.eq_of_getElem_eq _ _ (ei.2.trans ej.2.symm)
      subst j
      exact ei.1.symm.trans ej.1

private theorem merge_eval {env : Env} {ws : List Value} (he : evalAtoms env args = some ws)
    (bound : ∀ y ∈ ps, y.toNat < env.size) (fresh : ∀ y ∈ ps, y ∉ V) (nd : ps.Nodup)
    {a d : Atom} (h : MergeAtom V args ps a d) :
    evalAtom (env.bind ps ws) d = evalAtom env a := by
  cases h with
  | keep hk => exact evalAtom_bind_not_mem fun z hz hm => fresh z hm (hk z hz)
  | param hp =>
    obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, Prod.mk.injEq] at ei
    obtain ⟨hlen, hval⟩ := evalAtoms_spec he
    simp only [List.length_zip, Nat.lt_min] at hi
    have hw : i < ws.length := hlen.symm ▸ hi.1
    rw [← ei.1, ← ei.2, evalAtom, hval i hi.1 hw]
    exact Env.get_bind_at hi.2 hw bound fun _ hj => nd.eq_of_getElem_eq hj hi.2

private theorem mapM_mem {α β : Type} {l : List α} {f : α → Option β} (h : l.mapM f ≠ none)
    {a : α} (ha : a ∈ l) : f a ≠ none := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.mapM_cons] at h
    cases hb : f b with
    | none => simp [hb] at h
    | some v =>
      rcases List.mem_cons.mp ha with rfl | hm
      · simp [hb]
      · exact ih (fun e => by simp [hb, e] at h) hm

private theorem held_position {held : List (Nat × VarId)} {owned : VarId → Bool} {x : VarId}
    (hp : holdPositions held (outLive owned held live0) args ≠ none)
    (hx : held.any (·.2 == x) = true) :
    (x ∈ atomVars live0 ∧ .var x ∉ args) ∨
    (x ∉ atomVars live0 ∧ args.count (.var x) = 1) := by
  obtain ⟨⟨l, z⟩, hm, hz⟩ := List.any_eq_true.mp hx
  simp only [beq_iff_eq] at hz
  subst z
  unfold holdPositions at hp
  have h := mapM_mem hp hm
  simp only [← List.count_eq_length_filter] at h
  split at h
  · rename_i test
    simpa [outLive, hx, mem_atomVars, List.count_eq_zero] using test
  · contradiction

private theorem lookup_of_unique {l : List (Atom × VarId)} {a : Atom} {y : VarId}
    (hc : (l.map Prod.fst).count a = 1) (hm : (a, y) ∈ l) : l.lookup a = some y := by
  induction l with
  | nil => cases hm
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    rcases List.mem_cons.mp hm with h | ht
    · rw [← h, List.lookup_cons_self]
    · by_cases e : a = k
      · have ha : a ∈ l.map Prod.fst := List.mem_map_of_mem ht
        have hpos := List.count_pos_iff.mpr ha
        simp [← e] at hc
        omega
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr e]
        exact ih (by simpa [List.count_cons, Ne.symm e] using hc) ht

private def moved (args : List Atom) (ps : List VarId) (x : VarId) : VarId :=
  ((args.zip ps).lookup (.var x)).getD x

private theorem merge_held {held : List (Nat × VarId)} {owned : VarId → Bool} {x : VarId}
    (hp : holdPositions held (outLive owned held live0) args ≠ none)
    (hlen : ps.length = args.length) (hx : held.any (·.2 == x) = true) :
    MergeAtom (atomVars live0) args ps (.var x) (.var (moved args ps x)) ∧
      ∀ d, MergeAtom (atomVars live0) args ps (.var x) d → d = .var (moved args ps x) := by
  rcases held_position hp hx with ⟨hl, ha⟩ | ⟨hl, hc⟩
  · have hn : (args.zip ps).lookup (.var x) = none := by
      apply List.lookup_eq_none_iff.mpr
      rintro ⟨a, y⟩ hm
      exact bne_iff_ne.mpr fun e => ha (e.symm ▸ (List.of_mem_zip hm).1)
    simp only [moved, hn, Option.getD_none]
    refine ⟨.keep (by simpa using hl), fun d hd => ?_⟩
    cases hd with
    | keep => rfl
    | param h => exact absurd (List.of_mem_zip h).1 ha
  · rw [← List.map_fst_zip (Nat.le_of_eq hlen.symm)] at hc
    have hm := List.count_pos_iff.mp (show 0 < (List.map Prod.fst (args.zip ps)).count (.var x) by omega)
    obtain ⟨⟨a, y⟩, hy, he⟩ := List.mem_map.mp hm
    change a = .var x at he
    subst a
    constructor
    · rw [moved, lookup_of_unique hc hy, Option.getD_some]
      exact .param hy
    · intro d hd
      cases hd with
      | keep h => exact absurd (h _ rfl) hl
      | param h => rw [moved, lookup_of_unique hc h, Option.getD_some]

private theorem merge_type (ht : VarsTyped T args (ps.map T)) {x y : VarId}
    (h : MergeAtom V args ps (.var x) (.var y)) : T x = T y := by
  cases h with
  | keep => rfl
  | param hp =>
    refine ht.2 (.var x, T y) ?_ x rfl
    rw [List.zip_map_right]
    exact List.mem_map_of_mem hp

private theorem merge_values {owned : VarId → Bool} {ws : List Value} {fr' : CoreK.Frame}
    (M : Agrees cx ke T W eid σ sE c fr vs) (hco : co.held = outHeld c.held args ps)
    (hp : holdPositions c.held (outLive owned c.held live0) args ≠ none)
    (hlen : ps.length = args.length) (fresh : ∀ y ∈ ps, y ∉ atomVars live0) (nd : ps.Nodup)
    (ht : VarsTyped T args (ps.map T)) (he : evalAtoms fr.env args = some ws)
    (bound : ∀ y ∈ ps, y.toNat < fr.env.size) (henv : fr'.env = fr.env.bind ps ws) :
    let σ' := moved args ps ∘ σ
    LRel (HoldRel σ') sE.held co.held ∧ Distinct σ' sE.held ∧
    (∀ h ∈ sE.held, evalAtom fr'.env (.var (σ' h.tag)) = some h.val ∧ T (σ' h.tag) = h.ty) ∧
    ∀ ev a d, MergeAtom (atomVars live0) args ps a d →
      VAgree (Match.ctx σ sE c fr) ev a → VAgree (Match.ctx σ' sE co fr') ev d := by
  intro σ'
  have hr : LRel (HoldRel σ') sE.held co.held := by
    rw [hco, outHeld, ← List.map_id (l := sE.held)]
    refine LRel.map (fun h s hs => ⟨hs.1, ?_⟩) M.held
    exact congrArg (moved args ps) hs.2
  have dest (t : Nat) (hm : sE.held.any (·.tag == t) = true) :=
    merge_held hp hlen (LRel.any_tag M.held hm)
  have image (h : HoldE) (hh : h ∈ sE.held) :
      MergeAtom (atomVars live0) args ps (.var (σ h.tag)) (.var (σ' h.tag)) :=
    (dest h.tag (List.any_eq_true.mpr ⟨h, hh, by simp⟩)).1
  have read (a d : Atom) (had : MergeAtom (atomVars live0) args ps a d) :
      evalAtom fr'.env d = evalAtom fr.env a := by
    rw [henv, merge_eval he bound fresh nd had]
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro h hh h' hh' e
    have hi := image h hh
    rw [e] at hi
    exact M.distinct h hh h' hh' (Atom.var.inj (merge_source fresh nd hi (image h' hh')))
  · intro h hh
    have hi := image h hh
    rw [read _ _ hi, ← merge_type ht hi]
    exact M.vals h hh
  · intro ev a d had hv
    refine ⟨(read _ _ had).trans hv.1, ?_, ?_⟩
    · intro t ht hm
      have ha : a = .var (σ t) := hv.2.1 t ht hm
      rw [ha] at had
      exact (dest t hm).2 d had
    · intro y hd hm
      subst d
      obtain ⟨h, hh, e⟩ := LRel.any_var hr hm
      have hi := image h hh
      rw [e] at hi
      have ha := merge_source fresh nd had hi
      have hm' := LRel.any_tag (t := h.tag) M.held (List.any_eq_true.mpr ⟨h, hh, by simp⟩)
      obtain ⟨t, ht, hs, hlive⟩ := hv.2.2 _ ha hm'
      exact ⟨t, ht, (congrArg (moved args ps) hs).trans e, hlive⟩

private theorem eval_out (M : Agrees cx ke T W eid σ sE c fr vs) {evs : List EV}
    (ha : LRel (VAgree (Match.ctx σ sE c fr)) evs as) (live : List Atom) :
    ∃ ws, evalAtoms fr.env (outArgs c.held live as) = some ws := by
  suffices h : ∀ a ∈ outArgs c.held live as, ∃ w, evalAtom fr.env a = some w from
    evalAtoms_of_get fun _ hi => h _ (List.getElem_mem hi)
  intro a hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    obtain ⟨hlen, hval⟩ := evalAtoms_spec (evalAtoms_of_lrel ha)
    exact ⟨_, hval i hi (hlen.symm ▸ hi)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have hheld := (List.mem_filter.mp hx).1
    rw [← LRel.vars M.held] at hheld
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hheld
    obtain ⟨held, hh, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, (M.vals held hh).1⟩

private theorem merge_results {x x' : CoreE.Ctx} {evs : List EV} {extra : List Atom}
    (ha : LRel (VAgree x) evs as) (hlen : ps.length = (as ++ extra).length)
    (h : ∀ ev a y, (a, y) ∈ (as ++ extra).zip ps → VAgree x ev a → VAgree x' ev (.var y)) :
    LRel (VAgree x') evs ((ps.take as.length).map Atom.var) := by
  induction ha generalizing ps with
  | nil => exact .nil
  | @cons ev a es as hv _ ih =>
    cases ps with
    | nil => simp at hlen
    | cons y ps =>
      refine .cons (h ev a y (List.mem_cons_self ..) hv) (ih (by simpa using hlen) ?_)
      exact fun e a' z hm => h e a' z (List.mem_cons_of_mem _ hm)

private theorem merge_kont {x x' : CoreE.Ctx} {k : List CoreE.Frame} {js : List JInfo} {n : Nat}
    (hk : KontRel cx ke T W x k [.out b live0] js vs) (hn : ∀ defs k', k ≠ .join defs :: k')
    (hw : W b.toNat = some co) (keep : Keeps x x' (atomVars live0) n vs)
    (tags : ∀ f ∈ k, ∀ ev ∈ f.evs, ev.Below n) :
    Agree x' co.gam vs ∧ depth k = co.lvl ∧ KontRel cx ke T W x' k co.sk co.joins vs ∧ co.joins = js := by
  cases hk with
  | @frame f _ _ _ _ _ _ hf => cases f <;> simp [FrameRel] at hf
  | outJoin => exact absurd rfl (hn _ _)
  | outCase hl hbase hkr hag hd =>
    obtain ⟨⟨ks, hgam⟩, hj, hlvl, hsk⟩ := hbase co hw
    rw [hl, atomVars_map_var] at keep
    rw [hgam, hj, hlvl, hsk]
    exact ⟨agree_forget (Agree.keep keep hag (fun _ hv => hv) (fun _ _ _ hz => mem_live_gam hz)) ks,
      hd, KontRel.keep keep hkr (fun _ hz => mem_live_sk hz) (fun _ hv => hv) tags, rfl⟩

private theorem impl_out {ss : List Stmt} {ed : Edge} (hi : Impl cx ke T W c ss ed)
    (hc : c.ctl = .ret as) (hsk : c.sk = [.out b live0]) :
    ss = [] ∧ ∃ co ps live, live = outLive (fun y => cx.sig.owns (T y)) c.held live0 ∧
      ed = .jump { block := b, args := (outArgs c.held live as).toArray } ∧
      W b.toNat = some co ∧ Params ke T b.toNat ps ∧ ps.length = (outArgs c.held live as).length ∧
      holdPositions c.held live (outArgs c.held live as) ≠ none ∧
      co.ctl = .ret ((ps.take as.length).map .var) ∧ co.held = outHeld c.held (outArgs c.held live as) ps ∧
      (∀ y ∈ ps, y ∉ atomVars live0) ∧ ps.Nodup ∧ VarsTyped T (outArgs c.held live as) (ps.map T) := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | out he hk hl hw hp hlen hpos ho hh hf nd ht =>
    rw [hc] at he
    rw [hsk] at hk
    cases he
    cases hk
    exact ⟨rfl, _, _, _, hl, rfl, hw, hp, hlen, hpos, ho, hh, hf, nd, ht⟩
  | _ => simp_all

/-- Where Core-E returns from inside a `case` to what follows it, Core-K
first jumps to the case's merge block, alone, with no event. -/
theorem step_merge :
    ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
      (h : THost) (σ : Nat → VarId) (sE : State) (c : Cfg) (fr : CoreK.Frame) (vs : List EVar)
      (st : CoreK.State) (tr : List Event) (as : List Atom) (b : BlockId) (live0 : List Atom),
      Setting cx ke T W eid es h → Match cx ke T W eid σ sE c fr vs → st.stack = [fr] → st.status = .run →
      sE.status = .run → c.ctl = .ret as → c.sk = [.out b live0] → (∀ defs k, sE.kont ≠ .join defs :: k) →
      ∃ σ' c' fr' vs', tK (kprog cx es) h (st, tr) = ({ st with stack := [fr'] }, tr) ∧
        Match cx ke T W eid σ' sE c' fr' vs' := by
  intro cx ke T W eid es h σ sE c fr vs st tr as b live0 H M hs hr _ hc hsk hn
  obtain ⟨evs, hret, ha⟩ : ∃ evs, sE.ctl = .ret evs ∧ LRel (VAgree (Match.ctx σ sE c fr)) evs as := by
    have hctl := M.ctl
    rw [hc] at hctl
    cases he : sE.ctl <;> rw [he] at hctl <;> simp [CtlRel] at hctl
    exact ⟨_, rfl, hctl⟩
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc])
  obtain ⟨hend, co, ps, live, hl, hed, hw, ⟨dest, hd, hps⟩, hlen, hp, ho, hh, fresh, nd, ht⟩ :=
    impl_out hi hc hsk
  obtain ⟨ws, he⟩ := eval_out M.toAgrees ha live
  let args := outArgs c.held live as
  let σ' := moved args ps ∘ σ
  let fr' := { fr with block := b.toNat, pc := 0, env := fr.env.bind ps ws }
  have hkont := M.kont
  simp only [KontOk, hc, hsk] at hkont
  obtain ⟨vk, _, hk⟩ := hkont
  refine ⟨σ', co, fr', vk, ?_, ?_⟩
  · have hentry : (kprog cx es).entry fr.entry = ke := by
      simp [Program.entry, M.entry, H.entry]
    exact quiet_jump hr hs (by simp [CoreK.Frame.blk, hentry, hb]) hend hed
      (by rw [hentry]; exact hd) hps he
  have param (y : VarId) (hy : y ∈ ps) : (y, T y) ∈ dest.params.toList := by
    rw [hps]
    exact List.mem_map_of_mem (f := fun z => (z, T z)) hy
  have bound : ∀ y ∈ ps, y.toNat < fr.env.size := by
    rw [M.envSize]
    exact fun y hy => (H.lowered.binds _ _ hd).1 _ (param y hy)
  change holdPositions c.held live args ≠ none at hp
  rw [hl] at hp
  obtain ⟨held, distinct, vals, agree⟩ :=
    merge_values (fr' := fr') M.toAgrees hh hp hlen fresh nd ht he bound rfl
  have keep : Keeps (Match.ctx σ sE c fr) (Match.ctx σ' sE co fr') (atomVars live0) sE.tags vk :=
    { agree := fun ev a hV _ => agree ev a a (.keep hV)
      envE := fun _ _ => rfl
      envTags := fun v _ ev hv t ht => M.envTags v.toNat ev t hv ht }
  obtain ⟨hgam, hdepth, hkr, hj⟩ := merge_kont hk hn hw keep M.kontTags
  obtain ⟨_, _, _, _, _, hstart⟩ := H.lowered.start
  have hctx := (H.lowered.ctxVar _ _ _ hw hstart).trans (M.ctxStart _ hstart).symm
  refine { entry := M.entry
           agree := hgam
           held := held
           distinct := distinct
           unique := M.unique
           envESize := M.envESize
           todo := M.todo
           vals := vals
           ledger := M.ledger
           tags := M.tags
           envTags := M.envTags
           kontTags := M.kontTags
           envSize := (Env.size_bind fr.env ps ws).trans M.envSize
           depth := hdepth
           kont := by simp only [KontOk, ho]; exact ⟨vk, fun _ hv => hv, hkr⟩
           labels := by rw [hj]; exact M.labels
           runCtx := ?_
           noCtx := fun hnone => M.noCtx (hctx.symm.trans hnone)
           ctxStart := fun _ h0 => H.lowered.ctxVar _ _ _ hw h0
           code := ?_
           ctl := ?_
           wellScoped := by simp [hret]
           ctlTags := M.ctlTags }
  · intro cv hcv
    obtain ⟨⟨blk0, hb0, hin⟩, k, n, hE, hK, hkind⟩ := M.runCtx cv (hctx.symm.trans hcv)
    have hne : b.toNat ≠ 0 := by
      intro e
      rw [e, hstart] at hw
      cases hw
      cases ho
    have hfree : cv ∉ ps := fun hm => (H.lowered.inputs _ _ _ hd hb0).2.1 hne _ (param cv hm) hin
    exact ⟨⟨blk0, hb0, hin⟩, k, n, hE, (Env.get_bind_not_mem hfree).trans hK, hkind⟩
  · obtain ⟨blk', hb', hi'⟩ := H.lowered.blocks _ _ hw
    exact Or.inl ⟨blk', hb', hi'⟩
  · rw [hret, ho]
    exact merge_results ha hlen (fun ev a y hm => agree ev a (.var y) (.param hm))

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {c co : Cfg} {sE : State} {fr : CoreK.Frame} {σ : Nat → VarId} {vs : List EVar}
  {b : BlockId} {live0 as args : List Atom} {ps V : List VarId}

variable {es : Array Entry} {h : THost} {st : CoreK.State} {tr : List Event}
  {evs : List EV} {k : List CoreE.Frame} {x : CoreE.Ctx} {vf vk : List EVar}

private theorem match_ret (M : Match cx ke T W eid σ sE c fr vs) (hret : sE.ctl = .ret evs) :
    ∃ as, c.ctl = .ret as ∧ LRel (VAgree (Match.ctx σ sE c fr)) evs as := by
  have hctl := M.ctl
  rw [hret] at hctl
  cases he : c.ctl <;> rw [he] at hctl <;> simp [CtlRel] at hctl
  exact ⟨_, rfl, hctl⟩

/-- Both kinds of merge resume the continuation of a base configuration.
Keep the agreement with the original context as well, since another merge
may precede the jump that pops the join. -/
private theorem merge_step (H : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ sE c fr vs)
    (hr : st.status = .run) (hs : st.stack = [fr]) (hret : sE.ctl = .ret evs) (base : Cfg)
    (hsk : c.sk = [.out b (base.live.map .var)])
    (hout : ∀ co, W b.toNat = some co → SameBase co base)
    (prev : Keeps x (Match.ctx σ sE c fr) base.live sE.tags vf)
    (hag : Agree x base.gam vf) (hdp : depth k = base.lvl)
    (hk : KontRel cx ke T W x k base.sk base.joins vk) (hsub : ∀ v ∈ vk, v ∈ vf)
    (htags : ∀ f ∈ k, ∀ ev ∈ f.evs, ev.Below sE.tags) (labels : (base.joins.map (·.label)).Nodup) :
    ∃ σ' co fr', tK (kprog cx es) h (st, tr) = ({ st with stack := [fr'] }, tr) ∧
      co.sk = base.sk ∧ co.joins = base.joins ∧
      Keeps x (Match.ctx σ' sE co fr') (base.sk.flatMap SFrame.vars) sE.tags vk ∧
      Match cx ke T W eid σ' { sE with kont := k } co fr' vf := by
  obtain ⟨as, hc, ha⟩ := match_ret M hret
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc])
  obtain ⟨hend, co, ps, live, hl, hed, hw, ⟨dest, hd, hps⟩, hlen, hp, ho, hh, fresh, nd, ht⟩ :=
    impl_out hi hc hsk
  obtain ⟨⟨ks, hgam⟩, hj, hlvl, hsk'⟩ := hout co hw
  obtain ⟨ws, he⟩ := eval_out M.toAgrees ha live
  let args := outArgs c.held live as
  let σ' := moved args ps ∘ σ
  let fr' := { fr with block := b.toNat, pc := 0, env := fr.env.bind ps ws }
  refine ⟨σ', co, fr', ?_, hsk', hj, ?_⟩
  · have hentry : (kprog cx es).entry fr.entry = ke := by
      simp [Program.entry, M.entry, H.entry]
    exact quiet_jump hr hs (by simp [CoreK.Frame.blk, hentry, hb]) hend hed
      (by rw [hentry]; exact hd) hps he
  have param (y : VarId) (hy : y ∈ ps) : (y, T y) ∈ dest.params.toList := by
    rw [hps]
    exact List.mem_map_of_mem (f := fun z => (z, T z)) hy
  have bound : ∀ y ∈ ps, y.toNat < fr.env.size := by
    rw [M.envSize]
    exact fun y hy => (H.lowered.binds _ _ hd).1 _ (param y hy)
  change holdPositions c.held live args ≠ none at hp
  rw [hl] at hp
  obtain ⟨held, distinct, vals, agree⟩ :=
    merge_values (fr' := fr') M.toAgrees hh hp hlen fresh nd ht he bound rfl
  rw [atomVars_map_var] at agree
  have keep : Keeps x (Match.ctx σ' sE co fr') base.live sE.tags vf := prev.trans
    { agree := fun ev a hV _ => agree ev a a (.keep hV)
      envE := fun _ _ => rfl
      envTags := fun v _ ev hv t ht => M.envTags v.toNat ev t hv ht }
  refine ⟨{ agree := fun ev a ha => keep.agree ev a (fun z hz => mem_live_sk (ha z hz))
            envE := fun v hv => keep.envE v (hsub v hv)
            envTags := fun v hv => keep.envTags v (hsub v hv) }, ?_⟩
  obtain ⟨_, _, _, _, _, hstart⟩ := H.lowered.start
  have hctx := (H.lowered.ctxVar _ _ _ hw hstart).trans (M.ctxStart _ hstart).symm
  refine { entry := M.entry
           agree := ?_
           held := held
           distinct := distinct
           unique := M.unique
           envESize := M.envESize
           todo := M.todo
           vals := vals
           ledger := M.ledger
           tags := M.tags
           envTags := M.envTags
           kontTags := htags
           envSize := (Env.size_bind fr.env ps ws).trans M.envSize
           depth := hdp.trans hlvl.symm
           kont := ?_
           labels := by rw [hj]; exact labels
           runCtx := ?_
           noCtx := fun hnone => M.noCtx (hctx.symm.trans hnone)
           ctxStart := fun _ h0 => H.lowered.ctxVar _ _ _ hw h0
           code := ?_
           ctl := ?_
           wellScoped := by simp [hret]
           ctlTags := M.ctlTags }
  · rw [hgam]
    exact agree_forget (Agree.keep keep hag (fun _ hv => hv) (fun _ _ _ hz => mem_live_gam hz)) ks
  · simp only [KontOk, ho, hsk', hj]
    exact ⟨vk, hsub, KontRel.keep keep hk (fun _ hz => mem_live_sk hz) hsub htags⟩
  · intro cv hcv
    obtain ⟨⟨blk0, hb0, hin⟩, k, n, hE, hK, hkind⟩ := M.runCtx cv (hctx.symm.trans hcv)
    have hne : b.toNat ≠ 0 := by
      intro e
      rw [e, hstart] at hw
      cases hw
      cases ho
    have hfree : cv ∉ ps := fun hm => (H.lowered.inputs _ _ _ hd hb0).2.1 hne _ (param cv hm) hin
    exact ⟨⟨blk0, hb0, hin⟩, k, n, hE, (Env.get_bind_not_mem hfree).trans hK, hkind⟩
  · obtain ⟨blk', hb', hi'⟩ := H.lowered.blocks _ _ hw
    exact Or.inl ⟨blk', hb', hi'⟩
  · simp only [hret, ho, CtlRel]
    exact merge_results ha hlen (fun ev a y hm => agree ev a (.var y) (.param hm))

/-- Core-E can already have a join on top while Core-K is still leaving
one or more nested cases. Each outCase consumes one jump without changing
the Core-E stack. The outJoin jump matches the pop. -/
private theorem follow_join {defs : List (Label × List JParam × Expr)} {kE : List CoreE.Frame}
    {sk : List SFrame} {js : List JInfo} (H : Setting cx ke T W eid es h)
    (hret : sE.ctl = .ret evs) (hjoin : sE.kont = .join defs :: k)
    (kr : KontRel cx ke T W x kE sk js vf) (hkE : kE = sE.kont)
    (M : Match cx ke T W eid σ sE c fr vs) (hsk : c.sk = sk) (hj : c.joins = js)
    (prev : Keeps x (Match.ctx σ sE c fr) (sk.flatMap SFrame.vars) sE.tags vf)
    (hr : st.status = .run) (hs : st.stack = [fr]) :
    ∃ n σ' co fr' vs',
      iter (tK (kprog cx es) h) (n + 1) (st, tr) = ({ st with stack := [fr'] }, tr) ∧
      Match cx ke T W eid σ' { sE with kont := k } co fr' vs' ∧
      ∀ i ≤ n, ∃ f, iter (tK (kprog cx es) h) i (st, tr) = ({ st with stack := [f] }, tr) := by
  induction kr generalizing σ c fr vs st with
  | nil => rw [hjoin] at hkE; contradiction
  | @frame f sf _ _ _ _ _ hf =>
    rw [(List.cons.inj (hkE.trans hjoin)).1] at hf
    cases sf <;> simp [FrameRel] at hf
  | @outCase kE b live base vk hl hout hk hag hd ih =>
    subst kE
    rw [hl] at hsk
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SFrame.vars, atomVars_map_var, hl] at prev
    have labels := M.labels
    rw [hj] at labels
    obtain ⟨σ', co, fr', hstep, hsk', hj', keep, M'⟩ :=
      merge_step (tr := tr) H M hr hs hret base hsk hout prev hag hd hk (fun _ hv => hv) M.kontTags labels
    obtain ⟨n, σ'', co', fr'', vs', hsteps, M'', pre⟩ :=
      ih (st := { st with stack := [fr'] }) rfl M' hsk' hj' keep hr rfl
    refine ⟨n + 1, σ'', co', fr'', vs', ?_, M'', ?_⟩
    · rw [iter, hstep]
      exact hsteps
    · intro i hi
      cases i with
      | zero => exact ⟨fr, by rw [iter, ← hs]⟩
      | succ i =>
        rw [iter, hstep]
        exact pre i (Nat.le_of_succ_le_succ hi)
  | @outJoin ds k' b live entry atK plans vj vk ok hk hsub hag hd =>
    have he := (List.cons.inj (hkE.trans hjoin)).2
    subst k'
    rw [ok.live_eq] at hsk
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SFrame.vars, atomVars_map_var, ok.live_eq] at prev
    have labels := M.labels
    rw [hj, List.map_append] at labels
    have tags := M.kontTags
    rw [hjoin] at tags
    obtain ⟨σ', co, fr', hstep, _, _, _, M'⟩ :=
      merge_step (tr := tr) H M hr hs hret _ hsk ok.out prev hag hd hk hsub
        (fun f hf => tags f (List.mem_cons_of_mem _ hf)) (List.nodup_append.mp labels).1
    refine ⟨0, σ', co, fr', vj, hstep, M', ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨fr, by rw [iter, ← hs]⟩

/-- A value returns to a `join` frame: Core-K jumps to its merge block. -/
theorem step_join_pop :
    CaseGoal fun _ st => ∃ vs defs k, st.ctl = .ret vs ∧ st.kont = .join defs :: k := by
  rintro cx ke T W eid es h ⟨sE, tr⟩ ⟨st, tr'⟩ H ⟨htr, hst, hsto, hm⟩ hrun ⟨evs, defs, k, hret, hjoin⟩
  simp only at htr hst hsto hm hrun hret hjoin
  subst tr'
  obtain ⟨c, fr, hs, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | M
  rotate_left
  · obtain ⟨_, _, _, _, _, _, hc, -⟩ := M.next
    rw [hret] at hc
    cases hc
  obtain ⟨_, hc, _⟩ := match_ret M hret
  have kont := M.kont
  simp only [KontOk, hc] at kont
  obtain ⟨vf, _, hk⟩ := kont
  have keep : Keeps (Match.ctx σ sE c fr) (Match.ctx σ sE c fr) (c.sk.flatMap SFrame.vars) sE.tags vf :=
    { agree := fun _ _ _ _ hv => hv
      envE := fun _ _ => rfl
      envTags := fun v _ ev hv t ht => M.envTags v.toNat ev t hv ht }
  obtain ⟨n, σ', co, fr', vs', hsteps, M', pre⟩ :=
    follow_join (tr := tr) H hret hjoin hk rfl M rfl rfl keep (hst.symm.trans hrun) hs
  have he : tE cx.p cx.e h (sE, tr) = ({ sE with kont := k }, tr) := by
    rw [tE_quiet hrun (by simp [eventE, hrun, hret]) (by simp [waitsE, hrun, hret])]
    simp [stepE, hrun, hret, retTo, hjoin]
  right
  rw [he]
  refine ⟨n, ?_, ?_⟩
  · rw [hsteps]
    exact ⟨rfl, hst, hsto, fun _ => ⟨co, fr', rfl, Or.inl ⟨σ', vs', M'⟩⟩⟩
  · intro i hi
    obtain ⟨f, hframe⟩ := pre i hi
    rw [hframe]
    exact ⟨Or.inl rfl, fun _ => rfl⟩

end

end CoreE
