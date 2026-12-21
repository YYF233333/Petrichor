import Problems.Goals

namespace CoreE.Problems
open CoreK

private abbrev EArm := String × List EVar × Expr
private abbrev Tags := List (String × List TyId)

variable {cx : LCx} {c : Cfg} {s t sf : GS} {x : VarId} {arms : List EArm}
  {k : List SFrame} {ps : List VarId} {tys : List TyId} {tags : Tags}

private theorem bind_ok {α β : Type} {m : GenM α} {f : α → GenM β} {b : β}
    (h : (m >>= f) s = .ok (b, t)) :
    ∃ a r, m s = .ok (a, r) ∧ f a r = .ok (b, t) := by
  cases e : m s with
  | error => simp [bind, StateT.bind, e, Except.bind] at h
  | ok p =>
    obtain ⟨a, r⟩ := p
    exact ⟨a, r, rfl, by simpa [bind, StateT.bind, e, Except.bind] using h⟩

private theorem pure_ok {α : Type} {a b : α} (h : (pure a : GenM α) s = .ok (b, t)) :
    a = b ∧ s = t := Prod.mk.inj (Except.ok.inj h)

private theorem need_ok {α : Type} {p : Bool} {msg : String} {f : Unit → GenM α} {a : α}
    (h : (need p msg >>= f) s = .ok (a, t)) : p = true ∧ f () s = .ok (a, t) := by
  cases p
  · contradiction
  · exact ⟨rfl, h⟩

private theorem mapM_step {α β : Type} {a : α} {as : List α} {bs : List β} {f : α → GenM β}
    (h : (a :: as).mapM f s = .ok (bs, t)) :
    ∃ b rest r, f a s = .ok (b, r) ∧ as.mapM f r = .ok (rest, t) ∧ bs = b :: rest := by
  rw [List.mapM_cons] at h
  obtain ⟨b, r, hb, h⟩ := bind_ok h
  obtain ⟨rest, _, hr, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨b, rest, r, hb, hr, rfl⟩

private theorem grows_refl (s : GS) : Grows s s :=
  ⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, fun _ _ h => h⟩

private theorem same_refl (lo hi : Nat) (s : GS) : Same lo hi s s :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

/-- The variables allocated by one traversal of the payload types. -/
private structure FreshList (s t : GS) (ps : List VarId) (tys : List TyId) : Prop where
  bounds : ∀ p ∈ ps, s.names.size ≤ p.toNat ∧ p.toNat < t.names.size
  nodup : ps.Nodup
  types : ps.map t.T = tys

private theorem FreshList.not_live (hp : FreshList s t ps tys) (hw : WF c s) :
    ∀ p ∈ ps, p ∉ c.live := by
  intro p h h'
  exact Nat.not_lt_of_le (hp.bounds p h).1 (hw.kept p (List.mem_append_left _ h'))

private theorem FreshList.length (hp : FreshList s t ps tys) : ps.length = tys.length := by
  rw [← hp.types, List.length_map]

private theorem FreshList.typed (hp : FreshList s t ps tys) (ht : t.Ok) (g : Grows t sf) :
    ∀ yt ∈ ps.zip tys, sf.T yt.1 = yt.2 := by
  have eq : ps.zip tys = ps.map (fun p => (p, t.T p)) := by
    simpa [hp.types] using (List.zip_map' (l := ps) (f := id) (g := t.T))
  rw [eq]
  intro yt hy
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hy
  exact g.T_eq ht.toSized (hp.bounds p hm).2

private theorem fresh_step {hint : String} {ty : TyId} (hs : s.Ok)
    (h : fresh hint ty s = .ok (x, t)) :
    t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size ∧ Same 0 s.blocks.size s t ∧
    x.toNat = s.names.size ∧ x.toNat < t.names.size ∧ t.T x = ty := by
  obtain ⟨_, hx, rfl⟩ := fresh_ok h
  refine ⟨⟨⟨by simp [hs.tys], hs.outs, hs.cfgs⟩, ?_⟩,
    ⟨by simp [List.prefix_append], by simp [List.prefix_append], Nat.le_refl _, fun _ _ e => e⟩,
    rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩, hx, by simp [hx],
    by simp only [GS.T, Array.getElem?_push, hx, hs.tys, ↓reduceIte, Option.getD_some]⟩
  intro b r hr
  have hr' := hs.recs b r hr
  exact { hr' with uses := fun v hv => by simpa using Nat.lt_succ_of_lt (hr'.uses v hv) }

private theorem fresh_list {hint : String} (hs : s.Ok)
    (h : tys.mapM (fresh hint) s = .ok (ps, t)) :
    t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size ∧ Same 0 s.blocks.size s t ∧
    FreshList s t ps tys := by
  induction tys generalizing s ps with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨hs, grows_refl _, rfl, same_refl _ _ _, by constructor <;> simp⟩
  | cons ty ts ih =>
    obtain ⟨x, xs, r, hx, hxs, rfl⟩ := mapM_step h
    obtain ⟨hr, g, size, same, num, lt, tyx⟩ := fresh_step hs hx
    obtain ⟨ht, g', size', same', rest⟩ := ih hr hxs
    refine ⟨ht, g.trans g', size'.trans size, same.trans (size ▸ same'), ⟨?_, ?_, ?_⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact ⟨Nat.le_of_eq num.symm, Nat.lt_of_lt_of_le lt g'.names_le⟩
      · exact ⟨Nat.le_trans g.names_le (rest.bounds y hmem).1, (rest.bounds y hmem).2⟩
    · exact List.nodup_cons.mpr ⟨fun hm => Nat.not_le_of_lt lt (rest.bounds x hm).1, rest.nodup⟩
    · rw [List.map_cons, rest.types, g'.T_eq hr.toSized lt, tyx]

private theorem typed_eq (ps : List VarId) (s : GS) :
    typed ps s = .ok (ps.map (fun p => (p, s.T p)), s) := by
  unfold typed
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.mapM_cons]
    simp only [bind, StateT.bind, varTyG, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.bind, Except.pure] at ih ⊢
    rw [ih]
    rfl

private theorem reserve_ok {hint : String} {b : BlockId} (hs : s.Ok)
    (h : reserve hint s = .ok (b, t)) :
    t.Ok ∧ Grows s t ∧ Same 0 s.blocks.size s t ∧ t.names.size = s.names.size ∧
    b.toNat = s.blocks.size ∧ t.blocks.size = s.blocks.size + 1 := by
  by_cases hlt : noRef.toNat ≤ s.blocks.size
  · simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
    StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl : s.blocks.size < 4294967296 := by simp [noRef] at hlt; omega
  refine ⟨⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, ?_⟩,
    ⟨List.prefix_rfl, List.prefix_rfl, by simp, ?_⟩, ?_, rfl, by simp [Nat.mod_eq_of_lt hl], by simp⟩
  · intro i r e
    simp only [Array.getElem?_push] at e
    split at e
    · cases e
    · exact hs.recs i r e
  · intro i r e
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp e).choose)]
    exact e
  · intro i _ hi
    simp only [Array.getElem?_push, hs.cfgs, hs.outs, ite_eq_right (Nat.ne_of_lt hi), and_self]

private theorem open_ok {hint : String} {ob : Opened} (hs : s.Ok)
    (h : openBlock cx hint c tys s = .ok (ob, t)) :
    t.Ok ∧ Grows s t ∧ Same 0 s.blocks.size s t ∧ ob.block.toNat = s.blocks.size ∧
    t.blocks.size = s.blocks.size + 1 ∧ FreshList s t ob.payload tys ∧
    ob.params = ob.payload.map (fun p => (p, t.T p)) := by
  unfold openBlock at h
  obtain ⟨b, r, hb, h⟩ := bind_ok h
  obtain ⟨zs, v, hz, h⟩ := bind_ok h
  obtain ⟨hr, g, same, hn, num, sz⟩ := reserve_ok hs hb
  obtain ⟨hv, g', sz', same', hp⟩ := fresh_list hr hz
  have hp' : FreshList s v zs tys :=
    ⟨fun p hm => hn ▸ hp.bounds p hm, hp.nodup, hp.types⟩
  have pre := same.trans (same'.mono (Nat.le_refl 0) g.blocks)
  cases hctx : c.runCtx <;>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.bind, Except.pure, hctx, typed_eq, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨hv, g.trans g', pre, num, sz'.trans sz, hp', rfl⟩

private theorem fill_ok {ob : Opened} {ss : List Stmt} {ed : Edge} (hs : s.Ok)
    (hb : ob.block.toNat < s.blocks.size) (h : fill ob c (ss, ed) s = .ok ((), t)) :
    t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size ∧
    Same 0 ob.block.toNat s t ∧ Same (ob.block.toNat + 1) s.blocks.size s t ∧
    t.cfgs[ob.block.toNat]? = some (some c) ∧
    ∃ blk, t.blocks[ob.block.toNat]? = some blk ∧ blk.params.toList = ob.params ∧
      blk.stmts.toList = ss ∧ blk.edge = ed := by
  let blk : Block :=
    { name := (s.blocks[ob.block.toNat]?.map (·.name)).getD "", params := ob.params.toArray,
      stmts := ss.toArray, edge := ed, contract := { uses := ob.uses.toArray, facts := ob.facts.toArray } }
  have he : { s with blocks := s.blocks.set! ob.block.toNat blk,
                     cfgs := s.cfgs.set! ob.block.toNat (some c) } = t :=
    (Prod.mk.inj (Except.ok.inj h)).2
  subst t
  have eq (i : Nat) (ne : ob.block.toNat ≠ i) :
      (s.blocks.set! ob.block.toNat blk)[i]? = s.blocks[i]? ∧
      (s.cfgs.set! ob.block.toNat (some c))[i]? = s.cfgs[i]? := by
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right ne, and_self]
  refine ⟨⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, hs.recs⟩,
    ⟨List.prefix_rfl, List.prefix_rfl, by simp, fun _ _ e => e⟩, by simp,
    fun i _ hi => ⟨(eq i (by omega)).1, (eq i (by omega)).2, rfl⟩,
    fun i hi _ => ⟨(eq i (by omega)).1, (eq i (by omega)).2, rfl⟩,
    ?_, blk, ?_, by simp [blk], by simp [blk], rfl⟩ <;>
    simp [Array.set!_eq_setIfInBounds, hs.cfgs, hb]

/-- A name read after the arm binders came from the old environment or the payload. -/
private theorem bind_mem {gam : Array (Option Atom)} {xs : List EVar} {v : VarId}
    (hm : some (Atom.var v) ∈ bindG gam xs (ps.map .var)) :
    some (Atom.var v) ∈ gam ∨ v ∈ ps := by
  induction xs generalizing gam ps with
  | nil => exact .inl hm
  | cons y ys ih =>
    cases ps with
    | nil => exact .inl hm
    | cons z zs =>
      rw [List.map_cons, bindG] at hm
      rcases ih hm with h | h
      · obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp h
        rw [Array.getElem?_setIfInBounds] at hi
        split at hi
        · split at hi
          · cases hi
            exact .inr (List.mem_cons_self ..)
          · contradiction
        · exact .inl (Array.mem_of_getElem? hi)
      · exact .inr (List.mem_cons_of_mem _ h)

private theorem gam_mem {gam : Array (Option Atom)} {ks : List VarId} {xs : List EVar} {v : VarId}
    (hm : v ∈ atomVars ((bindG (forget gam ks) xs (ps.map .var)).toList.filterMap id)) :
    v ∈ atomVars (gam.toList.filterMap id) ∨ v ∈ ps := by
  simp only [mem_atomVars, List.mem_filterMap, id_eq, exists_eq_right, Array.mem_toList_iff] at hm ⊢
  rcases bind_mem hm with h | h
  · left
    rw [forget, Array.mem_map] at h
    obtain ⟨a, ha, he⟩ := h
    split at he
    · split at he
      · contradiction
      · cases he; exact ha
    · rw [← he]; exact ha
  · exact .inr h

private theorem refine_ok {held : List (Nat × VarId)} (hn : (held.map (·.2)).Nodup)
    (hf : ∀ p ∈ ps, p ∉ held.map (·.2)) (x : VarId) :
    ((refineS held x ps).map (·.2)).Nodup ∧
    ∀ v ∈ (refineS held x ps).map (·.2), v ∈ held.map (·.2) ∨ v ∈ ps := by
  unfold refineS
  split
  · rename_i z
    rw [List.map_map]
    constructor
    · rw [List.Nodup, List.pairwise_map] at hn ⊢
      apply hn.imp_of_mem
      intro a b ha hb ne
      have hz := hf z (List.mem_cons_self ..)
      have hza : a.2 ≠ z := fun e => hz (List.mem_map.mpr ⟨a, ha, e⟩)
      have hzb : b.2 ≠ z := fun e => hz (List.mem_map.mpr ⟨b, hb, e⟩)
      simp only [Function.comp_apply, beq_iff_eq]
      split <;> split
      · rename_i ha' hb'
        exact False.elim (ne (ha'.trans hb'.symm))
      · exact Ne.symm hzb
      · exact hza
      · exact ne
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      simp only [Function.comp_apply]
      split
      · exact .inr (List.mem_cons_self ..)
      · exact .inl (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · exact ⟨hn.sublist (List.filter_sublist.map _),
      fun _ hv => .inl ((List.filter_sublist.map _).subset hv)⟩

private theorem arm_wf {xs : List EVar} {body : Expr} (hw : WF c s) (hk : c.sk = .case arms :: k)
    (g : Grows s t) (hp : FreshList s t ps tys) : WF (armCfg c x xs body k ps) t := by
  have hw' := hw.mono g.names_le g.blocks
  obtain ⟨nodup, mem⟩ := refine_ok hw.held
    (fun p hm h => hp.not_live hw p hm (mem_live_held h)) x
  refine ⟨?_, hw'.joins, nodup, ?_⟩
  · intro v hv
    have fresh_bound (h : v ∈ ps) := (hp.bounds v h).2
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, armCfg, SCtl.vars,
      List.not_mem_nil, or_false] at hv
    apply Or.elim (b := v ∈ ps) _ (fun h => hw'.kept v h) fresh_bound
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, hk,
      List.flatMap_cons, SFrame.vars, List.nil_append]
    rcases hv with ((((hg | hh) | hj) | hs) | ha)
    · rcases gam_mem hg with h | h <;> simp only [h, true_or, or_true]
    · rcases mem v hh with h | h <;> simp only [h, true_or, or_true]
    · simp only [hj, true_or, or_true]
    · simp only [hs, true_or, or_true]
    · simp only [ha, or_true, true_or]
  · intro b live h
    exact hw'.outs b live (hk.symm ▸ List.mem_cons_of_mem _ h)

private theorem prefix_get {α : Type} {xs ys : Array α} (h : xs.toList <+: ys.toList)
    {i : Nat} (hi : i < xs.size) : ys[i]? = xs[i]? := by
  obtain ⟨zs, eq⟩ := h
  rw [← Array.getElem?_toList, ← Array.getElem?_toList (xs := xs), ← eq,
    List.getElem?_append_left (by simpa using hi)]

/-- A sibling arm can update merge records only for frames below the case.
Those blocks predate the first arm, so earlier siblings' blocks stay intact. -/
private theorem gen_same {base : GS} {ss : List Stmt} {ed : Edge} {cb : Cfg}
    (freshGoal : GenFreshGoal) (hw : WF c base) (hk : c.sk = .case arms :: cb.sk)
    (hs : s.Ok) (h : gen cx cb s = .ok ((ss, ed), t)) :
    Grows s t ∧ Same base.blocks.size s.blocks.size s t := by
  obtain ⟨r, _, outs, _⟩ := freshGoal cx cb s ss ed t hs.toSized h
  refine ⟨r.toGrows, ?_⟩
  intro b lo hi
  refine ⟨prefix_get r.blocksPre hi, prefix_get r.cfgsPre (hs.cfgs.symm ▸ hi), ?_⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨ob, live, hm, rfl⟩ := outs b hi ne
  exact Nat.not_lt_of_le lo (hw.outs ob live (hk.symm ▸ List.mem_cons_of_mem _ hm)).1

private def Recorded (cx : LCx) (lo : Nat) (s sf : GS) : Prop :=
  ∀ b co, lo ≤ b → s.cfgs[b]? = some (some co) →
    ∃ blk, s.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge

private theorem recorded_at {lo b : Nat} {co : Cfg} (h : Recorded cx lo s sf)
    (same : Same lo s.blocks.size s t) (hl : lo ≤ b) (hh : b < s.blocks.size)
    (hc : t.cfgs[b]? = some (some co)) :
    ∃ blk, t.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge := by
  obtain ⟨hb, hc', _⟩ := same b hl hh
  rw [hb]
  exact h b co hl (hc'.symm.trans hc)

/-- What one arm or a sequence of arms produces, starting at `s`. The
first arm of the case starts at `base`. -/
private structure ArmsOk (cx : LCx) (c : Cfg) (base s t : GS) (P : GS → Prop) : Prop where
  ok : t.Ok
  grows : Grows s t
  same : Same base.blocks.size s.blocks.size s t
  result : ∀ sf, Keep s t sf → Pend cx c sf → P sf ∧ Recorded cx s.blocks.size t sf

private def ArmSpec (cx : LCx) (c : Cfg) (x : VarId) (k : List SFrame) (tags : Tags)
    (arm : Arm) (a : EArm) (sf : GS) : Prop :=
  ∃ tys, tags.lookup a.1 = some tys ∧ a.2.1.length = tys.length ∧
    ArmTo (sf.entry cx) sf.T sf.W c.live arm a.1 tys (armCfg c x a.2.1 a.2.2 k)

private theorem arm_lookup {tag : String} (hm : tags.any (·.1 == tag)) :
    tags.lookup tag = some (((tags.find? (·.1 == tag)).map (·.2)).getD []) := by
  induction tags with
  | nil => contradiction
  | cons p ts ih =>
    obtain ⟨t, ts'⟩ := p
    by_cases eq : t = tag
    · subst t
      simp
    · rw [List.any_cons, beq_eq_false_iff_ne.mpr eq, Bool.false_or] at hm
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm eq)]
      simpa [eq] using ih hm

/-- The function mapped over the arms in `gen`, with the membership proof
removed. `case_gen` checks the equality on each attached arm by reduction. -/
private def genArm (cx : LCx) (c : Cfg) (x : VarId) (k : List SFrame) (tags : Tags)
    (a : EArm) : GenM Arm := do
  let tys := ((tags.find? (·.1 == a.1)).map (·.2)).getD []
  need (a.2.1.length == tys.length) "case arm binds another number of values"
  let ob ← openBlock cx a.1 { c with ctl := .ret [], sk := k, gam := forget c.gam (movedVars c.held [.var x]),
                                     held := c.held.filter (·.2 != x) } tys
  let cb := armCfg c x a.2.1 a.2.2 k ob.payload
  fill ob cb (← gen cx cb)
  let zs ← tys.mapM (fresh "c")
  return { tag := a.1, binds := zs.toArray, target := { block := ob.block, args := (zs.map Atom.var).toArray } }

private theorem arm_lt {a : EArm} (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k)
    (hm : a ∈ arms) : GenLt cx (armCfg c x a.2.1 a.2.2 k ps) c := by
  apply Prod.Lex.left
  have := Expr.sz_le_arms hm
  simp only [Cfg.msr, armCfg, hc, hk, SCtl.sz, skSz, SFrame.sz]
  omega

private theorem genArm_ok {base : GS} {a : EArm} {arm : Arm}
    (freshGoal : GenFreshGoal) (ih : ∀ c', GenLt cx c' c → GenOk cx c')
    (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k) (hw : WF c base)
    (hm : a ∈ arms) (htag : tags.any (·.1 == a.1)) (hs : s.Ok) (g : Grows base s)
    (h : genArm cx c x k tags a s = .ok (arm, t)) :
    ArmsOk cx c base s t (ArmSpec cx c x k tags arm a) := by
  unfold genArm at h
  obtain ⟨hlen, h⟩ := need_ok h
  obtain ⟨ob, opened, hopen, h⟩ := bind_ok h
  obtain ⟨⟨ss, ed⟩, generated, hgen, h⟩ := bind_ok h
  obtain ⟨⟨⟩, filled, hfill, h⟩ := bind_ok h
  obtain ⟨zs, out, hfresh, h⟩ := bind_ok h
  obtain ⟨rfl, hout⟩ := pure_ok h
  subst out
  let cb := armCfg c x a.2.1 a.2.2 k ob.payload
  change gen cx cb opened = .ok ((ss, ed), generated) at hgen
  obtain ⟨openOk, openGrow, openSame, blockId, openSize, payload, params⟩ := open_ok hs hopen
  have wf := hw.mono g.names_le g.blocks
  have wfb : WF cb opened := arm_wf wf hk openGrow payload
  obtain ⟨genOk, post⟩ := ih cb (arm_lt hc hk hm) opened ss ed generated openOk wfb trivial hgen
  obtain ⟨genGrow, genSame⟩ := gen_same freshGoal hw hk openOk hgen
  have hb : ob.block.toNat < generated.blocks.size := by have := genGrow.blocks; omega
  obtain ⟨fillOk, fillGrow, fillSize, before, after, cfg, blk, block, pars, stmts, edge⟩ := fill_ok genOk hb hfill
  obtain ⟨outOk, freshGrow, outSize, freshSame, fresh⟩ := fresh_list fillOk hfresh
  have grow := (openGrow.trans genGrow).trans fillGrow
  have saved : Same opened.blocks.size generated.blocks.size generated t :=
    (after.mono (by omega) (Nat.le_refl _)).trans (freshSame.mono (Nat.zero_le _) (by omega))
  refine ⟨outOk, grow.trans freshGrow, ?_, ?_⟩
  · apply (openSame.mono (Nat.zero_le _) (Nat.le_refl _)).trans
    apply (genSame.mono (Nat.le_refl _) openGrow.blocks).trans
    exact (before.mono (Nat.zero_le _) (by omega)).trans (freshSame.mono (Nat.zero_le _) grow.blocks)
  intro sf keep pend
  have inner := keep.inner (fillGrow.trans freshGrow) saved openGrow.blocks (fillGrow.trans freshGrow).blocks
  have pend' : Pend cx cb sf := fun b live hm => pend b live (hk.symm ▸ List.mem_cons_of_mem _ hm)
  obtain ⟨impl, recs⟩ := post sf inner pend'
  obtain ⟨blockEq, cfgEq, _⟩ := freshSame ob.block.toNat (Nat.zero_le _) (by omega)
  constructor
  · have toFinal := genGrow.trans inner.toGrows
    obtain ⟨finalBlock, finalCfg, _⟩ := keep.same ob.block.toNat (by omega) (by omega)
    refine ⟨_, arm_lookup htag, beq_iff_eq.mp hlen, zs, ob.payload, rfl, List.toList_toArray,
      List.toList_toArray, fresh.length, payload.length, payload.typed openOk toFinal,
      fresh.not_live (wf.mono grow.names_le grow.blocks), payload.not_live wf, fresh.nodup,
      payload.nodup, ⟨blk, finalBlock.trans (blockEq.trans block), ?_⟩, ?_⟩
    · rw [pars, params]
      apply List.map_congr_left
      intro p hmem
      rw [toFinal.T_eq openOk.toSized (payload.bounds p hmem).2]
    · change sf.W ob.block.toNat = some cb
      rw [GS.W, finalCfg, cfgEq, cfg]
      rfl
  · intro b co lo hco
    by_cases eq : b = ob.block.toNat
    · subst b
      rw [cfgEq, cfg] at hco
      cases hco
      refine ⟨blk, blockEq.trans block, ?_⟩
      rw [stmts, edge]
      exact impl
    · have bound : b < generated.blocks.size := by
        have := (Array.getElem?_eq_some_iff.mp hco).choose
        have := outOk.cfgs
        omega
      exact recorded_at recs saved (by omega) bound hco

private theorem arms_ok {base : GS} {as : List EArm} {aks : List Arm}
    (freshGoal : GenFreshGoal) (ih : ∀ c', GenLt cx c' c → GenOk cx c')
    (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k) (hw : WF c base)
    (htags : ∀ a ∈ arms, tags.any (·.1 == a.1)) (sub : as ⊆ arms) (hs : s.Ok) (g : Grows base s)
    (h : as.mapM (genArm cx c x k tags) s = .ok (aks, t)) :
    aks.length = as.length ∧ ArmsOk cx c base s t
      (fun sf => ∀ aa ∈ aks.zip as, ArmSpec cx c x k tags aa.1 aa.2 sf) := by
  induction as generalizing s aks with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨rfl, hs, grows_refl _, same_refl _ _ _, fun _ _ _ => ⟨by simp, ?_⟩⟩
    intro b co lo eq
    rw [Array.getElem?_eq_none (hs.cfgs.symm ▸ lo)] at eq
    contradiction
  | cons a as tail =>
    obtain ⟨arm, rest, r, ha, hr, rfl⟩ := mapM_step h
    have hm := sub (List.mem_cons_self ..)
    have head := genArm_ok freshGoal ih hc hk hw hm (htags a hm) hs g ha
    obtain ⟨len, more⟩ := tail (fun _ h => sub (List.mem_cons_of_mem _ h)) head.ok (g.trans head.grows) hr
    have saved := more.same.mono g.blocks (Nat.le_refl _)
    refine ⟨by simp [len], more.ok, head.grows.trans more.grows,
      head.same.trans (more.same.mono (Nat.le_refl _) head.grows.blocks), ?_⟩
    intro sf keep pend
    obtain ⟨ha', hs'⟩ := head.result sf
      (keep.inner more.grows saved (Nat.le_refl _) more.grows.blocks) pend
    obtain ⟨hr', ht'⟩ := more.result sf
      ⟨keep.toGrows, keep.same.mono head.grows.blocks (Nat.le_refl _)⟩ pend
    constructor
    · intro aa hm'
      rw [List.zip_cons_cons] at hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact ha'
      · exact hr' aa hm'
    · intro b co lo eq
      rcases Nat.lt_or_ge b r.blocks.size with hi | hi
      · exact recorded_at hs' saved lo hi eq
      · exact ht' b co hi eq

private theorem map_attached {f : {a // a ∈ arms} → GenM Arm} {g : EArm → GenM Arm} {aks : List Arm}
    (h : arms.attach.mapM f s = .ok (aks, t)) (eq : ∀ a ha, f ⟨a, ha⟩ = g a) :
    arms.mapM g s = .ok (aks, t) := by
  rw [List.mapM_subtype eq, List.unattach_attach] at h
  exact h

private theorem case_gen {as : List Atom} {ss : List Stmt} {ed : Edge}
    (hc : c.ctl = .ret as) (hk : c.sk = .case arms :: k)
    (h : gen cx c s = .ok ((ss, ed), t)) :
    ∃ x tags aks, as = [.var x] ∧ caseTags cx.sig (s.T x) = some tags ∧
      (∀ tt ∈ tags, (arms.filter (·.1 == tt.1)).length = 1) ∧
      (∀ a ∈ arms, tags.any (·.1 == a.1)) ∧
      arms.mapM (genArm cx c x k tags) s = .ok (aks, t) ∧
      ss = [] ∧ ed = .case (.var x) aks.toArray := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  change ctl = _ at hc
  change sk = _ at hk
  subst ctl sk
  rw [gen.eq_def] at h
  rcases as with _ | ⟨(x | _), _ | ⟨_, _⟩⟩ <;> try contradiction
  obtain ⟨ty, r, hty, gen'⟩ := bind_ok h
  clear h
  change Except.ok (ε := String) (s.T x, s) = .ok (ty, r) at hty
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hty)
  refine ⟨x, ?_⟩
  unfold caseTags
  split at gen' <;> try contradiction
  all_goals
    rename_i kind
    rw [kind]
    obtain ⟨tags, r, ht, step⟩ := bind_ok gen'
    clear gen'
    obtain ⟨rfl, rfl⟩ := pure_ok ht
    obtain ⟨first, step⟩ := need_ok step
    obtain ⟨second, step⟩ := need_ok step
    obtain ⟨aks, _, run, done⟩ := bind_ok step
    obtain ⟨eq, rfl⟩ := pure_ok done
    rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
    refine ⟨_, aks, rfl, rfl, ?_, ?_, map_attached run ?_, rfl, rfl⟩
    · rintro ⟨tag, ts⟩ hm
      exact beq_iff_eq.mp (List.all_eq_true.mp first _ hm)
    · rintro ⟨tag, xs, body⟩ hm
      exact List.all_eq_true.mp second _ hm
    · rintro ⟨tag, xs, body⟩ hm
      rfl

theorem p31 : GenCaseGoal := by
  intro freshGoal cx c _ cfg ih s ss ed t hs hw _ h
  unfold CasePopCfg at cfg
  split at cfg <;> try contradiction
  rename_i as arms k hc hk
  obtain ⟨x, tags, aks, rfl, htags, cover, valid, run, rfl, rfl⟩ := case_gen hc hk h
  obtain ⟨len, out⟩ := arms_ok freshGoal ih hc hk hw valid (List.Subset.refl _) hs (grows_refl _) run
  refine ⟨out.ok, ?_⟩
  intro sf keep pend
  obtain ⟨spec, recs⟩ := out.result sf keep pend
  refine ⟨Impl.case hc hk ?_ cover valid len spec, recs⟩
  have hx : x ∈ c.live := by
    rw [Cfg.live, List.mem_eraseDups, hc]
    exact List.mem_append_right _ (mem_atomVars.mpr (List.mem_cons_self ..))
  rw [(out.grows.trans keep.toGrows).T_eq hs.toSized (hw.kept x (List.mem_append_left _ hx))]
  exact htags

end CoreE.Problems
