import Problems.Goals

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {c : Cfg} {s s' : GS} {x : VarId} {todo : List VarId} {next : SNext}

private theorem bind_ok {α β : Type} {a : GenM α} {f : α → GenM β} {r : β}
    (h : (a >>= f) s = .ok (r, s')) : ∃ x t, a s = .ok (x, t) ∧ (f x).run t = .ok (r, s') := by
  cases ha : a s with
  | error => simp [bind, StateT.bind, ha, Except.bind] at h
  | ok p =>
    obtain ⟨x, t⟩ := p
    exact ⟨x, t, rfl, by simpa [StateT.run, bind, StateT.bind, ha, Except.bind] using h⟩

private theorem done (hs : s.Ok) (c : Cfg) (ed : Edge)
    (hi : ∀ sf, Grows s sf → Impl cx (sf.entry cx) sf.T sf.W c [] ed) :
    s.Ok ∧ ∀ sf, Keep s s sf → Pend cx c sf →
      Impl cx (sf.entry cx) sf.T sf.W c [] ed ∧
      ∀ b co, s.blocks.size ≤ b → s.cfgs[b]? = some (some co) →
        ∃ blk, s.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge := by
  refine ⟨hs, fun sf hk _ => ⟨hi sf hk.toGrows, ?_⟩⟩
  intro b co hb hc
  rw [Array.getElem?_eq_none (by rw [hs.cfgs]; exact hb)] at hc
  contradiction

private theorem clean_nil (hc : c.ctl = .clean [] next)
    (ih : ∀ c', GenLt cx c' c → GenOk cx c') : GenOk cx c := by
  intro s ss ed s' hs hw hct hg
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  rw [gen.eq_def] at hg
  cases next with
  | ret as =>
    have hw' : WF { ctl := .ret as, gam, held, joins, lvl, sk, runCtx, ctxVar } s := by
      refine ⟨fun v hv => hw.kept v ?_, hw.joins, hw.held, hw.outs⟩
      simpa [Cfg.kept, Cfg.live, SCtl.vars, SNext.vars] using hv
    obtain ⟨ok, rest⟩ := ih _ (.left _ _ (by simp [Cfg.msr, SCtl.sz, SNext.w]))
      s ss ed s' hs hw' (by simp [CtlOk]) hg
    refine ⟨ok, fun sf hk hp => ?_⟩
    obtain ⟨hi, blocks⟩ := rest sf hk hp
    exact ⟨.silent (.cleanRet rfl) hi, blocks⟩
  | jump h as =>
    have hfilter : held.filter (fun p => !([] : List VarId).contains p.2) = held :=
      List.filter_eq_self.mpr fun _ _ => rfl
    simp only [CtlOk, hfilter] at hct
    obtain ⟨j, hj, ⟨len, typed⟩, modes, arr⟩ := hct
    dsimp only at hg
    rw [hj] at hg
    cases hg
    refine done hs _ _ fun sf grows => .cleanJump rfl hj ⟨len, ?_⟩ modes arr
    intro p hp v hv
    rw [grows.T_eq hs.toSized (hw.kept v ?_)]
    · exact typed p hp v hv
    · have hm : Atom.var v ∈ as := hv ▸ (List.of_mem_zip hp).1
      simp [Cfg.kept, Cfg.live, SCtl.vars, SNext.vars, mem_atomVars, hm]
  | exit k as hand =>
    cases k <;> simp only [CtlOk] at hct
    · cases hg
      exact done hs _ _ fun _ _ => .endOk rfl hct.1 hct.2
    · cases hg
      exact done hs _ _ fun _ _ => .endFault rfl hct.2 hct.1
    · dsimp only at hg
      obtain ⟨_, t, hn, hend⟩ := bind_ok hg
      unfold need at hn
      split at hn <;> try contradiction
      cases hn
      cases hend
      exact done hs _ _ fun _ _ => .endStop rfl hct.2 hct.1

private def remaining (c : Cfg) (x : VarId) (todo : List VarId) (next : SNext) : Cfg :=
  { c with ctl := .clean todo next, held := c.held.filter (·.2 != x), gam := forget c.gam [x] }

private theorem remaining_wf (hc : c.ctl = .clean (x :: todo) next) (hw : WF c s) :
    WF (remaining c x todo next) s := by
  have held : ((c.held.filter (·.2 != x)).map Prod.snd).Sublist (c.held.map Prod.snd) :=
    List.filter_sublist.map _
  refine ⟨fun v hv => hw.kept v ?_, hw.joins, hw.held.sublist held, hw.outs⟩
  simp only [remaining, Cfg.kept, Cfg.live, hc, SCtl.vars, List.mem_eraseDups, List.mem_append] at hv ⊢
  refine Or.imp_left ?_ hv
  refine Or.imp ?_ (Or.imp_left (List.mem_cons_of_mem x))
  refine Or.imp_left (Or.imp_left (Or.imp ?_ (fun h => held.subset h)))
  intro gam
  rw [mem_atomVars, List.mem_filterMap, forget, Array.toList_map] at gam
  obtain ⟨a, ha, eq⟩ := gam
  obtain ⟨val, hval, rfl⟩ := List.mem_map.mp ha
  rw [mem_atomVars, List.mem_filterMap]
  refine ⟨val, hval, ?_⟩
  match val with
  | none | some (.lit _) => exact eq
  | some (.var z) =>
    simp only [id_eq] at eq
    split at eq <;> first | contradiction | exact eq

private theorem remaining_ctl (hc : c.ctl = .clean (x :: todo) next) (hct : CtlOk cx c s) :
    CtlOk cx (remaining c x todo next) s := by
  cases next with
  | ret => trivial
  | exit k => cases k <;> simp only [CtlOk, hc] at hct <;> exact hct
  | jump =>
    have hf : (c.held.filter (·.2 != x)).filter (fun p => !todo.contains p.2) =
        c.held.filter (fun p => !(x :: todo).contains p.2) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro p _
      by_cases h : p.2 = x <;> simp [h]
    simpa only [CtlOk, remaining, hc, hf] using hct

private theorem reserve_ok {b : BlockId} (hs : s.Ok) (h : reserve "rel" s = .ok (b, s')) :
    b.toNat = s.blocks.size ∧ s'.Ok ∧ Grows s s' ∧
    ∃ blk, s' = { s with blocks := s.blocks.push blk, outs := s.outs.push none, cfgs := s.cfgs.push none } := by
  unfold reserve at h
  obtain ⟨_, _, hget, hres⟩ := bind_ok h
  cases hget
  split at hres <;> try contradiction
  rename_i hlt
  cases hres
  have hl : s.blocks.size < 4294967296 := by simp [noRef] at hlt; omega
  refine ⟨by simp [Nat.mod_eq_of_lt hl], ⟨⟨hs.tys, ?_, ?_⟩, ?_⟩, ⟨by simp, by simp, by simp, ?_⟩, _, rfl⟩
  · simp [hs.outs]
  · simp [hs.cfgs]
  · intro i r hr
    rw [Array.getElem?_push] at hr
    split at hr
    · cases hr
    · exact hs.recs i r hr
  · intro i r hr
    have hi := (Array.getElem?_eq_some_iff.mp hr).choose
    simpa [Array.getElem?_push, Nat.ne_of_lt hi] using hr

private theorem open_rel {n : Opened} (hs : s.Ok) (h : openBlock cx "rel" c [] s = .ok (n, s')) :
    n.block.toNat = s.blocks.size ∧ n.params = [] ∧ s'.Ok ∧ s'.blocks.size = s.blocks.size + 1 ∧
    s'.names = s.names ∧ s'.tys = s.tys := by
  unfold openBlock at h
  obtain ⟨b, t, hb, ht⟩ := bind_ok h
  obtain ⟨eq, ok, _, blk, rfl⟩ := reserve_ok hs hb
  cases hr : c.runCtx <;> simp only [hr] at ht <;> cases ht <;>
    exact ⟨eq, rfl, ok, Array.size_push _, rfl, rfl⟩

private theorem fresh_rel {ty : TyId} (hs : s.Ok) (hw : WF c s) (h : fresh "o" ty s = .ok (x, s')) :
    x ∉ c.kept ∧ s'.Ok ∧ Grows s s' ∧ s'.blocks = s.blocks ∧ s'.outs = s.outs ∧ s'.cfgs = s.cfgs ∧
    ∀ sf, Grows s' sf → sf.T x = ty := by
  obtain ⟨_, hx, rfl⟩ := fresh_ok h
  have ok : GS.Ok { s with names := s.names.push s!"o_{x}", tys := s.tys.push ty } := by
    refine ⟨⟨by simp [hs.tys], hs.outs, hs.cfgs⟩, fun i r hr => ?_⟩
    obtain ⟨uses, nd, holds, pos⟩ := hs.recs i r hr
    exact ⟨fun v hv => by simpa using Nat.lt_succ_of_lt (uses v hv), nd, holds, pos⟩
  refine ⟨hw.not_kept hx, ok, ⟨by simp, by simp, Nat.le_refl _, fun _ _ hr => hr⟩, rfl, rfl, rfl, ?_⟩
  intro sf hg
  rw [hg.T_eq ok.toSized (by simp [hx])]
  simp [GS.T, hx, ← hs.tys]

/-- The local function `rel1` in `gen`, used both directly and inside the Full block. -/
private def request (rel : UInt32) (rq : Request) (y : Reply) (n : BlockId) (a : VarId) (ty : TyId) :
    GenM (List Stmt × Edge) := do
  let pt := (rq.params[0]?).getD noRef
  let edge (v : VarId) : Edge :=
    .ask (opRef rq.name rel) #[.var v] "ℓ" #[{ tag := y.tag, binds := #[], target := { block := n, args := #[] } }]
  if ty == pt then return ([], edge a)
  let v ← fresh "o" pt
  return ([.pure v pt (opRef "view" noRef) #[.var a]], edge v)

private theorem request_ok {rel : UInt32} {rq : Request} {y : Reply} {n : BlockId} {a : VarId} {ty : TyId}
    {body : List Stmt × Edge} (hs : s.Ok) (hw : WF c s)
    (h : request rel rq y n a ty s = .ok (body, s')) :
    s'.Ok ∧ Grows s s' ∧ s'.blocks = s.blocks ∧ s'.outs = s.outs ∧ s'.cfgs = s.cfgs ∧
    ∀ sf, Grows s' sf → RelCode sf.T c.kept rel rq y n a ty body.1 body.2 := by
  unfold request at h
  dsimp only at h
  split at h
  · rename_i he
    cases h
    exact ⟨hs, ⟨by simp, by simp, Nat.le_refl _, fun _ _ hr => hr⟩, rfl, rfl, rfl,
      fun _ _ => by simp [RelCode, beq_iff_eq.mp he]⟩
  · rename_i he
    obtain ⟨v, t, hv, ht⟩ := bind_ok h
    cases ht
    obtain ⟨new, ok, grows, blocks, outs, cfgs, tv⟩ := fresh_rel hs hw hv
    refine ⟨ok, grows, blocks, outs, cfgs, fun sf g => ?_⟩
    simp only [RelCode, mt beq_iff_eq.mpr he, ↓reduceIte]
    exact ⟨v, new, tv sf g, rfl, rfl⟩

private theorem set_block {b : BlockId} {ps : List (VarId × TyId)} {uses : List VarId}
    {body : List Stmt × Edge} {facts : List Fact}
    (hs : s.Ok) (hb : b.toNat < s.blocks.size)
    (h : setBlock b ps uses body facts s = .ok ((), s')) :
    s'.Ok ∧ Grows s s' ∧ s'.blocks.size = s.blocks.size ∧ s'.outs = s.outs ∧ s'.cfgs = s.cfgs ∧
    (∀ i, b.toNat ≠ i → s'.blocks[i]? = s.blocks[i]?) ∧
    ∃ blk, s'.blocks[b.toNat]? = some blk ∧ blk.params = ps.toArray ∧
      blk.stmts.toList = body.1 ∧ blk.edge = body.2 := by
  cases h
  refine ⟨⟨⟨hs.tys, ?_, ?_⟩, hs.recs⟩, ⟨by simp, by simp, ?_, fun _ _ hr => hr⟩, ?_, rfl, rfl,
    fun i hi => ?_, ?_⟩
  · simp [Array.set!, hs.outs]
  · simp [Array.set!, hs.cfgs]
  · simp [Array.set!]
  · simp [Array.set!]
  · simp [Array.set!, hi]
  · simp [Array.set!, hb]

/-- After the continuation is filled, the release may add a Full block. It has no recorded
configuration, and its code is part of the enclosing release's implementation. -/
private theorem release_code (cx : LCx) (x : VarId) (xt : TyId) (rel : UInt32) (rq : Request) (y : Reply)
    (n : Opened) {ss : List Stmt} {ed : Edge} (hs : s.Ok) (hw : WF c s)
    (h : StateT.run (match cx.sig.kindOf xt with
      | .opt cls => do
        let br ← reserve "rel"
        let o ← fresh "o" cls
        setBlock br [(o, cls)] n.uses (← request rel rq y n.block o cls)
        let z ← fresh "o" cls
        return ([], .case (.var x) #[{ tag := "Empty", binds := #[], target := { block := n.block, args := #[] } },
          { tag := "Full", binds := #[z], target := { block := br, args := #[.var z] } }])
      | _ => request rel rq y n.block x xt) s = .ok ((ss, ed), s')) :
    s'.Ok ∧ Grows s s' ∧ Same 0 s.blocks.size s s' ∧
    (∀ (b : Nat) co, s'.cfgs[b]? = some (some co) → s.cfgs[b]? = some (some co)) ∧
    ∀ sf, Keep s s' sf →
      match cx.sig.kindOf xt with
      | .opt cls => ∃ br z o, z ∉ c.kept ∧ o ∉ c.kept ∧ ss = [] ∧
          ed = .case (.var x) #[{ tag := "Empty", binds := #[], target := { block := n.block, args := #[] } },
            { tag := "Full", binds := #[z], target := { block := br, args := #[.var z] } }] ∧
          ∃ blk, sf.blocks[br.toNat]? = some blk ∧ blk.params = #[(o, cls)] ∧
            RelCode sf.T c.kept rel rq y n.block o cls blk.stmts.toList blk.edge
      | _ => RelCode sf.T c.kept rel rq y n.block x xt ss ed := by
  split at h
  · obtain ⟨br, t, hb, h₁⟩ := bind_ok h
    obtain ⟨o, u, ho, h₂⟩ := bind_ok h₁
    obtain ⟨body, v, hr, h₃⟩ := bind_ok h₂
    obtain ⟨_, w, hset, h₄⟩ := bind_ok h₃
    obtain ⟨z, _, hz, hend⟩ := bind_ok h₄
    cases hend
    obtain ⟨id, okt, gt, dummy, rfl⟩ := reserve_ok hs hb
    obtain ⟨onew, oku, gu, bu, ou, cu, _⟩ := fresh_rel okt (hw.mono gt.names_le gt.blocks) ho
    have gsu := gt.trans gu
    obtain ⟨okv, gv, bv, ov, cv, code⟩ := request_ok oku (hw.mono gsu.names_le gsu.blocks) hr
    have lt : br.toNat < v.blocks.size := by rw [bv, bu, id]; simp
    obtain ⟨okw, gw, bw, ow, cw, old, blk, get, ps, stmts, edge⟩ := set_block okv lt hset
    have gsw := (gsu.trans gv).trans gw
    obtain ⟨znew, ok, gz, bz, oz, cz, _⟩ := fresh_rel okw (hw.mono gsw.names_le gsw.blocks) hz
    refine ⟨ok, gsw.trans gz, ?_, ?_, fun sf hk => ?_⟩
    · intro i _ hi
      have ne : br.toNat ≠ i := by omega
      rw [bz, old i ne, bv, bu, cz, cw, cv, cu, oz, ow, ov, ou]
      simp [Array.getElem?_push, hs.cfgs, hs.outs, Nat.ne_of_lt hi]
    · intro b co hc
      rw [cz, cw, cv, cu, Array.getElem?_push] at hc
      split at hc
      · cases hc
      · exact hc
    · have keep := hk.same br.toNat (by omega) (by rw [bz, bw]; exact lt)
      refine ⟨br, z, o, znew, onew, rfl, rfl, blk, keep.1.trans (by rw [bz, get]), ps, ?_⟩
      rw [stmts, edge]
      exact code sf (gw.trans (gz.trans hk.toGrows))
  · obtain ⟨ok, g, blocks, outs, cfgs, code⟩ := request_ok hs hw h
    exact ⟨ok, g, fun i _ _ => by rw [blocks, cfgs, outs]; exact ⟨rfl, rfl, rfl⟩,
      fun b co hc => by rwa [cfgs] at hc, fun sf hk => code sf hk.toGrows⟩

private theorem fill_rel {n : Opened} {body : List Stmt × Edge}
    (hs : s.Ok) (hn : n.block.toNat < s.blocks.size) (hp : n.params = [])
    (h : fill n c body s = .ok ((), s')) :
    s'.Ok ∧ Grows s s' ∧ s'.blocks.size = s.blocks.size ∧ Same (n.block.toNat + 1) s.blocks.size s s' ∧
    s'.cfgs[n.block.toNat]? = some (some c) ∧ ∃ blk, s'.blocks[n.block.toNat]? = some blk ∧
      blk.params = #[] ∧ blk.stmts.toList = body.1 ∧ blk.edge = body.2 := by
  unfold fill at h
  obtain ⟨_, t, hset, hrec⟩ := bind_ok h
  obtain ⟨ok, grows, size, outs, cfgs, old, blk, get, params, stmts, edge⟩ := set_block hs hn hset
  cases hrec
  rw [hp] at params
  refine ⟨⟨⟨ok.tys, ok.outs, ?_⟩, ok.recs⟩, ⟨grows.names, grows.tys, grows.blocks, grows.outs⟩,
    size, ?_, ?_, blk, get, params, stmts, edge⟩
  · simp [Array.set!, ok.cfgs]
  · intro i hi _
    have ne : n.block.toNat ≠ i := by omega
    exact ⟨old i ne, by simp [Array.set!, cfgs, ne], by rw [← outs]⟩
  · simp [Array.set!, cfgs, hs.cfgs, hn]

private theorem clean_cons (freshness : GenFreshGoal) (hc : c.ctl = .clean (x :: todo) next)
    (ih : ∀ c', GenLt cx c' c → GenOk cx c') : GenOk cx c := by
  intro s ss ed s' hs hw hct hg
  have grows := (freshness cx c s ss ed s' hs.toSized hg).1.toGrows
  rw [show c = { c with ctl := .clean (x :: todo) next } by rw [← hc], gen.eq_def] at hg
  dsimp only at hg
  obtain ⟨xt, t, hx, h⟩ := bind_ok hg
  change Except.ok (s.T x, s) = _ at hx
  cases hx
  split at h <;> try contradiction
  rename_i rel hrel
  split at h <;> try contradiction
  rename_i rq hrq
  split at h <;> try contradiction
  rename_i y hy
  -- Block n is reserved before the recursive call and filled with its result afterwards.
  obtain ⟨n, s₁, hn, h₁⟩ := bind_ok h
  obtain ⟨⟨bs, be⟩, s₂, hb, h₂⟩ := bind_ok h₁
  obtain ⟨_, s₃, hf, h₃⟩ := bind_ok h₂
  obtain ⟨id, params, ok₁, size₁, names, tys⟩ := open_rel hs hn
  let nb := remaining c x todo next
  have lt : GenLt cx nb c := by
    simp [GenLt, Prod.lex_def, Cfg.msr, nb, remaining, hc, SCtl.sz, SCtl.todo]
  have wf₁ : WF c s₁ := hw.mono (by simp [names]) (by simp [size₁])
  have ct : CtlOk cx nb s₁ := by
    have ht : s₁.T = s.T := by funext v; simp [GS.T, tys]
    unfold CtlOk
    rw [ht]
    exact remaining_ctl hc hct
  obtain ⟨ok₂, inner⟩ := ih nb lt s₁ bs be s₂ ok₁ (remaining_wf hc wf₁) ct hb
  have g₂ := (freshness cx nb s₁ bs be s₂ ok₁.toSized hb).1.toGrows
  have bound : n.block.toNat < s₂.blocks.size := by have := g₂.blocks; omega
  obtain ⟨ok₃, g₃, size₃, same, cfg, blk, get, ps, stmts, edge⟩ := fill_rel ok₂ bound params hf
  have g := g₂.trans g₃
  obtain ⟨ok, g', kept, cfgs, code⟩ :=
    release_code cx x (s.T x) rel rq y n ok₃ (wf₁.mono g.names_le g.blocks) h₃
  refine ⟨ok, fun sf hk hp => ?_⟩
  have later : Same 0 s₂.blocks.size s₃ s' := size₃ ▸ kept
  have fromBody : Same s₁.blocks.size s₂.blocks.size s₂ s' :=
    (same.mono (by omega) (Nat.le_refl _)).trans (later.mono (Nat.zero_le _) (Nat.le_refl _))
  have afterBody := g₃.trans g'
  have keepBody : Keep s₁ s₂ sf :=
    hk.inner afterBody fromBody (by omega) afterBody.blocks
  obtain ⟨impl, blocks⟩ := inner sf keepBody hp
  have keepN := hk.same n.block.toNat (by omega) (Nat.lt_of_lt_of_le bound afterBody.blocks)
  have atN := later n.block.toNat (Nat.zero_le _) bound
  have tx : sf.T x = s.T x :=
    (grows.trans hk.toGrows).T_eq hs.toSized (hw.kept x (by simp [Cfg.kept, Cfg.live, hc, SCtl.vars]))
  refine ⟨.release (n := n.block) hc (by rw [tx]; exact hrel) hrq hy ?_ ?_ ?_, ?_⟩
  · exact ⟨blk, keepN.1.trans (atN.1.trans get), by simp [ps]⟩
  · unfold GS.W
    rw [keepN.2.1, atN.2.1, cfg]
    rfl
  · rw [tx]
    exact code sf ⟨hk.toGrows, hk.same.mono (by omega) (Nat.le_refl _)⟩
  · intro i co hi hco
    have hcfg := cfgs i co hco
    have hi' := (Array.getElem?_eq_some_iff.mp hcfg).choose
    rw [ok₃.cfgs, size₃] at hi'
    by_cases he : i = n.block.toNat
    · subst i
      rw [cfg] at hcfg
      cases hcfg
      refine ⟨blk, atN.1.trans get, ?_⟩
      rw [stmts, edge]
      exact impl
    · have lo : s₁.blocks.size ≤ i := by omega
      obtain ⟨bi, ci, _⟩ := fromBody i lo hi'
      obtain ⟨block, hb', himpl⟩ := blocks i co lo (ci.symm.trans hco)
      exact ⟨block, bi.trans hb', himpl⟩

theorem p29 : GenCleanGoal := by
  intro freshness cx c _ clean ih
  unfold CleanCfg at clean
  split at clean <;> try contradiction
  rename_i todo next hc
  cases todo with
  | nil => exact clean_nil hc ih
  | cons x todo => exact clean_cons freshness hc ih

end CoreE.Problems
