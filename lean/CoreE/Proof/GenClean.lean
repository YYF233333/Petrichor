/-
Theorem 2, step 5: a cleanup: a release, or what follows the last one.
-/
import CoreE.Proof.Emit

namespace CoreE
open CoreK

variable {cx : LCx} {c : Cfg} {s s' : GS} {x : VarId} {todo : List VarId} {next : SNext}

private theorem done (hs : s.Ok) (c : Cfg) (ed : Edge)
    (hi : ∀ sf, Grows s sf → Impl cx (sf.entry cx) sf.T sf.W c [] ed) :
    s.Ok ∧ ∀ sf, Keep s s sf → Pend cx c sf →
      Impl cx (sf.entry cx) sf.T sf.W c [] ed ∧ Recorded cx s.blocks.size s sf :=
  ⟨hs, fun sf hk _ => ⟨hi sf hk.toGrows, hs.no_records⟩⟩

private theorem clean_nil (hc : c.ctl = .clean [] next)
    (ih : ∀ c', GenLt cx c' c → GenOk cx c') : GenOk cx c := by
  intro s ss ed s' hs hw hct hg
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc
  subst ctl
  rw [gen.eq_def] at hg
  cases next with
  | ret as =>
    have hw' : WF { ctl := .ret as, gam, held, joins, lvl, sk, runCtx, ctxVar, loans } s := by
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

/-- The local function `rel1` in `gen`, used both directly and inside the Full block. -/
private def request (rel : UInt32) (rq : Request) (y : Reply) (n : BlockId) (a : VarId) (ty : TyId) :
    GenM (List Stmt × Edge) := do
  let pt := (rq.params[0]?).getD noRef
  let edge (v : VarId) : Edge :=
    .ask (opRef rq.name rel) #[.var v] .none #[{ tag := y.tag, binds := #[], target := { block := n, args := #[] } }]
  if ty == pt then return ([], edge a)
  let v ← fresh "o" pt
  return ([.pure v pt (opRef "view" noRef) #[.var a]], edge v)

private theorem request_ok {rel : UInt32} {rq : Request} {y : Reply} {n : BlockId} {a : VarId} {ty : TyId}
    {body : List Stmt × Edge} (hs : s.Ok) (hw : WF c s)
    (h : request rel rq y n a ty s = .ok (body, s')) :
    ∃ vs ts, NewVars s s' vs ts ∧
    ∀ sf, Grows s' sf → RelCode sf.T c.kept rel rq y n a ty body.1 body.2 := by
  unfold request at h
  dsimp only at h
  split at h
  · rename_i he
    cases h
    exact ⟨_, _, .nil hs, fun _ _ => by simp [RelCode, beq_iff_eq.mp he]⟩
  · rename_i he
    obtain ⟨v, t, hv, ht⟩ := bind_ok h
    cases ht
    have var := fresh_new hs hv
    refine ⟨_, _, var, fun sf g => ?_⟩
    simp only [RelCode, mt beq_iff_eq.mpr he, ↓reduceIte]
    exact ⟨v, var.not_kept hw v List.mem_cons_self, var.type_in g, rfl, rfl⟩

/-- After the continuation is filled, the release may add a Full block. It has no recorded
configuration, and its code is part of the enclosing release's implementation. -/
private theorem release_code (cx : LCx) (x : VarId) (xt : TyId) (rel : UInt32) (rq : Request) (y : Reply)
    (n : Opened) {ss : List Stmt} {ed : Edge} (hs : s.Ok) (hw : WF c s)
    (h : StateT.run (match cx.sig.kindOf xt with
      | .opt cls => do
        let br ← reserve "rel"
        let o ← fresh "o" cls
        setBlock br [(o, cls)] n.uses (← request rel rq y n.block o cls) n.facts
        let z ← fresh "o" cls
        return ([], .case (.var x) #[{ tag := "Empty", binds := #[], target := { block := n.block, args := #[] } },
          { tag := "Full", binds := #[z], target := { block := br, args := #[.var z] } }])
      | _ => request rel rq y n.block x xt) s = .ok ((ss, ed), s')) :
    s'.Ok ∧ Grows s s' ∧ Same 0 s.blocks.size s s' ∧
    (∀ (b : Nat) co, s'.cfgs[b]? = some (some co) → b < s.blocks.size) ∧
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
    have nb := reserve_new hs hb
    have wo := nb.grows.wf hw
    have param := fresh_new nb.ok ho
    obtain ⟨_, _, req, code⟩ := request_ok param.ok (param.grows.wf wo) hr
    have vars := param.append req
    have lt := Nat.lt_of_lt_of_le nb.lt vars.grows.blocks
    obtain ⟨set, cfgs⟩ := set_sets vars.ok lt hset
    have gsw := (nb.grows.trans vars.grows).trans set.grows
    have bind := fresh_new set.ok hz
    refine ⟨bind.ok, gsw.trans bind.grows, ?_, ?_, fun sf hk => ?_⟩
    · apply ((nb.same 0).trans (vars.same _ _)).trans
      exact (set.same cfgs (.inr (Nat.le_of_eq nb.id.symm))).trans (bind.same _ _)
    · intro i co hc
      rw [bind.cfgs, cfgs, vars.cfgs] at hc
      apply nb.old (nb.ok.cfg_lt hc)
      rintro rfl
      rw [nb.empty] at hc
      cases hc
    · obtain ⟨blk, get, ps, stmts, edge⟩ := set.code
      have keep := hk.same br.toNat (Nat.le_of_eq nb.id.symm) (by rw [bind.size, set.size]; exact lt)
      refine ⟨br, z, o, bind.not_kept (gsw.wf hw) z List.mem_cons_self,
        param.not_kept wo o List.mem_cons_self, rfl, rfl, blk, keep.1.trans (by rw [bind.blocks, get]), ps, ?_⟩
      rw [stmts, edge]
      exact code sf (set.grows.trans (bind.grows.trans hk.toGrows))
  · obtain ⟨_, _, req, code⟩ := request_ok hs hw h
    exact ⟨req.ok, req.grows, req.same _ _, fun _ _ hc => hs.cfg_lt (by rwa [req.cfgs] at hc),
      fun sf hk => code sf hk.toGrows⟩

private theorem clean_cons (freshness : GenFreshGoal) (hc : c.ctl = .clean (x :: todo) next)
    (ih : ∀ c', GenLt cx c' c → GenOk cx c') : GenOk cx c := by
  intro s ss ed s' hs hw hct hg
  rw [show c = { c with ctl := .clean (x :: todo) next } by rw [← hc], gen.eq_def] at hg
  dsimp only at hg
  obtain ⟨xt, t, hx, h⟩ := bind_ok hg
  change Except.ok (s.T x, s) = _ at hx
  cases hx
  change StateT.run _ _ = _ at h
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
  obtain ⟨op, _, params⟩ := open_empty hs hn
  let nb := remaining c x todo next
  have lt : GenLt cx nb c := by
    simp [GenLt, Prod.lex_def, Cfg.msr, nb, remaining, hc, SCtl.sz, SCtl.todo]
  have wf₁ : WF c s₁ := op.grows.wf hw
  have ct : CtlOk cx nb s₁ := by
    have ht : s₁.T = s.T := by funext v; simp [GS.T, op.tys]
    unfold CtlOk
    rw [ht]
    exact remaining_ctl hc hct
  obtain ⟨ok₂, inner⟩ := ih nb lt s₁ bs be s₂ op.ok (remaining_wf hc wf₁) ct hb
  have g₂ := (freshness cx nb s₁ bs be s₂ op.ok.toSized hb).1.toGrows
  have bound := Nat.lt_of_lt_of_le op.lt g₂.blocks
  have f := fill_fills ok₂ bound hf
  have g := g₂.trans f.grows
  obtain ⟨ok, g', kept, cfgs, code⟩ :=
    release_code cx x (s.T x) rel rq y n f.ok (g.wf wf₁) h₃
  refine ⟨ok, fun sf hk hp => ?_⟩
  have fromBody := (f.after op.lt).trans (kept.mono (Nat.zero_le _) f.grows.blocks)
  have afterBody := f.grows.trans g'
  have keepBody := hk.inner afterBody fromBody op.grows.blocks afterBody.blocks
  obtain ⟨impl, blocks⟩ := inner sf keepBody hp
  have before := kept.mono (Nat.zero_le s.blocks.size) (Nat.le_refl _)
  have saved := before.trans (hk.same.mono (Nat.le_refl _) g'.blocks)
  have keepN := saved n.block.toNat (Nat.le_of_eq op.id.symm) (f.ok.cfg_lt f.cfg)
  obtain ⟨ps, cfg⟩ := f.target (cx := cx) (ps := []) keepN params
  have grows := (op.grows.trans g).trans g'
  have tx : sf.T x = s.T x :=
    (grows.trans hk.toGrows).T_eq hs.toSized (hw.kept x (by simp [Cfg.kept, Cfg.live, hc, SCtl.vars]))
  refine ⟨.release (n := n.block) hc (by rw [tx]; exact hrel) hrq hy ps cfg ?_, ?_⟩
  · rw [tx]
    exact code sf ⟨hk.toGrows, hk.same.mono (op.grows.trans g).blocks (Nat.le_refl _)⟩
  · have recs := f.recorded op.id op.size impl blocks
    exact fun i co hi hco => recorded_at recs before hi (cfgs i co hco) hco

theorem genOk_clean : GenStep CleanCfg := by
  intro cx c _ clean ih
  unfold CleanCfg at clean
  split at clean <;> try contradiction
  rename_i todo next hc
  cases todo with
  | nil => exact clean_nil hc ih
  | cons x todo => exact clean_cons gen_fresh hc ih

end CoreE
