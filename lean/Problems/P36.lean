import Problems.Goals

namespace CoreE.Problems
open CoreK

private theorem bind_ok {α β : Type} {m : GenM α} {k : α → GenM β} {s u : GS} {y : β}
    (h : (m >>= k) s = .ok (y, u)) : ∃ x t, m s = .ok (x, t) ∧ k x t = .ok (y, u) := by
  change (m s >>= fun p => k p.1 p.2) = .ok (y, u) at h
  obtain ⟨⟨x, t⟩, hm, hk⟩ := Except.bind_ok_iff.mp h
  exact ⟨x, t, hm, hk⟩

private theorem need_ok {α : Type} {b : Bool} {msg : String} {k : Unit → GenM α} {s t : GS} {x : α}
    (h : (need b msg >>= k) s = .ok (x, t)) : b = true ∧ k () s = .ok (x, t) := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

private abbrev Code := List Stmt × Edge

private def Implements (cx : LCx) (d : Cfg) (body : Code) (sf : GS) : Prop :=
  Impl cx (sf.entry cx) sf.T sf.W d body.1 body.2

private def Written (cx : LCx) (sf : GS) (b : Nat) : Prop :=
  ∀ d, sf.W b = some d → ∃ blk, sf.blocks[b]? = some blk ∧
    Impl cx (sf.entry cx) sf.T sf.W d blk.stmts.toList blk.edge

/-- From the initial state `s` up to `t`, every recorded block implements its
configuration and `P` collects the facts needed for the enclosing edge. While
generating a block's body, `slot` exempts just that block from the requirement
that the final state preserve the blocks already generated. -/
private structure History (cx : LCx) (c : Cfg) (s t : GS) (P : GS → Prop)
    (slot : Option Nat := none) : Prop where
  ok : t.Ok
  grow : Grows s t
  reserved : ∀ b, slot = some b → s.blocks.size ≤ b ∧ b < t.blocks.size ∧ t.cfgs[b]? = some none
  post : ∀ sf, Grows t sf → Pend cx c sf →
    (∀ b, s.blocks.size ≤ b → b < t.blocks.size → slot ≠ some b →
      sf.blocks[b]? = t.blocks[b]? ∧ sf.cfgs[b]? = t.cfgs[b]? ∧ sf.outs[b]? = t.outs[b]?) →
    P sf ∧ ∀ b, s.blocks.size ≤ b → b < t.blocks.size → slot ≠ some b → Written cx sf b

variable {cx : LCx} {c d : Cfg} {s t u : GS} {P Q : GS → Prop} {slot : Option Nat}
  {body : Code} {ob : Opened} {hint : String} {ty : TyId} {x : VarId}

private theorem start (cx : LCx) (c : Cfg) (h : s.Ok) : History cx c s s (Grows s) :=
  ⟨h, ⟨List.prefix_refl _, List.prefix_refl _, Nat.le_refl _, fun _ _ e => e⟩,
    by simp, fun _ g _ _ => ⟨g, fun _ hl hh => False.elim (Nat.not_lt_of_ge hl hh)⟩⟩

private theorem History.map (a : History cx c s t P slot) (f : ∀ sf, P sf → Q sf) :
    History cx c s t Q slot := by
  refine ⟨a.ok, a.grow, a.reserved, fun sf g p k => ?_⟩
  obtain ⟨h, w⟩ := a.post sf g p k
  exact ⟨f sf h, w⟩

private theorem History.finish (a : History cx c s t (Implements cx c body)) :
    t.Ok ∧ ∀ sf, Keep s t sf → Pend cx c sf →
      Implements cx c body sf ∧ ∀ b co, s.blocks.size ≤ b → t.cfgs[b]? = some (some co) →
        ∃ blk, t.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge := by
  refine ⟨a.ok, fun sf k p => ?_⟩
  obtain ⟨h, w⟩ := a.post sf k.toGrows p (fun b l r _ => k.same b l r)
  refine ⟨h, fun b co l hc => ?_⟩
  have r := (Array.getElem?_eq_some_iff.mp hc).choose
  rw [a.ok.cfgs] at r
  obtain ⟨hb, hw, _⟩ := k.same b l r
  rw [← hb]
  exact w b l r (by simp) co (by simp [GS.W, hw, hc])

private structure WaitStart (cx : LCx) (c : Cfg) (s : GS) : Prop where
  fresh : GenFreshGoal
  wf : WF c s
  ih : ∀ d, GenLt cx d c → GenOk cx d
  stop : (exitOf cx .stop).isSome
  pos : 0 < c.ctl.sz

private theorem History.call (a : History cx c s t P slot) (ctx : WaitStart cx c s)
    (lt : GenLt cx d c) (wd : WF d t) (cd : CtlOk cx d t)
    (frames : ∀ b l, SFrame.out b l ∈ d.sk → SFrame.out b l ∈ c.sk)
    (h : gen cx d t = .ok (body, u)) :
    History cx c s u (fun sf => P sf ∧ Implements cx d body sf) slot := by
  obtain ⟨grow, _, outs, _⟩ := ctx.fresh cx d t body.1 body.2 u a.ok.toSized h
  obtain ⟨ok, post⟩ := ctx.ih d lt t body.1 body.2 u a.ok wd cd h
  -- A changed merge record would require a frame of c targeting a block added since s.
  have same : Same s.blocks.size t.blocks.size t u := by
    intro b l r
    have pre {α : Type} {xs ys : Array α} (hp : xs.toList <+: ys.toList) (lt : b < xs.size) :
        ys[b]? = xs[b]? := by
      obtain ⟨z, hz⟩ := hp
      rw [← Array.getElem?_toList, ← hz, List.getElem?_append_left (by simpa using lt),
        Array.getElem?_toList]
    refine ⟨pre grow.blocksPre r, pre grow.cfgsPre (by rw [a.ok.cfgs]; exact r), ?_⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨ob, live, hm, rfl⟩ := outs b r hn
    exact Nat.not_lt_of_ge l (ctx.wf.outs ob live (frames ob live hm)).1
  refine ⟨ok, a.grow.trans grow.toGrows, ?_, fun sf g p k => ?_⟩
  · intro b e
    obtain ⟨l, r, hc⟩ := a.reserved b e
    exact ⟨l, Nat.lt_of_lt_of_le r grow.blocks, (same b l r).2.1.trans hc⟩
  have kept : Same t.blocks.size u.blocks.size u sf := by
    intro b l r
    exact k b (Nat.le_trans a.grow.blocks l) r fun e => Nat.not_lt_of_ge l (a.reserved b e).2.1
  obtain ⟨old, w⟩ := a.post sf (grow.toGrows.trans g) p fun b l r ne => by
    obtain ⟨h₁, h₂, h₃⟩ := k b l (Nat.lt_of_lt_of_le r grow.blocks) ne
    obtain ⟨e₁, e₂, e₃⟩ := same b l r
    exact ⟨h₁.trans e₁, h₂.trans e₂, h₃.trans e₃⟩
  obtain ⟨impl, recs⟩ := post sf ⟨g, kept⟩ (fun b l hm => p b l (frames b l hm))
  refine ⟨⟨old, impl⟩, fun b l r ne => ?_⟩
  by_cases lo : t.blocks.size ≤ b
  · obtain ⟨hb, hc, _⟩ := kept b lo r
    intro co he
    rw [hb]
    apply recs b co lo
    simp only [GS.W, hc] at he
    cases hcfg : u.cfgs[b]? <;> simp [hcfg] at he
    exact congrArg some he
  · exact w b l (by omega) ne

private theorem History.alloc (a : History cx c s t P slot) (hw : WF c s)
    (h : fresh hint ty t = .ok (x, u)) :
    x ∉ c.live ∧ x.toNat < u.names.size ∧ u.T x = ty ∧
      History cx c s u (fun sf => P sf ∧ sf.T x = ty) slot := by
  obtain ⟨_, hx, rfl⟩ := fresh_ok h
  have ok := a.ok
  have tyx : (t.tys.push ty)[x.toNat]? = some ty := by
    rw [hx, ← ok.tys, Array.getElem?_push_size]
  have step : Grows t { t with names := t.names.push s!"{hint}_{x}", tys := t.tys.push ty } :=
    ⟨⟨[s!"{hint}_{x}"], by simp⟩, ⟨[ty], by simp⟩, Nat.le_refl _, fun _ _ e => e⟩
  refine ⟨(hw.mono a.grow.names_le a.grow.blocks).not_live hx, by simp [hx],
    by simp [GS.T, tyx], ?_, a.grow.trans step, a.reserved, fun sf g p k => ?_⟩
  · refine ⟨⟨by simp [ok.tys], ok.outs, ok.cfgs⟩, fun b r hr => ?_⟩
    have old := ok.recs b r hr
    exact ⟨fun v hv => by simpa using Nat.lt_succ_of_lt (old.uses v hv), old.nodup, old.holds, old.pos⟩
  obtain ⟨prev, w⟩ := a.post sf (step.trans g) p k
  refine ⟨⟨prev, ?_⟩, w⟩
  rw [g.T_eq ⟨by simp [ok.tys], ok.outs, ok.cfgs⟩ (by simp [hx])]
  simp [GS.T, tyx]

private theorem History.newVar (a : History cx c s t P slot) (hw : WF c s)
    (h : fresh hint ty t = .ok (x, u)) : x ∉ c.live ∧ History cx c s u P slot := by
  obtain ⟨hx, _, _, a'⟩ := a.alloc hw h
  exact ⟨hx, a'.map (fun _ h => h.1)⟩

private theorem History.reserveBlock {b : BlockId} (a : History cx c s t P)
    (h : reserve hint t = .ok (b, u)) :
    History cx c s u P (some b.toNat) := by
  by_cases big : noRef.toNat ≤ t.blocks.size
  · simp [reserve, big, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  simp [reserve, big, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
    StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have lt : t.blocks.size < 4294967296 := by simp [noRef] at big; omega
  have eq : (UInt32.ofNat t.blocks.size).toNat = t.blocks.size := by simp [Nat.mod_eq_of_lt lt]
  rw [eq]
  have ok := a.ok
  have push {α : Type} {xs : Array α} {i : Nat} {x : α} (h : i < xs.size) :
      (xs.push x)[i]? = xs[i]? := by rw [Array.getElem?_push_lt h, getElem?_pos xs i h]
  have grow : ∀ blk : Block, Grows t
      { t with blocks := t.blocks.push blk, outs := t.outs.push none, cfgs := t.cfgs.push none } := by
    intro blk
    refine ⟨List.prefix_refl _, List.prefix_refl _, by simp, fun i r e => ?_⟩
    exact (push (Array.getElem?_eq_some_iff.mp e).choose).trans e
  refine ⟨?_, a.grow.trans (grow _), ?_, fun sf g p k => ?_⟩
  · refine ⟨⟨ok.tys, by simp [ok.outs], by simp [ok.cfgs]⟩, fun i r hi => ?_⟩
    have ilt := (Array.getElem?_eq_some_iff.mp hi).choose
    simp only [Array.size_push] at ilt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ilt) with l | e
    · rw [push l] at hi
      exact ok.recs i r hi
    · simp [e] at hi
  · rintro _ ⟨⟩
    exact ⟨a.grow.blocks, by simp, by simp [← ok.cfgs]⟩
  · obtain ⟨old, w⟩ := a.post sf ((grow _).trans g) p fun i l r _ => by
      have hi := k i l (by simp; omega) (by simp; omega)
      simpa only [push r, push (show i < t.cfgs.size by rwa [ok.cfgs]),
        push (show i < t.outs.size by rwa [ok.outs])] using hi
    refine ⟨old, fun i l r ne => w i l ?_ (by simp)⟩
    simp only [Array.size_push] at r
    simp at ne
    omega

private theorem History.openEmpty (a : History cx c s t P)
    (h : openBlock cx hint d [] t = .ok (ob, u)) :
    ob.params = [] ∧ History cx c s u P (some ob.block.toNat) := by
  unfold openBlock at h
  obtain ⟨b, v, hb, h⟩ := bind_ok h
  have av := a.reserveBlock hb
  cases hr : d.runCtx <;> rw [hr] at h <;> cases h <;> exact ⟨rfl, av⟩

private theorem History.openOne (a : History cx c s t P) (hw : WF c s)
    (h : openBlock cx hint d [ty] t = .ok (ob, u)) :
    ∃ y, ob.payload = [y] ∧ ob.params = [(y, ty)] ∧ y ∉ c.live ∧ y.toNat < u.names.size ∧
      History cx c s u (fun sf => P sf ∧ sf.T y = ty) (some ob.block.toNat) := by
  unfold openBlock at h
  obtain ⟨b, v, hb, h⟩ := bind_ok h
  obtain ⟨zs, w, hz, h⟩ := bind_ok h
  rw [List.mapM_cons] at hz
  obtain ⟨y, w', hy, hh⟩ := bind_ok hz
  have av := a.reserveBlock hb
  obtain ⟨freshY, lt, hty, aw⟩ := av.alloc hw hy
  cases hh
  cases hr : d.runCtx <;> rw [hr] at h <;> cases h <;>
    exact ⟨y, rfl, congrArg (fun z => [(y, z)]) hty, freshY, lt, aw⟩

private def HasCode (ob : Opened) (body : Code) (sf : GS) : Prop :=
  ∃ blk, sf.blocks[ob.block.toNat]? = some blk ∧ blk.params = ob.params.toArray ∧
    blk.stmts = body.1.toArray ∧ blk.edge = body.2

private theorem History.close {cfg : Option Cfg} (a : History cx c s t P (some ob.block.toNat))
    (h : (match cfg with
      | some co => fill ob co body
      | none => setBlock ob.block ob.params ob.uses body ob.facts) t = .ok ((), u))
    (impl : ∀ sf, P sf → ∀ co, cfg = some co → Implements cx co body sf) :
    History cx c s u (fun sf => P sf ∧ HasCode ob body sf ∧ sf.W ob.block.toNat = cfg) := by
  let i := ob.block.toNat
  obtain ⟨l, r, he⟩ := a.reserved i rfl
  have rc : i < t.cfgs.size := by rwa [a.ok.cfgs]
  have shape : ∃ blk : Block, blk.params = ob.params.toArray ∧ blk.stmts = body.1.toArray ∧
      blk.edge = body.2 ∧ u = { t with blocks := t.blocks.set! i blk, cfgs := t.cfgs.set! i cfg } := by
    cases cfg with
    | some co => cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
    | none =>
      have unchanged : t.cfgs.set! i none = t.cfgs := by
        have val : t.cfgs[i] = none := (Array.getElem?_eq_some_iff.mp he).choose_spec
        simp [Array.set!, Array.setIfInBounds, rc, ← val]
      rw [unchanged]
      cases h
      exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨blk, hp, hs, hed, rfl⟩ := shape
  have step : Grows t { t with blocks := t.blocks.set! i blk, cfgs := t.cfgs.set! i cfg } :=
    ⟨List.prefix_refl _, List.prefix_refl _, by simp, fun _ _ e => e⟩
  refine ⟨⟨⟨a.ok.tys, by simp [a.ok.outs], by simp [a.ok.cfgs]⟩, a.ok.recs⟩,
    a.grow.trans step, by simp, fun sf g p k => ?_⟩
  simp only [Array.size_set!] at k ⊢
  obtain ⟨prev, w⟩ := a.post sf (step.trans g) p fun j lj rj ne => by
    have ij : i ≠ j := fun e => ne (congrArg some e)
    simpa only [Array.set!, Array.getElem?_setIfInBounds_ne ij] using k j lj rj (by simp)
  obtain ⟨hb, hc, _⟩ := k i l r (by simp)
  have found : sf.blocks[i]? = some blk := hb.trans (by simp [Array.set!, r])
  have recorded : sf.W i = cfg := by simp [GS.W, hc, Array.set!, rc]
  refine ⟨⟨prev, ⟨blk, found, hp, hs, hed⟩, recorded⟩, fun j lj rj _ => ?_⟩
  by_cases ij : i = j
  · subst j
    intro co hco
    refine ⟨blk, found, ?_⟩
    rw [hs, List.toList_toArray, hed]
    exact impl sf prev co (recorded.symm.trans hco)
  · exact w j lj rj (fun e => ij (Option.some.inj e))

private def AtBlock (cx : LCx) (b : BlockId) (ps : List VarId) (d : Cfg) (sf : GS) : Prop :=
  Params (sf.entry cx) sf.T b.toNat ps ∧ sf.W b.toNat = some d

private theorem History.filled {ps : List VarId} (a : History cx c s t P (some ob.block.toNat))
    (h : fill ob d body t = .ok ((), u))
    (proof : ∀ sf, P sf → ob.params = ps.map (fun y => (y, sf.T y)) ∧ Implements cx d body sf) :
    History cx c s u (fun sf => P sf ∧ AtBlock cx ob.block ps d sf) := by
  have done := a.close (cfg := some d) (body := body) h fun sf p co e => by
    cases e
    exact (proof sf p).2
  apply done.map
  rintro sf ⟨p, ⟨blk, hb, hp, _⟩, hc⟩
  exact ⟨p, ⟨blk, hb, by rw [hp, List.toList_toArray, (proof sf p).1]⟩, hc⟩

private theorem ctl_wf {ctl : SCtl} (hw : WF c s)
    (h : ∀ v ∈ ctl.vars, v.toNat < s.names.size) : WF { c with ctl } s := by
  refine ⟨fun v hv => ?_, hw.joins, hw.held, hw.outs⟩
  rw [Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups, List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · exact hw.kept v (List.mem_append_left _ (List.mem_eraseDups.mpr (List.mem_append_left _ hv)))
  · exact h v hv
  · exact hw.kept v (List.mem_append_right _ hv)

private theorem exit_wf {k : ExitKind} {as : List Atom} {rest : List (Nat × VarId)}
    (cx : LCx) (hw : WF c s) (sub : rest.Sublist c.held) (h : ∀ v ∈ atomVars as, v.toNat < s.names.size) :
    WF (exitBy cx c k as rest) s := by
  have held : ∀ v ∈ c.held.map (·.2), v.toNat < s.names.size :=
    fun v hv => hw.kept v (by simp [Cfg.kept, Cfg.live, hv])
  have rest' : ∀ v ∈ rest.map (·.2), v.toNat < s.names.size :=
    fun v hv => held v ((sub.map Prod.snd).subset hv)
  unfold exitBy
  split <;> refine ⟨fun v hv => ?_, by simp [exitCfg], hw.held, by simp [exitCfg]⟩ <;>
    simp [Cfg.kept, Cfg.live, exitCfg, SCtl.vars, SNext.vars, atomVars] at hv <;>
    grind [atomVars]

private theorem exit_lt {k : ExitKind} {as : List Atom} {rest : List (Nat × VarId)}
    (hp : 0 < c.ctl.sz) : GenLt cx (exitBy cx d k as rest) c := by
  apply Prod.Lex.left
  simp only [Cfg.msr, exitBy_sz, exitBy_sk, skSz]
  omega

private def StopArm (cx : LCx) (c base : Cfg) (b : BlockId) (sf : GS) : Prop :=
  ∃ y, y ∉ c.live ∧ sf.T y = reasonTy cx ∧ AtBlock cx b [y] (exitBy cx base .stop [.var y] base.held) sf

private theorem History.stopBlock {base : Cfg} {v w : GS}
    (a : History cx c s t P) (ctx : WaitStart cx c s) (wb : WF base s)
    (ho : openBlock cx hint (exitBy cx base .stop [] base.held) [reasonTy cx] t = .ok (ob, u))
    (hg : gen cx d u = .ok (body, v)) (h : fill ob d body v = .ok ((), w))
    (he : let eb := exitBy cx base .stop [] base.held
          d = exitBy cx eb .stop (ob.payload.map Atom.var) eb.held) :
    History cx c s w (fun sf => P sf ∧ StopArm cx c base ob.block sf) := by
  obtain ⟨y, hy, hp, freshY, lt, au⟩ := a.openOne ctx.wf ho
  have eq : d = exitBy cx base .stop [.var y] base.held := by
    rw [he, hy]
    simp only [exitBy, exitCfg]
    split <;> rfl
  rw [eq] at hg h
  have wd := exit_wf (as := [.var y]) (k := .stop) cx
    (wb.mono au.grow.names_le au.grow.blocks) (List.Sublist.refl base.held)
    (by simpa [atomVars] using lt)
  have av := au.call ctx (exit_lt ctx.pos) wd
    (by unfold exitBy; split <;> simp [CtlOk, exitCfg, ctx.stop])
    (by simp [exitBy_sk]) hg
  have aw := av.filled (ps := [y]) h fun _ p => ⟨by simp [hp, p.1.2], p.2⟩
  exact aw.map fun _ ⟨⟨⟨p, yt⟩, _⟩, block⟩ => ⟨p, y, freshY, yt, block⟩

variable {q cv : VarId} {l : String} {sid : UInt32} {next : SPlanNext}

private def wakeCfg (cx : LCx) (c : Cfg) (y : VarId) : Cfg :=
  let co := { c with ctl := .ret [.var y] }
  checkedCfg cx co (.ret [.var y]) co

private theorem History.woke (a : History cx c s t P) (ctx : WaitStart cx c s)
    (hc : c.ctl = .park (.var q) l) {v : GS} {k : Unit → GenM Code}
    (ho : openBlock cx "woke" { c with ctl := .ret [] } [ty] t = .ok (ob, u))
    (h : (let as := ob.payload.map Atom.var
          let co := { c with ctl := .ret as }
          match planVar cx co with
          | some (x, i) => do
            let d := { co with ctl := .plan x i (.ret as) }
            let r ← fill ob d (← gen cx d)
            k r
          | none => do
            let r ← fill ob co (← gen cx co)
            k r) u = .ok (body, v)) :
    ∃ w, History cx c s w (fun sf => P sf ∧
      ∃ y, y ∉ c.live ∧ sf.T y = ty ∧ AtBlock cx ob.block [y] (wakeCfg cx c y) sf) ∧ k () w = .ok (body, v) := by
  obtain ⟨y, hy, hp, freshY, lt, au⟩ := a.openOne ctx.wf ho
  have run : (do
      let r ← fill ob (wakeCfg cx c y) (← gen cx (wakeCfg cx c y))
      k r) u = .ok (body, v) := by
    simp only [hy, List.map_cons, List.map_nil] at h
    simp only [wakeCfg, checkedCfg]
    cases e : planVar cx { c with ctl := .ret [.var y] } with
    | none => rw [e] at h; exact h
    | some p => cases p; rw [e] at h; exact h
  obtain ⟨b, w, hg, rest⟩ := bind_ok run
  obtain ⟨⟨⟩, w₁, hf, hk⟩ := bind_ok rest
  have gt : GenLt cx (wakeCfg cx c y) c := by
    simp only [wakeCfg, checkedCfg]
    split <;> simp [GenLt, Prod.lex_def, Cfg.msr, hc, SCtl.sz, SCtl.todo, SCtl.rank, SPlanNext.w]
  have wd : WF (wakeCfg cx c y) u := by
    simp only [wakeCfg, checkedCfg]
    split <;> apply ctl_wf (ctx.wf.mono au.grow.names_le au.grow.blocks) <;>
      simpa [SCtl.vars, SPlanNext.vars, atomVars] using lt
  have cd : CtlOk cx (wakeCfg cx c y) u := by
    simp only [wakeCfg, checkedCfg]
    split
    · assumption
    · trivial
  have aw := au.call ctx gt wd cd (by simp only [wakeCfg, checkedCfg]; split <;> simp) hg
  have av := aw.filled (ps := [y]) hf fun _ p => ⟨by simp [hp, p.1.2], p.2⟩
  exact ⟨w₁, av.map (fun _ ⟨⟨⟨p, yt⟩, _⟩, block⟩ => ⟨p, y, freshY, yt, block⟩), hk⟩

private theorem raiser_ok {k : String} {r : { x : UInt32 // cx.quiet x = true }}
    (h : raiser cx k t = .ok (r, u)) : cx.p.failOf k = some r.val ∧ u = t := by
  unfold raiser at h
  cases e : cx.p.failOf k with
  | none => rw [e] at h; cases h
  | some x =>
    by_cases q : cx.quiet x = true
    · simp only [e, q, ↓reduceDIte] at h
      cases h
      exact ⟨rfl, rfl⟩
    · simp only [e, q] at h
      cases h

private theorem History.deep (a : History cx c s t P) (ctx : WaitStart cx c s)
    (hc : c.ctl = .park (.var q) l) {k : Option Target → GenM Code}
    (h : (match cx.sig.callPres with
      | [] => pure none >>= k
      | [pr] => do
        let ⟨r, _hq⟩ ← raiser cx pr.fault
        let db ← openBlock cx "deep" c []
        let d := { c with ctl := .exec (.ask r) l [.lit (.loc l)] }
        fill db d (← gen cx d)
        let deep : Option Target ← pure (some { block := db.block, args := #[] })
        k deep
      | _ => throw "the call key has more than one precondition" >>= k) t = .ok (body, u)) :
    ∃ target v, History cx c s v (fun sf => P sf ∧ DeepImpl cx (sf.entry cx) sf.T sf.W c l target) ∧
      k target v = .ok (body, u) := by
  rcases pres : cx.sig.callPres with _ | ⟨pr, _ | ⟨a', rest⟩⟩ <;> rw [pres] at h
  · exact ⟨none, t, a.map (fun _ p => ⟨p, pres⟩), h⟩
  · obtain ⟨⟨r, quiet⟩, t1, hr, h⟩ := bind_ok h
    obtain ⟨raised, same⟩ := raiser_ok hr
    subst t1
    obtain ⟨db, v, hv, h⟩ := bind_ok h
    obtain ⟨code, w, hg, h⟩ := bind_ok h
    obtain ⟨⟨⟩, w₁, hf, h⟩ := bind_ok h
    obtain ⟨params, av⟩ := a.openEmpty hv
    have gt : GenLt cx { c with ctl := .exec (.ask r) l [.lit (.loc l)] } c := by
      simp [GenLt, Prod.lex_def, Cfg.msr, hc, SCtl.sz, SCtl.todo, SCtl.rank, quiet]
    have aw := av.call ctx gt
      (ctl_wf (ctx.wf.mono av.grow.names_le av.grow.blocks) (by simp [SCtl.vars, atomVars]))
      (by trivial) (fun _ _ e => e) hg
    have done := aw.filled (ps := []) hf fun _ p => ⟨params, p.2⟩
    exact ⟨some { block := db.block, args := #[] }, w₁,
      done.map (fun _ p => ⟨p.1.1, pr, r, pres, raised, quiet, rfl, p.2⟩), h⟩
  · cases h

private theorem park_step {ticket : Atom} (hf : GenFreshGoal) (hc : c.ctl = .park ticket l)
    (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed u ok hw _ hg
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  rw [gen.eq_def] at hg
  apply History.finish (body := (ss, ed))
  obtain ⟨task, h₁⟩ := need_ok hg
  obtain ⟨stop, h₂⟩ := need_ok h₁
  cases ticket with
  | lit => cases h₂
  | var q =>
    let base : Cfg := { ctl := .park (.var q) l, gam, held, joins, lvl, sk, runCtx, ctxVar }
    have ctx : WaitStart cx base s := ⟨hf, hw, ih, stop, Nat.zero_lt_succ _⟩
    obtain ⟨ty, s₁, ht, h₃⟩ := bind_ok h₂
    change Except.ok (s.T q, s) = Except.ok (ty, s₁) at ht
    cases ht
    cases kind : cx.sig.kindOf (s.T q) <;> rw [kind] at h₃ <;> try cases h₃
    rename_i rt
    obtain ⟨woke, t, ho, h⟩ := bind_ok h₃
    have a := start cx base ok
    obtain ⟨t₁, a₁, h⟩ := a.woke ctx (q := q) (l := l) rfl ho h
    obtain ⟨st, t₂, hs, h⟩ := bind_ok h
    obtain ⟨b, t₃, hb, h⟩ := bind_ok h
    obtain ⟨⟨⟩, t₄, hfill, h⟩ := bind_ok h
    have a₂ := a₁.stopBlock ctx hw hs hb hfill rfl
    obtain ⟨deep, t₅, a₃, h⟩ := a₂.deep ctx (q := q) (l := l) rfl h
    obtain ⟨z, t₆, hz, h⟩ := bind_ok h
    obtain ⟨w, t₇, hw', h⟩ := bind_ok h
    cases h
    obtain ⟨znew, a₄⟩ := a₃.newVar hw hz
    obtain ⟨wnew, a₅⟩ := a₄.newVar hw hw'
    apply a₅.map
    rintro sf ⟨⟨⟨g, y, yn, yt, yp, yc⟩, r, rn, rt', rp, rc⟩, hd⟩
    have qlt := hw.kept q (by simp [Cfg.kept, Cfg.live, SCtl.vars, atomVars])
    exact .park rfl (by rw [g.T_eq ok.toSized qlt]; exact kind) znew wnew rfl rfl
      ⟨y, yp, yt, yn, yc⟩ ⟨r, rp, rt', rn, rc⟩ hd (by simpa using (Bool.and_eq_true _ _).mp task |>.2)

private theorem History.halt (a : History cx c s t P) (ctx : WaitStart cx c s)
    (h : (do
      let eb := exitBy cx { c with runCtx := some cv } .stop [] c.held
      let hb ← openBlock cx "halt" eb [reasonTy cx]
      let ce := exitBy cx eb .stop (hb.payload.map Atom.var) eb.held
      fill hb ce (← gen cx ce)
      pure hb) t = .ok (ob, u)) :
    History cx c s u (fun sf => P sf ∧ StopArm cx c { c with runCtx := some cv } ob.block sf) := by
  obtain ⟨hb, t₁, ho, h⟩ := bind_ok h
  obtain ⟨b, t₂, hg, h⟩ := bind_ok h
  obtain ⟨⟨⟩, t₃, hf, h⟩ := bind_ok h
  cases h
  exact a.stopBlock (base := { c with runCtx := some cv }) ctx
    ⟨ctx.wf.kept, ctx.wf.joins, ctx.wf.held, ctx.wf.outs⟩ ho hg hf rfl

private theorem History.planned {goBody : Code} (a : History cx c s t P) (hw : WF c s)
    (hc : c.ctl = .plan cv sid next) (hv : planVar cx c = some (cv, sid)) (go : PlanGo cx c next d)
    (prev : ∀ sf, P sf → Implements cx d goBody sf ∧ StopArm cx c { c with runCtx := some cv } ob.block sf)
    (h : planned cx c cv sid d goBody ob t = .ok (body, u)) :
    History cx c s u (Implements cx c body) := by
  unfold CoreE.planned at h
  cases lookup : cx.sig.storages[sid.toNat]? with
  | none => rw [lookup] at h; cases h
  | some sto =>
    rw [lookup] at h
    obtain ⟨empty, h⟩ := need_ok h
    obtain ⟨_, h⟩ := need_ok h
    obtain ⟨_, h⟩ := need_ok h
    obtain ⟨gb, t₁, ho, h⟩ := bind_ok h
    obtain ⟨⟨⟩, t₂, hf, h⟩ := bind_ok h
    obtain ⟨ck, t₃, hc₁, h⟩ := bind_ok h
    obtain ⟨pl, t₄, hp, h⟩ := bind_ok h
    obtain ⟨r, t₅, hr, h⟩ := bind_ok h
    obtain ⟨⟨⟩, t₆, hset, h⟩ := bind_ok h
    obtain ⟨i, t₇, hi, h⟩ := bind_ok h
    obtain ⟨z, t₈, hz, h⟩ := bind_ok h
    cases h
    obtain ⟨gp, a₁⟩ := a.openEmpty ho
    have a₂ := a₁.filled (ps := []) hf fun sf p => ⟨gp, (prev sf p).1⟩
    obtain ⟨y, payload, pars, freshY, _, a₃⟩ := a₂.openOne hw hc₁
    obtain ⟨freshPl, a₄⟩ := a₃.newVar hw hp
    obtain ⟨freshR, a₅⟩ := a₄.newVar hw hr
    have a₆ := a₅.close (cfg := none) (ob := ck) hset (by simp)
    obtain ⟨freshI, a₇⟩ := a₆.newVar hw hi
    obtain ⟨freshZ, a₈⟩ := a₇.newVar hw hz
    apply a₈.map
    rintro sf ⟨⟨⟨p, pg, wg⟩, yt⟩, ⟨blk, found, params, load, edge⟩, _⟩
    obtain ⟨yh, freshH, _, ph, wh⟩ := (prev sf p).2
    exact .plan hc hv lookup (by simpa using empty) freshI freshZ freshY freshPl freshR freshH
      found (by rw [params, pars, yt]) (by rw [load, payload]; rfl) edge pg wg go ph wh

private theorem return_ok {as : List Atom} {rest : List (Nat × VarId)}
    (h : returnRest cx c as t = .ok (rest, u)) : ReturnOk cx c as rest ∧ u = t := by
  unfold returnRest at h
  cases he : exitOf cx .ok with
  | none => rw [he] at h; cases h
  | some ex =>
    rw [he] at h
    obtain ⟨⟨⟩, v, fitsAll, h⟩ := bind_ok h
    cases ht : takeS c.held as (cx.sig.ownPos cx.c.outputs).toList with
    | none => rw [ht] at h; cases h
    | some rest' =>
      rw [ht] at h
      cases h
      unfold needFits at fitsAll
      obtain ⟨len, check⟩ := need_ok fitsAll
      refine ⟨⟨by simp [he], ht, by simpa using len⟩, ?_⟩
      clear fitsAll
      generalize as.zip cx.c.outputs.toList = xs at check
      induction xs with
      | nil => cases check; rfl
      | cons a xs ih =>
        obtain ⟨atom, ty⟩ := a
        simp only [List.forIn_cons, bind_assoc] at check
        obtain ⟨ok, v, hf, tail⟩ := bind_ok check
        obtain ⟨_, tailOk⟩ := need_ok tail
        cases atom <;> cases hf <;> exact ih tailOk

private theorem History.planGo (a : History cx c s t P) (ctx : WaitStart cx c s)
    (hc : c.ctl = .plan cv sid next) (go : PlanGo cx c next d) (hg : gen cx d t = .ok (body, u)) :
    History cx c s u (fun sf => P sf ∧ Implements cx d body sf) := by
  have hw := ctx.wf.mono a.grow.names_le a.grow.blocks
  have vars : ∀ v ∈ next.vars, v.toNat < t.names.size := fun v hv =>
    hw.kept v (by simp [Cfg.kept, Cfg.live, hc, SCtl.vars, hv])
  cases next with
  | done as =>
    obtain ⟨rest, ⟨decl, take, len⟩, rfl⟩ := go
    exact a.call ctx (exit_lt ctx.pos)
      (exit_wf cx hw (takeS_sublist take) vars)
      (by unfold exitBy; split <;> simp [CtlOk, exitCfg, decl, len])
      (by simp [exitBy_sk]) hg
  | ret as | park _ _ =>
    simp only [PlanGo] at go
    subst d
    exact a.call ctx (by simp [GenLt, Prod.lex_def, Cfg.msr, hc, SCtl.sz, SPlanNext.w])
      (ctl_wf hw vars) (by trivial) (fun _ _ e => e) hg

private theorem plan_step (hf : GenFreshGoal) (hc : c.ctl = .plan cv sid next)
    (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed u ok hw ct hg
  have hv : planVar cx c = some (cv, sid) := by simpa [CtlOk, hc] using ct
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  let base : Cfg := { ctl := .plan cv sid next, gam, held, joins, lvl, sk, runCtx, ctxVar }
  rw [gen.eq_def] at hg
  obtain ⟨stop, h⟩ := need_ok hg
  clear hg
  have ctx : WaitStart cx base s := ⟨hf, hw, ih, stop, Nat.zero_lt_succ _⟩
  have a := start cx base ok
  apply History.finish (body := (ss, ed))
  cases next with
  | ret as =>
    obtain ⟨hb, t₁, hh, h⟩ := bind_ok h
    obtain ⟨code, t₂, hg, h⟩ := bind_ok h
    have a₁ := a.halt (cv := cv) ctx hh
    have a₂ := a₁.planGo ctx (next := .ret as) (cv := cv) (sid := sid) rfl rfl hg
    exact a₂.planned hw rfl hv rfl (fun _ p => ⟨p.2, p.1.2⟩) h
  | done as =>
    obtain ⟨hb, t₁, hh, h⟩ := bind_ok h
    obtain ⟨rest, t₂, hr, h⟩ := bind_ok h
    obtain ⟨ret, same⟩ := return_ok hr
    subst t₂
    obtain ⟨code, t₃, hg, h⟩ := bind_ok h
    have a₁ := a.halt (cv := cv) ctx hh
    have a₂ := a₁.planGo ctx (next := .done as) (cv := cv) (sid := sid) rfl ⟨rest, ret, rfl⟩ hg
    exact a₂.planned hw rfl hv ⟨rest, ret, rfl⟩ (fun _ p => ⟨p.2, p.1.2⟩) h
  | park t l =>
    obtain ⟨code, t₁, hg, h⟩ := bind_ok h
    obtain ⟨hb, t₂, hh, h⟩ := bind_ok h
    have a₁ := a.planGo ctx (next := .park t l) (cv := cv) (sid := sid) rfl rfl hg
    have a₂ := a₁.halt (cv := cv) ctx hh
    exact a₂.planned hw rfl hv rfl (fun _ p => ⟨p.1.2, p.2⟩) h

theorem p36 : GenWaitGoal := by
  intro hf cx c _ wait ih
  cases hc : c.ctl <;> simp [WaitCfg, hc] at wait
  · exact park_step hf hc ih
  · exact plan_step hf hc ih

end CoreE.Problems
