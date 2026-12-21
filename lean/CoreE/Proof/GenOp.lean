/-
Theorem 2, step 5: the check chain `wrapChecks` emits before an op
(`GenWrapGoal`), and the ops that go on in the same block: a primitive,
`Full`, `Empty`, `view`, `swapIn`, `swapOut`.
-/
import CoreE.Proof.GenFresh

namespace CoreE
open CoreK

/-- The check chain `wrapChecks` emits before an op, as `OpImpl.check`
describes it, given the blocks that raise each check's error and the code
of the op itself. It adds only blocks it records no configuration for, and
leaves the merge records alone. -/
def GenWrapGoal : Prop :=
  ∀ (cx : LCx) (c : Cfg) (o : Op) (l : String) (as : List Atom) (cs : List (Fact × String))
    (bads : List (Fact × BlockId)) (known : List Fact) (run : List Stmt × Edge) (s : GS) (ss : List Stmt)
    (ed : Edge) (s' : GS),
    c.ctl = .exec o l as → s.Ok → WF c s → wrapChecks cx c bads known run s = .ok ((ss, ed), s') →
    cs.map (·.1) = bads.map (·.1) →
    Reaches s s' ∧ s'.Ok ∧ (∀ b, b < s.blocks.size → s'.outs[b]? = s.outs[b]?) ∧
    (∀ b, s.blocks.size ≤ b → b < s'.blocks.size → s'.cfgs[b]? = some none) ∧
    ∀ sf, Keep s s' sf →
      (∀ fb ∈ cs.zip bads, ∃ r, cx.p.failOf fb.1.2 = some r ∧ cx.quiet r = true ∧
        Params (sf.entry cx) sf.T fb.2.2.toNat [] ∧
        sf.W fb.2.2.toNat = some { c with ctl := .exec (.ask r) l [.lit (.loc l)] }) →
      OpImpl cx (sf.entry cx) sf.T sf.W c [] run.1 run.2 →
      OpImpl cx (sf.entry cx) sf.T sf.W c cs ss ed

section

private theorem open_ok {cx : LCx} {c : Cfg} {s t : GS} {good : Opened}
    (h : openBlock cx "ok" c [] s = .ok (good, t)) :
    good.block.toNat = s.blocks.size ∧
    ∃ blk, t = { s with blocks := s.blocks.push blk, outs := s.outs.push none, cfgs := s.cfgs.push none } := by
  unfold openBlock at h
  obtain ⟨b, u, hb, h⟩ := bind_ok h
  obtain ⟨hblock, rfl⟩ : good.block = b ∧ t = u := by
    cases hr : c.runCtx <;> simp only [List.mapM_nil, pure_bind, hr, typed] at h <;>
      cases h <;> exact ⟨rfl, rfl⟩
  rw [hblock]
  unfold reserve at hb
  obtain ⟨x, y, hget, hb'⟩ := bind_ok hb
  cases hget
  split at hb'
  · cases hb'
  next hlt =>
    cases hb'
    have hl := Nat.lt_trans (Nat.lt_of_succ_lt (Nat.lt_of_not_ge hlt)) noRef.toNat_lt_size
    exact ⟨UInt32.toNat_ofNat_of_lt hl, _, rfl⟩

private theorem set_ok {b : BlockId} {uses : List VarId} {body : List Stmt × Edge} {facts : List Fact}
    {s t : GS} {u : Unit} (h : setBlock b [] uses body facts s = .ok (u, t)) :
    ∃ blk, t = { s with blocks := s.blocks.setIfInBounds b.toNat blk } ∧
      blk.params = #[] ∧ blk.stmts.toList = body.1 ∧ blk.edge = body.2 := by
  cases h
  exact ⟨_, rfl, rfl, List.toList_toArray, rfl⟩

theorem wrapChecks_ok : GenWrapGoal := by
  intro cx c o l as cs bads
  induction bads generalizing cs with
  | nil =>
    intro known run s ss ed s' _ hs _ h hcs
    simp at hcs
    subst cs
    cases h
    exact ⟨⟨⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, fun _ _ hr => hr⟩,
      List.prefix_rfl, List.prefix_rfl⟩, hs, fun _ _ => rfl, fun _ lo hi => by omega,
      fun _ _ _ hop => hop⟩
  | cons fb rest ih =>
    rcases fb with ⟨f, bad⟩
    intro known run s ss ed s' hctl hs hw h hcs
    rcases cs with _ | ⟨⟨g, k⟩, cs⟩
    · simp at hcs
    simp only [List.map_cons, List.cons.injEq] at hcs
    obtain ⟨hfg, hcs⟩ := hcs
    subst g

    rw [wrapChecks, need] at h
    split at h
    case isFalse => cases h
    rename_i hbt
    rw [pure_bind] at h
    obtain ⟨good, t, hg, h₁⟩ := bind_ok h
    obtain ⟨⟨ss₁, ed₁⟩, u, hi, h₂⟩ := bind_ok h₁
    obtain ⟨_, v, hset, h₃⟩ := bind_ok h₂
    obtain ⟨ok, w, hfresh, h₄⟩ := bind_ok h₃
    cases h₄

    -- The block reserved at s.blocks.size is in this call's Keep range, below the recursive call's.
    obtain ⟨hgood, old, ht⟩ := open_ok hg
    have ht_size : t.blocks.size = s.blocks.size + 1 := by simp [ht]
    have ht_ok : t.Ok := by
      subst t
      refine ⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, ?_⟩
      intro b r hb
      apply hs.recs b r
      simp only [Array.getElem?_push] at hb
      split at hb
      · cases hb
      · exact hb
    have hwt : WF c t := hw.mono (by simp [ht]) (by omega)
    obtain ⟨hr, hu, houts, hcfgs, hop⟩ := ih cs _ run t _ _ u hctl ht_ok hwt hi hcs

    obtain ⟨blk, rfl, hp, hss, he⟩ := set_ok hset
    obtain ⟨_, hnum, hfinal⟩ := fresh_ok hfresh
    change ok.toNat = u.names.size at hnum
    have htu := hr.blocks
    have hsize : s'.blocks.size = u.blocks.size := by simp [hfinal]
    have hlt : good.block.toNat < u.blocks.size := by omega
    have hug : Grows u s' := by
      rw [hfinal]
      exact ⟨by simp, by simp, by simp, fun _ _ hb => hb⟩
    have hs' : s'.Ok := by
      rw [hfinal]
      refine ⟨⟨by simp [hu.tys], by simp [hu.outs], by simp [hu.cfgs]⟩, ?_⟩
      intro b r hb
      have ho := hu.recs b r hb
      refine ⟨?_, ho.nodup, ho.holds, ho.pos⟩
      intro x hx
      simpa using Nat.lt_succ_of_lt (ho.uses x hx)
    have hold : ∀ b, b < s.blocks.size → s'.outs[b]? = s.outs[b]? := by
      intro b hb
      simp only [hfinal, houts b (by omega), ht, Array.getElem?_push, hs.outs, ite_eq_right (Nat.ne_of_lt hb)]

    refine ⟨?_, hs', hold, ?_, ?_⟩
    · have htg := hr.toGrows.trans hug
      refine ⟨⟨by simpa [ht] using htg.names, by simpa [ht] using htg.tys, by omega, ?_⟩, ?_, ?_⟩
      · intro b r hb
        have hbo : b < s.outs.size := (Array.getElem?_eq_some_iff.mp hb).choose
        exact (hold b (by rwa [← hs.outs])).trans hb
      · obtain ⟨tail, htail⟩ := hr.blocksPre
        simp only [ht, Array.toList_push] at htail
        simp only [hfinal, Array.toList_setIfInBounds, ← htail, List.append_assoc, hgood]
        rw [List.set_append_right _ _ (by simp)]
        exact List.prefix_append _ _
      · have hpre : s.cfgs.toList <+: t.cfgs.toList := by simp [ht]
        simpa only [hfinal] using hpre.trans hr.cfgsPre
    · intro b lo hi
      rw [hsize] at hi
      simp only [hfinal]
      by_cases hle : t.blocks.size ≤ b
      · exact hcfgs b hle hi
      · obtain ⟨tail, htail⟩ := hr.cfgsPre
        rw [← Array.getElem?_toList, ← htail, List.getElem?_append_left (by simp [ht_ok.cfgs]; omega),
          Array.getElem?_toList]
        simp only [ht, show b = s.blocks.size by omega, ← hs.cfgs, Array.getElem?_push_size]

    · intro sf hk hbad hrun
      have hsame : Same t.blocks.size u.blocks.size u s' := by
        intro b lo _
        have hne : good.block.toNat ≠ b := by omega
        simp [hfinal, hne]
      have hk' : Keep t u sf := hk.inner hug hsame (by omega) (by omega)
      have hwu : WF c u := hwt.mono hr.toGrows.names_le hr.blocks
      have htype : sf.T ok = cx.sig.findTy .bool := by
        rw [hk.toGrows.T_eq hs'.toSized (by simp [hfinal, hnum])]
        simp only [GS.T, hfinal, hnum, ← hu.tys, Array.getElem?_push_size, Option.getD_some]
      have hblk : sf.blocks[good.block.toNat]? = some blk := by
        rw [(hk.same _ (by omega) (by omega)).1, hfinal]
        exact Array.getElem?_setIfInBounds_self_of_lt hlt
      obtain ⟨r, hfail, hquiet, hparams, hwbad⟩ := hbad ((f, k), (f, bad)) (by simp)
      refine OpImpl.check hctl hfail hquiet (bne_iff_ne.mp hbt) (hwu.not_live hnum)
        htype hblk hp ?_ hparams hwbad
      rw [hss, he]
      exact hop sf hk' (fun fb hfb => hbad fb (List.mem_cons_of_mem _ hfb)) hrun

end

section

variable {cx : LCx} {c : Cfg} {s t u sf : GS} {lo : Nat}

private theorem pure_eq {α : Type} {x y : α} (h : (pure x : GenM α) s = .ok (y, t)) :
    y = x ∧ t = s := by
  exact Prod.mk.inj (Except.ok.inj h).symm

private theorem prefix_at {α : Type} {a b : Array α} (hp : a.toList <+: b.toList) {i : Nat}
    (hi : i < a.size) : b[i]? = a[i]? := by
  obtain ⟨r, hr⟩ := hp
  rw [← Array.getElem?_toList, ← hr, List.getElem?_append_left (by simpa using hi), Array.getElem?_toList]

private theorem same_of_reaches (hs : s.Sized) (h : Reaches s t)
    (ho : ∀ b, lo ≤ b → b < s.blocks.size → t.outs[b]? = s.outs[b]?) :
    Same lo s.blocks.size s t :=
  fun b hl hb => ⟨prefix_at h.blocksPre hb, prefix_at h.cfgsPre (by rw [hs.cfgs]; exact hb), ho b hl hb⟩

/-- A stage of the op preserves the blocks already made since `lo`. Its
own blocks implement their configurations in every state keeping them. -/
private structure Stage (cx : LCx) (c : Cfg) (lo : Nat) (s t : GS) (P : GS → Prop) : Prop where
  ok : t.Ok
  grows : Grows s t
  same : Same lo s.blocks.size s t
  sound : ∀ sf, Keep s t sf → Pend cx c sf → P sf ∧ Recorded cx s.blocks.size t sf

private theorem Stage.compose {P Q R : GS → Prop}
    (h : Stage cx c lo s t P) (k : Stage cx c lo t u Q) (hl : lo ≤ s.blocks.size)
    (f : ∀ sf, P sf → Q sf → R sf) : Stage cx c lo s u R := by
  refine ⟨k.ok, h.grows.trans k.grows, h.same.trans (k.same.mono (Nat.le_refl _) h.grows.blocks), ?_⟩
  intro sf keep pend
  have same := k.same.mono hl (Nat.le_refl _)
  obtain ⟨p, hp⟩ := h.sound sf (keep.inner k.grows same (Nat.le_refl _) k.grows.blocks) pend
  obtain ⟨q, hq⟩ := k.sound sf ⟨keep.toGrows, keep.same.mono h.grows.blocks (Nat.le_refl _)⟩ pend
  refine ⟨f sf p q, fun b co hb hc => ?_⟩
  by_cases ht : b < t.blocks.size
  · exact recorded_at hp same hb ht hc
  · exact hq b co (Nat.le_of_not_lt ht) hc

private theorem gen_stage (hf : GenFreshGoal) {d : Cfg} {ss : List Stmt} {ed : Edge}
    (ho : GenOk cx d) (hs : s.Ok) (hw : WF d s) (hct : CtlOk cx d s) (hsk : d.sk = c.sk)
    (hb : ∀ b live, SFrame.out b live ∈ c.sk → b.toNat < lo)
    (hg : gen cx d s = .ok ((ss, ed), t)) :
    Stage cx c lo s t (fun sf => Impl cx (sf.entry cx) sf.T sf.W d ss ed) := by
  obtain ⟨hr, _, hout, _⟩ := hf cx d s ss ed t hs.toSized hg
  obtain ⟨ht, h⟩ := ho s ss ed t hs hw hct hg
  refine ⟨ht, hr.toGrows, same_of_reaches hs.toSized hr ?_, fun sf k p => h sf k ?_⟩
  · intro b hl hu
    apply Classical.byContradiction
    intro hn
    obtain ⟨ob, live, hm, rfl⟩ := hout b hu hn
    rw [hsk] at hm
    exact Nat.not_lt_of_ge hl (hb ob live hm)
  · unfold Pend
    rw [hsk]
    exact p

private theorem reserve_ok {hint : String} {b : BlockId} (hs : s.Ok)
    (h : reserve hint s = .ok (b, t)) :
    b.toNat = s.blocks.size ∧ t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size + 1 ∧
      Same lo s.blocks.size s t := by
  by_cases hlt : noRef.toNat ≤ s.blocks.size + 1
  · simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
    StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl : s.blocks.size < 4294967296 := by simp [noRef] at hlt; omega
  refine ⟨by simp [Nat.mod_eq_of_lt hl], ⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, ?_⟩,
    ⟨by simp, by simp, by simp, ?_⟩, by simp, ?_⟩
  · intro i r hr
    simp only [Array.getElem?_push] at hr
    split at hr
    · cases hr
    · exact hs.recs i r hr
  · intro i r hr
    have ne : i ≠ s.outs.size := by
      obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hr
      exact Nat.ne_of_lt hi
    simp [Array.getElem?_push, ne, hr]
  · intro i _ hi
    simp [Array.getElem?_push, hs.cfgs, hs.outs, Nat.ne_of_lt hi]

private theorem open_bad {ob : Opened} (hs : s.Ok) (h : openBlock cx "bad" c [] s = .ok (ob, t)) :
    ob.params = [] ∧ ob.block.toNat = s.blocks.size ∧ t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size + 1 ∧
      Same lo s.blocks.size s t := by
  unfold openBlock at h
  obtain ⟨b, v, hr, h⟩ := bind_ok h
  have hh := reserve_ok (lo := lo) hs hr
  cases hc : c.runCtx <;> simp [hc, typed, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, hh⟩

private theorem fill_bad {ob : Opened} {ss : List Stmt} {ed : Edge} (hs : s.Ok)
    (hb : ob.block.toNat < s.blocks.size) (hp : ob.params = []) (h : fill ob c (ss, ed) s = .ok ((), t)) :
    t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size ∧
    (∀ i, i ≠ ob.block.toNat →
      t.blocks[i]? = s.blocks[i]? ∧ t.cfgs[i]? = s.cfgs[i]? ∧ t.outs[i]? = s.outs[i]?) ∧
    t.cfgs[ob.block.toNat]? = some (some c) ∧
    ∃ blk, t.blocks[ob.block.toNat]? = some blk ∧ blk.params = #[] ∧ blk.stmts.toList = ss ∧ blk.edge = ed := by
  let blk : Block := { name := (s.blocks[ob.block.toNat]?.map (·.name)).getD "", params := ob.params.toArray,
                       stmts := ss.toArray, edge := ed, contract := { uses := ob.uses.toArray, facts := ob.facts.toArray } }
  have ht : t = { s with blocks := s.blocks.setIfInBounds ob.block.toNat blk, cfgs := s.cfgs.setIfInBounds ob.block.toNat (some c) } :=
    (Prod.mk.inj (Except.ok.inj h).symm).2
  subst t
  refine ⟨⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, hs.recs⟩, ⟨by simp, by simp, by simp, fun _ _ hr => hr⟩,
    by simp, ?_, ?_, blk, ?_, by simp [blk, hp], by simp [blk], rfl⟩
  · intro i hi
    simp [Ne.symm hi]
  · simp [hs.cfgs, hb]
  · simp [hb]

def raiseCfg (c : Cfg) (l : String) (r : UInt32) : Cfg :=
  { c with ctl := .exec (.ask r) l [.lit (.loc l)] }

abbrev Raiser (cx : LCx) := { x : Fact × UInt32 // cx.quiet x.2 = true }

private def makeBad (cx : LCx) (c : Cfg) (l : String) : Raiser cx → GenM (Fact × BlockId) :=
  fun ⟨(f, r), _⟩ => do
    let bad ← openBlock cx "bad" c []
    fill bad (raiseCfg c l r) (← gen cx (raiseCfg c l r))
    pure (f, bad.block)

private def Bad (cx : LCx) (c : Cfg) (l : String) (r : UInt32) (b : BlockId) (sf : GS) : Prop :=
  Params (sf.entry cx) sf.T b.toNat [] ∧ sf.W b.toNat = some (raiseCfg c l r)

private theorem wf_raise (hw : WF c s) (l : String) (r : UInt32) : WF (raiseCfg c l r) s := by
  refine ⟨fun v hv => hw.kept v ?_, hw.joins, hw.held, hw.outs⟩
  simp only [raiseCfg, Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, SCtl.vars] at hv ⊢
  rcases hv with (h | h) | h
  · exact .inl (.inl h)
  · exact absurd h List.not_mem_nil
  · exact .inr h

variable {o : Op} {l : String} {as : List Atom}

private theorem makeBad_ok (hf : GenFreshGoal) (hc : c.ctl = .exec o l as)
    (rank : (SCtl.exec o l as).rank cx.quiet = 1) (ih : ∀ d, GenLt cx d c → GenOk cx d)
    (hs : s.Ok) (hw : WF c s) (bound : ∀ b live, SFrame.out b live ∈ c.sk → b.toNat < lo)
    {fr : Raiser cx} {fb : Fact × BlockId} (h : makeBad cx c l fr s = .ok (fb, t)) :
    fb.1 = fr.val.1 ∧ Stage cx c lo s t (Bad cx c l fr.val.2 fb.2) := by
  rcases fr with ⟨⟨f, r⟩, hq⟩
  simp only [makeBad] at h
  obtain ⟨ob, v, hop, h⟩ := bind_ok h
  obtain ⟨⟨ss, ed⟩, w, hg, h⟩ := bind_ok h
  obtain ⟨⟨⟩, z, hfill, h⟩ := bind_ok h
  obtain ⟨rfl, hzt⟩ := pure_eq h
  subst t
  obtain ⟨hp, hb, hv, gv, size, same⟩ := open_bad (lo := lo) hs hop
  have lt : GenLt cx (raiseCfg c l r) c := by
    have hr : (SCtl.exec (.ask r) l [.lit (.loc l)]).rank cx.quiet = 0 := by simp [SCtl.rank, hq]
    simp only [GenLt, Prod.lex_def, raiseCfg, Cfg.msr, hc, SCtl.sz, SCtl.todo, rank, hr]
    simp
  have mid := gen_stage hf (ih _ lt) hv ((wf_raise hw l r).mono gv.names_le gv.blocks)
    (by trivial) (c := c) rfl bound hg
  have vw := mid.grows.blocks
  have bw : ob.block.toNat < w.blocks.size := by omega
  obtain ⟨hz, gz, sz, away, cfg, blk, hblk, hparams, hss, hed⟩ :=
    fill_bad mid.ok bw hp hfill
  have rest : Same v.blocks.size w.blocks.size w z := fun i hi _ => away i (by omega)
  refine ⟨rfl, hz, (gv.trans mid.grows).trans gz, ?_, ?_⟩
  · exact (same.trans (mid.same.mono (Nat.le_refl _) gv.blocks)).trans fun i _ hi =>
      away i (by omega)
  intro sf k p
  obtain ⟨impl, recs⟩ := mid.sound sf (k.inner gz rest gv.blocks gz.blocks) p
  obtain ⟨blk', cfg', _⟩ := k.same ob.block.toNat (Nat.le_of_eq hb.symm) (by omega)
  refine ⟨⟨⟨blk, blk'.trans hblk, by simp [hparams]⟩, ?_⟩, ?_⟩
  · change sf.W ob.block.toNat = _
    rw [GS.W, cfg', cfg]; rfl
  intro i co hi hco
  by_cases he : i = ob.block.toNat
  · subst i
    rw [cfg] at hco
    cases hco
    exact ⟨blk, hblk, by rw [hss, hed]; exact impl⟩
  · have hi' := (Array.getElem?_eq_some_iff.mp hco).choose
    rw [hz.cfgs, sz] at hi'
    exact recorded_at recs rest (by omega) hi' hco

private theorem raisers_ok {cs : List (Fact × String)} {rs : List (Raiser cx)}
    (h : raisers cx cs s = .ok (rs, t)) :
    t = s ∧ cs.map (fun p => (p.1, cx.p.failOf p.2)) = rs.map (fun p => (p.val.1, some p.val.2)) := by
  unfold raisers at h
  induction cs generalizing s rs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_eq h
    exact ⟨rfl, rfl⟩
  | cons p cs ih =>
    rcases p with ⟨f, k⟩
    rw [List.mapM_cons] at h
    obtain ⟨fr, v, head, hrest⟩ := bind_ok h
    simp only at head
    obtain ⟨_, _, hget, head⟩ := bind_ok head
    cases hget
    obtain ⟨_, head⟩ := need_bind_ok head
    obtain ⟨⟨r, hq⟩, w, hr, hr'⟩ := bind_ok head
    simp only at hr'
    obtain ⟨he, rfl⟩ := raiser_ok hr
    obtain ⟨rfl, rfl⟩ := pure_eq hr'
    obtain ⟨rs', u, ht, hend⟩ := bind_ok hrest
    obtain ⟨rfl, rfl⟩ := pure_eq hend
    obtain ⟨rfl, he'⟩ := ih ht
    exact ⟨rfl, by simp only [List.map_cons, he, he']⟩

private def Bads (cx : LCx) (c : Cfg) (l : String) (cs : List (Fact × String))
    (bs : List (Fact × BlockId)) (sf : GS) : Prop :=
  ∀ p ∈ cs.zip bs, ∃ r, cx.p.failOf p.1.2 = some r ∧ cx.quiet r = true ∧ Bad cx c l r p.2.2 sf

private theorem bads_ok (hf : GenFreshGoal) (hc : c.ctl = .exec o l as)
    (rank : (SCtl.exec o l as).rank cx.quiet = 1) (ih : ∀ d, GenLt cx d c → GenOk cx d)
    (hs : s.Ok) (hw : WF c s) (bound : ∀ b live, SFrame.out b live ∈ c.sk → b.toNat < lo)
    (hl : lo ≤ s.blocks.size) {cs : List (Fact × String)} {rs : List (Raiser cx)}
    {bs : List (Fact × BlockId)}
    (hr : cs.map (fun p => (p.1, cx.p.failOf p.2)) = rs.map (fun p => (p.val.1, some p.val.2)))
    (h : rs.mapM (makeBad cx c l) s = .ok (bs, t)) :
    cs.map (·.1) = bs.map (·.1) ∧ Stage cx c lo s t (Bads cx c l cs bs) := by
  induction rs generalizing s cs bs with
  | nil =>
    simp at hr
    subst cs
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_eq h
    refine ⟨rfl, hs, ⟨by simp, by simp, Nat.le_refl _, fun _ _ h => h⟩,
      fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun sf _ _ => ⟨by simp [Bads], ?_⟩⟩
    intro b co hb he
    rw [Array.getElem?_eq_none (by rw [hs.cfgs]; exact hb)] at he
    contradiction
  | cons fr rs step =>
    cases cs with
    | nil => simp at hr
    | cons p cs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hr
      rw [List.mapM_cons] at h
      obtain ⟨fb, v, hhead, h⟩ := bind_ok h
      obtain ⟨bs', w, htail, h⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_eq h
      obtain ⟨he, head⟩ := makeBad_ok hf hc rank ih hs hw bound hhead
      obtain ⟨he', tail⟩ := step head.ok (hw.mono head.grows.names_le head.grows.blocks)
        (Nat.le_trans hl head.grows.blocks) hr.2 htail
      refine ⟨by simp only [List.map_cons, he', he, hr.1.1], head.compose tail hl ?_⟩
      intro sf h1 h2 z hz
      rw [List.zip_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨_, hr.1.2, fr.property, h1⟩
      · exact h2 z hz

/-- For `Full`, `Empty` and `view`, `opChecks` is empty and this reduces to `pure run`. -/
private def finishOp (cx : LCx) (c : Cfg) (o : Op) (l : String) (as : List Atom)
    (run : List Stmt × Edge) : GenM (List Stmt × Edge) := do
  let bs ← (← raisers cx (opChecks cx o as)).mapM (makeBad cx c l)
  wrapChecks cx c bs [] run

private theorem checks_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) (hc : c.ctl = .exec o l as)
    (rank : (SCtl.exec o l as).rank cx.quiet = 1) (ih : ∀ d, GenLt cx d c → GenOk cx d)
    (hs : s.Ok) (hw : WF c s) (bound : ∀ b live, SFrame.out b live ∈ c.sk → b.toNat < lo)
    (hl : lo ≤ s.blocks.size) {run : List Stmt × Edge} {ss : List Stmt} {ed : Edge}
    (h : finishOp cx c o l as run s = .ok ((ss, ed), t)) :
    Stage cx c lo s t (fun sf => OpImpl cx (sf.entry cx) sf.T sf.W c [] run.1 run.2 →
      Impl cx (sf.entry cx) sf.T sf.W c ss ed) := by
  unfold finishOp at h
  obtain ⟨rs, v, hr, hmap⟩ := bind_ok h
  obtain ⟨rfl, hr'⟩ := raisers_ok hr
  obtain ⟨bs, w, hb, hwc⟩ := bind_ok hmap
  obtain ⟨he, bads⟩ := bads_ok hf hc rank ih hs hw bound hl hr' hb
  obtain ⟨hr, ht, hout, hcfg, emit⟩ := wrap cx c o l as _ bs [] run w ss ed t hc bads.ok
    (hw.mono bads.grows.names_le bads.grows.blocks) hwc he
  have tail : Stage cx c lo w t (fun sf => Bads cx c l (opChecks cx o as) bs sf →
      OpImpl cx (sf.entry cx) sf.T sf.W c [] run.1 run.2 → Impl cx (sf.entry cx) sf.T sf.W c ss ed) := by
    refine ⟨ht, hr.toGrows, same_of_reaches bads.ok.toSized hr (fun b _ => hout b), ?_⟩
    intro sf k _
    refine ⟨fun b run => .op hc (emit sf k b run), ?_⟩
    intro b co hb he
    have hu := (Array.getElem?_eq_some_iff.mp he).choose
    rw [ht.cfgs] at hu
    rw [hcfg b hb hu] at he
    cases he
  exact bads.compose tail hl fun _ b f => f b

private theorem result_var {hint : String} {ty : TyId} {x : VarId} (hs : s.Ok)
    (h : fresh hint ty s = .ok (x, t)) :
    t.Ok ∧ t.blocks.size = s.blocks.size ∧ x.toNat = s.names.size ∧
    x.toNat < t.names.size ∧ t.T x = ty := by
  obtain ⟨_, hx, rfl⟩ := fresh_ok h
  refine ⟨⟨⟨by simp [hs.tys], hs.outs, hs.cfgs⟩, ?_⟩, rfl, hx, by simp [hx], ?_⟩
  · intro b r hr
    have ok := hs.recs b r hr
    refine ⟨fun v hv => ?_, ok.nodup, ok.holds, ok.pos⟩
    simpa using Nat.lt_succ_of_lt (ok.uses v hv)
  · simp [GS.T, hx, ← hs.tys]

private def NamesFrom (c : Cfg) (gam : Array (Option Atom)) : Prop :=
  atomVars (gam.toList.filterMap id) ⊆ atomVars (c.gam.toList.filterMap id)

private theorem forget_names (c : Cfg) (ks : List VarId) : NamesFrom c (forget c.gam ks) := by
  intro v hv
  obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hv
  refine List.mem_filterMap.mpr ⟨a, ?_, he⟩
  simp only [forget, Array.toList_map, List.mem_filterMap, List.mem_map, id_eq] at ha
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := ha
  refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
  match x with
  | some (.var y) => simp only at h; split at h <;> first | contradiction | exact h
  | some (.lit _) | none => exact h

private def HeldFrom (c : Cfg) (x : VarId) (held : List (Nat × VarId)) : Prop :=
  (held.map Prod.snd).Nodup ∧ held.map Prod.snd ⊆ x :: c.held.map Prod.snd

private theorem held_same (hw : WF c s) (x : VarId) : HeldFrom c x c.held :=
  ⟨hw.held, List.subset_cons_of_subset _ (List.Subset.refl _)⟩

private theorem held_add {x : VarId} {held : List (Nat × VarId)} (hw : WF c s) (hx : x ∉ c.live)
    (sub : held.Sublist c.held) : HeldFrom c x (held ++ [(c.lvl, x)]) := by
  have hsub := (sub.map Prod.snd).subset
  simp only [HeldFrom, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
  refine ⟨⟨(sub.map Prod.snd).nodup hw.held, by simp, ?_⟩, ?_⟩
  · intro y hy z hz
    obtain rfl := List.mem_singleton.mp hz
    exact fun he => hx (mem_live_held (he ▸ hsub hy))
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_cons_of_mem _ (hsub h)
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))

private theorem held_full {x : VarId} (hw : WF c s) (hx : x ∉ c.live) (a : Atom) :
    HeldFrom c x (fullHeld c.held x a) := by
  cases a with
  | lit _ => exact held_same hw x
  | var y =>
    let f := fun v : VarId => if v == y then x else v
    change ((c.held.map fun p => (p.1, f p.2)).map Prod.snd).Nodup ∧
      (c.held.map fun p => (p.1, f p.2)).map Prod.snd ⊆ _
    have ne : ∀ v ∈ c.held.map Prod.snd, v ≠ x := by
      intro v hv he
      exact hx (mem_live_held (he ▸ hv))
    have eq : (c.held.map fun p => (p.1, f p.2)).map Prod.snd = (c.held.map Prod.snd).map f := by
      simp only [List.map_map]; rfl
    rw [eq]
    constructor
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ hw.held
      intro v w hv hw' n
      have hvx := ne v hv
      have hwx := ne w hw'
      simp only [f, beq_iff_eq]
      split <;> split <;> grind
    · intro v hv
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hv
      unfold f
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hw'

private theorem wf_ret {gam : Array (Option Atom)} {held : List (Nat × VarId)} {x : VarId}
    (hw : WF c s) (hx : x.toNat < s.names.size) (hn : NamesFrom c gam) (hh : HeldFrom c x held) :
    WF (retVar { c with gam } x held) s := by
  refine ⟨fun v hv => ?_, hw.joins, hh.1, hw.outs⟩
  have old := hw.kept v
  have names := @hn v
  have heldVars := @hh.2 v
  have ret : atomVars [.var x] = [x] := rfl
  simp only [retVar, Cfg.kept, Cfg.live, SCtl.vars, List.mem_append, List.mem_eraseDups,
    ret, List.mem_cons, List.not_mem_nil] at hv old heldVars
  grind only

private theorem op_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) (hc : c.ctl = .exec o l as)
    (rank : (SCtl.exec o l as).rank cx.quiet = 1) (ih : ∀ d, GenLt cx d c → GenOk cx d)
    (hs : s.Ok) (hw : WF c s)
    {hint : String} {ty : TyId} {x : VarId} {v : GS} (freshX : fresh hint ty s = .ok (x, v))
    {gam : Array (Option Atom)} {held : List (Nat × VarId)} {ss : List Stmt} {ed : Edge}
    (hg : gen cx (retVar { c with gam } x held) v = .ok ((ss, ed), u))
    (hn : NamesFrom c gam) (hh : x ∉ c.live → HeldFrom c x held)
    (stmt : Stmt) (emit : ∀ sf : GS, x ∉ c.live → sf.T x = ty →
      Impl cx (sf.entry cx) sf.T sf.W (retVar { c with gam } x held) ss ed →
      OpImpl cx (sf.entry cx) sf.T sf.W c [] (stmt :: ss) ed)
    {ss' : List Stmt} {ed' : Edge} (h : finishOp cx c o l as (stmt :: ss, ed) u = .ok ((ss', ed'), t)) :
    t.Ok ∧ ∀ sf, Keep s t sf → Pend cx c sf →
      Impl cx (sf.entry cx) sf.T sf.W c ss' ed' ∧ Recorded cx s.blocks.size t sf := by
  obtain ⟨hv, sz, hx, hlt, hty⟩ := result_var hs freshX
  have new := hw.not_live hx
  have wf := hw.mono (s' := v) (by omega) (by omega)
  have lt : GenLt cx (retVar { c with gam } x held) c := by
    apply Prod.Lex.left
    simp [retVar, Cfg.msr, hc, SCtl.sz]
  have bound := fun b live hm => (hw.outs b live hm).1
  have body := gen_stage (c := c) hf (ih _ lt) hv (wf_ret wf hlt hn (hh new)) (by trivial) rfl bound hg
  have low := Nat.le_of_eq sz.symm
  have checks := checks_ok wrap hf hc rank ih body.ok (wf.mono body.grows.names_le body.grows.blocks)
    bound (Nat.le_trans low body.grows.blocks) h
  have both := body.compose (R := fun sf => sf.T x = ty → Impl cx (sf.entry cx) sf.T sf.W c ss' ed')
    checks low (fun sf code f ht => f (emit sf new ht code))
  refine ⟨both.ok, fun sf k p => ?_⟩
  obtain ⟨code, recs⟩ := both.sound sf ⟨k.toGrows, by rw [sz]; exact k.same⟩ p
  have ht := (both.grows.trans k.toGrows).T_eq hv.toSized hlt
  exact ⟨code (ht.trans hty), fun b co hb => recs b co (by rw [sz]; exact hb)⟩

private theorem for_ok {α β : Type} {xs : List α} {b y : β} {f : α → β → GenM (ForInStep β)}
    (h : forIn xs b f s = .ok (y, t)) (hf : ∀ a b z v, f a b s = .ok (z, v) → v = s) : t = s := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil] at h; exact (pure_eq h).2
  | cons a xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨z, v, hz, rest⟩ := bind_ok h
    have := hf a b z v hz
    subst v
    cases z with
    | done _ => exact (pure_eq rest).2
    | yield _ => exact ih rest

private theorem fits_state {a : Atom} {ty : TyId} {x : Bool} (h : fits cx a ty s = .ok (x, t)) :
    t = s := by
  cases a <;> exact (Prod.mk.inj (Except.ok.inj h).symm).2

private theorem lends_state {a : Atom} {ty : TyId} {x : Bool} (h : lends cx a ty s = .ok (x, t)) :
    t = s := by
  unfold lends at h
  obtain ⟨ok, v, ha, hb⟩ := bind_ok h
  have := fits_state ha
  subst v
  cases ok <;> cases a <;> exact (Prod.mk.inj (Except.ok.inj hb).symm).2

private theorem args_ok {ts : List TyId} {lent : List Nat} {what : String}
    (h : needArgs cx as ts lent what s = .ok ((), t)) : as.length = ts.length ∧ t = s := by
  unfold needArgs at h
  obtain ⟨he, hfor⟩ := need_bind_ok h
  obtain ⟨_, u, loop, endLoop⟩ := bind_ok hfor
  refine ⟨eq_of_beq he, (pure_eq endLoop).2.trans (for_ok loop ?_)⟩
  rintro ⟨⟨a, ty⟩, j⟩ _ z w hstep
  simp only at hstep
  split at hstep <;> obtain ⟨ok, v', ha, hneed⟩ := bind_ok hstep <;>
    refine (pure_eq (need_bind_ok hneed).2).2.trans ?_
  · exact lends_state ha
  · exact fits_state ha

private theorem kind_state {a : Atom} {k : Kind} (h : kindOfAtom cx a s = .ok (k, t)) :
    t = s := by
  cases a with
  | var _ => exact (Prod.mk.inj (Except.ok.inj h).symm).2
  | lit l => cases l <;> exact (Prod.mk.inj (Except.ok.inj h).symm).2

private theorem atom_state {a : Atom} {ty : TyId} (h : atomTy cx a s = .ok (ty, t)) :
    t = s := by
  cases a with
  | var _ => exact (Prod.mk.inj (Except.ok.inj h).symm).2
  | lit l =>
    simp only [atomTy] at h
    split at h
    · contradiction
    · exact (pure_eq h).2

private theorem exec_eq (hc : c.ctl = .exec o l as) :
    gen cx c = gen cx { c with ctl := .exec o l as } := by rw [← hc]

private theorem full_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {ty : TyId}
    (hc : c.ctl = .exec (.full ty) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  cases hk : cx.sig.kindOf ty <;> rw [hk] at hg <;> try contradiction
  obtain ⟨_, hg⟩ := need_bind_ok hg
  rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
  dsimp only at hg
  obtain ⟨_, w, hfit, rest⟩ := bind_ok hg
  have := fits_state hfit
  subst w
  obtain ⟨_, rest'⟩ := need_bind_ok rest
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok rest'
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  exact op_ok wrap hf hc rfl ih hs hw hfr hgen (forget_names c _) (fun hx => held_full hw hx a)
    (.pure x ty (opRef "Full" noRef) #[a]) (fun _ hn ht code => .full hc hk hn ht code) hend

private theorem empty_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {ty : TyId}
    (hc : c.ctl = .exec (.empty ty) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  cases hk : cx.sig.kindOf ty <;> rw [hk] at hg <;> try contradiction
  obtain ⟨_, hg⟩ := need_bind_ok hg
  obtain ⟨he, rest⟩ := need_bind_ok hg
  obtain rfl := List.isEmpty_iff.mp he
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok rest
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  refine op_ok wrap hf hc rfl ih hs hw hfr hgen (List.Subset.refl _) ?_
    (.pure x ty (opRef "Empty" noRef) #[]) (fun _ hn ht code => .empty hc hk hn ht code) hend
  intro hx
  split
  · exact held_add hw hx (List.Sublist.refl _)
  · exact held_same hw x

private theorem view_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {ty : TyId}
    (hc : c.ctl = .exec (.view ty) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
  dsimp only at hg
  obtain ⟨aty, v, ha, h1⟩ := bind_ok hg
  have := atom_state ha
  subst v
  obtain ⟨hk, h2⟩ := need_bind_ok h1
  obtain ⟨held, h3⟩ := need_bind_ok h2
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok h3
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  have cls : (cx.sig.kindOf ty).isCls = true := (Bool.and_eq_true _ _ |>.mp hk).1
  refine op_ok wrap hf hc rfl ih hs hw hfr hgen ?_ ?_
    (.pure x ty (opRef "view" noRef) #[a]) ?_ hend
  · split
    · exact forget_names c _
    · exact List.Subset.refl _
  · intro hx
    split
    · exact held_full hw hx a
    · exact held_same hw x
  · intro sf hn ht code
    refine .view hc cls hn ht (fun h => by simpa [h] using held) ?_
    cases ho : cx.sig.owns ty <;> simpa [viewCfg, retVar, ho] using code

private theorem prim_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {q : Prim}
    (hc : c.ctl = .exec (.prim q) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rw [← hc] at hg
  obtain ⟨_, h1⟩ := need_bind_ok hg
  obtain ⟨_, w, hfor, h2⟩ := bind_ok h1
  have hwv : w = s := by
    apply for_ok hfor
    rintro ⟨a, k⟩ _ y t hstep
    simp only at hstep
    obtain ⟨_, u, ha, rest⟩ := bind_ok hstep
    exact (pure_eq (need_bind_ok rest).2).2.trans (kind_state ha)
  subst w
  obtain ⟨ht, h3⟩ := need_bind_ok h2
  obtain ⟨x, u', hfr, hbody⟩ := bind_ok h3
  rw [emitStmt_eq] at hbody
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  exact op_ok wrap hf hc rfl ih hs hw hfr hgen (List.Subset.refl _) (fun _ => held_same hw x)
    (.pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray)
    (fun _ hn hty code => .prim hc (by simpa using ht) hn hty code) hend

private theorem swapIn_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {id : UInt32}
    (hc : c.ctl = .exec (.swapIn id) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rw [← hc] at hg
  cases hsto : cx.sig.storages[id.toNat]? with
  | none => rw [hsto] at hg; contradiction
  | some sto =>
    simp only [hsto] at hg
    obtain ⟨_, h1⟩ := need_bind_ok hg
    cases hlast : as.getLast? with
    | none => rw [hlast] at h1; contradiction
    | some new =>
      simp only [hlast] at h1
      obtain ⟨⟨⟩, w, ha, h2⟩ := bind_ok h1
      obtain ⟨len, rfl⟩ := args_ok ha
      obtain ⟨_, h3⟩ := need_bind_ok h2
      obtain ⟨held, h4⟩ := need_bind_ok h3
      obtain ⟨x, u, hfr, hbody⟩ := bind_ok h4
      rw [emitStmt_eq] at hbody
      obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
      refine op_ok wrap hf hc rfl ih hs hw hfr hgen (forget_names c _) ?_
        (.swap x (slotTy cx.sig id) (opRef sto.name id) as.dropLast.toArray (some new))
        (fun _ hn ht code => .swapIn hc hsto hlast (fun h => by simpa [h] using held)
          hn ht code (by simpa using len)) hend
      intro hx
      split
      · exact held_add hw hx List.filter_sublist
      · exact held_same hw x

private theorem swapOut_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {id : UInt32}
    (hc : c.ctl = .exec (.swapOut id) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rw [← hc] at hg
  cases hsto : cx.sig.storages[id.toNat]? with
  | none => rw [hsto] at hg; contradiction
  | some sto =>
    simp only [hsto] at hg
    obtain ⟨_, h1⟩ := need_bind_ok hg
    obtain ⟨⟨⟩, w, ha, h2⟩ := bind_ok h1
    obtain ⟨len, rfl⟩ := args_ok ha
    obtain ⟨_, h3⟩ := need_bind_ok h2
    obtain ⟨x, u, hfr, hbody⟩ := bind_ok h3
    rw [emitStmt_eq] at hbody
    obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
    refine op_ok wrap hf hc rfl ih hs hw hfr hgen (List.Subset.refl _) ?_
      (.swap x (slotTy cx.sig id) (opRef sto.name id) as.toArray none)
      (fun _ hn ht code => .swapOut hc hsto hn ht code (by simpa using len)) hend
    intro hx
    split
    · exact held_add hw hx (List.Sublist.refl _)
    · exact held_same hw x

theorem genOk_op_inline : GenStep Op1Cfg := by
  intro cx c _ ho ih
  cases hc : c.ctl with
  | exec o l as =>
    cases o with
    | prim q => exact prim_ok wrapChecks_ok gen_fresh hc ih
    | full ty => exact full_ok wrapChecks_ok gen_fresh hc ih
    | empty ty => exact empty_ok wrapChecks_ok gen_fresh hc ih
    | view ty => exact view_ok wrapChecks_ok gen_fresh hc ih
    | swapIn id => exact swapIn_ok wrapChecks_ok gen_fresh hc ih
    | swapOut id => exact swapOut_ok wrapChecks_ok gen_fresh hc ih
    | _ => simp [Op1Cfg, hc] at ho
  | _ => simp [Op1Cfg, hc] at ho

end

end CoreE
