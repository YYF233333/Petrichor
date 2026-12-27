/-
Theorem 2, step 5: the check chain `wrapChecks` emits before an op
(`GenWrapGoal`), and the ops that go on in the same block: a primitive,
`Full`, `Empty`, `view`, `swapIn`, `swapOut`.
-/
module

public import CoreE.Proof.Emit
import all CoreK.Check
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-- The check chain `wrapChecks` emits before an op, as `OpImpl.check`
describes it, given the blocks that raise each check's error and the code
of the op itself. It adds only blocks it records no configuration for, and
leaves the merge records alone. -/
@[expose] def GenWrapGoal : Prop :=
  ∀ (cx : LCx) (c : Cfg) (o : Op) (l : Loc) (as : List Atom) (cs : List (Fact × String))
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

theorem wrapChecks_ok : GenWrapGoal := by
  intro cx c o l as cs bads
  induction bads generalizing cs with
  | nil =>
    intro known run s ss ed s' _ hs _ h hcs
    simp at hcs
    subst cs
    cases h
    exact ⟨⟨grows_refl _, List.prefix_rfl, List.prefix_rfl⟩, hs, fun _ _ => rfl, fun _ lo hi => by omega,
      fun _ _ _ hop => hop⟩
  | cons fb rest ih =>
    rcases fb with ⟨f, bad⟩
    intro known run s ss ed s' hctl hs hw h hcs
    rcases cs with _ | ⟨⟨g, k⟩, cs⟩
    · simp at hcs
    simp only [List.map_cons, List.cons.injEq] at hcs
    obtain ⟨hfg, hcs⟩ := hcs
    subst g

    rw [wrapChecks] at h
    dsimp only [need] at h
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
    obtain ⟨nb, _, _⟩ := open_empty hs hg
    have hwt := nb.grows.wf hw
    obtain ⟨hr, hu, houts, hcfgs, hop⟩ := ih cs _ run t _ _ u hctl nb.ok hwt hi hcs
    have hlt := Nat.lt_of_lt_of_le nb.lt hr.blocks
    obtain ⟨set, cfgs⟩ := set_sets hu hlt hset
    have var := fresh_new set.ok hfresh
    have tail := set.grows.trans var.grows
    have grow := (nb.grows.trans hr.toGrows).trans tail
    have old : Same 0 s.blocks.size s s' := by
      apply (nb.same 0).trans
      apply ((hr.same nb.ok.toSized (fun i _ => houts i)).mono (Nat.le_refl _) nb.grows.blocks).trans
      exact (set.same cfgs (.inr (Nat.le_of_eq nb.id.symm))).trans (var.same _ _)
    refine ⟨?_, var.ok, fun i h => (old i (Nat.zero_le _) h).2.2, ?_, ?_⟩
    · have pre {α : Type} {a b : Array α} (eq : ∀ i, i < a.size → b[i]? = a[i]?) : a.toList <+: b.toList := by
        apply List.prefix_iff_getElem?.mpr
        intro i h
        rw [← List.getElem?_eq_getElem h, Array.getElem?_toList, Array.getElem?_toList]
        exact eq i (by simpa using h)
      exact ⟨grow, pre (fun i h => (old i (Nat.zero_le _) h).1),
        pre (fun i h => (old i (Nat.zero_le _) (by rwa [← hs.cfgs])).2.1)⟩
    · intro i lo hi
      rw [var.size, set.size] at hi
      rw [var.cfgs, cfgs]
      by_cases h : t.blocks.size ≤ i
      · exact hcfgs i h hi
      · have eq : i = good.block.toNat := by rw [nb.id]; rw [nb.size] at h; omega
        subst i
        exact nb.empty_in hr
    · intro sf hk hbad hrun
      have hk' := hk.inner tail ((set.same cfgs (.inl nb.lt)).trans (var.same _ _)) nb.grows.blocks tail.blocks
      have gv := (nb.grows.trans hr.toGrows).trans set.grows
      have new := var.not_live (gv.wf hw) ok List.mem_cons_self
      obtain ⟨blk, get, hp, hss, he⟩ := set.code
      have kept := hk.same good.block.toNat (Nat.le_of_eq nb.id.symm) (Nat.lt_of_lt_of_le hlt tail.blocks)
      have hblk := kept.1.trans (by rw [var.blocks, get] : s'.blocks[good.block.toNat]? = some blk)
      obtain ⟨r, hfail, hquiet, hparams, hwbad⟩ := hbad ((f, k), (f, bad)) (by simp)
      refine OpImpl.check hctl hfail hquiet (bne_iff_ne.mp hbt) new
        (var.type_in hk.toGrows) hblk hp ?_ hparams hwbad
      rw [hss, he]
      exact hop sf hk' (fun fb hfb => hbad fb (List.mem_cons_of_mem _ hfb)) hrun

section

variable {cx : LCx} {c : Cfg} {s t u sf : GS} {lo : Nat}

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
  exact ⟨f sf p q, hp.append same hq⟩

private theorem gen_stage (hf : GenFreshGoal) {d : Cfg} {ss : List Stmt} {ed : Edge}
    (ho : GenOk cx d) (hs : s.Ok) (hw : WF d s) (hct : CtlOk cx d s) (hsk : d.sk = c.sk)
    (hb : ∀ b live, SFrame.out b live ∈ c.sk → b.toNat < lo)
    (hg : gen cx d s = .ok ((ss, ed), t)) :
    Stage cx c lo s t (fun sf => Impl cx (sf.entry cx) sf.T sf.W d ss ed) := by
  obtain ⟨hr, above⟩ := hf.above hs.toSized hg
  obtain ⟨ht, h⟩ := ho s ss ed t hs hw hct hg
  rw [hsk] at above
  refine ⟨ht, hr.toGrows, above hb, fun sf k p => h sf k ?_⟩
  rwa [Pend, hsk]

@[expose] def raiseCfg (c : Cfg) (l : Loc) (r : UInt32) : Cfg :=
  { c with ctl := .exec (.ask r) l [.lit (.loc l)] }

abbrev Raiser (cx : LCx) := { x : Fact × UInt32 // cx.quiet x.2 = true }

private def makeBad (cx : LCx) (c : Cfg) (l : Loc) : Raiser cx → GenM (Fact × BlockId) :=
  fun ⟨(f, r), _⟩ => do
    let bad ← openBlock cx "bad" c []
    fill bad (raiseCfg c l r) (← gen cx (raiseCfg c l r))
    pure (f, bad.block)

private def Bad (cx : LCx) (c : Cfg) (l : Loc) (r : UInt32) (b : BlockId) (sf : GS) : Prop :=
  Params (sf.entry cx) sf.T b.toNat [] ∧ sf.W b.toNat = some (raiseCfg c l r)

private theorem wf_raise (hw : WF c s) (l : Loc) (r : UInt32) : WF (raiseCfg c l r) s := by
  refine ⟨fun v hv => hw.kept v ?_, hw.joins, hw.held, hw.outs⟩
  simp only [raiseCfg, Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, SCtl.vars] at hv ⊢
  rcases hv with (h | h) | h
  · exact .inl (.inl h)
  · exact absurd h List.not_mem_nil
  · exact .inr h

variable {o : Op} {l : Loc} {as : List Atom}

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
  obtain ⟨rfl, hzt⟩ := pure_ok h
  subst t
  obtain ⟨nb, _, hp⟩ := open_empty hs hop
  have lt : GenLt cx (raiseCfg c l r) c := by
    have hr : (SCtl.exec (.ask r) l [.lit (.loc l)]).rank cx.quiet = 0 := by simp [SCtl.rank, hq]
    simp only [GenLt, Prod.lex_def, raiseCfg, Cfg.msr, hc, SCtl.sz, SCtl.todo, rank, hr]
    simp
  have mid := gen_stage hf (ih _ lt) nb.ok (nb.grows.wf (wf_raise hw l r))
    (by trivial) (c := c) rfl bound hg
  have bw := Nat.lt_of_lt_of_le nb.lt mid.grows.blocks
  have filled := fill_fills mid.ok bw hfill
  refine ⟨rfl, filled.ok, (nb.grows.trans mid.grows).trans filled.grows,
    ((nb.same lo).trans (mid.same.mono (Nat.le_refl _) nb.grows.blocks)).trans (filled.before nb.id), ?_⟩
  intro sf k p
  have inner := k.inner filled.grows (filled.after nb.lt) nb.grows.blocks filled.grows.blocks
  obtain ⟨impl, recs⟩ := mid.sound sf inner p
  have kept := k.same ob.block.toNat (Nat.le_of_eq nb.id.symm) (filled.ok.cfg_lt filled.cfg)
  exact ⟨filled.target (ps := []) kept hp, filled.recorded nb.id nb.size impl recs⟩

private theorem raisers_ok {cs : List (Fact × String)} {rs : List (Raiser cx)}
    (h : raisers cx cs s = .ok (rs, t)) :
    t = s ∧ cs.map (fun p => (p.1, cx.p.failOf p.2)) = rs.map (fun p => (p.val.1, some p.val.2)) := by
  unfold raisers at h
  induction cs generalizing s rs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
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
    obtain ⟨rfl, rfl⟩ := pure_ok hr'
    obtain ⟨rs', u, ht, hend⟩ := bind_ok hrest
    obtain ⟨rfl, rfl⟩ := pure_ok hend
    obtain ⟨rfl, he'⟩ := ih ht
    exact ⟨rfl, by simp only [List.map_cons, he, he']⟩

private def Bads (cx : LCx) (c : Cfg) (l : Loc) (cs : List (Fact × String))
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
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, hs, grows_refl _, same_refl _ _ _, fun _ _ _ => ⟨by simp [Bads], hs.no_records⟩⟩
  | cons fr rs step =>
    cases cs with
    | nil => simp at hr
    | cons p cs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hr
      rw [List.mapM_cons] at h
      obtain ⟨fb, v, hhead, h⟩ := bind_ok h
      obtain ⟨bs', w, htail, h⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      obtain ⟨he, head⟩ := makeBad_ok hf hc rank ih hs hw bound hhead
      obtain ⟨he', tail⟩ := step head.ok (head.grows.wf hw)
        (Nat.le_trans hl head.grows.blocks) hr.2 htail
      refine ⟨by simp only [List.map_cons, he', he, hr.1.1], head.compose tail hl ?_⟩
      intro sf h1 h2 z hz
      rw [List.zip_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨_, hr.1.2, fr.property, h1⟩
      · exact h2 z hz

/-- For `Full`, `Empty` and `view`, `opChecks` is empty and this reduces to `pure run`. -/
private def finishOp (cx : LCx) (c : Cfg) (o : Op) (l : Loc) (as : List Atom)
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
    (bads.grows.wf hw) hwc he
  have tail : Stage cx c lo w t (fun sf => Bads cx c l (opChecks cx o as) bs sf →
      OpImpl cx (sf.entry cx) sf.T sf.W c [] run.1 run.2 → Impl cx (sf.entry cx) sf.T sf.W c ss ed) := by
    refine ⟨ht, hr.toGrows, hr.same bads.ok.toSized (fun b _ => hout b), ?_⟩
    intro sf k _
    exact ⟨fun b run => .op hc (emit sf k b run), ht.recorded_of_empty hcfg⟩
  exact bads.compose tail hl fun _ b f => f b

private def NamesFrom (c : Cfg) (gam : Array (Option Atom)) : Prop :=
  atomVars (gam.toList.filterMap id) ⊆ atomVars (c.gam.toList.filterMap id)

private theorem forget_names (c : Cfg) (ks : List VarId) : NamesFrom c (forget c.gam ks) := fun _ hv => names_forget hv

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

/-- `x` takes the place of `y` among holdings that remain. -/
private theorem held_rename {x : VarId} {held : List (Nat × VarId)} (hw : WF c s) (hx : x ∉ c.live)
    (sub : held.Sublist c.held) (y : VarId) :
    HeldFrom c x (held.map fun (l, v) => (l, if v == y then x else v)) := by
  let f := fun v : VarId => if v == y then x else v
  have subset := (sub.map Prod.snd).subset
  have ne : ∀ v ∈ held.map Prod.snd, v ≠ x := fun v hv he => hx (mem_live_held (he ▸ subset hv))
  have eq : (held.map fun (l, v) => (l, f v)).map Prod.snd = (held.map Prod.snd).map f := by
    simp only [List.map_map]; rfl
  change ((held.map fun (l, v) => (l, f v)).map Prod.snd).Nodup ∧ (held.map fun (l, v) => (l, f v)).map Prod.snd ⊆ _
  rw [eq]
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((sub.map Prod.snd).nodup hw.held)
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
    · exact List.mem_cons_of_mem _ (subset hw')

private theorem held_full {x : VarId} (hw : WF c s) (hx : x ∉ c.live) (a : Atom) :
    HeldFrom c x (fullHeld c.held x a) := by
  cases a with
  | lit _ => exact held_same hw x
  | var y =>
    rw [fullHeld, refineS_one]
    exact held_rename hw hx (List.Sublist.refl _) y

private theorem wf_ret {gam : Array (Option Atom)} {loans : Loans} {held : List (Nat × VarId)}
    {x : VarId}
    (hw : WF c s) (hx : x.toNat < s.names.size) (hn : NamesFrom c gam) (hh : HeldFrom c x held) :
    WF (retVar { c with gam, loans } x held) s := by
  refine ⟨fun v hv => ?_, hw.joins, hh.1, hw.outs⟩
  have old := hw.kept v
  have names := @hn v
  have heldVars := @hh.2 v
  have ret : atomVars [.var x] = [x] := rfl
  simp only [retVar, Cfg.kept, Cfg.live, SCtl.vars, List.mem_append, List.mem_eraseDups,
    ret, List.mem_cons, List.not_mem_nil] at hv old heldVars
  grind only

/-- `emit` may use that the variables from before keep their types. -/
private theorem op_typed (wrap : GenWrapGoal) (hf : GenFreshGoal) (hc : c.ctl = .exec o l as)
    (rank : (SCtl.exec o l as).rank cx.quiet = 1) (ih : ∀ d, GenLt cx d c → GenOk cx d)
    (hs : s.Ok) (hw : WF c s)
    {hint : String} {ty : TyId} {x : VarId} {v : GS} (freshX : fresh hint ty s = .ok (x, v))
    {gam : Array (Option Atom)} {loans : Loans} {held : List (Nat × VarId)} {ss : List Stmt} {ed : Edge}
    (hg : gen cx (retVar { c with gam, loans } x held) v = .ok ((ss, ed), u))
    (hn : NamesFrom c gam) (hh : x ∉ c.live → HeldFrom c x held)
    (stmt : Stmt) (emit : ∀ sf : GS, (∀ y : VarId, y.toNat < s.names.size → sf.T y = s.T y) → x ∉ c.live → sf.T x = ty →
      Impl cx (sf.entry cx) sf.T sf.W (retVar { c with gam, loans } x held) ss ed →
      OpImpl cx (sf.entry cx) sf.T sf.W c [] (stmt :: ss) ed)
    {ss' : List Stmt} {ed' : Edge} (h : finishOp cx c o l as (stmt :: ss, ed) u = .ok ((ss', ed'), t)) :
    t.Ok ∧ ∀ sf, Keep s t sf → Pend cx c sf →
      Impl cx (sf.entry cx) sf.T sf.W c ss' ed' ∧ Recorded cx s.blocks.size t sf := by
  have var := fresh_new hs freshX
  have new := var.not_live hw x List.mem_cons_self
  have wf := var.grows.wf hw
  have hlt := (var.bounds x List.mem_cons_self).2
  have lt : GenLt cx (retVar { c with gam, loans } x held) c := by
    apply Prod.Lex.left
    simp [retVar, Cfg.msr, hc, SCtl.sz]
  have bound := fun b live hm => (hw.outs b live hm).1
  have body := gen_stage (c := c) hf (ih _ lt) var.ok (wf_ret wf hlt hn (hh new)) (by trivial) rfl bound hg
  have low := var.grows.blocks
  have checks := checks_ok wrap hf hc rank ih body.ok (body.grows.wf wf)
    bound (Nat.le_trans low body.grows.blocks) h
  have both := body.compose (R := fun sf => (∀ y : VarId, y.toNat < s.names.size → sf.T y = s.T y) → sf.T x = ty →
      Impl cx (sf.entry cx) sf.T sf.W c ss' ed')
    checks low (fun sf code f keep ht => f (emit sf keep new ht code))
  refine ⟨both.ok, fun sf k p => ?_⟩
  obtain ⟨code, recs⟩ := both.sound sf ⟨k.toGrows, by rw [var.size]; exact k.same⟩ p
  rw [var.size] at recs
  have grown := both.grows.trans k.toGrows
  exact ⟨code (fun _ hy => (var.grows.trans grown).T_eq hs.toSized hy) (var.type_in grown), recs⟩

private theorem op_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) (hc : c.ctl = .exec o l as)
    (rank : (SCtl.exec o l as).rank cx.quiet = 1) (ih : ∀ d, GenLt cx d c → GenOk cx d)
    (hs : s.Ok) (hw : WF c s)
    {hint : String} {ty : TyId} {x : VarId} {v : GS} (freshX : fresh hint ty s = .ok (x, v))
    {gam : Array (Option Atom)} {loans : Loans} {held : List (Nat × VarId)} {ss : List Stmt} {ed : Edge}
    (hg : gen cx (retVar { c with gam, loans } x held) v = .ok ((ss, ed), u))
    (hn : NamesFrom c gam) (hh : x ∉ c.live → HeldFrom c x held)
    (stmt : Stmt) (emit : ∀ sf : GS, x ∉ c.live → sf.T x = ty →
      Impl cx (sf.entry cx) sf.T sf.W (retVar { c with gam, loans } x held) ss ed →
      OpImpl cx (sf.entry cx) sf.T sf.W c [] (stmt :: ss) ed)
    {ss' : List Stmt} {ed' : Edge} (h : finishOp cx c o l as (stmt :: ss, ed) u = .ok ((ss', ed'), t)) :
    t.Ok ∧ ∀ sf, Keep s t sf → Pend cx c sf →
      Impl cx (sf.entry cx) sf.T sf.W c ss' ed' ∧ Recorded cx s.blocks.size t sf :=
  op_typed wrap hf hc rank ih hs hw freshX hg hn hh stmt (fun sf _ => emit sf) h

private theorem for_ok {α β : Type} {xs : List α} {b y : β} {f : α → β → GenM (ForInStep β)}
    (h : forIn xs b f s = .ok (y, t)) (hf : ∀ a b z v, f a b s = .ok (z, v) → v = s) : t = s := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil] at h; exact (pure_ok h).2.symm
  | cons a xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨z, v, hz, rest⟩ := bind_ok h
    have := hf a b z v hz
    subst v
    cases z with
    | done _ => exact (pure_ok rest).2.symm
    | yield _ => exact ih rest

private theorem fits_state {a : Atom} {ty : TyId} {x : Bool} (h : fits cx a ty s = .ok (x, t)) :
    t = s := by
  cases a <;> exact (Prod.mk.inj (Except.ok.inj h).symm).2

private theorem lends_state {a : Atom} {ty : TyId} {slot x : Bool} (h : lends cx a ty slot s = .ok (x, t)) :
    t = s := by
  unfold lends at h
  obtain ⟨ok, v, ha, hb⟩ := bind_ok h
  have := fits_state ha
  subst v
  cases ok <;> cases a <;> exact (Prod.mk.inj (Except.ok.inj hb).symm).2

private theorem args_ok {ts : List TyId} {lent : List Nat} {what : String} {slot : Bool}
    (h : needArgs cx as ts lent what slot s = .ok ((), t)) : as.length = ts.length ∧ t = s := by
  unfold needArgs at h
  obtain ⟨he, hfor⟩ := need_bind_ok h
  obtain ⟨_, u, loop, endLoop⟩ := bind_ok hfor
  refine ⟨eq_of_beq he, (pure_ok endLoop).2.symm.trans (for_ok loop ?_)⟩
  rintro ⟨⟨a, ty⟩, j⟩ _ z w hstep
  simp only at hstep
  split at hstep <;> obtain ⟨ok, v', ha, hneed⟩ := bind_ok hstep <;>
    refine (pure_ok (need_bind_ok hneed).2).2.symm.trans ?_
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
    · exact (pure_ok h).2.symm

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

private theorem rep_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {t : TyId}
    (hc : c.ctl = .exec (.rep t) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed s' hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rw [← hc] at hg
  obtain ⟨at_, h1⟩ := need_bind_ok hg
  obtain ⟨none, h2⟩ := need_bind_ok h1
  obtain rfl := List.isEmpty_iff.mp none
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok h2
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  exact op_ok wrap hf hc rfl ih hs hw hfr hgen (List.Subset.refl _) (fun _ => held_same hw x)
    (.pure x (cx.sig.tyIdOf (.named "Type" #[t])) (opRef "type" noRef) #[])
    (fun _ hn ht code => .rep hc (by simpa using at_) hn ht code) hend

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
  obtain ⟨live, h2⟩ := need_bind_ok h2
  obtain ⟨isVar, h3⟩ := need_bind_ok h2
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok h3
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  let d := viewCfg cx c ty x a
  refine op_typed (gam := d.gam) (loans := d.loans) (held := d.held) wrap hf hc rfl ih hs hw hfr hgen ?_ ?_
    (.pure x ty (opRef "view" noRef) #[a]) ?_ hend
  · simp only [d, viewCfg]; split
    · exact forget_names c _
    · exact List.Subset.refl _
  · intro hx
    simp only [d, viewCfg]; split
    · split
      · exact held_full hw hx a
      · exact held_add hw hx (List.Sublist.refl _)
    · exact held_same hw x
  · intro sf keep hn ht code
    refine .view hc hn ht (fun own => ?_) code
    cases a with
    | lit _ => cases isVar
    | var z =>
      cases hh : heldVar c.held (.var z) with
      | true => exact .inl rfl
      | false =>
        have hz : z.toNat < s.names.size := hw.kept z (List.mem_append_left _ (by
          rw [Cfg.live, List.mem_eraseDups, hc]
          exact List.mem_append_right _ (by simp [SCtl.vars, atomVars])))
        have hty : aty = s.T z := (Prod.mk.inj (Except.ok.inj ha)).1.symm
        have free : cx.sig.owns aty = false := by simpa [hh] using live
        -- Only a class above can carry a holding where the operand's type carries none.
        refine .inr ⟨?_, z, rfl, by rw [keep z hz, ← hty]; exact free⟩
        have same {b : TyId} (h : cx.sig.same aty b = true) : cx.sig.owns b = false := (same_kind h).1 ▸ free
        cases k : cx.sig.kindOf ty with
        | cls _ => rfl
        | unowned _ | ref _ => rw [owns_of_no_parts (by rw [k]; rfl), Program.ownLeaf, k] at own; cases own
        | _ => rw [k] at hk; rw [same hk] at own; cases own

private theorem needFits_ok {ts : List TyId} {what : String} (h : needFits cx as ts what s = .ok ((), t)) :
    as.length = ts.length ∧ t = s := by
  unfold needFits at h
  obtain ⟨he, hfor⟩ := need_bind_ok h
  obtain ⟨_, u, loop, endLoop⟩ := bind_ok hfor
  refine ⟨eq_of_beq he, (pure_ok endLoop).2.symm.trans (for_ok loop ?_)⟩
  rintro ⟨a, ty⟩ _ z w hstep
  obtain ⟨ok, v', ha, hneed⟩ := bind_ok hstep
  exact (pure_ok (need_bind_ok hneed).2).2.symm.trans (fits_state ha)

private theorem make_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {ty : TyId} {tag : String}
    (hc : c.ctl = .exec (.make ty tag) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  cases hm : cx.sig.making ty (makeName tag) as.length with
  | none => rw [hm] at hg; contradiction
  | some m =>
  obtain ⟨tagK, tys⟩ := m
  simp only [hm] at hg
  obtain ⟨⟨⟩, w, ha, h1⟩ := bind_ok hg
  obtain ⟨len, rfl⟩ := needFits_ok ha
  obtain ⟨parts, h2⟩ := need_bind_ok h1
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok h2
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  let d := makeCfg cx c ty x as
  refine op_ok (gam := d.gam) (loans := d.loans) (held := d.held) wrap hf hc rfl ih hs hw hfr hgen
    (forget_names c _) ?_ (.pure x ty (opRef (makeName tag) noRef) as.toArray)
    (fun _ hn ht code => .make hc hm len parts hn ht code) hend
  intro hx
  simp only [d, makeCfg]
  split
  · exact held_rename hw hx List.filter_sublist _
  · split
    · exact held_add hw hx (List.Sublist.refl _)
    · exact held_same hw x

private theorem field_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {ty : TyId} {f : String}
    (hc : c.ctl = .exec (.field ty f) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
  dsimp only at hg
  obtain ⟨aty, v, ha, h1⟩ := bind_ok hg
  have := atom_state ha
  subst v
  cases hm : cx.sig.fieldAt ty (fieldOp f) with
  | none => rw [hm] at h1; contradiction
  | some m =>
  obtain ⟨i, part⟩ := m
  simp only [hm] at h1
  obtain ⟨_, h2⟩ := need_bind_ok h1
  obtain ⟨_, h3⟩ := need_bind_ok h2
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok h3
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  let d := lentCfg cx c (cx.sig.lentTy part) x a
  exact op_ok (gam := d.gam) (loans := d.loans) (held := d.held) wrap hf hc rfl ih hs hw hfr hgen
    (List.Subset.refl _) (fun _ => held_same hw x)
    (.pure x (cx.sig.lentTy part) { name := fieldOp f, args := #[ty], ref := noRef } #[a])
    (fun _ hn ht code => .field hc hm hn ht code) hend

private theorem borrow_ok (wrap : GenWrapGoal) (hf : GenFreshGoal)
    (hc : c.ctl = .exec .borrow l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
  dsimp only at hg
  obtain ⟨aty, v, ha, h1⟩ := bind_ok hg
  have := atom_state ha
  subst v
  generalize (if cx.sig.isBorrow aty then aty else cx.sig.tyIdOf (.borrow aty)) = ty at h1
  obtain ⟨hb, h2⟩ := need_bind_ok h1
  obtain ⟨x, u, hfr, hbody⟩ := bind_ok h2
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  simp only [Bool.and_eq_true, bne_iff_ne] at hb
  obtain ⟨b, kind⟩ : ∃ b, cx.sig.kindOf ty = .ref b := by
    have := hb.2
    unfold Program.isBorrow at this
    split at this
    · exact ⟨_, ‹_›⟩
    · cases this
  let d := lentCfg cx c ty x a
  exact op_ok (gam := d.gam) (loans := d.loans) (held := d.held) wrap hf hc rfl ih hs hw hfr hgen
    (List.Subset.refl _) (fun _ => held_same hw x)
    (.pure x ty (opRef "borrow" noRef) #[a])
    (fun _ hn ht code => .borrow hc kind hn ht code) hend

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
    exact (pure_ok (need_bind_ok rest).2).2.symm.trans (kind_state ha)
  subst w
  obtain ⟨ht, h3⟩ := need_bind_ok h2
  obtain ⟨x, u', hfr, hbody⟩ := bind_ok h3
  rw [emitStmt_eq] at hbody
  obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
  exact op_ok wrap hf hc rfl ih hs hw hfr hgen (List.Subset.refl _) (fun _ => held_same hw x)
    (.pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray)
    (fun _ hn hty code => .prim hc (by simpa using ht) hn hty code) hend

private theorem row_ok (wrap : GenWrapGoal) (hf : GenFreshGoal) {id : UInt32}
    (hc : c.ctl = .exec (.row id) l as) (ih : ∀ d, GenLt cx d c → GenOk cx d) : GenOk cx c := by
  intro s ss ed t hs hw _ hg
  rw [exec_eq hc, gen.eq_def] at hg
  dsimp only at hg
  rw [← hc] at hg
  cases hr : cx.sig.prims[id.toNat]? with
  | none => rw [hr] at hg; contradiction
  | some r =>
    simp only [hr] at hg
    obtain ⟨at_, h1⟩ := need_bind_ok hg
    obtain ⟨⟨⟩, w, ha, h2⟩ := bind_ok h1
    obtain ⟨-, rfl⟩ := args_ok ha
    obtain ⟨x, u, hfr, hbody⟩ := bind_ok h2
    rw [emitStmt_eq] at hbody
    obtain ⟨⟨ss', ed'⟩, z, hgen, hend⟩ := bind_ok hbody
    exact op_ok wrap hf hc rfl ih hs hw hfr hgen (List.Subset.refl _) (fun _ => held_same hw x)
      (.pure x r.result (rowRef r id) as.toArray)
      (fun _ hn hty code => .row hc hr (by simpa using at_) hn hty code) hend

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
      refine op_ok wrap hf hc rfl ih hs hw hfr hgen (fun _ hv => names_forget (names_forget hv)) ?_
        (.swap x (slotTy cx.sig id) (opRef sto.name id sto.targs) as.dropLast.toArray (some new))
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
    refine op_ok wrap hf hc rfl ih hs hw hfr hgen (forget_names c _) ?_
      (.swap x (slotTy cx.sig id) (opRef sto.name id sto.targs) as.toArray none)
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
    | row q => exact row_ok wrapChecks_ok gen_fresh hc ih
    | rep t => exact rep_ok wrapChecks_ok gen_fresh hc ih
    | full ty => exact full_ok wrapChecks_ok gen_fresh hc ih
    | empty ty => exact empty_ok wrapChecks_ok gen_fresh hc ih
    | view ty => exact view_ok wrapChecks_ok gen_fresh hc ih
    | make ty tag => exact make_ok wrapChecks_ok gen_fresh hc ih
    | field ty f => exact field_ok wrapChecks_ok gen_fresh hc ih
    | borrow => exact borrow_ok wrapChecks_ok gen_fresh hc ih
    | swapIn id => exact swapIn_ok wrapChecks_ok gen_fresh hc ih
    | swapOut id => exact swapOut_ok wrapChecks_ok gen_fresh hc ih
    | _ => simp [Op1Cfg, hc] at ho
  | _ => simp [Op1Cfg, hc] at ho

end

end CoreE
