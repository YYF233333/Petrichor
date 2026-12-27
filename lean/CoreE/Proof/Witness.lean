/-
Theorem 2, step 5: the lowering's witness. `GenOk` holds of every
configuration, by induction on the order in which `gen` recurses (`GenLt`),
each configuration falling under one of the cases. The final state of the
`gen` call `lowerEntry` makes for block 0 is then a witness of the entry
(`lowerEntry_lowered`), and `lowerChecked` gives one for every entry
(`witness`).
-/
module

public import CoreE.Proof.GenSilent
public import CoreE.Proof.GenLeave
public import CoreE.Proof.GenClean
public import CoreE.Proof.GenMerge
public import CoreE.Proof.GenCasePop
public import CoreE.Proof.GenJoin
public import CoreE.Proof.GenOpArms
public import CoreE.Proof.GenWait
import all CoreK.Syntax
import all CoreK.Check
import all CoreE.Syntax
import all CoreE.Semantics
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-- An op that `gen` refuses. -/
def PendingCfg (c : Cfg) : Prop :=
  match c.ctl with
  | .exec o .. => o.pending.isSome
  | _ => False

theorem genOk_pending : GenStep PendingCfg := by
  intro cx c _ hp _ s ss ed s' _ _ _ h
  unfold PendingCfg at hp
  split at hp
  · rename_i o l as hc
    rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
    simp only at hc; subst hc
    rw [gen.eq_def] at h
    cases o <;> first | (cases hp; done) | (change Except.error _ = Except.ok _ at h; contradiction)
  · exact hp.elim

theorem cfg_cases (c : Cfg) : SilentCfg c ∨ LeaveCfg c ∨ CleanCfg c ∨ MergeCfg c ∨ CasePopCfg c ∨ JoinCfg c ∨
    Op1Cfg c ∨ Op2Cfg c ∨ PendingCfg c ∨ WaitCfg c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  rcases ctl with e | as | ⟨o, l, as⟩ | ⟨t, l⟩ | ⟨cv, s, n⟩ | ⟨todo, n⟩
  · cases e with
    | jump h es => cases es <;> simp [SilentCfg, LeaveCfg]
    | ret es => cases es <;> simp [SilentCfg, LeaveCfg]
    | _ => simp [SilentCfg, LeaveCfg, MergeCfg, JoinCfg]
  · rcases sk with _ | ⟨f, k⟩
    · simp [LeaveCfg]
    · cases f with
      | jump h done rest => cases rest <;> simp [SilentCfg, LeaveCfg]
      | ret done rest => cases rest <;> simp [SilentCfg, LeaveCfg]
      | _ => simp [SilentCfg, LeaveCfg, MergeCfg, CasePopCfg]
  · cases o <;> simp [Op1Cfg, Op2Cfg, PendingCfg, Op.pending]
  · simp [WaitCfg]
  · simp [WaitCfg]
  · simp [CleanCfg]

/-- B3: every `gen` call gives what `GenOk` says. -/
theorem genOk (cx : LCx) (hs : checkSigma cx.sig = .ok ()) (c : Cfg) : GenOk cx c := by
  have ih : ∀ c', GenLt cx c' c → GenOk cx c' := fun c' _ => genOk cx hs c'
  rcases cfg_cases c with h | h | h | h | h | h | h | h | h | h
  · exact genOk_silent cx c hs h ih
  · exact genOk_leave cx c hs h ih
  · exact genOk_clean cx c hs h ih
  · exact genOk_merge cx c hs h ih
  · exact genOk_case_pop cx c hs h ih
  · exact genOk_join cx c hs h ih
  · exact genOk_op_inline cx c hs h ih
  · exact genOk_op_arms cx c hs h ih
  · exact genOk_pending cx c hs h ih
  · exact genOk_wait cx c hs h ih
termination_by (c.msr, c.ctl.todo, c.ctl.rank cx.quiet, c.ctl.flag)
decreasing_by
  all_goals simp_wf
  all_goals rename_i hlt
  all_goals simpa [GenLt] using hlt

/-! ## B4: the witness of one entry -/

/-- The inputs' variables: numbered on from the count, typed as declared. -/
private theorem mapM_fresh (hint : EVar × TyId → String) : ∀ (L : List (EVar × TyId)) (s s' : GS) (xs : List VarId),
    L.mapM (fun x => fresh (hint x) x.2) s = .ok (xs, s') →
    xs.length = L.length ∧ (∀ i (h : i < xs.length), xs[i].toNat = s.names.size + i) ∧
    s'.names.size = s.names.size + L.length ∧ s'.tys.toList = s.tys.toList ++ L.map (·.2) ∧
    s'.blocks = s.blocks ∧ s'.outs = s.outs ∧ s'.cfgs = s.cfgs
  | [], s, s', xs, h => by
    simp only [List.mapM_nil] at h
    cases h; simp
  | a :: L, s, s', xs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, u, hx, h⟩ := bind_ok h
    obtain ⟨ys, v, hys, h⟩ := bind_ok h
    cases h
    obtain ⟨-, hxn, rfl⟩ := fresh_ok hx
    obtain ⟨hl, hi, hn, ht, hb, ho, hc⟩ := mapM_fresh hint L _ _ _ hys
    simp only [Array.size_push] at hi hn
    refine ⟨by simp [hl], fun i hi' => ?_, by simp [hn]; omega, by simp [ht], hb, ho, hc⟩
    cases i with
    | zero => simpa using hxn
    | succ i => simp only [List.getElem_cons_succ]; rw [hi i (by simp at hi'; omega)]; omega

private theorem keep_start {s1 s2 : GS} {blk : Block} {c0 : Cfg} (h1 : s1.blocks.size = 1) :
    Keep s1 s2 { s2 with blocks := s2.blocks.setIfInBounds 0 blk, cfgs := s2.cfgs.setIfInBounds 0 (some c0) } := by
  refine ⟨⟨List.prefix_refl _, List.prefix_refl _, by simp, fun b r h => h⟩, fun b hl hh => ?_⟩
  simp only [Array.getElem?_setIfInBounds]
  have : (0 = b) = False := by simp; omega
  simp [this]

private theorem bindG_vars {n : Nat} : ∀ (gam : Array (Option Atom)) (vs : List EVar) (as : List Atom),
    (∀ x, some (Atom.var x) ∈ gam.toList → x.toNat < n) → (∀ x, Atom.var x ∈ as → x.toNat < n) →
    ∀ x, some (Atom.var x) ∈ (bindG gam vs as).toList → x.toNat < n
  | gam, v :: vs, a :: as, hg, ha => by
    simp only [bindG]
    refine bindG_vars _ vs as (fun x hx => ?_) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    rw [Array.toList_setIfInBounds] at hx
    rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact hg x h
    · cases h; exact ha x List.mem_cons_self
  | gam, [], _, hg, _ => hg
  | gam, _ :: _, [], hg, _ => hg

/-- The configuration `lowerEntry` generates block 0 from, the inputs being `xs`. -/
private def startCfg (cx : LCx) (xs : List VarId) : Cfg :=
  { ctl := .eval cx.e.body, gam := bindG (Array.replicate cx.e.vars.size none) (cx.e.params.map (·.1)) (xs.map .var),
    held := ((List.range cx.e.params.length).filter fun k => cx.sig.owns ((cx.e.params[k]?.map (·.2)).getD noRef)).map
      fun k => (0, xs.getD k 0),
    joins := [], lvl := 0, sk := [],
    ctxVar := ((xs.zip cx.e.params).find? fun (_, _, t) => cx.sig.kindOf t == .ctx).map (·.1) }

/-- The start configuration is well formed once the inputs are numbered `0 … n-1`. -/
private theorem wf_start (cx : LCx) (xs : List VarId) (s1 : GS) (hl : xs.length = cx.e.params.length)
    (hi : ∀ i (h : i < xs.length), xs[i].toNat = i) (hn : s1.names.size = cx.e.params.length) :
    WF (startCfg cx xs) s1 := by
  have hx' : ∀ x ∈ xs, x.toNat < s1.names.size := fun x hx => by
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    rw [hi i hi', hn, ← hl]; exact hi'
  have hget : ∀ k, k < cx.e.params.length → (xs.getD k 0).toNat = k := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hi k (by omega)
  refine ⟨fun v hv => ?_, fun j hj => by simp [startCfg] at hj, ?_, fun b l h => by simp [startCfg] at h⟩
  · simp only [startCfg, Cfg.kept, Cfg.live, List.flatMap_nil, List.append_nil, List.mem_eraseDups, SCtl.vars,
      List.mem_append, List.mem_map] at hv
    rcases hv with hv | ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    · have hm : some (Atom.var v) ∈ (bindG (Array.replicate cx.e.vars.size none) (cx.e.params.map (·.1)) (xs.map .var)).toList := by
        simp only [atomVars, List.mem_filterMap] at hv
        obtain ⟨a, ha, hav⟩ := hv
        cases a with
        | var y => cases hav; simpa using ha
        | lit _ => cases hav
      refine bindG_vars _ _ _ (fun x hx => by simp at hx) (fun x hx => ?_) v hm
      obtain ⟨y, hy, he⟩ := List.mem_map.1 hx
      cases he; exact hx' _ hy
    · simp only [List.mem_filter, List.mem_range] at hk
      simp only; rw [hget k hk.1, hn]; exact hk.1
  · simp only [startCfg]; rw [List.map_map]
    refine List.Pairwise.of_map UInt32.toNat (fun a b h e => h (congrArg _ e)) (?_ : List.Nodup _)
    rw [List.map_map]
    have : ∀ k ∈ (List.range cx.e.params.length).filter (fun k => cx.sig.owns ((cx.e.params[k]?.map (·.2)).getD noRef)),
        (UInt32.toNat ∘ Prod.snd ∘ fun k => ((0 : Nat), xs.getD k 0)) k = k := fun k hk => by
      simp only [List.mem_filter, List.mem_range] at hk
      simp only [Function.comp]; exact hget k hk.1
    rw [List.map_congr_left this, List.map_id']
    exact (List.nodup_range).filter _

/-- The witness adds the known start configuration to the generator's
records. Its block and variable tables are exactly those of `lowerEntry`. -/
private theorem lowered_start (cx : LCx) (hs : checkSigma cx.sig = .ok ())
    (hh : cx.e.params.map (·.2) = cx.c.inputs.toList ∧ cx.e.outputs = cx.c.outputs.toList)
    (hsc : scopeOk cx.e (cx.e.params.map (·.1)) [] cx.e.body = .ok ()) (xs : List VarId) (s1 s2 : GS)
    (ss : List Stmt) (ed : Edge) (blk0 : Block) (hl : xs.length = cx.e.params.length)
    (hi : ∀ i (h : i < xs.length), xs[i].toNat = i) (hn : s1.names.size = cx.e.params.length)
    (ht : s1.tys.toList = cx.e.params.map (·.2)) (hb : s1.blocks.size = 1) (ho : s1.outs = #[none])
    (hcf : s1.cfgs = #[none]) (hgen : gen cx (startCfg cx xs) s1 = .ok ((ss, ed), s2))
    (hp0 : blk0.params.toList = xs.map fun y => (y, s1.T y)) (hs0 : blk0.stmts.toList = ss) (he0 : blk0.edge = ed) :
    let sf : GS := { s2 with blocks := s2.blocks.setIfInBounds 0 blk0, cfgs := s2.cfgs.setIfInBounds 0 (some (startCfg cx xs)) }
    TypesOk (sf.entry cx) sf.T → Lowered cx (sf.entry cx) sf.T sf.W := by
  intro sf types
  have hx : ∀ x ∈ xs, x.toNat < s1.names.size := fun x hx => by
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    rw [hi i hi', hn, ← hl]; exact hi'
  have hsz1 : s1.Sized := ⟨by rw [← Array.length_toList, ht, hn]; simp, by simp [ho, hb], by simp [hcf, hb]⟩
  have hok1 : s1.Ok := ⟨hsz1, fun b r h => by rw [ho] at h; cases b <;> simp at h⟩
  have hwf := wf_start cx xs s1 hl hi hn
  obtain ⟨hok2, hg⟩ := genOk cx hs (startCfg cx xs) s1 ss ed s2 hok1 hwf trivial hgen
  obtain ⟨hR, hsz2, -, hctx, hcode, hblocks⟩ := gen_fresh cx (startCfg cx xs) s1 ss ed s2 hsz1 hgen
  have hb2 : 0 < s2.blocks.size := by have := hR.blocks; omega
  have hK : Keep s1 s2 sf := keep_start hb
  obtain ⟨hI0, hIb⟩ := hg sf hK (fun b l h => by simp [startCfg] at h)
  have hT : ∀ y ∈ xs, sf.T y = s1.T y := fun y hy => hR.toGrows.T_eq hsz1 (hx y hy)
  have hn2 := hR.toGrows.names_le
  have hsf0 : sf.blocks[0]? = some blk0 := by simp [sf, hb2]
  have hW0 : sf.W 0 = some (startCfg cx xs) := by simp [sf, GS.W, hsz2.cfgs, hb2]
  -- Blocks other than 0 are as gen left them.
  have hsfb : ∀ b, b ≠ 0 → sf.blocks[b]? = s2.blocks[b]? ∧ sf.cfgs[b]? = s2.cfgs[b]? := fun b hb' => by
    simp [sf, Ne.symm hb']
  have hW : ∀ b co, sf.W b = some co → (b = 0 ∧ co = startCfg cx xs) ∨ (s1.blocks.size ≤ b ∧ s2.cfgs[b]? = some (some co)) :=
    fun b co h => by
      by_cases hb' : b = 0
      · subst hb'; rw [hW0] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
      · right; refine ⟨by omega, ?_⟩
        simp only [GS.W, (hsfb b hb').2, Option.join_eq_some_iff] at h; exact h
  -- What a block of the final state binds and where it goes.
  have hcodeIn : ∀ b blk, sf.blocks[b]? = some blk →
      CodeIn (startCfg cx xs) s1 s2 (codeBinds blk.stmts.toList blk.edge) blk.edge ∧
      (∀ yt ∈ blk.params.toList, yt.1.toNat < s2.names.size) ∧
      (b ≠ 0 → ∀ yt ∈ blk.params.toList, s1.names.size ≤ yt.1.toNat) := fun b blk h => by
    by_cases hb' : b = 0
    · subst hb'; rw [hsf0] at h; cases h
      refine ⟨by rw [hs0, he0]; exact hcode, fun yt hy => ?_, fun h => absurd rfl h⟩
      rw [hp0] at hy; obtain ⟨y, hy', he⟩ := List.mem_map.1 hy; rw [← he]; have := hx y hy'; dsimp only; omega
    · rw [(hsfb b hb').1] at h
      obtain ⟨h1, h2⟩ := hblocks b blk (by omega) h
      exact ⟨⟨fun v hv => h1 v (List.mem_append_right _ hv), h2⟩,
        fun yt hy => (h1 yt.1 (List.mem_append_left _ (List.mem_map_of_mem hy))).2,
        fun _ yt hy => (h1 yt.1 (List.mem_append_left _ (List.mem_map_of_mem hy))).1⟩
  have hdst : ∀ blk : Block, ∀ s ∈ blk.stmts.toList, s.dst ∈ codeBinds blk.stmts.toList blk.edge :=
    fun _ s hs => List.mem_append_left _ (List.mem_map_of_mem hs)
  have harm : ∀ blk : Block, ∀ zs ∈ blk.edge.armBinds.toList, ∀ z ∈ zs.toList, z ∈ codeBinds blk.stmts.toList blk.edge :=
    fun _ zs hzs z hz => List.mem_append_right _ (List.mem_flatMap.2 ⟨zs, hzs, hz⟩)
  have hin : ∀ y : VarId, s1.names.size ≤ y.toNat → y ∉ blk0.params.toList.map (·.1) := fun y hy hm => by
    rw [hp0, List.map_map] at hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
    have := hx z hz; simp at hy; omega
  refine ⟨types, rfl, hh, hsc, ⟨xs, ⟨blk0, hsf0, ?_⟩, hl, ?_, ?_, hW0⟩, ?_, ?_, ?_, ?_⟩
  · rw [hp0]; exact List.map_congr_left fun y hy => by rw [hT y hy]
  · refine List.Pairwise.of_map UInt32.toNat (fun a b h e => h (congrArg _ e)) (?_ : List.Nodup _)
    have : xs.map UInt32.toNat = List.range xs.length :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp [hi i (by simpa using h1)]
    rw [this]; exact List.nodup_range
  · intro xt hxt
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hxt
    simp only [List.getElem_zip]
    have hix : i < xs.length := by simp at hi'; omega
    rw [hT _ (List.getElem_mem hix), GS.T, ← Array.getElem?_toList, ht, hi i hix]
    simp [List.getElem?_eq_getElem (by omega : i < cx.e.params.length)]
  · intro b cb h
    rcases hW b cb h with ⟨rfl, rfl⟩ | ⟨hle, hc⟩
    · exact ⟨blk0, hsf0, by rw [hs0, he0]; exact hI0⟩
    · obtain ⟨blk, h1, h2⟩ := hIb b cb hle hc
      exact ⟨blk, by show sf.blocks[b]? = _; rw [(hsfb b (by omega)).1]; exact h1, h2⟩
  · intro b co c0 h h0
    rw [hW0] at h0; cases h0
    rcases hW b co h with ⟨rfl, rfl⟩ | ⟨hle, hc⟩
    · rfl
    · exact hctx b co hle hc
  · intro b blk h
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hcodeIn b blk h
    exact ⟨h2, fun s hs => (h1 _ (hdst blk s hs)).2, fun zs hzs z hz => (h1 z (harm blk zs hzs z hz)).2⟩
  · intro b blk blk0' h h0
    change sf.blocks[0]? = _ at h0; rw [hsf0] at h0; cases h0
    obtain ⟨⟨h1, h3⟩, -, h2⟩ := hcodeIn b blk h
    refine ⟨fun t ht' => ?_, fun hb' yt hy => hin _ (h2 hb' yt hy), fun s hs => hin _ (h1 _ (hdst blk s hs)).1,
      fun zs hzs z hz => hin _ (h1 z (harm blk zs hzs z hz)).1⟩
    rcases h3 t ht' with ⟨h4, -⟩ | h4
    · intro h5; rw [h5, hb] at h4; exact absurd h4 (by decide)
    · simp [Cfg.refs, startCfg] at h4

/-- What `lowerEntry` checks last. -/
private theorem typesOk_of {ke : Entry} {tys : Array TyId} (h : typedAs ke tys = true) :
    TypesOk ke fun x => (tys[x.toNat]?).getD noRef := by
  intro x
  by_cases hx : x.toNat < (defSites ke).size
  · have := List.all_eq_true.mp h x.toNat (List.mem_range.mpr hx)
    simp only [siteOf]
    cases hd : (defSites ke)[x.toNat]?.getD .none <;> simp only [hd] at this ⊢ <;> exact beq_iff_eq.mp this
  · have : siteOf (defSites ke) x = .none := by
      simp only [siteOf, Array.getElem?_eq_none (Nat.le_of_not_lt hx), Option.getD_none]
    rw [this]
    trivial

/-- B4: an entry `lowerEntry` lowers has a witness. -/
theorem lowerEntry_lowered (p : EProgram) (e : EEntry) (ke : Entry) (hs : checkSigma p.sigma = .ok ())
    (h : lowerEntry p e = .ok ke) :
    ∃ c T W, p.sigma.contractOf e.name = some c ∧ Lowered { p, e, c } ke T W := by
  unfold lowerEntry at h
  cases hc : p.sigma.contractOf e.name with
  | none => simp [hc] at h
  | some c =>
  simp only [hc] at h
  split at h
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  split at h
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨⟨⟩, hsc, h⟩ := Except.bind_ok_iff.mp h
  obtain ⟨⟨⟨⟩, sf⟩, hgo, h⟩ := Except.bind_ok_iff.mp h
  split at h
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i typed
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have types := typesOk_of typed
  obtain ⟨b0, sr, hr, hgo⟩ := bind_ok hgo
  obtain ⟨xs, s1, hxs, hgo⟩ := bind_ok hgo
  obtain ⟨ps, s1', hps, hgo⟩ := bind_ok hgo
  obtain ⟨⟨ss, ed⟩, s2, hgen, hset⟩ := bind_ok hgo
  simp [reserve, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
    StateT.pure, Except.bind, Except.pure, noRef] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hl, hi, hn, ht, hb, ho, hcf⟩ := mapM_fresh (fun x => e.vars[x.1.toNat]?.getD "p") _ _ _ _ hxs
  rw [typed_ok] at hps
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hps)
  simp only [setBlock, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at hset
  obtain ⟨_, rfl⟩ := hset
  simp at hi hn ht hb ho hcf
  exact ⟨c, _, _, rfl, lowered_start { p, e, c } hs hh hsc xs _ _ ss ed _ hl hi hn ht (by simp [hb]) ho hcf hgen
    (by simp) (by simp) rfl types⟩

/-! ## B5: a witness for every checked program -/

private theorem list_mapM_ok {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
      l'.length = l.length ∧ ∀ i (h : i < l.length) (h' : i < l'.length), f l[i] = .ok l'[i]
  | [], l', h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Except.bind_ok_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Except.bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨hl, hf⟩ := list_mapM_ok hbs
    refine ⟨by simp [hl], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact hb
    | succ i => exact hf i (by simp at hi; omega) (by simp at hi'; omega)

private theorem array_mapM_ok {α β : Type} {f : α → Except String β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ i (hi : i < xs.size), ∃ y, ys[i]? = some y ∧ f xs[i] = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : xs.toList.mapM f with
  | error e => rw [hl] at h; cases h
  | ok l' =>
    rw [hl] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h; subst h
    obtain ⟨hlen, hf⟩ := list_mapM_ok hl
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    have hi' : i < l'.length := by rw [hlen]; simpa using hi
    refine ⟨l'[i], by simp [hi'], ?_⟩
    have := hf i (by simpa using hi) hi'
    rwa [Array.getElem_toList] at this

/-- B5: every program `checkE` accepts has a witness. -/
theorem witness (p : EProgram) (h : checkE p = .ok ()) :
    ∃ es wit, lowerE p = { p.sigma with entries := es } ∧ es.size = p.entries.size ∧ WitOk p es wit := by
  cases hl : lowerChecked p with
  | error v => simp [checkE, hl, Except.map] at h
  | ok k =>
  have hk : lowerE p = k := by rw [lowerE, hl]; rfl
  cases hs : checkSigma p.sigma with
  | error v => cases he : p.sigma.entries.isEmpty <;> simp [lowerChecked, he, hs] at hl
  | ok u =>
  cases he : p.sigma.entries.isEmpty
  · simp [lowerChecked, he] at hl
  simp only [lowerChecked, he, hs, ↓reduceIte] at hl
  split at hl <;> try contradiction
  split at hl <;> try contradiction
  obtain ⟨es, hes, hl⟩ := Except.bind_ok_iff.mp hl
  simp only [pure, Except.pure, Except.ok.injEq] at hl
  subst hl
  have hw : ∀ i, ∃ w : Wit, ∀ hi : i < p.entries.size, w.cx.p = p ∧ w.cx.e = p.entries[i] ∧
      p.sigma.contractOf p.entries[i].name = some w.cx.c ∧ es[i]? = some w.ke ∧ Lowered w.cx w.ke w.T w.W := by
    intro i
    by_cases hi : i < p.entries.size
    · obtain ⟨ke, hke, hle⟩ := (array_mapM_ok hes).2 i hi
      obtain ⟨c, T, W, hc, hL⟩ := lowerEntry_lowered p p.entries[i] ke hs hle
      exact ⟨⟨⟨p, p.entries[i], c⟩, ke, T, W⟩, fun _ => ⟨rfl, rfl, hc, hke, hL⟩⟩
    · exact ⟨⟨⟨p, default, default⟩, default, fun _ => default, fun _ => none⟩, fun h => absurd h hi⟩
  exact ⟨es, fun i => Classical.choose (hw i), hk, (array_mapM_ok hes).1, fun i hi => Classical.choose_spec (hw i) hi⟩

end CoreE
