import Problems.Goals

namespace CoreE.Problems
open CoreK

variable {α β : Type} {cx : LCx} {c : Cfg} {s t u : GS}

/- A sequence of arms can change an old merge record only through the
   enclosing stack. In particular the next arm leaves the previous arm's
   blocks, configurations and merge records alone. -/
private def Below (c : Cfg) (lo : Nat) : Prop :=
  ∀ b live, SFrame.out b live ∈ c.sk → b.toNat < lo

private structure Built (cx : LCx) (c : Cfg) (s t : GS) (P : GS → Prop) : Prop where
  ok : t.Ok
  grows : Grows s t
  same : ∀ lo, Below c lo → Same lo s.blocks.size s t
  post : ∀ sf, Keep s t sf → Pend cx c sf → P sf ∧
    ∀ b co, s.blocks.size ≤ b → t.cfgs[b]? = some (some co) →
      ∃ blk, t.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge

private def Builds (cx : LCx) (c : Cfg) (m : GenM α) (P : α → GS → Prop) : Prop :=
  ∀ ⦃s t : GS⦄ ⦃a : α⦄, s.Ok → WF c s → m s = .ok (a, t) → Built cx c s t (P a)

private theorem bind_ok {m : GenM α} {f : α → GenM β} {b : β}
    (h : (m >>= f) s = .ok (b, t)) : ∃ a u, m s = .ok (a, u) ∧ f a u = .ok (b, t) := by
  change (m s >>= fun p => f p.1 p.2) = .ok (b, t) at h
  obtain ⟨⟨a,u⟩, h1, h2⟩ := Except.bind_ok_iff.mp h
  exact ⟨a, u, h1, h2⟩

private theorem pure_ok {a b : α} (h : (pure a : GenM α) s = .ok (b, t)) : a = b ∧ s = t :=
  Prod.mk.inj (Except.ok.inj h)

private theorem bind_build {m : GenM α} {f : α → GenM β} {P : α → GS → Prop} {Q : β → GS → Prop}
    (hm : Builds cx c m P)
    (hf : ∀ a, Builds cx c (f a) (fun b sf => P a sf → Q b sf)) :
    Builds cx c (m >>= f) Q := by
  intro s t b hs hw h
  obtain ⟨a, u, ha, hb⟩ := bind_ok h
  have x := hm hs hw ha
  have y := hf a x.ok (hw.mono x.grows.names_le x.grows.blocks) hb
  refine ⟨y.ok, x.grows.trans y.grows, fun lo hl =>
    (x.same lo hl).trans ((y.same lo hl).mono (Nat.le_refl _) x.grows.blocks), ?_⟩
  intro sf hk hp
  have he := y.same s.blocks.size (fun ob live hm => (hw.outs ob live hm).1)
  obtain ⟨pa, ra⟩ := x.post sf (hk.inner y.grows he (Nat.le_refl _) y.grows.blocks) hp
  obtain ⟨pb, rb⟩ := y.post sf ⟨hk.toGrows, hk.same.mono x.grows.blocks (Nat.le_refl _)⟩ hp
  refine ⟨pb pa, ?_⟩
  intro i co hi hc
  by_cases hlt : i < u.blocks.size
  · obtain ⟨eb, ec, _⟩ := he i hi hlt
    rw [eb]; rw [ec] at hc
    exact ra i co hi hc
  · exact rb i co (Nat.le_of_not_gt hlt) hc

private theorem pure_build {a : α} {P : α → GS → Prop} (hp : ∀ sf, P a sf) :
    Builds cx c (pure a) P := by
  intro s t b hs _ h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨hs, ⟨by simp, by simp, Nat.le_refl _, fun _ _ h => h⟩,
    fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun sf _ _ => ⟨hp sf, ?_⟩⟩
  intro i _ hi hc
  rw [Array.getElem?_eq_none (hs.cfgs ▸ hi : s.cfgs.size ≤ i)] at hc
  contradiction

private theorem throw_build {msg : String} {P : α → GS → Prop} :
    Builds cx c (throw msg) P := by
  intro _ _ _ _ _ h
  cases h

private theorem map_build {xs : List α} {f : α → GenM β} {R : β → α → GS → Prop}
    (hf : ∀ a ∈ xs, Builds cx c (f a) (fun b => R b a)) :
    Builds cx c (xs.mapM f) (fun ys sf =>
      ys.length = xs.length ∧ ∀ p ∈ ys.zip xs, R p.1 p.2 sf) := by
  induction xs with
  | nil =>
    rw [List.mapM_nil]
    apply pure_build
    simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply bind_build (hf x List.mem_cons_self)
    intro y
    apply bind_build (ih fun a ha => hf a (List.mem_cons_of_mem _ ha))
    intro ys
    apply pure_build
    rintro sf ⟨hl, hr⟩ hy
    refine ⟨congrArg Nat.succ hl, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact hy
    · exact hr p hm

private structure Vars (s t : GS) (xs : List VarId) (ts : List TyId) : Prop where
  len : xs.length = ts.length
  nd : xs.Nodup
  range : ∀ x ∈ xs, s.names.size ≤ x.toNat ∧ x.toNat < t.names.size
  types : ∀ p ∈ xs.zip ts, t.T p.1 = p.2

private theorem Vars.types_in {xs : List VarId} {ts : List TyId} (h : Vars s t xs ts)
    (ht : t.Ok) (g : Grows t u) : ∀ p ∈ xs.zip ts, u.T p.1 = p.2 := by
  intro p hp
  rw [g.T_eq ht.toSized (h.range _ (List.of_mem_zip hp).1).2]
  exact h.types p hp

private theorem fresh_step {x : VarId} {ty : TyId} {hint : String}
    (hs : s.Ok) (h : fresh hint ty s = .ok (x, t)) :
    t.Ok ∧ Grows s t ∧ t.blocks = s.blocks ∧ t.cfgs = s.cfgs ∧ t.outs = s.outs ∧
    x.toNat = s.names.size ∧ x.toNat < t.names.size ∧ t.T x = ty := by
  obtain ⟨_, hx, rfl⟩ := fresh_ok h
  refine ⟨⟨⟨by simp [hs.tys], hs.outs, hs.cfgs⟩, fun b r hr => ?_⟩,
    ⟨⟨[s!"{hint}_{x}"], by simp⟩, ⟨[ty], by simp⟩, Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, rfl, hx,
    by simp [hx], by simp only [GS.T, Array.getElem?_push, hs.tys, hx, ↓reduceIte, Option.getD_some]⟩
  have ho := hs.recs b r hr
  exact ⟨fun v hv => by simpa only [Array.size_push] using Nat.lt_succ_of_lt (ho.uses v hv), ho.nodup, ho.holds, ho.pos⟩

private theorem fresh_many {hint : String} {xs : List VarId} {ts : List TyId}
    (hs : s.Ok) (h : ts.mapM (fresh hint) s = .ok (xs, t)) :
    t.Ok ∧ Grows s t ∧ t.blocks = s.blocks ∧ t.cfgs = s.cfgs ∧ t.outs = s.outs ∧ Vars s t xs ts := by
  induction ts generalizing s xs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨hs, ⟨by simp, by simp, Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, rfl,
      rfl, .nil, by simp, by simp⟩
  | cons ty ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x, u, hx, h⟩ := bind_ok h
    obtain ⟨ys, v, hy, he⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok he
    obtain ⟨hu, gu, bu, cu, ou, hn, hl, ht⟩ := fresh_step hs hx
    obtain ⟨hv, gv, bv, cv, ov, hy⟩ := ih hu hy
    refine ⟨hv, gu.trans gv, bv.trans bu, cv.trans cu, ov.trans ou,
      congrArg Nat.succ hy.len, List.nodup_cons.mpr ⟨?_, hy.nd⟩, ?_, ?_⟩
    · exact fun h => Nat.not_le_of_gt hl (hy.range x h).1
    · intro y h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨Nat.le_of_eq hn.symm, Nat.lt_of_lt_of_le hl gv.names_le⟩
      · exact ⟨Nat.le_trans gu.names_le (hy.range y h).1, (hy.range y h).2⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact (gv.T_eq hu.toSized hl).trans ht
      · exact hy.types p h

private theorem vars_build {hint : String} {ts : List TyId} :
    Builds cx c (ts.mapM (fresh hint)) (fun xs _ =>
      xs.length = ts.length ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ c.live) := by
  intro s t xs hs hw h
  obtain ⟨ht, g, hb, hc, ho, hv⟩ := fresh_many hs h
  refine ⟨ht, g, fun _ _ _ _ _ => by simp only [hb, hc, ho, and_self], fun _ _ _ =>
    ⟨⟨hv.len, hv.nd, fun x hx hm =>
      Nat.not_le_of_gt (hw.kept x (List.mem_append_left _ hm)) (hv.range x hx).1⟩, ?_⟩⟩
  intro i _ hi he
  rw [hc, Array.getElem?_eq_none (hs.cfgs ▸ hi : s.cfgs.size ≤ i)] at he
  contradiction

private theorem fresh_build {hint : String} {ty : TyId} :
    Builds cx c (fresh hint ty) (fun x sf => x ∉ c.live ∧ sf.T x = ty) := by
  intro s t x hs hw h
  obtain ⟨ht, g, hb, hc, ho, hn, hl, hx⟩ := fresh_step hs h
  refine ⟨ht, g, fun _ _ _ _ _ => by simp only [hb, hc, ho, and_self], fun sf hk _ =>
    ⟨⟨hw.not_live hn, (hk.T_eq ht.toSized hl).trans hx⟩, ?_⟩⟩
  intro i _ hi he
  rw [hc, Array.getElem?_eq_none (hs.cfgs ▸ hi : s.cfgs.size ≤ i)] at he
  contradiction

private theorem reserve_ok {hint : String} {b : BlockId} (hs : s.Ok)
    (h : reserve hint s = .ok (b, t)) :
    t.Ok ∧ Grows s t ∧ Same 0 s.blocks.size s t ∧ b.toNat = s.blocks.size ∧
    t.blocks.size = s.blocks.size + 1 ∧ t.names = s.names := by
  by_cases hlt : noRef.toNat ≤ s.blocks.size
  · simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
    StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl : s.blocks.size < 4294967296 := by simp [noRef] at hlt; omega
  refine ⟨⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, ?_⟩,
    ⟨by simp, by simp, by simp, ?_⟩, ?_, by simp [Nat.mod_eq_of_lt hl], by simp, rfl⟩
  · intro i r hr
    simp only [Array.getElem?_push] at hr
    split at hr
    · cases hr
    · exact hs.recs i r hr
  · intro i r hr
    have hi := (Array.getElem?_eq_some_iff.mp hr).choose
    simp only [Array.getElem?_push, Nat.ne_of_lt hi, ↓reduceIte, hr]
  · intro i _ hi
    simp only [Array.getElem?_push, hs.outs, hs.cfgs, Nat.ne_of_lt hi, ↓reduceIte, and_self]

private theorem typed_ok (xs : List VarId) :
    typed xs s = .ok (xs.map (fun x => (x, s.T x)), s) := by
  unfold typed
  induction xs with
  | nil => rw [List.mapM_nil]; rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    change ((do
      let ys ← xs.mapM (fun y => do return (y, ← varTyG y))
      pure ((x, s.T x) :: ys)) : GenM _) s = _
    simp only [bind, StateT.bind] at ih ⊢
    rw [ih]; rfl

private structure OpenOk (s t : GS) (ob : Opened) (ts : List TyId) : Prop where
  ok : t.Ok
  grows : Grows s t
  same : Same 0 s.blocks.size s t
  id : ob.block.toNat = s.blocks.size
  size : t.blocks.size = s.blocks.size + 1
  vars : Vars s t ob.payload ts
  params : ob.params = ob.payload.map fun x => (x, t.T x)

private theorem open_ok {hint : String} {ob : Opened} {ts : List TyId}
    (hs : s.Ok) (h : openBlock cx hint c ts s = .ok (ob, t)) : OpenOk s t ob ts := by
  unfold openBlock at h
  obtain ⟨b, u, hb, h⟩ := bind_ok h
  obtain ⟨xs, v, hx, h⟩ := bind_ok h
  obtain ⟨hu, gu, eu, hi, hl, hn⟩ := reserve_ok hs hb
  obtain ⟨hv, gv, bv, cv, ov, hy⟩ := fresh_many hu hx
  have hv' : Vars s v xs ts := ⟨hy.len, hy.nd, fun x h => by rw [← hn]; exact hy.range x h, hy.types⟩
  have he : Same 0 s.blocks.size s v := by rw [Same]; simp only [bv, cv, ov]; exact eu
  obtain ⟨w, w', hw, h⟩ := bind_ok h
  change Except.ok (v,v) = _ at hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hw)
  split at h <;> obtain ⟨ps, z, hp, h⟩ := bind_ok h <;> rw [typed_ok] at hp <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp) <;> obtain ⟨rfl, rfl⟩ := pure_ok h <;>
    exact ⟨hv, gu.trans gv, he, hi, by rw [bv, hl], hv', rfl⟩

private theorem fill_ok {ob : Opened} {body : List Stmt × Edge}
    (hs : s.Ok) (hi : ob.block.toNat < s.blocks.size) (h : fill ob c body s = .ok ((), t)) :
    t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size ∧
    (∀ i, i ≠ ob.block.toNat →
      t.blocks[i]? = s.blocks[i]? ∧ t.cfgs[i]? = s.cfgs[i]? ∧ t.outs[i]? = s.outs[i]?) ∧
    t.cfgs[ob.block.toNat]? = some (some c) ∧
    ∃ blk, t.blocks[ob.block.toNat]? = some blk ∧ blk.params.toList = ob.params ∧
      blk.stmts.toList = body.1 ∧ blk.edge = body.2 := by
  cases h
  refine ⟨⟨⟨hs.tys, ?_, ?_⟩, hs.recs⟩, ⟨by simp, by simp, ?_, fun _ _ h => h⟩, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Array.set!,
    Array.size_setIfInBounds, Array.getElem?_setIfInBounds, hs.outs, hs.cfgs, hi, ↓reduceIte,
    Nat.le_refl, Option.some.injEq]
  · intro i h
    simp [Ne.symm h]
  · exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem pre_get {xs ys : Array α} (h : xs.toList <+: ys.toList)
    {i : Nat} (hi : i < xs.size) : ys[i]? = xs[i]? := by
  obtain ⟨l, hl⟩ := h
  rw [← Array.getElem?_toList, ← hl, List.getElem?_append_left (by simpa using hi), Array.getElem?_toList]

private structure Step (cx : LCx) (c : Cfg) : Prop where
  fresh : GenFreshGoal
  ih : ∀ d, GenLt cx d c → GenOk cx d

private def Ready (cx : LCx) (c : Cfg) (ts : List TyId) (cb : List VarId → Cfg) : Prop :=
  ∀ ⦃s t ps⦄, WF c s → Grows s t → Vars s t ps ts →
    WF (cb ps) t ∧ CtlOk cx (cb ps) t ∧ (cb ps).sk ⊆ c.sk ∧ GenLt cx (cb ps) c

private def Target (cx : LCx) (c : Cfg) (ts : List TyId) (cb : List VarId → Cfg)
    (b : BlockId) (sf : GS) : Prop :=
  ∃ ps, ps.length = ts.length ∧ (∀ p ∈ ps.zip ts, sf.T p.1 = p.2) ∧
    (∀ y ∈ ps, y ∉ c.live) ∧ ps.Nodup ∧ Params (sf.entry cx) sf.T b.toNat ps ∧
    sf.W b.toNat = some (cb ps)

private def makeBlock (cx : LCx) (hint : String) (base : Cfg) (ts : List TyId)
    (cb : List VarId → Cfg) : GenM Opened := do
  let ob ← openBlock cx hint base ts
  fill ob (cb ob.payload) (← gen cx (cb ob.payload))
  pure ob

private theorem block_build (d : Step cx c) {ts : List TyId} {cb : List VarId → Cfg}
    {hint : String} {base : Cfg} (ready : Ready cx c ts cb) :
    Builds cx c (makeBlock cx hint base ts cb) (fun ob => Target cx c ts cb ob.block) := by
  intro s t ob hs hw h
  unfold makeBlock at h
  obtain ⟨o, u, hopen, h⟩ := bind_ok h
  obtain ⟨⟨ss, ed⟩, v, hg, h⟩ := bind_ok h
  obtain ⟨⟨⟩, w, hf, he⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok he
  have ho := open_ok hs hopen
  obtain ⟨hw', hc, hsk, hlt⟩ := ready hw ho.grows ho.vars
  obtain ⟨hv, post⟩ := d.ih _ hlt _ _ _ _ ho.ok hw' hc hg
  obtain ⟨g, _, outs, _⟩ := d.fresh _ _ _ _ _ _ ho.ok.toSized hg
  have hi : o.block.toNat < u.blocks.size := by rw [ho.id, ho.size]; omega
  have hi' := Nat.lt_of_lt_of_le hi g.blocks
  obtain ⟨hok, gw, sz, eq, recd, blk, hb, hps, hss, hed⟩ := fill_ok hv hi' hf
  refine ⟨hok, (ho.grows.trans g.toGrows).trans gw, ?_, ?_⟩
  · intro lo hlo i il ih
    have hu := Nat.lt_of_lt_of_le ih ho.grows.blocks
    have hvu : v.outs[i]? = u.outs[i]? := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨b, l, hm, e⟩ := outs i hu hn
      exact Nat.not_lt_of_ge il (e ▸ hlo b l (hsk hm))
    obtain ⟨eb, ec, eo⟩ := eq i (by rw [ho.id]; omega)
    rw [eb, ec, eo, hvu, pre_get g.blocksPre hu, pre_get g.cfgsPre (ho.ok.cfgs ▸ hu)]
    exact ho.same i (Nat.zero_le _) ih
  · intro sf hk hp
    have ku : Keep u v sf := hk.inner gw
      (fun i il _ => eq i (by omega)) ho.grows.blocks gw.blocks
    obtain ⟨impl, recs⟩ := post sf ku (fun b l hm => hp b l (hsk hm))
    have gf := g.toGrows.trans ku.toGrows
    obtain ⟨eb, ec, _⟩ := hk.same o.block.toNat (Nat.le_of_eq ho.id.symm) (sz ▸ hi')
    refine ⟨⟨o.payload, ho.vars.len, ho.vars.types_in ho.ok gf,
      fun x hx hm => Nat.not_le_of_gt (hw.kept x (List.mem_append_left _ hm)) (ho.vars.range x hx).1,
      ho.vars.nd, ⟨blk, eb.trans hb, ?_⟩, ?_⟩, ?_⟩
    · rw [hps, ho.params, List.map_inj_left]
      intro x hx
      rw [gf.T_eq ho.ok.toSized (ho.vars.range x hx).2]
    · simp only [GS.W, ec, recd]; rfl
    · intro i co il hc
      by_cases hio : i = o.block.toNat
      · subst i
        rw [recd] at hc
        cases hc
        exact ⟨blk, hb, by rw [hss, hed]; exact impl⟩
      · obtain ⟨eb, ec, _⟩ := eq i hio
        rw [eb]; rw [ec] at hc
        exact recs i co (by rw [ho.size]; rw [ho.id] at hio; omega) hc

private theorem with_block (d : Step cx c) {ts : List TyId} {cb : List VarId → Cfg}
    {hint : String} {base : Cfg} {f : Opened → GenM α} {P : α → GS → Prop}
    (ready : Ready cx c ts cb)
    (hf : ∀ o, Builds cx c (f o) (fun a sf => Target cx c ts cb o.block sf → P a sf)) :
    Builds cx c (do
      let ob ← openBlock cx hint base ts
      fill ob (cb ob.payload) (← gen cx (cb ob.payload))
      f ob) P := by
  have h : Builds cx c (makeBlock cx hint base ts cb >>= f) P :=
    bind_build (block_build d ready) hf
  simp only [makeBlock, bind_assoc, pure_bind] at h
  exact @h

/- The operand checks inspect the generator state without changing it. -/
private def Reads (m : GenM α) : Prop :=
  ∀ {s t : GS} {a}, m s = .ok (a, t) → s = t

private theorem read_pure {a : α} : Reads (pure a) := fun h => (pure_ok h).2

private theorem read_bind {m : GenM α} {f : α → GenM β} (hm : Reads m)
    (hf : ∀ a, Reads (f a)) : Reads (m >>= f) := by
  intro s t b h
  obtain ⟨a, u, h1, h2⟩ := bind_ok h
  exact (hm h1).trans (hf a h2)

private theorem read_loop {xs : List α} {f : α → β → GenM (ForInStep β)} {b : β}
    (hf : ∀ a b, Reads (f a b)) : Reads (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact read_pure
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply read_bind (hf a b)
    rintro (_ | _)
    · exact read_pure
    · exact ih

private theorem need_ok {b : Bool} {msg : String} {a : Unit}
    (h : need b msg s = .ok (a, t)) : s = t ∧ b = true := by
  unfold need at h
  split at h
  · exact ⟨(pure_ok h).2, by assumption⟩
  · cases h

private theorem read_need {b : Bool} {msg : String} : Reads (need b msg) :=
  fun h => (need_ok h).1

private theorem read_fits {a : Atom} {ty : TyId} : Reads (fits cx a ty) := by
  cases a <;> intro s t x h <;> cases h <;> rfl

private theorem read_lends {a : Atom} {ty : TyId} : Reads (lends cx a ty) := by
  unfold lends
  apply read_bind read_fits
  intro b
  cases b <;> cases a <;> intro s t x h <;> cases h <;> rfl

private theorem read_build {m : GenM Unit} {f : Unit → GenM α} {P : α → GS → Prop}
    (hm : Reads m) (hf : Builds cx c (f ()) P) : Builds cx c (m >>= f) P := by
  intro s t a hs hw h
  obtain ⟨⟨⟩, u, h1, h2⟩ := bind_ok h
  obtain rfl := hm h1
  exact hf hs hw h2

private theorem need_build {b : Bool} {msg : String} {f : Unit → GenM α} {P : α → GS → Prop}
    (hf : b = true → Builds cx c (f ()) P) : Builds cx c (need b msg >>= f) P := by
  intro s t a hs hw h
  obtain ⟨⟨⟩, u, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, hb⟩ := need_ok h1
  exact hf hb hs hw h2

private theorem args_build {as : List Atom} {ts : List TyId} {lent : List Nat} {msg : String}
    {f : Unit → GenM α} {P : α → GS → Prop} (hf : as.length = ts.length → Builds cx c (f ()) P) :
    Builds cx c (needArgs cx as ts lent msg >>= f) P := by
  unfold needArgs
  rw [bind_assoc, bind_assoc, pure_bind]
  apply need_build
  intro hl
  refine read_build (read_loop ?_) (hf (eq_of_beq hl))
  rintro ⟨⟨a, ty⟩, i⟩ _
  by_cases hi : lent.contains i = true <;> simp only [hi, ↓reduceIte]
  · exact read_bind read_lends fun _ => read_bind read_need fun _ => read_pure
  · exact read_bind read_fits fun _ => read_bind read_need fun _ => read_pure

private theorem raiser_ok {k : String} {r : {r // cx.quiet r = true}}
    (h : raiser cx k s = .ok (r,t)) : s = t ∧ cx.p.failOf k = some r.val := by
  cases he : cx.p.failOf k with
  | none => simp only [raiser, he] at h; cases h
  | some x =>
    by_cases hq : cx.quiet x = true <;> simp only [raiser, he, hq, ↓reduceDIte] at h
    · obtain ⟨rfl, rfl⟩ := pure_ok h
      exact ⟨rfl, rfl⟩
    · cases h

private abbrev Quiet (cx : LCx) := { x : Fact × UInt32 // cx.quiet x.2 = true }

private def Raises (cx : LCx) (p : Fact × String) (q : Quiet cx) : Prop :=
  p.1 = q.val.1 ∧ cx.p.failOf p.2 = some q.val.2

private theorem raisers_ok {cs : List (Fact × String)} {rs : List (Quiet cx)}
    (h : raisers cx cs s = .ok (rs,t)) : s = t ∧ LRel (Raises cx) cs rs := by
  unfold raisers at h
  induction cs generalizing s rs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, .nil⟩
  | cons p cs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨q, u, hq, h⟩ := bind_ok h
    obtain ⟨r, v, hr, hp⟩ := bind_ok hq
    obtain ⟨rfl, rfl⟩ := pure_ok hp
    obtain ⟨rfl, he⟩ := raiser_ok hr
    obtain ⟨qs, w, ht, ha⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok ha
    obtain ⟨rfl, hrel⟩ := ih ht
    exact ⟨rfl, .cons ⟨rfl, he⟩ hrel⟩

variable {l : String} {o : Op} {as : List Atom}

private def badCfg (c : Cfg) (l : String) (r : UInt32) : Cfg :=
  { c with ctl := .exec (.ask r) l [.lit (.loc l)] }

private theorem bad_ready (hc : c.ctl = .exec o l as) (hr : c.ctl.rank cx.quiet = 1)
    {r : UInt32} (hq : cx.quiet r = true) :
    Ready cx c [] (fun _ => badCfg c l r) := by
  intro s t ps hw g _
  have w := hw.mono g.names_le g.blocks
  refine ⟨⟨fun v hv => w.kept v ?_, w.joins, w.held, w.outs⟩, by simp [badCfg, CtlOk], fun _ h => h, ?_⟩
  · simp only [badCfg, Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups] at hv ⊢
    rcases hv with (h | h) | h
    · exact .inl (.inl h)
    · cases h
    · exact .inr h
  · simp only [badCfg, GenLt, Prod.lex_def, Cfg.msr]
    rw [hr, hc]
    simp [SCtl.sz, SCtl.todo, SCtl.rank, hq]

private theorem empty_target {b : BlockId} {co : Cfg} {sf : GS}
    (h : Target cx c [] (fun _ => co) b sf) :
    Params (sf.entry cx) sf.T b.toNat [] ∧ sf.W b.toNat = some co := by
  obtain ⟨ps, hl, _, _, _, hp, hw⟩ := h
  obtain rfl := List.length_eq_zero_iff.mp hl
  exact ⟨hp, hw⟩

private def badBlock (cx : LCx) (c : Cfg) (l : String) (q : Quiet cx) : GenM (Fact × BlockId) := do
  let bad ← openBlock cx "bad" c []
  fill bad (badCfg c l q.val.2) (← gen cx (badCfg c l q.val.2))
  pure (q.val.1, bad.block)

private def BadTargets (cx : LCx) (c : Cfg) (l : String) (cs : List (Fact × String))
    (bs : List (Fact × BlockId)) (sf : GS) : Prop :=
  ∀ fb ∈ cs.zip bs, ∃ r, cx.p.failOf fb.1.2 = some r ∧ cx.quiet r = true ∧
    Params (sf.entry cx) sf.T fb.2.2.toNat [] ∧ sf.W fb.2.2.toNat = some (badCfg c l r)

private theorem bads_build (d : Step cx c) (hc : c.ctl = .exec o l as) (hr : c.ctl.rank cx.quiet = 1)
    {cs : List (Fact × String)} {rs : List (Quiet cx)} (hs : LRel (Raises cx) cs rs)
    {f : List (Fact × BlockId) → GenM α} {P : α → GS → Prop}
    (hf : ∀ bs, cs.map Prod.fst = bs.map Prod.fst →
      Builds cx c (f bs) (fun a sf => BadTargets cx c l cs bs sf → P a sf)) :
    Builds cx c (rs.mapM (badBlock cx c l) >>= f) P := by
  induction hs generalizing f P with
  | nil =>
    rw [List.mapM_nil, pure_bind]
    intro s t a hs hw h
    have b := hf [] rfl hs hw h
    refine ⟨b.ok, b.grows, b.same, fun sf hk hp => ?_⟩
    obtain ⟨hp, hb⟩ := b.post sf hk hp
    exact ⟨hp (by simp [BadTargets]), hb⟩
  | @cons p q cs rs hq _ ih =>
    rw [List.mapM_cons, bind_assoc]
    simp only [badBlock, bind_assoc, pure_bind]
    apply with_block d (bad_ready hc hr q.property)
    intro ob
    apply ih
    intro bs he
    intro s t a hs hw h
    have b := hf ((q.val.1, ob.block) :: bs) (by rw [List.map_cons, List.map_cons, hq.1, he]) hs hw h
    refine ⟨b.ok, b.grows, b.same, fun sf hk hp => ?_⟩
    obtain ⟨hpost, hb⟩ := b.post sf hk hp
    refine ⟨fun ht ho => hpost ?_, hb⟩
    intro fb hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨q.val.2, hq.2, q.property, empty_target ho⟩
    · exact ht fb hm

private abbrev Code := List Stmt × Edge

private def Implements (cx : LCx) (c : Cfg) (code : Code) (sf : GS) : Prop :=
  Impl cx (sf.entry cx) sf.T sf.W c code.1 code.2

private def RunOp (cx : LCx) (c : Cfg) (code : Code) (sf : GS) : Prop :=
  OpImpl cx (sf.entry cx) sf.T sf.W c [] code.1 code.2

private def checked (cx : LCx) (c : Cfg) (o : Op) (l : String) (as : List Atom) (run : Code) : GenM Code := do
  let bs ← (← raisers cx (opChecks cx o as)).mapM (badBlock cx c l)
  wrapChecks cx c bs [] run

private theorem checked_build (d : Step cx c) (wrap : GenWrapGoal) (hc : c.ctl = .exec o l as)
    (hr : c.ctl.rank cx.quiet = 1) {run : Code} {P : Code → GS → Prop}
    (hp : ∀ code sf, (RunOp cx c run sf → Implements cx c code sf) → P code sf) :
    Builds cx c (checked cx c o l as run) P := by
  intro s t a hs hw h
  unfold checked at h
  obtain ⟨rs, u, hr', h⟩ := bind_ok h
  obtain ⟨rfl, hrel⟩ := raisers_ok hr'
  refine bads_build (P := P) (f := fun bs => wrapChecks cx c bs [] run) d hc hr hrel ?_ hs hw h
  intro bs he s t a hs hw h
  obtain ⟨g, ht, out, cfg, post⟩ := wrap cx c o l as _ bs [] run s a.1 a.2 t hc hs hw h he
  refine ⟨ht, g.toGrows, fun _ _ i _ hi =>
    ⟨pre_get g.blocksPre hi, pre_get g.cfgsPre (hs.cfgs ▸ hi), out i hi⟩,
    fun sf hk _ => ⟨fun hb => hp a sf (fun hr => .op hc (post sf hk hb hr)), ?_⟩⟩
  intro i co hi he
  have hl := (Array.getElem?_eq_some_iff.mp he).choose
  rw [ht.cfgs] at hl
  rw [cfg i hi hl] at he
  cases he

private theorem got_ready {ts : List TyId} (hc : c.ctl = .exec o l as) :
    Ready cx c ts (fun ps => { c with ctl := .ret (ps.map .var) }) := by
  intro s t ps hw g hv
  have w := hw.mono g.names_le g.blocks
  refine ⟨⟨fun v h => ?_, w.joins, w.held, w.outs⟩, by simp [CtlOk], fun _ h => h, ?_⟩
  · simp only [Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups, SCtl.vars, atomVars_map_var] at h
    rcases h with (h | h) | h
    · apply w.kept
      simp only [Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups]
      exact .inl (.inl h)
    · exact (hv.range v h).2
    · exact w.kept _ (List.mem_append_right _ h)
  · simp [GenLt, Prod.lex_def, Cfg.msr, hc, SCtl.sz]

private theorem raiser_build {k : String} {f : {r // cx.quiet r = true} → GenM α} {P : α → GS → Prop}
    (hf : ∀ r, cx.p.failOf k = some r.val → Builds cx c (f r) P) :
    Builds cx c (raiser cx k >>= f) P := by
  intro s t a hs hw h
  obtain ⟨r, u, hra, h⟩ := bind_ok h
  obtain ⟨rfl, he⟩ := raiser_ok hra
  exact hf r he hs hw h

private theorem load_build (d : Step cx c) (wrap : GenWrapGoal) {sid : UInt32}
    (hc : c.ctl = .exec (.load sid) l as) : Builds cx c (gen cx c) (Implements cx c) := by
  have hr : c.ctl.rank cx.quiet = 1 := by rw [hc]; rfl
  have hctl := hc
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  rw [gen.eq_def]
  dsimp only
  cases hs : cx.sig.storages[sid.toNat]? with
  | none => exact throw_build
  | some sto =>
    apply args_build
    intro hl
    apply need_build
    intro _
    cases hk : sto.empty with
    | none => exact throw_build
    | some k =>
      apply raiser_build
      intro r he
      apply need_build
      intro _
      apply bind_build fresh_build
      intro x
      apply with_block d (got_ready hctl)
      intro got
      apply with_block d (bad_ready hctl hr r.property)
      intro bad
      apply bind_build fresh_build
      intro z
      apply checked_build d wrap hctl hr
      intro code sf hcheck hz hb hg hx
      apply hcheck
      obtain ⟨ps, hlen, ht, hn, hnd, hp, hw⟩ := hg
      obtain ⟨bp, bw⟩ := empty_target hb
      exact .load hctl hs hk he hx.1 hx.2
        ⟨[z], ps, rfl, rfl, rfl, rfl, hlen, ht, by simpa using hz.1, hn,
          by simp, hnd, hp, hw⟩ bp bw (by simpa using hl)

/- Both kinds of call retire the names of the holdings they take. -/
private def afterTake (c : Cfg) (as : List Atom) (take : Array UInt32)
    (held : List (Nat × VarId)) : Cfg :=
  { c with ctl := .ret [], held, gam := forget c.gam (movedVars c.held (picks as.toArray take)) }

private theorem after_wf {take : Array UInt32} {held : List (Nat × VarId)}
    (ht : takeS c.held as take.toList = some held) (w : WF c s) : WF (afterTake c as take held) s := by
  have sub := (takeS_sublist ht).map Prod.snd
  refine ⟨fun v hv => w.kept v ?_, w.joins, w.held.sublist sub, w.outs⟩
  simp only [afterTake, Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars,
    atomVars, List.filterMap_nil, List.not_mem_nil, or_false] at hv ⊢
  rcases hv with (((h | h) | h) | h) | h
  · refine .inl (.inl (.inl (.inl (.inl ?_))))
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp (mem_atomVars.mp h)
    change a = _ at he
    subst a
    simp only [forget, Array.toList_map, List.mem_map] at ha
    obtain ⟨a, ha, he⟩ := ha
    apply mem_atomVars.mpr
    refine List.mem_filterMap.mpr ⟨a, ha, ?_⟩
    cases a with
    | none => cases he
    | some a => cases a with
      | lit => cases he
      | var => simp only at he; split at he <;> cases he; rfl
  · exact .inl (.inl (.inl (.inl (.inr (sub.subset h)))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inr h

private theorem call_wf {base : Cfg} {ce : Contract} {k : ExitKind} (w : WF base s) :
    WF (callArm cx base as ce k) s := by
  obtain ⟨r, he⟩ := callArm_eq cx base as ce k
  rw [he]
  exact ⟨w.kept, w.joins, w.held, w.outs⟩

private def gives (cx : LCx) (base : Cfg) (tys : Array TyId) (ps : List VarId) :=
  (cx.sig.ownPos tys).toList.map fun j => (base.lvl, ps.getD j.toNat 0)

private theorem gives_ok {tys : Array TyId} {ps : List VarId} {base : Cfg}
    (h : Vars s t ps tys.toList) :
    ((gives cx base tys ps).map Prod.snd).Nodup ∧ (gives cx base tys ps).map Prod.snd ⊆ ps := by
  have len : ps.length = tys.size := by simpa using h.len
  have bound : ps.length ≤ 2 ^ 32 := by
    have nd : (ps.map UInt32.toNat).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (UInt32.toNat_inj.mp e)) h.nd)
    have sub : ps.map UInt32.toNat ⊆ List.range (2 ^ 32) := by
      intro i hi
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
      exact List.mem_range.mpr (UInt32.toNat_lt x)
    simpa using nd.length_le_of_subset sub
  let js := (List.range tys.size).filter fun j => cx.sig.owns (tys[j]?.getD noRef)
  have lt (j) (hj : j ∈ js) : j < ps.length := len.symm ▸ List.mem_range.mp (List.mem_filter.mp hj).1
  let atPos := fun j => ps.getD (UInt32.ofNat j).toNat 0
  have get (j) (hj : j ∈ js) : atPos j = ps[j]'(lt j hj) := by
    have := lt j hj
    simp [atPos, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega),
      List.getD_eq_getElem?_getD, this]
  simp only [gives, Program.ownPos, Array.toList_map, List.map_map]
  change (js.map atPos).Nodup ∧ js.map atPos ⊆ ps
  constructor
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show js.Nodup from List.Pairwise.filter _ List.nodup_range)
    intro i j hi hj hne he
    rw [get i hi, get j hj] at he
    exact hne (h.nd.getElem_inj.mp he)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [get i hi]
    exact List.getElem_mem _

private def goCfg (cx : LCx) (base : Cfg) (tys : Array TyId) (ps : List VarId) : Cfg :=
  { base with ctl := .ret (ps.map .var), held := base.held ++ gives cx base tys ps }

private def normalCfg (cx : LCx) (base : Cfg) (tys : Array TyId) (ps : List VarId) : Cfg :=
  let go := goCfg cx base tys ps
  checkedCfg cx go (.ret (ps.map .var)) go

private theorem normal_wf {base : Cfg} {tys : Array TyId} {ps : List VarId} (w : WF base s)
    (g : Grows s t) (h : Vars s t ps tys.toList) : WF (normalCfg cx base tys ps) t := by
  have wt := w.mono g.names_le g.blocks
  obtain ⟨nd, sub⟩ := gives_ok (base := base) (cx := cx) h
  have kept {v} (hv : v ∈ base.held.map Prod.snd) : v ∈ base.kept := by
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups]
    exact .inl (.inl (.inl (.inl (.inr hv))))
  have hn : ((base.held ++ gives cx base tys ps).map Prod.snd).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨w.held, nd, ?_⟩
    rintro x hx _ hy rfl
    exact Nat.not_le_of_gt (w.kept x (kept hx)) (h.range x (sub hy)).1
  have wf (ctl : SCtl) (eq : ctl.vars = ps) :
      WF { base with ctl, held := base.held ++ gives cx base tys ps } t := by
    refine ⟨fun v hv => ?_, wt.joins, hn, wt.outs⟩
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, List.map_append, eq] at hv
    rcases hv with ((((hv | (hv | hv)) | hv) | hv) | hv) | hv
    · apply wt.kept; simp [Cfg.kept, Cfg.live, hv]
    · exact wt.kept v (kept hv)
    · exact (h.range v (sub hv)).2
    · apply wt.kept; simp [Cfg.kept, Cfg.live, hv]
    · apply wt.kept; simp [Cfg.kept, Cfg.live, hv]
    · exact (h.range v hv).2
    · exact wt.kept v (List.mem_append_right _ hv)
  simp only [normalCfg, checkedCfg]
  split
  · exact wf (.plan _ _ (.ret (ps.map .var))) (atomVars_map_var ps)
  · exact wf (.ret (ps.map .var)) (atomVars_map_var ps)

private theorem normal_ready (hc : c.ctl = .exec o l as) {base : Cfg} {tys : Array TyId}
    (hw : ∀ {s}, WF c s → WF base s) (hk : base.sk = c.sk) :
    Ready cx c tys.toList (normalCfg cx base tys) := by
  intro s t ps w g h
  refine ⟨normal_wf (hw w) g h, ?_⟩
  simp only [normalCfg, checkedCfg]
  split
  · rename_i cv sid hpl
    refine ⟨?_, by simp [goCfg, hk], ?_⟩
    · simp only [CtlOk]
      exact hpl
    · simp only [GenLt, Prod.lex_def, Cfg.msr, goCfg, hc, hk, SCtl.sz, SPlanNext.w,
        SCtl.todo, SCtl.rank, SCtl.flag, true_and]
      omega
  · exact ⟨by simp [CtlOk, goCfg], by simp [goCfg, hk],
      by simp [GenLt, Prod.lex_def, Cfg.msr, goCfg, hc, hk, SCtl.sz]⟩

private def exitTarget (cx : LCx) (base : Cfg) (k : ExitKind) (ps : List VarId) :=
  exitBy cx base k (ps.map .var) base.held

private theorem exit_ready {k : ExitKind} {base : Cfg} {ts : List TyId}
    (hc : c.ctl = .exec o l as) (hw : ∀ {s}, WF c s → WF base s) (hk : k ≠ .ok)
    (hl : ts.length = 1) (he : (exitOf cx k).isSome = true) :
    Ready cx c ts (exitTarget cx base k) := by
  intro s t ps w g h
  have wt := (hw w).mono g.names_le g.blocks
  have held {v} (hv : ∃ a, (a, v) ∈ base.held) : v.toNat < t.names.size := by
    apply wt.kept
    simp [Cfg.kept, Cfg.live, hv]
  refine ⟨?_, ?_, by simp [exitTarget, exitBy_sk], ?_⟩
  · unfold exitTarget exitBy
    split <;> refine ⟨fun v hv => ?_, by simp [exitCfg], wt.held, by simp [exitCfg]⟩ <;>
      simp [exitCfg, Cfg.kept, Cfg.live, SCtl.vars, SNext.vars, atomVars_map_var,
        show atomVars [] = [] from rfl] at hv
    · exact hv.elim held (fun h' => h'.elim (fun hp => (h.range v hp).2) held)
    · exact hv.elim held (fun hp => (h.range v hp).2)
  · have len := h.len.trans hl
    cases k with
    | ok => contradiction
    | fault | stop =>
      unfold exitTarget exitBy
      split <;> simp [exitCfg, CtlOk, he, len]
  · simp only [GenLt, Prod.lex_def, Cfg.msr, exitTarget, exitBy_sz, exitBy_sk, skSz, hc]
    left; simp only [SCtl.sz]; omega

private def armTo (tag : String) (zs : List VarId) (b : BlockId) : Arm :=
  { tag, binds := zs.toArray, target := { block := b, args := (zs.map Atom.var).toArray } }

private theorem arm_ok {sf : GS} {ts : List TyId} {cb : List VarId → Cfg}
    {zs : List VarId} {b : BlockId} {tag : String}
    (ht : Target cx c ts cb b sf)
    (hz : zs.length = ts.length ∧ zs.Nodup ∧ ∀ z ∈ zs, z ∉ c.live) :
    ArmTo (sf.entry cx) sf.T sf.W c.live (armTo tag zs b) tag ts cb := by
  obtain ⟨ps, hl, hty, hn, hnd, hp, hw⟩ := ht
  exact ⟨zs, ps, rfl, rfl, rfl, hz.1, hl, hty, hz.2.2, hn, hz.2.1, hnd, hp, hw⟩

private def normalArm (cx : LCx) (base : Cfg) (tag : String) (tys : Array TyId) : GenM Arm := do
  let zs ← tys.toList.mapM (fresh "y")
  let ob ← openBlock cx tag base tys.toList
  let go := goCfg cx base tys ob.payload
  match planVar cx go with
  | some (cv, sid) =>
    let co := { go with ctl := .plan cv sid (.ret (ob.payload.map .var)) }
    fill ob co (← gen cx co)
  | none => fill ob go (← gen cx go)
  pure (armTo tag zs ob.block)

private theorem normal_build (d : Step cx c) (hc : c.ctl = .exec o l as)
    (base : Cfg) (hw : ∀ {s}, WF c s → WF base s) (hk : base.sk = c.sk)
    (tag : String) (tys : Array TyId) :
    Builds cx c (normalArm cx base tag tys) (fun arm sf =>
      ArmTo (sf.entry cx) sf.T sf.W c.live arm tag tys.toList (normalCfg cx base tys)) := by
  have eq : normalArm cx base tag tys = (do
      let zs ← tys.toList.mapM (fresh "y")
      let ob ← openBlock cx tag base tys.toList
      let co := normalCfg cx base tys ob.payload
      fill ob co (← gen cx co)
      pure (armTo tag zs ob.block)) := by
    unfold normalArm
    apply congrArg (Bind.bind _)
    funext zs
    apply congrArg (Bind.bind _)
    funext ob
    simp only [normalCfg, checkedCfg]
    cases planVar cx (goCfg cx base tys ob.payload) with
    | none => rfl
    | some p => cases p; rfl
  rw [eq]
  apply bind_build vars_build
  intro zs
  apply with_block d (normal_ready hc hw hk)
  intro ob
  apply pure_build
  exact fun _ ht hz => arm_ok ht hz

private def exitArm (cx : LCx) (base : Cfg) (tag : String) (k : ExitKind) (ts : List TyId) : GenM Arm := do
  let zs ← ts.mapM (fresh "y")
  need ((exitOf cx k).isSome) s!"the contract has no {k.tag} exit"
  let eb := exitBy cx base k [] base.held
  let ob ← openBlock cx tag eb ts
  let co := exitBy cx eb k (ob.payload.map Atom.var) eb.held
  fill ob co (← gen cx co)
  pure (armTo tag zs ob.block)

private theorem exit_build (d : Step cx c) (hc : c.ctl = .exec o l as)
    (base : Cfg) (hw : ∀ {s}, WF c s → WF base s)
    (tag : String) (k : ExitKind) (hk : k ≠ .ok) (ts : List TyId) (hl : ts.length = 1) :
    Builds cx c (exitArm cx base tag k ts) (fun arm sf =>
      ArmTo (sf.entry cx) sf.T sf.W c.live arm tag ts (exitTarget cx base k)) := by
  have eq (ps : List VarId) :
      let eb := exitBy cx base k [] base.held
      exitBy cx eb k (ps.map Atom.var) eb.held = exitTarget cx base k ps := by
    simp only [exitTarget, exitBy, exitCfg]; split <;> rfl
  simp only [exitArm, eq]
  apply bind_build vars_build
  intro zs
  apply need_build
  intro he
  apply with_block d (exit_ready hc hw hk hl he)
  intro ob
  apply pure_build
  exact fun _ ht hz => arm_ok ht hz

private theorem reply_size {r : UInt32} {rq : Request} {y : Reply}
    (hs : checkSigma cx.sig = .ok ()) (hr : cx.sig.requests[r.toNat]? = some rq)
    (hy : y ∈ rq.replies.toList) (hk : y.kind ≠ .normal) : y.payload.toList.length = 1 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
  rw [Array.getElem?_toList] at hi
  simp only [checkSigma, Except.bind_unit_ok] at hs
  obtain ⟨_, _, _, _, _, _, _, _, marks⟩ := hs
  have hm := forIdx_ok marks _ (Array.getElem?_eq_some_iff.mp hr).choose
  simp only [hr, Option.getD_some, Except.bind_unit_ok] at hm
  have hw := forIdx_ok hm.1 _ (Array.getElem?_eq_some_iff.mp hi).choose
  simp only [hi, Option.getD_some, req_ok] at hw
  have h : ∃ k, y.payload.map cx.sig.kindOf = #[k] := by
    cases e : y.kind with
    | normal => contradiction
    | fault => exact ⟨.fault, by simpa [e] using hw⟩
    | stop => exact ⟨.reason, by simpa [e] using hw⟩
  obtain ⟨_, he⟩ := h
  simpa using congrArg Array.size he

private theorem quiet_checks {r : UInt32} {rq : Request} (hr : cx.sig.requests[r.toNat]? = some rq)
    (hq : cx.quiet r = true) : opChecks cx (.ask r) as = [] := by
  simp [LCx.quiet, hr] at hq
  simp [opChecks, hr, hq]

private def askTarget (cx : LCx) (c : Cfg) (as : List Atom) (rq : Request) (held : List (Nat × VarId))
    (arm : Arm) (y : Reply) (sf : GS) : Prop :=
  ArmTo (sf.entry cx) sf.T sf.W c.live arm y.tag y.payload.toList
    (replyCfg cx { c with gam := forget c.gam (movedVars c.held (picks as.toArray rq.take)) } held y)

private theorem ask_build (d : Step cx c) (wrap : GenWrapGoal) (hs : checkSigma cx.sig = .ok ())
    {r : UInt32} (hc : c.ctl = .exec (.ask r) l as) : Builds cx c (gen cx c) (Implements cx c) := by
  have hctl := hc
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  let c : Cfg := ⟨.exec (.ask r) l as, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  rw [gen.eq_def]
  dsimp only
  cases hr : cx.sig.requests[r.toNat]? with
  | none => exact throw_build
  | some rq =>
    apply args_build
    intro hl
    cases ht : takeS held as rq.take.toList with
    | none => exact throw_build
    | some rest =>
      apply need_build
      intro _
      refine bind_build (map_build (R := askTarget cx c as rq rest) ?_) ?_
      · intro y hy
        let base := afterTake c as rq.take rest
        have hw : ∀ {s}, WF c s → WF base s := fun w => after_wf ht w
        rcases y with ⟨tag, tys, kind⟩
        cases kind with
        | normal => exact normal_build d hctl base hw rfl tag tys
        | fault => exact exit_build d hctl base hw tag .fault (by decide) tys.toList (reply_size hs hr hy (by simp))
        | stop => exact exit_build d hctl base hw tag .stop (by decide) tys.toList (reply_size hs hr hy (by simp))
      · intro arms
        have impl (sf : GS) (ha : arms.length = rq.replies.toList.length ∧
            ∀ p ∈ arms.zip rq.replies.toList, askTarget cx c as rq rest p.1 p.2 sf) :
            RunOp cx c ([], .ask (opRef rq.name r) as.toArray l arms.toArray) sf :=
          .ask hctl hr ht (by simpa using ha.1) ha.2 (by simpa using hl)
        by_cases hq : cx.quiet r = true
        · simp only [hq, ↓reduceDIte]
          apply pure_build
          intro sf ha
          apply Impl.op hctl
          rw [quiet_checks hr hq]
          exact impl sf ha
        · simp only [hq]
          apply checked_build d wrap hctl (by rw [hctl]; simp [SCtl.rank, hq])
          exact fun _ sf h ha => h (impl sf ha)

private def callTarget (cx : LCx) (c : Cfg) (as : List Atom) (ce : Contract) (held : List (Nat × VarId))
    (arm : Arm) (x : ExitSpec) (sf : GS) : Prop :=
  ArmTo (sf.entry cx) sf.T sf.W c.live arm x.kind.tag (exitReply cx ce x).payload.toList
    (replyCfg cx (callArm cx { c with gam := forget c.gam (movedVars c.held (picks as.toArray (cx.sig.ownPos ce.inputs))) }
      as ce x.kind) held (exitReply cx ce x))

private theorem direct_build (d : Step cx c) (wrap : GenWrapGoal) {f : UInt32}
    (hc : c.ctl = .exec (.direct f) l as) : Builds cx c (gen cx c) (Implements cx c) := by
  have hctl := hc
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  let c : Cfg := ⟨.exec (.direct f) l as, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  rw [gen.eq_def]
  dsimp only
  cases hf : cx.p.entries[f.toNat]? with
  | none => exact throw_build
  | some fe =>
    dsimp only
    cases he : cx.sig.contractOf fe.name with
    | none => exact throw_build
    | some ce =>
      apply need_build
      intro hfinal
      apply need_build
      intro hctx
      apply need_build
      intro hlen
      apply need_build
      intro hvar
      apply read_build
      · apply read_loop
        rintro ⟨a, ty⟩ _
        dsimp only
        cases cx.sig.kindOf ty <;> first
          | exact read_bind read_lends fun _ => read_bind read_need fun _ => read_pure
          | exact read_bind read_fits fun _ => read_bind read_need fun _ => read_pure
      cases ht : takeS held as (cx.sig.ownPos ce.inputs).toList with
      | none => exact throw_build
      | some rest =>
        apply read_build
        · apply read_loop
          intro x _
          split
          · exact read_bind read_need fun _ => read_pure
          · exact read_pure
        refine bind_build (map_build (R := callTarget cx c as ce rest) ?_) ?_
        · rintro ⟨k⟩ _
          let base := afterTake c as (cx.sig.ownPos ce.inputs) rest
          have hw : ∀ {s}, WF c s → WF base s := fun w => after_wf ht w
          cases k with
          | ok => exact normal_build d hctl base hw rfl "ok" ce.outputs
          | fault =>
            exact exit_build d hctl (callArm cx base as ce .fault) (fun w => call_wf (hw w))
              "fault" .fault (by decide) [faultTy cx] rfl
          | stop =>
            exact exit_build d hctl (callArm cx base as ce .stop) (fun w => call_wf (hw w))
              "stop" .stop (by decide) [reasonTy cx] rfl
        · intro arms
          apply checked_build d wrap hctl rfl
          rintro code sf hcheck ⟨hl, ha⟩
          apply hcheck
          refine .direct hctl hf he (by simpa using hfinal) hctx ?_ ht hl ha (eq_of_beq hlen)
          intro p hp hk
          have h := List.all_eq_true.mp hvar p hp
          cases e : ctxVar <;> simp [hk, e] at h ⊢
          exact h

theorem p35 : GenOp2Goal := by
  intro wrap fresh cx c hs ho ih
  have d : Step cx c := ⟨fresh, ih⟩
  have h : Builds cx c (gen cx c) (Implements cx c) := by
    unfold Op2Cfg at ho
    cases hc : c.ctl <;> rw [hc] at ho <;> try contradiction
    rename_i op l as
    cases op <;> try contradiction
    · exact load_build d wrap hc
    · exact ask_build d wrap hs hc
    · exact direct_build d wrap hc
  intro s ss ed t ok hw _ hg
  have b := h ok hw hg
  exact ⟨b.ok, b.post⟩

end CoreE.Problems
