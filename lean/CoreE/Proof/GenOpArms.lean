/-
Theorem 2, step 5: the ops that end their block with arms: a slot read, a
request, a call.
-/
module

public import CoreE.Proof.Emit
public import CoreE.Proof.GenOp
import all CoreK.Syntax
import all CoreK.Check
import all CoreE.Syntax
import all CoreE.Lower

public section

namespace CoreE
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
  post : ∀ sf, Keep s t sf → Pend cx c sf → P sf ∧ Recorded cx s.blocks.size t sf

private def Builds (cx : LCx) (c : Cfg) (m : GenM α) (P : α → GS → Prop) : Prop :=
  ∀ ⦃s t : GS⦄ ⦃a : α⦄, s.Ok → WF c s → m s = .ok (a, t) → Built cx c s t (P a)

private theorem bind_build {m : GenM α} {f : α → GenM β} {P : α → GS → Prop} {Q : β → GS → Prop}
    (hm : Builds cx c m P)
    (hf : ∀ a, Builds cx c (f a) (fun b sf => P a sf → Q b sf)) :
    Builds cx c (m >>= f) Q := by
  intro s t b hs hw h
  obtain ⟨a, u, ha, hb⟩ := bind_ok h
  have x := hm hs hw ha
  have y := hf a x.ok (x.grows.wf hw) hb
  refine ⟨y.ok, x.grows.trans y.grows, fun lo hl =>
    (x.same lo hl).trans ((y.same lo hl).mono (Nat.le_refl _) x.grows.blocks), ?_⟩
  intro sf hk hp
  have he := y.same s.blocks.size (fun ob live hm => (hw.outs ob live hm).1)
  obtain ⟨pa, ra⟩ := x.post sf (hk.inner y.grows he (Nat.le_refl _) y.grows.blocks) hp
  obtain ⟨pb, rb⟩ := y.post sf ⟨hk.toGrows, hk.same.mono x.grows.blocks (Nat.le_refl _)⟩ hp
  exact ⟨pb pa, ra.append he rb⟩

private theorem pure_build {a : α} {P : α → GS → Prop} (hp : ∀ sf, P a sf) :
    Builds cx c (pure a) P := by
  intro s t b hs _ h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨hs, grows_refl _, fun _ _ => same_refl _ _ _, fun sf _ _ => ⟨hp sf, hs.no_records⟩⟩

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

private theorem vars_build {hint : String} {ts : List TyId} :
    Builds cx c (ts.mapM (fresh hint)) (fun xs _ =>
      xs.length = ts.length ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ c.live) := by
  intro s t xs hs hw h
  have v := fresh_types hs h
  exact ⟨v.ok, v.grows, fun _ _ => v.same _ _, fun _ _ _ =>
    ⟨⟨v.length, v.nodup, v.not_live hw⟩, by rw [← v.size]; exact v.ok.no_records⟩⟩

private theorem fresh_build {hint : String} {ty : TyId} :
    Builds cx c (fresh hint ty) (fun x sf => x ∉ c.live ∧ sf.T x = ty) := by
  intro s t x hs hw h
  have v := fresh_new hs h
  exact ⟨v.ok, v.grows, fun _ _ => v.same _ _, fun _ hk _ =>
    ⟨⟨v.not_live hw x List.mem_cons_self, v.type_in hk.toGrows⟩, by rw [← v.size]; exact v.ok.no_records⟩⟩

private structure Step (cx : LCx) (c : Cfg) : Prop where
  fresh : GenFreshGoal
  ih : ∀ d, GenLt cx d c → GenOk cx d

private def Ready (cx : LCx) (c : Cfg) (ts : List TyId) (cb : List VarId → Cfg) : Prop :=
  ∀ ⦃s t ps⦄, WF c s → NewVars s t ps ts →
    WF (cb ps) t ∧ CtlOk cx (cb ps) t ∧ (cb ps).sk ⊆ c.sk ∧ GenLt cx (cb ps) c

private def Target (cx : LCx) (c : Cfg) (ts : List TyId) (cb : List VarId → Cfg)
    (b : BlockId) (sf : GS) : Prop :=
  ∃ ps, ps.length = ts.length ∧ (∀ p ∈ ps.zip ts, sf.T p.1 = p.2) ∧
    (∀ y ∈ ps, y ∉ c.live) ∧ ps.Nodup ∧ Params (sf.entry cx) sf.T b.toNat ps ∧
    sf.W b.toNat = some (cb ps)

/-- `lent` says what the opened block's parameters rest on. -/
private def makeBlock (cx : LCx) (hint : String) (base : Cfg) (ts : List TyId)
    (cb : List VarId → Cfg) (lent : Opened → List Loan) : GenM Opened := do
  let ob ← openBlock cx hint base ts
  fill { ob with borrows := lent ob } (cb ob.payload) (← gen cx (cb ob.payload))
  pure ob

private theorem block_build (d : Step cx c) {ts : List TyId} {cb : List VarId → Cfg}
    {hint : String} {base : Cfg} (ready : Ready cx c ts cb) {lent : Opened → List Loan} :
    Builds cx c (makeBlock cx hint base ts cb lent) (fun ob => Target cx c ts cb ob.block) := by
  intro s t ob hs hw h
  unfold makeBlock at h
  obtain ⟨o₀, u, hopen, h⟩ := bind_ok h
  have ho := (open_new hs hopen).lends (lent o₀)
  obtain ⟨⟨ss, ed⟩, v, hg, h⟩ := bind_ok h
  obtain ⟨⟨⟩, w, hf, he⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok he
  let o : Opened := { o₀ with borrows := lent o₀ }
  obtain ⟨_, nb, vars⟩ := ho.mid
  obtain ⟨hw', hc, hsk, hlt⟩ := ready (nb.grows.wf hw) vars
  obtain ⟨hv, post⟩ := d.ih _ hlt _ _ _ _ ho.ok hw' hc hg
  obtain ⟨g, above⟩ := d.fresh.above ho.ok.toSized hg
  have hi := Nat.lt_of_lt_of_le ho.lt g.blocks
  have f := fill_fills hv hi hf
  refine ⟨f.ok, (ho.grows.trans g.toGrows).trans f.grows, ?_, ?_⟩
  · intro lo hlo
    have same := above (lo := lo) (fun b l hm => hlo b l (hsk hm))
    exact ((ho.same lo).trans (same.mono (Nat.le_refl _) ho.grows.blocks)).trans (f.before ho.id)
  · intro sf hk hp
    have ku := hk.inner f.grows (f.after ho.lt) ho.grows.blocks f.grows.blocks
    obtain ⟨impl, recs⟩ := post sf ku (fun b l hm => hp b l (hsk hm))
    have gf := g.toGrows.trans ku.toGrows
    have kept := hk.same o.block.toNat (Nat.le_of_eq ho.id.symm) (f.ok.cfg_lt f.cfg)
    exact ⟨⟨o.payload, ho.length, ho.typed gf, ho.not_live hw, ho.nodup, f.target kept (ho.params_in gf)⟩,
      f.recorded ho.id ho.size impl recs⟩

private theorem with_lent (d : Step cx c) {ts : List TyId} {cb : List VarId → Cfg}
    {hint : String} {base : Cfg} {f : Opened → GenM α} {P : α → GS → Prop} (lent : Opened → List Loan)
    (ready : Ready cx c ts cb)
    (hf : ∀ o, Builds cx c (f o) (fun a sf => Target cx c ts cb o.block sf → P a sf)) :
    Builds cx c (do
      let ob ← openBlock cx hint base ts
      fill { ob with borrows := lent ob } (cb ob.payload) (← gen cx (cb ob.payload))
      f ob) P := by
  have h : Builds cx c (makeBlock cx hint base ts cb lent >>= f) P :=
    bind_build (block_build d ready) hf
  simp only [makeBlock, bind_assoc, pure_bind] at h
  exact @h

private theorem with_block (d : Step cx c) {ts : List TyId} {cb : List VarId → Cfg}
    {hint : String} {base : Cfg} {f : Opened → GenM α} {P : α → GS → Prop}
    (ready : Ready cx c ts cb)
    (hf : ∀ o, Builds cx c (f o) (fun a sf => Target cx c ts cb o.block sf → P a sf)) :
    Builds cx c (do
      let ob ← openBlock cx hint base ts
      fill ob (cb ob.payload) (← gen cx (cb ob.payload))
      f ob) P :=
  with_lent d (·.borrows) ready hf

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

private theorem read_need {b : Bool} {msg : String} : Reads (need b msg) :=
  fun h => (need_ok h).2

private theorem read_fits {a : Atom} {ty : TyId} : Reads (fits cx a ty) := by
  cases a <;> intro s t x h <;> cases h <;> rfl

private theorem read_lends {a : Atom} {ty : TyId} {slot : Bool} : Reads (lends cx a ty slot) := by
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
  obtain ⟨hb, rfl⟩ := need_ok h1
  exact hf hb hs hw h2

private theorem args_build {as : List Atom} {ts : List TyId} {lent : List Nat} {msg : String} {slot : Bool}
    {f : Unit → GenM α} {P : α → GS → Prop} (hf : as.length = ts.length → Builds cx c (f ()) P) :
    Builds cx c (needArgs cx as ts lent msg slot >>= f) P := by
  unfold needArgs
  rw [bind_assoc, bind_assoc, pure_bind]
  apply need_build
  intro hl
  refine read_build (read_loop ?_) (hf (eq_of_beq hl))
  rintro ⟨⟨a, ty⟩, i⟩ _
  by_cases hi : lent.contains i = true <;> simp only [hi, ↓reduceIte]
  · exact read_bind read_lends fun _ => read_bind read_need fun _ => read_pure
  · exact read_bind read_fits fun _ => read_bind read_need fun _ => read_pure

private def Raises (cx : LCx) (p : Fact × String) (q : Raiser cx) : Prop :=
  p.1 = q.val.1 ∧ cx.p.failOf p.2 = some q.val.2

private theorem raisers_ok {cs : List (Fact × String)} {rs : List (Raiser cx)}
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
    obtain ⟨_, _, hget, hq⟩ := bind_ok hq
    cases hget
    obtain ⟨_, _, hn, hq⟩ := bind_ok hq
    obtain ⟨_, rfl⟩ := need_ok hn
    obtain ⟨r, v, hr, hp⟩ := bind_ok hq
    obtain ⟨rfl, rfl⟩ := pure_ok hp
    obtain ⟨he, rfl⟩ := raiser_ok hr
    obtain ⟨qs, w, ht, ha⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok ha
    obtain ⟨rfl, hrel⟩ := ih ht
    exact ⟨rfl, .cons ⟨rfl, he⟩ hrel⟩

variable {l : Loc} {o : Op} {as : List Atom}

private theorem bad_ready (hc : c.ctl = .exec o l as) (hr : c.ctl.rank cx.quiet = 1)
    {r : UInt32} (hq : cx.quiet r = true) :
    Ready cx c [] (fun _ => raiseCfg c l r) := by
  intro s t ps hw vars
  have w := vars.grows.wf hw
  refine ⟨⟨fun v hv => w.kept v ?_, w.joins, w.held, w.outs⟩, by simp [raiseCfg, CtlOk], fun _ h => h, ?_⟩
  · simp only [raiseCfg, Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups] at hv ⊢
    rcases hv with (h | h) | h
    · exact .inl (.inl h)
    · cases h
    · exact .inr h
  · simp only [raiseCfg, GenLt, Prod.lex_def, Cfg.msr]
    rw [hr, hc]
    simp [SCtl.sz, SCtl.todo, SCtl.rank, hq]

private theorem empty_target {b : BlockId} {co : Cfg} {sf : GS}
    (h : Target cx c [] (fun _ => co) b sf) :
    Params (sf.entry cx) sf.T b.toNat [] ∧ sf.W b.toNat = some co := by
  obtain ⟨ps, hl, _, _, _, hp, hw⟩ := h
  obtain rfl := List.length_eq_zero_iff.mp hl
  exact ⟨hp, hw⟩

private def badBlock (cx : LCx) (c : Cfg) (l : Loc) (q : Raiser cx) : GenM (Fact × BlockId) := do
  let bad ← openBlock cx "bad" c []
  fill bad (raiseCfg c l q.val.2) (← gen cx (raiseCfg c l q.val.2))
  pure (q.val.1, bad.block)

private def BadTargets (cx : LCx) (c : Cfg) (l : Loc) (cs : List (Fact × String))
    (bs : List (Fact × BlockId)) (sf : GS) : Prop :=
  ∀ fb ∈ cs.zip bs, ∃ r, cx.p.failOf fb.1.2 = some r ∧ cx.quiet r = true ∧
    Params (sf.entry cx) sf.T fb.2.2.toNat [] ∧ sf.W fb.2.2.toNat = some (raiseCfg c l r)

private theorem bads_build (d : Step cx c) (hc : c.ctl = .exec o l as) (hr : c.ctl.rank cx.quiet = 1)
    {cs : List (Fact × String)} {rs : List (Raiser cx)} (hs : LRel (Raises cx) cs rs)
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

private def RunOp (cx : LCx) (c : Cfg) (code : Code) (sf : GS) : Prop :=
  OpImpl cx (sf.entry cx) sf.T sf.W c [] code.1 code.2

private def checkedOp (cx : LCx) (c : Cfg) (o : Op) (l : Loc) (as : List Atom) (run : Code) : GenM Code := do
  let bs ← (← raisers cx (opChecks cx o as)).mapM (badBlock cx c l)
  wrapChecks cx c bs [] run

private theorem checked_build (d : Step cx c) (wrap : GenWrapGoal) (hc : c.ctl = .exec o l as)
    (hr : c.ctl.rank cx.quiet = 1) {run : Code} {P : Code → GS → Prop}
    (hp : ∀ code sf, (RunOp cx c run sf → Implements cx c code sf) → P code sf) :
    Builds cx c (checkedOp cx c o l as run) P := by
  intro s t a hs hw h
  unfold checkedOp at h
  obtain ⟨rs, u, hr', h⟩ := bind_ok h
  obtain ⟨rfl, hrel⟩ := raisers_ok hr'
  refine bads_build (P := P) (f := fun bs => wrapChecks cx c bs [] run) d hc hr hrel ?_ hs hw h
  intro bs he s t a hs hw h
  obtain ⟨g, ht, out, cfg, post⟩ := wrap cx c o l as _ bs [] run s a.1 a.2 t hc hs hw h he
  exact ⟨ht, g.toGrows, fun _ _ => g.same hs.toSized (fun i _ => out i),
    fun sf hk _ => ⟨fun hb => hp a sf (fun hr => .op hc (post sf hk hb hr)), ht.recorded_of_empty cfg⟩⟩

private theorem got_ready {ts : List TyId} {ty : TyId} (hc : c.ctl = .exec o l as) :
    Ready cx c ts (loadCfg cx c ty) := by
  intro s t ps hw hv
  have w := hv.grows.wf hw
  refine ⟨⟨fun v h => ?_, w.joins, w.held, w.outs⟩, by simp [CtlOk, loadCfg], fun _ h => h, ?_⟩
  · simp only [loadCfg, Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups, SCtl.vars, atomVars_map_var] at h
    rcases h with (h | h) | h
    · apply w.kept
      simp only [Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups]
      exact .inl (.inl h)
    · exact (hv.bounds v h).2
    · exact w.kept _ (List.mem_append_right _ h)
  · simp [GenLt, Prod.lex_def, Cfg.msr, loadCfg, hc, SCtl.sz]

private theorem raiser_build {k : String} {f : {r // cx.quiet r = true} → GenM α} {P : α → GS → Prop}
    (hf : ∀ r, cx.p.failOf k = some r.val → Builds cx c (f r) P) :
    Builds cx c (raiser cx k >>= f) P := by
  intro s t a hs hw h
  obtain ⟨r, u, hra, h⟩ := bind_ok h
  obtain ⟨he, rfl⟩ := raiser_ok hra
  exact hf r he hs hw h

/-- Where the `Empty` arm of a load goes, beside the block `got` of a full slot. -/
private def EmptyGoes (cx : LCx) (c : Cfg) (l : Loc) (sto : Storage) (got : BlockId) (t : CoreK.Target) (sf : GS) : Prop :=
  match sto.empty with
  | some k => ∃ r, cx.p.failOf k = some r ∧ t.args = #[] ∧ Params (sf.entry cx) sf.T t.block.toNat [] ∧
      sf.W t.block.toNat = some (raiseCfg c l r)
  | none => ∃ zero, (cx.sig.kindOf sto.content).zero = some zero ∧ t = { block := got, args := #[.lit zero] }

private theorem load_build (d : Step cx c) (wrap : GenWrapGoal) {sid : UInt32}
    (hc : c.ctl = .exec (.load sid) l as) : Builds cx c (gen cx c) (Implements cx c) := by
  have hr : c.ctl.rank cx.quiet = 1 := by rw [hc]; rfl
  have hctl := hc
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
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
    apply bind_build fresh_build
    intro x
    apply with_lent d
      (fun ob => if cx.sig.owns sto.content then ob.payload.map ({ var := ·, lender := .slot }) else []) (got_ready hctl)
    intro got
    refine bind_build (P := EmptyGoes cx ⟨.exec (.load sid) l as, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩ l sto got.block) ?_ ?_
    · cases hk : sto.empty with
      | some k =>
        apply raiser_build
        intro r he
        apply with_block d (bad_ready hctl hr r.property)
        intro bad
        apply pure_build
        intro sf hb
        obtain ⟨bp, bw⟩ := empty_target hb
        simp only [EmptyGoes, hk]
        exact ⟨r.val, he, trivial, bp, bw⟩
      | none =>
        dsimp only
        cases hz : (cx.sig.kindOf sto.content).zero with
        | none => exact throw_build
        | some zero =>
          apply pure_build
          intro sf
          simp only [EmptyGoes, hk]
          exact ⟨zero, hz, rfl⟩
    intro none_
    apply bind_build fresh_build
    intro z
    apply checked_build d wrap hctl hr
    intro code sf hcheck hz he hg hx
    apply hcheck
    obtain ⟨ps, hlen, ht, hn, hnd, hp, hw⟩ := hg
    exact .load hctl hs hx.1 hx.2
      ⟨[z], ps, rfl, rfl, rfl, rfl, hlen, ht, by simpa using hz.1, hn, by simp, hnd, hp, hw⟩ he (by simpa using hl)

/- Both kinds of call retire the names of the holdings they take. -/

private def afterTake (c : Cfg) (as : List Atom) (take : Array UInt32)
    (held : List (Nat × VarId)) : Cfg :=
  { c.passed with ctl := .ret [], held, gam := forget c.passed.gam (movedVars c.held (picks as.toArray take)) }

private theorem after_wf {take : Array UInt32} {held : List (Nat × VarId)}
    (ht : takeS c.held as take.toList = some held) (w : WF c s) : WF (afterTake c as take held) s := by
  have sub := (takeS_sublist ht).map Prod.snd
  refine ⟨fun v hv => w.kept v ?_, w.joins, w.held.sublist sub, w.outs⟩
  simp only [afterTake, Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars,
    atomVars, List.filterMap_nil, List.not_mem_nil, or_false] at hv ⊢
  rcases hv with (((h | h) | h) | h) | h
  · exact .inl (.inl (.inl (.inl (.inl (names_forget (names_forget h))))))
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
    (h : NewVars s t ps tys.toList) :
    ((gives cx base tys ps).map Prod.snd).Nodup ∧ (gives cx base tys ps).map Prod.snd ⊆ ps := by
  have len : ps.length = tys.size := by simpa using h.length
  have bound : ps.length ≤ 2 ^ 32 := by
    have nd : (ps.map UInt32.toNat).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (UInt32.toNat_inj.mp e)) h.nodup)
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
    exact hne (h.nodup.getElem_inj.mp he)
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
    (h : NewVars s t ps tys.toList) : WF (normalCfg cx base tys ps) t := by
  have wt := h.grows.wf w
  obtain ⟨nd, sub⟩ := gives_ok (base := base) (cx := cx) h
  have kept {v} (hv : v ∈ base.held.map Prod.snd) : v ∈ base.kept := by
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups]
    exact .inl (.inl (.inl (.inl (.inr hv))))
  have hn : ((base.held ++ gives cx base tys ps).map Prod.snd).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨w.held, nd, ?_⟩
    rintro x hx _ hy rfl
    exact h.not_kept w x (sub hy) (kept hx)
  have wf (ctl : SCtl) (eq : ctl.vars = ps) :
      WF { base with ctl, held := base.held ++ gives cx base tys ps } t := by
    refine ⟨fun v hv => ?_, wt.joins, hn, wt.outs⟩
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, List.map_append, eq] at hv
    rcases hv with ((((hv | (hv | hv)) | hv) | hv) | hv) | hv
    · apply wt.kept; simp [Cfg.kept, Cfg.live, hv]
    · exact wt.kept v (kept hv)
    · exact (h.bounds v (sub hv)).2
    · apply wt.kept; simp [Cfg.kept, Cfg.live, hv]
    · apply wt.kept; simp [Cfg.kept, Cfg.live, hv]
    · exact (h.bounds v hv).2
    · exact wt.kept v (List.mem_append_right _ hv)
  simp only [normalCfg, checkedCfg]
  split
  · exact wf (.plan _ _ (.ret (ps.map .var))) (atomVars_map_var ps)
  · exact wf (.ret (ps.map .var)) (atomVars_map_var ps)

private theorem normal_ready (hc : c.ctl = .exec o l as) {base : Cfg} {tys : Array TyId}
    (hw : ∀ {s}, WF c s → WF base s) (hk : base.sk = c.sk) :
    Ready cx c tys.toList (normalCfg cx base tys) := by
  intro s t ps w h
  refine ⟨normal_wf (hw w) h, ?_⟩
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
  intro s t ps w h
  have wt := h.grows.wf (hw w)
  have held {v} (hv : ∃ a, (a, v) ∈ base.held) : v.toNat < t.names.size := by
    apply wt.kept
    simp [Cfg.kept, Cfg.live, hv]
  refine ⟨?_, ?_, by simp [exitTarget, exitBy_sk], ?_⟩
  · unfold exitTarget exitBy
    split <;> refine ⟨fun v hv => ?_, by simp [exitCfg], wt.held, by simp [exitCfg]⟩ <;>
      simp [exitCfg, Cfg.kept, Cfg.live, SCtl.vars, SNext.vars, atomVars_map_var,
        show atomVars [] = [] from rfl] at hv
    · exact hv.elim held (fun h' => h'.elim (fun hp => (h.bounds v hp).2) held)
    · exact hv.elim held (fun hp => (h.bounds v hp).2)
  · have len := h.length.trans hl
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
  have hm := forIdx_ok (sigma_rows hs).marks _ (Array.getElem?_eq_some_iff.mp hr).choose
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
    (replyCfg cx { c.passed with gam := forget c.passed.gam (movedVars c.held (picks as.toArray rq.take)) } held y)

private theorem ask_build (d : Step cx c) (wrap : GenWrapGoal) (hs : checkSigma cx.sig = .ok ())
    {r : UInt32} (hc : c.ctl = .exec (.ask r) l as) : Builds cx c (gen cx c) (Implements cx c) := by
  have hctl := hc
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc
  subst ctl
  let c : Cfg := ⟨.exec (.ask r) l as, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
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
      apply need_build
      intro _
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
            RunOp cx c ([], .ask (opRef rq.name r rq.targs) as.toArray l arms.toArray) sf :=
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
    (replyCfg cx (callArm cx { c.passed with gam := forget c.passed.gam (movedVars c.held (picks as.toArray (cx.sig.ownPos ce.inputs))) }
      as ce x.kind) held (exitReply cx ce x))

private theorem call_build (d : Step cx c) (wrap : GenWrapGoal) (hc : c.ctl = .exec o l as) (call : o.calls = true) :
    Builds cx c (gen cx c) (Implements cx c) := by
  have hctl := hc
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc
  subst ctl
  let c : Cfg := ⟨.exec o l as, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  rw [gen.eq_def]
  cases o <;> cases call
  all_goals
    dsimp only
    split
    · exact throw_build
    · rename_i ce he
      apply need_build
      intro hclosed
      apply need_build
      intro _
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
        apply need_build
        intro _
        apply read_build
        · apply read_loop
          intro x _
          split
          · exact read_bind read_need fun _ => read_pure
          · exact read_pure
        refine bind_build (map_build (R := callTarget cx c as ce rest) ?_) ?_
        · rintro ⟨k⟩ _
          apply need_build
          intro _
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
          refine .call hctl he hclosed hctx ?_ ht hl ha (eq_of_beq hlen)
          intro p hp hk
          have h := List.all_eq_true.mp hvar p hp
          cases e : ctxVar <;> simp [hk, e] at h ⊢
          exact h

theorem genOk_op_arms : GenStep Op2Cfg := by
  intro cx c hs ho ih
  have d : Step cx c := ⟨gen_fresh, ih⟩
  have h : Builds cx c (gen cx c) (Implements cx c) := by
    unfold Op2Cfg at ho
    cases hc : c.ctl <;> rw [hc] at ho <;> try contradiction
    rename_i op l as
    cases op <;> try contradiction
    · exact load_build d wrapChecks_ok hc
    · exact ask_build d wrapChecks_ok hs hc
    · exact call_build d wrapChecks_ok hc rfl
    · exact call_build d wrapChecks_ok hc rfl
  intro s ss ed t ok hw _ hg
  have b := h ok hw hg
  exact ⟨b.ok, b.post⟩

end CoreE
