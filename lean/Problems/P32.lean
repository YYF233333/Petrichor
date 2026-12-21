import Problems.Goals

namespace CoreE.Problems
open CoreK

/- The join reserves its merge block first, then one block per definition.
The recursive calls can add blocks and fix the merge record. Only the
enclosing join fills the reserved blocks. We track these two ranges
separately until `join_post` combines them in the final state. -/
private abbrev Defn := Label × List JParam × Expr
private abbrev Taken := List (EVar × VarId)
private abbrev Code := List Stmt × Edge
private abbrev Raw := Label × List VarId × List (Nat × VarId) × JInfo
private def plan (r : Raw) : Plan := ⟨r.2.1, r.2.2.2⟩

variable {cx : LCx} {c : Cfg} {s t u sf : GS} {b : BlockId} {live : List VarId}
  {ks : Taken} {ds : List Defn} {rs : List Raw}

private theorem bind_ok {α β : Type} {m : GenM α} {f : α → GenM β} {y : β}
    (h : (m >>= f) s = .ok (y, t)) : ∃ x u, m s = .ok (x, u) ∧ f x u = .ok (y, t) := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases e : m s with
  | error => simp [e] at h
  | ok z =>
    obtain ⟨x, u⟩ := z
    exact ⟨x, u, rfl, by simpa only [e] using h⟩

private theorem pure_ok {α : Type} {x y : α} (h : (pure x : GenM α) s = .ok (y, t)) :
    x = y ∧ s = t := Prod.mk.inj (Except.ok.inj h)

private theorem need_ok {v : Bool} {msg : String} (h : need v msg s = .ok ((), t)) :
    v = true ∧ s = t := by
  cases v
  · cases h
  · exact ⟨rfl, (pure_ok (x := ()) h).2⟩

private theorem grows_refl (s : GS) : Grows s s :=
  ⟨List.prefix_refl _, List.prefix_refl _, Nat.le_refl _, fun _ _ h => h⟩

private def Bound (s : GS) (vs : List VarId) := ∀ v ∈ vs, v.toNat < s.names.size

private theorem Bound.mono {vs : List VarId} (h : Bound s vs) (g : Grows s t) : Bound t vs :=
  fun v hv => Nat.lt_of_lt_of_le (h v hv) g.names_le

private theorem Bound.types {vs : List VarId} (h : Bound s vs) (o : s.Ok) (g : Grows s sf) :
    vs.map sf.T = vs.map s.T :=
  List.map_congr_left fun v hv => g.T_eq o.toSized (h v hv)

private structure FreshVars (s t : GS) (ys : List VarId) (ts : List TyId) : Prop where
  ok : t.Ok
  grow : Grows s t
  blocks : t.blocks = s.blocks
  cfgs : t.cfgs = s.cfgs
  outs : t.outs = s.outs
  lo : ∀ y ∈ ys, s.names.size ≤ y.toNat
  hi : Bound t ys
  nd : ys.Nodup
  types : ys.map t.T = ts

private theorem FreshVars.size {ys : List VarId} {ts : List TyId} (f : FreshVars s t ys ts) :
    t.blocks.size = s.blocks.size := congrArg Array.size f.blocks

private theorem fresh_many {α : Type} (name : α → String) (ty : α → TyId) {xs : List α}
    {ys : List VarId} (o : s.Ok)
    (h : xs.mapM (fun x => fresh (name x) (ty x)) s = .ok (ys, t)) :
    FreshVars s t ys (xs.map ty) := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨o, grows_refl _, rfl, rfl, rfl, by simp, by simp [Bound], .nil, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, s₁, hy, h⟩ := bind_ok h
    obtain ⟨zs, s₂, hz, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨_, ey, rfl⟩ := fresh_ok hy
    let s₁ := { s with names := s.names.push s!"{name x}_{y}", tys := s.tys.push (ty x) }
    have g : Grows s s₁ := ⟨by simp [s₁], by simp [s₁], Nat.le_refl _, fun _ _ e => e⟩
    have en : s₁.names.size = s.names.size + 1 := by simp [s₁]
    have o₁ : s₁.Ok := by
      refine ⟨⟨by simp [s₁, o.tys], o.outs, o.cfgs⟩, fun i r hr => ?_⟩
      have a := o.recs i r hr
      exact ⟨Bound.mono a.uses g, a.nodup, a.holds, a.pos⟩
    have f := ih o₁ hz
    have lt : y.toNat < s₁.names.size := by omega
    refine ⟨f.ok, g.trans f.grow, f.blocks, f.cfgs, f.outs, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.le_of_eq ey.symm
      · exact Nat.le_trans g.names_le (f.lo _ hv)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.lt_of_lt_of_le lt f.grow.names_le
      · exact f.hi _ hv
    · exact List.nodup_cons.mpr ⟨fun hy => Nat.not_le.mpr lt (f.lo y hy), f.nd⟩
    · rw [List.map_cons, List.map_cons, f.types, f.grow.T_eq o₁.toSized lt]
      simp only [GS.T, s₁, Array.getElem?_push, ey, o.tys, ↓reduceIte]; rfl

private theorem FreshVars.append {xs ys : List VarId} {ts vs : List TyId}
    (f : FreshVars s t xs ts) (g : FreshVars t u ys vs) : FreshVars s u (xs ++ ys) (ts ++ vs) := by
  refine ⟨g.ok, f.grow.trans g.grow, g.blocks.trans f.blocks, g.cfgs.trans f.cfgs, g.outs.trans f.outs,
    ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (List.mem_append.mp hy).elim (f.lo y) (fun h => Nat.le_trans f.grow.names_le (g.lo y h))
  · intro y hy
    exact (List.mem_append.mp hy).elim (f.hi.mono g.grow y) (g.hi y)
  · refine List.nodup_append.mpr ⟨f.nd, g.nd, ?_⟩
    rintro x hx y hy rfl
    exact Nat.not_le.mpr (f.hi _ hx) (g.lo _ hy)
  · rw [List.map_append, f.hi.types f.ok g.grow, f.types, g.types]

private structure Reserved (s t : GS) (b : BlockId) : Prop where
  ok : t.Ok
  grow : Grows s t
  size : t.blocks.size = s.blocks.size + 1
  num : b.toNat = s.blocks.size
  empty : t.cfgs[b.toNat]? = some none
  old : ∀ i, i < s.blocks.size → t.cfgs[i]? = s.cfgs[i]?

private theorem reserved {hint : String} (o : s.Ok) (h : reserve hint s = .ok (b,t)) :
    Reserved s t b := by
  by_cases hl : noRef.toNat ≤ s.blocks.size
  · simp [reserve, hl, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
      throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  simp [reserve, hl, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    pure, StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl' : s.blocks.size < 4294967296 := by simp [noRef] at hl; omega
  refine ⟨⟨⟨o.tys, by simp [o.outs], by simp [o.cfgs]⟩, ?_⟩,
          ⟨List.prefix_refl _, List.prefix_refl _, by simp, ?_⟩, by simp,
          by simp [Nat.mod_eq_of_lt hl'], by rw [Array.getElem?_push]; simp [Nat.mod_eq_of_lt hl', o.cfgs], ?_⟩
  · intro i r hr
    rw [Array.getElem?_push] at hr
    split at hr
    · cases hr
    · exact o.recs i r hr
  · intro i r hr
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp hr
    rwa [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]
  · intro i hi
    rw [Array.getElem?_push, o.cfgs, ite_eq_right (Nat.ne_of_lt hi)]

private theorem typed_run (s : GS) (ys : List VarId) :
    typed ys s = .ok (ys.map (fun y => (y, s.T y)), s) := by
  unfold typed
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.mapM_cons]
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at ih ⊢
    have e : varTyG y s = .ok (s.T y, s) := rfl
    simp only [e, ih]
    rfl

-- Name the parts of the join branch so that each run can be inverted separately.
-- `gen_join` checks this decomposition by definitional equality.
private def atNames (ds : List Defn) := ds.flatMap fun (_, ps, _) => ps.filterMap fun (_, _, m) =>
  match m with
  | .at y => some y
  | _ => none

private def resolveAt (cx : LCx) (c : Cfg) (y : EVar) : GenM (EVar × VarId) := do
  let a ← resolve cx c (.var y)
  need (heldVar c.held a) s!"held at {cx.e.vars[y.toNat]?.getD "?"}: it carries no holding"
  return (y, argVar a)

private def positions (ks : Taken) (ps : List JParam) :=
  ps.filterMap fun (_, _, m) => match m with | .at y => ks.lookup y | _ => none

private def uniqueAt (ks : Taken) (d : Defn) : Bool :=
  let vs := positions ks d.2.1
  vs.eraseDups.length == vs.length

private def baseOut (c : Cfg) (ks : Taken) : Cfg :=
  { joinBase c ks with held := c.held.filter fun (_, v) => !(ks.map (·.2)).contains v }

private def modes (ks : Taken) (ps : List JParam) := ps.map fun (_, _, m) => modeOf ks m

private def paramName (cx : LCx) (p : JParam) := cx.e.vars[p.1.toNat]?.getD "p"

private def make (cx : LCx) (c : Cfg) (ks : Taken) (b : BlockId) (live : List VarId)
    (d : Defn) : GenM Raw := do
  let ys ← d.2.1.mapM fun p => fresh (paramName cx p) p.2.1
  let held := defHeld c ((modes ks d.2.1).zip ys)
  let start : Cfg := { joinBase c ks with held, sk := [.out b (live.map Atom.var)] }
  let i ← reserve s!"{cx.e.labels[d.1.toNat]?.getD "j"}_"
  let tys := (← get).tys
  let uses := (start.carried fun v => cx.sig.owns ((tys[v.toNat]?).getD noRef)).filter fun v => !ys.contains v
  let j : JInfo := { label := d.1, block := i, lvl := c.lvl, entry := c.held, modes := modes ks d.2.1,
                     params := d.2.1.map (·.2.1), uses, after := live }
  return (d.1, ys, held, j)

private def emit {α : Type} (cx : LCx) (ch : Cfg) (i : BlockId) (ys uses : List VarId) (after : α) : GenM α := do
  setBlock i (← typed ys) uses (← gen cx ch)
  record i ch
  pure after

private def defStart (c : Cfg) (ks : Taken) (b : BlockId) (live : List VarId)
    (rs : List Raw) (z : Defn × Raw) : Cfg :=
  { c with ctl := .eval z.1.2.2,
           gam := bindG (forget c.gam (ks.map (·.2))) (z.1.2.1.map (·.1)) (z.2.2.1.map Atom.var),
           held := z.2.2.2.1, joins := c.joins ++ rs.map (·.2.2.2), sk := [.out b (live.map Atom.var)] }

private def runDef (cx : LCx) (c : Cfg) (ks : Taken) (b : BlockId) (live : List VarId)
    (rs : List Raw) (z : Defn × Raw) (_ : PUnit) : GenM (ForInStep PUnit) :=
  emit cx (defStart c ks b live rs z) (plan z.2).info.block (plan z.2).ys (plan z.2).info.uses (.yield ⟨⟩)

private def bodyCfg (c : Cfg) (x : Expr) (rs : List Raw) (b : BlockId) (live : List VarId) : Cfg :=
  { c with ctl := .eval x, joins := c.joins ++ rs.map (·.2.2.2), sk := [.out b (live.map Atom.var)] }

private def mergeCfg (base : Cfg) (r : OutRec) (xs hs : List VarId) : Cfg :=
  { base with ctl := .ret (xs.map Atom.var), held := mergeHeld r (r.uses ++ xs ++ hs),
              gam := forget base.gam (base.live.filter (!r.uses.contains ·)) }

private def merge (cx : LCx) (base : Cfg) (b : BlockId) (body : Code) : GenM Code := do
  match ((← get).outs[b.toNat]?).join with
  | none => pure body
  | some r =>
    let xs ← r.tys.mapM (fresh "r")
    let hs ← r.hide.mapM (fresh "h")
    emit cx (mergeCfg base r xs hs) b (xs ++ hs) r.uses body

private def genJoin (cx : LCx) (c : Cfg) (ds : List Defn) (x : Expr) : GenM Code := do
  need (ds.all fun (_, ps, _) => ps.all fun (_, t, _) => cx.sig.subsetTy t)
    "a join parameter has a type outside the subset"
  let ks ← (atNames ds).mapM (resolveAt cx c)
  need (ds.all (uniqueAt ks)) "two parameters take over the same holding"
  let b ← reserve "out"
  let live := (baseOut c ks).live
  let rs ← ds.mapM (make cx c ks b live)
  let _ ← forIn (ds.zip rs).attach PUnit.unit (fun z => runDef cx c ks b live rs z.val)
  let body ← gen cx (bodyCfg c x rs b live)
  merge cx (baseOut c ks) b body

private theorem gen_join {x : Expr} (hc : c.ctl = .eval (.join ds x)) :
    gen cx c = genJoin cx c ds x := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst hc
  rw [gen.eq_def]
  rfl

private def AtHeld (c : Cfg) (ks : Taken) :=
  ∀ p ∈ ks, c.gam[p.1.toNat]? = some (some (.var p.2)) ∧ heldVar c.held (.var p.2) = true

private theorem resolve_all {ys : List EVar}
    (h : ys.mapM (resolveAt cx c) s = .ok (ks, t)) : AtHeld c ks ∧ ks.map Prod.fst = ys ∧ s = t := by
  induction ys generalizing ks s with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨by simp [AtHeld], rfl, rfl⟩
  | cons y ys ih =>
    rw [List.mapM_cons] at h
    obtain ⟨p, _, hp, h⟩ := bind_ok h
    obtain ⟨rest, _, hr, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨ha, he, rfl⟩ := ih hr
    unfold resolveAt at hp
    obtain ⟨a, _, h1, hp⟩ := bind_ok hp
    obtain ⟨⟨⟩, _, h2, hp⟩ := bind_ok hp
    obtain ⟨held, rfl⟩ := need_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok hp
    cases a with
    | lit => cases held
    | var v =>
      rw [resolve] at h1
      cases eq : c.gam[y.toNat]? with
      | none => rw [eq] at h1; cases h1
      | some a =>
        cases a with
        | none => rw [eq] at h1; cases h1
        | some a =>
          rw [eq] at h1
          obtain ⟨rfl, rfl⟩ := pure_ok (x := a) h1
          refine ⟨fun p hm => ?_, by simp [he], rfl⟩
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨eq, held⟩
          · exact ha p hm

private theorem dedup (ls : List VarId) : ls.eraseDups.Sublist ls ∧ ls.eraseDups.Nodup := by
  match ls with
  | [] => simp
  | a :: as =>
    have : (as.filter fun b => !(b == a)).length < as.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨hs, hn⟩ := dedup (as.filter fun b => !(b == a))
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨(hs.trans List.filter_sublist).cons_cons a, by simp [List.mem_eraseDups], hn⟩
termination_by ls.length

-- Every name in a mode was resolved. Thus the default in `modeOf` cannot
-- introduce a position absent from the duplicate check.
private theorem once {d : Defn} (hks : ks.map Prod.fst = atNames ds) (hd : d ∈ ds)
    (hu : uniqueAt ks d = true) (v : VarId) : (modes ks d.2.1).count (.at v) ≤ 1 := by
  obtain ⟨sub, nd⟩ := dedup (positions ks d.2.1)
  rw [sub.eq_of_length (beq_iff_eq.mp hu)] at nd
  suffices (modes ks d.2.1).count (.at v) = (positions ks d.2.1).count v by
    rw [this]
    exact List.nodup_iff_count.mp nd v
  rw [modes, positions, List.count_filterMap, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  rintro ⟨x, t, m⟩ hm
  cases m with
  | none | append => simp [modeOf]
  | «at» y =>
    have mem : y ∈ ks.map Prod.fst := by
      rw [hks]
      exact List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨_, hm, rfl⟩⟩
    cases e : ks.lookup y with
    | some => simp [modeOf, e]
    | none =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      have := List.lookup_eq_none_iff.mp e p hp
      simp at this

private def Names (s : GS) (gam : Array (Option Atom)) :=
  ∀ v, some (Atom.var v) ∈ gam.toList → v.toNat < s.names.size

private theorem Names.forgetting {gam : Array (Option Atom)} (h : Names s gam) (xs : List VarId) :
    Names s (forget gam xs) := by
  intro v hv
  simp only [forget, Array.toList_map, List.mem_map] at hv
  obtain ⟨a, ha, he⟩ := hv
  apply h
  cases a with
  | none => cases he
  | some a =>
    cases a with
    | lit => cases he
    | var y =>
      change (if xs.contains y then none else some (Atom.var y)) = _ at he
      split at he
      · cases he
      · rw [← he]; exact ha

private theorem Names.binding {gam : Array (Option Atom)} {ys : List VarId}
    (h : Names s gam) (xs : List EVar) (hy : Bound s ys) :
    Names s (bindG gam xs (ys.map .var)) := by
  induction xs generalizing gam ys with
  | nil => exact h
  | cons x xs ih =>
    cases ys with
    | nil => exact h
    | cons y ys =>
      apply ih _ (fun v hv => hy v (List.mem_cons_of_mem _ hv))
      intro v hv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      rw [Array.getElem?_toList, Array.getElem?_setIfInBounds] at hi
      split at hi
      · split at hi
        · simp only [Option.some.injEq, Atom.var.injEq] at hi
          exact hi ▸ hy y List.mem_cons_self
        · cases hi
      · exact h v (List.mem_iff_getElem?.mpr ⟨i, by rwa [Array.getElem?_toList]⟩)

private def Joins (s : GS) (js : List JInfo) :=
  ∀ j ∈ js, (∀ p ∈ j.entry, p.2.toNat < s.names.size) ∧ Bound s j.uses ∧ Bound s j.after ∧
    j.block.toNat < s.blocks.size

private def Holdings (s : GS) (held : List (Nat × VarId)) :=
  Bound s (held.map Prod.snd) ∧ (held.map Prod.snd).Nodup

private theorem live_parts (v : VarId) (c : Cfg) :
    v ∈ c.live ↔ some (.var v) ∈ c.gam.toList ∨ v ∈ c.held.map Prod.snd ∨
      v ∈ c.joins.flatMap JInfo.uses ∨ v ∈ c.sk.flatMap SFrame.vars ∨ v ∈ c.ctl.vars := by
  simp only [Cfg.live, List.mem_eraseDups, List.mem_append, or_assoc]
  suffices v ∈ atomVars (c.gam.toList.filterMap id) ↔ some (.var v) ∈ c.gam.toList by rw [this]
  constructor
  · intro hv
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hv
    obtain ⟨p, hp, rfl⟩ := List.mem_filterMap.mp ha
    cases a with
    | lit => cases he
    | var => cases he; exact hp
  · intro hv
    exact List.mem_filterMap.mpr ⟨.var v, List.mem_filterMap.mpr ⟨_, hv, rfl⟩, rfl⟩

private theorem wf_live (w : WF c s) : Bound s c.live :=
  fun v hv => w.kept v (List.mem_append_left _ hv)

private theorem wf_names (w : WF c s) : Names s c.gam :=
  fun v hv => wf_live w v ((live_parts v c).mpr (.inl hv))

private theorem wf_held (w : WF c s) : Holdings s c.held :=
  ⟨fun v hv => wf_live w v ((live_parts v c).mpr (.inr (.inl hv))), w.held⟩

private theorem wf_stack (w : WF c s) : Bound s (c.sk.flatMap SFrame.vars) :=
  fun v hv => wf_live w v ((live_parts v c).mpr (.inr (.inr (.inr (.inl hv)))))

private theorem wf_kept (hn : Names s c.gam) (hh : Holdings s c.held) (hj : Joins s c.joins)
    (hk : Bound s (c.sk.flatMap SFrame.vars)) (hc : Bound s c.ctl.vars) : Bound s c.kept := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · rcases (live_parts v c).mp hv with h | h | h | h | h
    · exact hn _ h
    · exact hh.1 _ h
    · obtain ⟨j, hj', h⟩ := List.mem_flatMap.mp h
      exact (hj j hj').2.1 v h
    · exact hk _ h
    · exact hc _ h
  · obtain ⟨j, hj', h⟩ := List.mem_flatMap.mp hv
    exact (hj j hj').2.2.1 v h

private theorem wf_base (w : WF c s) (ks : Taken) : WF (baseOut c ks) s := by
  let held := (baseOut c ks).held
  have sub : (held.map Prod.snd).Sublist (c.held.map Prod.snd) := List.filter_sublist.map _
  have hh : Holdings s held :=
    ⟨fun v hv => (wf_held w).1 v (sub.subset hv), w.held.sublist sub⟩
  refine ⟨wf_kept ((wf_names w).forgetting _) hh w.joins (wf_stack (c := c) w) ?_, w.joins, hh.2, w.outs⟩
  change Bound s []
  simp [Bound]

private theorem wf_out {ch : Cfg} (hn : Names s ch.gam) (hh : Holdings s ch.held)
    (hj : Joins s ch.joins) (hk : ch.sk = [.out b (live.map .var)]) (hb : b.toNat < s.blocks.size)
    (hl : Bound s live) (nd : live.Nodup) (hc : ch.ctl.vars = []) : WF ch s := by
  refine ⟨wf_kept hn hh hj ?_ ?_, hj, hh.2, ?_⟩
  · simpa [hk, SFrame.vars, atomVars_map_var] using hl
  · simp [hc, Bound]
  · intro i l h
    simp only [hk, List.mem_singleton, SFrame.out.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hb, live, rfl, nd⟩

private def replaceAt (ms : List (KHold × VarId)) (v : VarId) : VarId :=
  match ms.find? (fun (m, _) => m == .at v) with
  | some (_, y) => y
  | none => v

private theorem replacement (ms : List (KHold × VarId)) (v : VarId) :
    replaceAt ms v = v ∨ (KHold.at v, replaceAt ms v) ∈ ms := by
  unfold replaceAt
  split
  · rename_i m y e
    have he := List.find?_some e
    have em : m = .at v := beq_iff_eq.mp he
    subst m
    exact .inr (List.mem_of_find?_eq_some e)
  · exact .inl rfl

-- An old position either stays as it was or receives the parameter at
-- that position. Equal fresh variables imply equal entries of the zip,
-- so the same parameter cannot also occur among the appended holdings.
private theorem held_start {ys : List VarId} (w : WF c s) (ms : List KHold)
    (len : ys.length = ms.length) (hi : Bound s ys) (nd : ys.Nodup)
    (dis : ∀ y ∈ ys, y ∉ c.live) : Holdings s (defHeld c (ms.zip ys)) := by
  let zs := ms.zip ys
  let old := c.held.map Prod.snd
  let extra := zs.filterMap (fun (m, y) => if m == .append then some y else none)
  have eq : (defHeld c zs).map Prod.snd = old.map (replaceAt zs) ++ extra := by
    rw [defHeld, List.map_append, List.map_map, List.map_filterMap]
    congr 1
    · unfold old
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨l, v⟩ _
      simp only [Function.comp_apply, replaceAt]
      cases zs.find? (fun x => x.1 == .at v) <;> rfl
    · unfold extra
      congr 1
      funext ⟨m, y⟩
      by_cases h : m = .append <;> simp [h]
  have ez : zs.map Prod.snd = ys := List.map_snd_zip (Nat.le_of_eq len)
  have nz : (zs.map Prod.snd).Nodup := by rw [ez]; exact nd
  have new : ∀ {m y}, (m, y) ∈ zs → y ∈ ys := fun {m y} hy => by
    rw [← ez]; exact List.mem_map.mpr ⟨(m, y), hy, rfl⟩
  have sep : ∀ {m y}, (m, y) ∈ zs → y ∉ old :=
    fun {_ _} hy ho => dis _ (new hy) ((live_parts _ _).mpr (.inr (.inl ho)))
  have appended : ∀ y ∈ extra, (KHold.append, y) ∈ zs := by
    intro y hy
    obtain ⟨⟨m, v⟩, hm, he⟩ := List.mem_filterMap.mp hy
    by_cases em : m = .append
    · subst m
      simp at he
      exact he ▸ hm
    · simp [em] at he
  unfold Holdings
  rw [eq]
  constructor
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      rcases replacement zs v with e | e
      · rw [e]; exact (wf_held w).1 v hv
      · exact hi _ (new e)
    · exact hi _ (new (appended y hy))
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ w.held
    intro v u hv hu hne e
    rcases replacement zs v with ev | ev <;> rcases replacement zs u with eu | eu
    · exact hne (ev.symm.trans (e.trans eu))
    · exact sep eu ((e.symm.trans ev).symm ▸ hv)
    · exact sep ev ((e.trans eu).symm ▸ hu)
    · exact hne (KHold.at.inj (congrArg Prod.fst (eq_of_nodup_map nz ev eu e)))
  · have pair := List.pairwise_map.mp nz
    refine List.Pairwise.filterMap _ ?_ pair
    rintro ⟨m,x⟩ ⟨n,y⟩ hne v hv u hu
    dsimp only at hv hu hne
    split at hv <;> split at hu <;> cases hv <;> cases hu
    exact hne
  · intro x hx y hy e
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    rcases replacement zs v with ev | ev
    · exact sep (appended y hy) ((ev.symm.trans e) ▸ hv)
    · have := congrArg Prod.fst (eq_of_nodup_map nz ev (appended y hy) e)
      cases this

private def uses (cx : LCx) (c : Cfg) (ks : Taken) (b : BlockId) (live : List VarId)
    (p : Plan) (s : GS) :=
  ((planStart c ks p b live).carried fun y => cx.sig.owns (s.T y)).filter fun v => !p.ys.contains v

private theorem uses_ok {p : Plan} (w : WF c s) (hl : Bound s live)
    (hh : Holdings s (defHeld c (p.info.modes.zip p.ys))) (o : s.Ok) :
    Bound s (uses cx c ks b live p s) ∧
    ∀ sf, Grows s sf → uses cx c ks b live p s = uses cx c ks b live p sf := by
  have h : Bound s (planStart c ks p b live).live := by
    have hk : Bound s (planStart c ks p b live).kept :=
      wf_kept ((wf_names w).forgetting _) hh w.joins
        (by simpa [planStart, SFrame.vars, atomVars_map_var] using hl)
        (by simp [Bound, planStart, SCtl.vars, atomVars])
    exact fun v hv => hk v (List.mem_append_left _ hv)
  refine ⟨fun v hv => h v (List.mem_filter.mp (List.mem_filter.mp hv).1).1, ?_⟩
  intro sf g
  unfold uses Cfg.carried
  congr 1
  apply List.filter_congr
  intro v hv
  simp only [g.T_eq o.toSized (h _ hv)]

private def slot (z : Defn × Raw) := (plan z.2).info.block.toNat

-- Parameter types and carried variables must still agree with the plan
-- after all the other definitions have allocated their variables.
private structure Planned (cx : LCx) (c : Cfg) (ks : Taken) (b : BlockId) (live : List VarId)
    (s t : GS) (d : Defn) (r : Raw) : Prop where
  label : (plan r).info.label = d.1
  lvl : (plan r).info.lvl = c.lvl
  entry : (plan r).info.entry = c.held
  mode : (plan r).info.modes = modes ks d.2.1
  params : (plan r).info.params = d.2.1.map (·.2.1)
  after : (plan r).info.after = live
  held : r.2.2.1 = defHeld c ((plan r).info.modes.zip (plan r).ys)
  len : (plan r).ys.length = d.2.1.length
  nd : (plan r).ys.Nodup
  vars : Bound t (plan r).ys
  lo : ∀ y ∈ (plan r).ys, s.names.size ≤ y.toNat
  block : s.blocks.size ≤ (plan r).info.block.toNat ∧ (plan r).info.block.toNat < t.blocks.size
  carried : Bound t (plan r).info.uses
  types : ∀ sf, Grows t sf → (plan r).ys.map sf.T = d.2.1.map (·.2.1)
  used : ∀ sf, Grows t sf → (plan r).info.uses = uses cx c ks b live (plan r) sf

private theorem Planned.extend {d : Defn} {r : Raw} {v : GS}
    (p : Planned cx c ks b live s t d r) (g : Grows u s) (g' : Grows t v) :
    Planned cx c ks b live u v d r :=
  { p with
    vars := p.vars.mono g'
    lo := fun y hy => Nat.le_trans g.names_le (p.lo y hy)
    block := ⟨Nat.le_trans g.blocks p.block.1, Nat.lt_of_lt_of_le p.block.2 g'.blocks⟩
    carried := p.carried.mono g'
    types := fun _ h => p.types _ (g'.trans h)
    used := fun _ h => p.used _ (g'.trans h) }

private theorem get_ok {x : GS} (h : (get : GenM GS) s = .ok (x,t)) : s = x ∧ s = t :=
  Prod.mk.inj (Except.ok.inj h)

private theorem plan_one {d : Defn} {r : Raw} (o : s.Ok) (w : WF c s) (hl : Bound s live)
    (h : make cx c ks b live d s = .ok (r,t)) :
    t.Ok ∧ Grows s t ∧ t.blocks.size = s.blocks.size + 1 ∧
    (∀ i, i < s.blocks.size → t.cfgs[i]? = s.cfgs[i]?) ∧ Planned cx c ks b live s t d r := by
  unfold make at h
  obtain ⟨ys, s₁, hys, h⟩ := bind_ok h
  obtain ⟨i, s₂, hi, h⟩ := bind_ok h
  obtain ⟨st, _, hst, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok hst
  obtain ⟨er, rfl⟩ := pure_ok h
  have f := fresh_many (paramName cx) (fun p => p.2.1) o hys
  have a := reserved f.ok hi
  have g := f.grow.trans a.grow
  have len : ys.length = d.2.1.length := by simpa using congrArg List.length f.types
  have hh := held_start (w.mono g.names_le g.blocks) (modes ks d.2.1) (ys := ys)
    (by simpa [modes] using len) (f.hi.mono a.grow) f.nd (by
      intro y hy hm
      exact Nat.not_le.mpr (wf_live w y hm) (f.lo y hy))
  have hu : (plan r).info.uses = uses cx c ks b live (plan r) s₂ := by rw [← er]; rfl
  have hu' := uses_ok (cx := cx) (ks := ks) (b := b) (p := plan r)
    (w.mono g.names_le g.blocks) (hl.mono g) (by rw [← er]; exact hh) a.ok
  have carried : Bound s₂ (plan r).info.uses := by rw [hu]; exact hu'.1
  have used := fun sf g' => hu.trans (hu'.2 sf g')
  subst r
  refine ⟨a.ok, g, a.size.trans (congrArg Nat.succ f.size), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, f.nd, f.hi.mono a.grow, f.lo, ?_, carried, ?_, used⟩
  · intro j hj
    rw [a.old _ (by rwa [f.size]), f.cfgs]
  · change s.blocks.size ≤ i.toNat ∧ i.toNat < s₂.blocks.size
    rw [a.num, a.size, f.size]
    omega
  · intro sf g'
    exact (f.hi.types f.ok (a.grow.trans g')).trans f.types

private structure Plans (cx : LCx) (c : Cfg) (ks : Taken) (b : BlockId) (live : List VarId)
    (s t : GS) (ds : List Defn) (rs : List Raw) : Prop where
  ok : t.Ok
  grow : Grows s t
  old : ∀ i, i < s.blocks.size → t.cfgs[i]? = s.cfgs[i]?
  len : rs.length = ds.length
  each : ∀ z ∈ ds.zip rs, Planned cx c ks b live s t z.1 z.2
  slots : ((ds.zip rs).map slot).Nodup
  cover : ∀ i, s.blocks.size ≤ i → i < t.blocks.size → i ∈ (ds.zip rs).map slot
  apart : ∀ p ∈ rs.map plan, ∀ q ∈ rs.map plan, p ≠ q → ∀ y ∈ p.ys, y ∉ q.ys

private theorem Plans.forRaw (a : Plans cx c ks b live s t ds rs) {r : Raw} (hr : r ∈ rs) :
    ∃ d, Planned cx c ks b live s t d r := by
  rw [← List.map_snd_zip (Nat.le_of_eq a.len)] at hr
  obtain ⟨⟨d, r⟩, hm, rfl⟩ := List.mem_map.mp hr
  exact ⟨d, a.each _ hm⟩

private theorem plan_all (o : s.Ok) (w : WF c s) (hl : Bound s live)
    (h : ds.mapM (make cx c ks b live) s = .ok (rs,t)) :
    Plans cx c ks b live s t ds rs := by
  induction ds generalizing s rs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨o, grows_refl _, fun _ _ => rfl, rfl, by simp, by simp, by intros; omega, by simp⟩
  | cons d ds ih =>
    rw [List.mapM_cons] at h
    obtain ⟨r, u, hr, h⟩ := bind_ok h
    obtain ⟨rs, _, hrs, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨ou, g, es, old, p⟩ := plan_one o w hl hr
    have a := ih ou (w.mono g.names_le g.blocks) (hl.mono g) hrs
    have eb : slot (d,r) = s.blocks.size := by
      have hp : s.blocks.size ≤ slot (d,r) ∧ slot (d,r) < u.blocks.size := p.block
      omega
    have dis : ∀ q ∈ rs.map plan, ∀ y ∈ (plan r).ys, y ∉ q.ys := by
      intro q hq y hy h
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hq
      obtain ⟨_, p'⟩ := a.forRaw hr'
      exact Nat.not_le.mpr (p.vars y hy) (p'.lo y h)
    refine ⟨a.ok, g.trans a.grow, fun i hi =>
      (a.old _ (Nat.lt_of_lt_of_le hi g.blocks)).trans (old i hi), by simp [a.len], ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp (List.zip_cons_cons ▸ hz) with rfl | hz
      · exact p.extend (grows_refl _) a.grow
      · exact (a.each _ hz).extend g (grows_refl _)
    · rw [List.zip_cons_cons, List.map_cons, List.nodup_cons]
      refine ⟨?_, a.slots⟩
      intro hm
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
      have : u.blocks.size ≤ slot z := (a.each z hz).block.1
      omega
    · intro i lo hi
      rw [List.zip_cons_cons, List.map_cons, List.mem_cons, eb]
      by_cases he : i = s.blocks.size
      · exact .inl he
      · exact .inr (a.cover i (by omega) hi)
    · intro p hp q hq ne y hy hq'
      rw [List.map_cons, List.mem_cons] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact ne rfl
      · exact dis _ hq y hy hq'
      · exact dis _ hp y hq' hy
      · exact a.apart _ hp _ hq ne y hy hq'

private theorem Plans.joins (a : Plans cx c ks b live s t ds rs) (w : WF c t)
    (hl : Bound t live) : Joins t (c.joins ++ rs.map (·.2.2.2)) := by
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact w.joins j hj
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
  obtain ⟨_, p⟩ := a.forRaw hr
  refine ⟨?_, p.carried, ?_, p.block.2⟩
  · change ∀ v ∈ (plan r).info.entry, _
    rw [p.entry]
    exact fun v hv => (wf_held w).1 _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · change Bound t (plan r).info.after
    rw [p.after]
    exact hl

private theorem Plans.wf_def (a : Plans cx c ks b live s t ds rs) (w : WF c s)
    (hl : Bound t live) (nd : live.Nodup) (hb : b.toNat < t.blocks.size)
    {z : Defn × Raw} (hz : z ∈ ds.zip rs) : WF (defStart c ks b live rs z) t := by
  have p := a.each _ hz
  have w' := w.mono a.grow.names_le a.grow.blocks
  refine wf_out ((Names.forgetting (wf_names w') _).binding _ p.vars) ?_ (a.joins w' hl) rfl hb hl nd rfl
  change Holdings t z.2.2.2.1
  rw [p.held]
  apply held_start w' _ _ p.vars p.nd
  · exact fun y hy hm => Nat.not_le.mpr (wf_live w y hm) (p.lo y hy)
  · rw [p.mode, modes, List.length_map, p.len]

-- State the block conclusions in the final state. Keep transfers them back to the call's result.
private def Valid (cx : LCx) (sf : GS) (i : Nat) :=
  ∀ co, sf.cfgs[i]? = some (some co) →
    ∃ blk, sf.blocks[i]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge

private def ValidRange (cx : LCx) (sf : GS) (lo hi : Nat) :=
  ∀ i, lo ≤ i → i < hi → Valid cx sf i

private theorem ValidRange.join {l m n : Nat} (a : ValidRange cx sf l m) (b : ValidRange cx sf m n) :
    ValidRange cx sf l n := by
  intro i hi hi'
  by_cases h : i < m
  · exact a i hi h
  · exact b i (by omega) hi'

private def Unchanged (s t : GS) (i : Nat) :=
  t.blocks[i]? = s.blocks[i]? ∧ t.cfgs[i]? = s.cfgs[i]? ∧ t.outs[i]? = s.outs[i]?

private theorem Unchanged.trans {i : Nat} (h : Unchanged s t i) (k : Unchanged t u i) : Unchanged s u i :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩

private theorem read_prefix {α : Type} {a b : Array α} (h : a.toList <+: b.toList)
    {i : Nat} (hi : i < a.size) : b[i]? = a[i]? := by
  obtain ⟨l, e⟩ := h
  rw [← Array.getElem?_toList, ← e, List.getElem?_append_left (by simpa using hi), Array.getElem?_toList]

private structure Call (cx : LCx) (ch : Cfg) (s t : GS) (code : Code) (lo : Nat) : Prop where
  ok : t.Ok
  grow : Grows s t
  cfg : ∀ i, i < s.blocks.size → t.cfgs[i]? = s.cfgs[i]?
  same : Same lo s.blocks.size s t
  done : ∀ sf, Grows t sf → Same s.blocks.size t.blocks.size t sf → Pend cx ch sf →
    Impl cx (sf.entry cx) sf.T sf.W ch code.1 code.2 ∧ ValidRange cx sf s.blocks.size t.blocks.size

private theorem call_ok {ch : Cfg} {code : Code} {lo : Nat} (hf : GenFreshGoal) (ih : GenOk cx ch)
    (o : s.Ok) (w : WF ch s) (ct : CtlOk cx ch s)
    (low : ∀ i vs, SFrame.out i vs ∈ ch.sk → i.toNat < lo)
    (h : gen cx ch s = .ok (code,t)) : Call cx ch s t code lo := by
  obtain ⟨g, _, outs, _⟩ := hf cx ch s code.1 code.2 t o.toSized h
  obtain ⟨ot, post⟩ := ih s code.1 code.2 t o w ct h
  have cfg : ∀ i, i < s.blocks.size → t.cfgs[i]? = s.cfgs[i]? :=
    fun _ hi => read_prefix g.cfgsPre (by rwa [o.cfgs])
  refine ⟨ot, g.toGrows, cfg, ?_, ?_⟩
  · intro i hli hi
    refine ⟨read_prefix g.blocksPre hi, cfg i hi, ?_⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨ob, vs, hm, e⟩ := outs i hi ne
    have := low ob vs hm
    omega
  · intro sf grow same pend
    obtain ⟨impl, blocks⟩ := post sf ⟨grow, same⟩ pend
    refine ⟨impl, ?_⟩
    intro i hi hi' co hco
    obtain ⟨eb, ec, _⟩ := same i hi hi'
    rw [eb]
    exact blocks i co hi (ec.symm.trans hco)

private def Installed (cx : LCx) (sf : GS) (i : Nat) (ch : Cfg) (ys : List VarId) :=
  Params (sf.entry cx) sf.T i ys ∧ sf.W i = some ch ∧ Valid cx sf i

private structure Emitted (cx : LCx) (ch : Cfg) (s t : GS) (lo i : Nat) (ys : List VarId) : Prop where
  ok : t.Ok
  grow : Grows s t
  cfg : ∀ j, j < s.blocks.size → j ≠ i → t.cfgs[j]? = s.cfgs[j]?
  same : ∀ j, lo ≤ j → j < s.blocks.size → j ≠ i → Unchanged s t j
  done : ∀ sf, Grows t sf → Same s.blocks.size t.blocks.size t sf → Unchanged t sf i → Pend cx ch sf →
    Installed cx sf i ch ys ∧ ValidRange cx sf s.blocks.size t.blocks.size

private def written (u : GS) (i : Nat) (blk : Block) (ch : Cfg) : GS :=
  { u with blocks := u.blocks.set! i blk, cfgs := u.cfgs.set! i (some ch) }

private theorem write_ok {ch : Cfg} {code : Code} {lo i : Nat} {ys : List VarId} {blk : Block}
    (o : s.Ok) (a : Call cx ch s u code lo) (hi : i < s.blocks.size) (hy : Bound s ys)
    (ep : blk.params.toList = ys.map (fun y => (y, s.T y))) (ess : blk.stmts.toList = code.1)
    (ed : blk.edge = code.2) : Emitted cx ch s (written u i blk ch) lo i ys := by
  let t := written u i blk ch
  have sz : t.blocks.size = u.blocks.size := Array.size_set! _ _ _
  have ot : t.Ok := by
    refine ⟨⟨a.ok.tys, a.ok.outs.trans sz.symm, ?_⟩, a.ok.recs⟩
    simp [t, written, a.ok.cfgs]
  have gu : Grows u t := ⟨List.prefix_refl _, List.prefix_refl _, Nat.le_of_eq sz.symm, fun _ _ h => h⟩
  have same : ∀ j, j ≠ i → Unchanged u t j := by
    intro j ne
    simp only [Unchanged, t, written, Array.set!, Array.getElem?_setIfInBounds, Ne.symm ne, ↓reduceIte,
      and_self]
  refine ⟨ot, a.grow.trans gu, fun j hj ne => (same j ne).2.1.trans (a.cfg j hj),
    fun j hl hj ne => Unchanged.trans (a.same j hl hj) (same j ne), ?_⟩
  intro sf g sm ei pend
  have hsm : Same s.blocks.size u.blocks.size u sf := by
    intro j hj hj'
    exact (same j (by omega)).trans (sm j hj (by change j < t.blocks.size; omega))
  obtain ⟨imp, rest⟩ := a.done sf (gu.trans g) hsm pend
  have hi' := Nat.lt_of_lt_of_le hi a.grow.blocks
  have eb : sf.blocks[i]? = some blk := by
    rw [ei.1]
    simp only [written, Array.set!, Array.getElem?_setIfInBounds_self, hi', ↓reduceIte]
  have ec : sf.cfgs[i]? = some (some ch) := by
    rw [ei.2.1]
    simp only [written, Array.set!, Array.getElem?_setIfInBounds_self, a.ok.cfgs, hi', ↓reduceIte]
  refine ⟨⟨⟨blk, eb, ?_⟩, by rw [GS.W, ec]; rfl, ?_⟩, ?_⟩
  · rw [ep]
    apply List.map_congr_left
    intro v hv
    rw [((a.grow.trans gu).trans g).T_eq o.toSized (hy _ hv)]
  · intro co e
    rw [ec] at e
    cases e
    exact ⟨blk, eb, by rwa [ess, ed]⟩
  · change ValidRange cx sf s.blocks.size t.blocks.size
    rwa [sz]

private theorem emit_ok {α : Type} {x y : α} {ch : Cfg} {i : BlockId} {ys us : List VarId} {lo : Nat}
    (hf : GenFreshGoal) (ih : GenOk cx ch) (o : s.Ok) (w : WF ch s) (ct : CtlOk cx ch s)
    (low : ∀ i vs, SFrame.out i vs ∈ ch.sk → i.toNat < lo)
    (hi : i.toNat < s.blocks.size) (hy : Bound s ys)
    (h : emit cx ch i ys us x s = .ok (y,t)) : x = y ∧ Emitted cx ch s t lo i.toNat ys := by
  unfold emit at h
  obtain ⟨ps, s₁, hp, h⟩ := bind_ok h
  rw [typed_run] at hp
  cases hp
  obtain ⟨code, u, hg, h⟩ := bind_ok h
  have a := call_ok hf ih o w ct low hg
  let blk : Block :=
    { name := (u.blocks[i.toNat]?.map (·.name)).getD "", params := (ys.map (fun y => (y, s.T y))).toArray,
      stmts := code.1.toArray, edge := code.2, contract := { uses := us.toArray, facts := #[] } }
  change Except.ok (x, written u i.toNat blk ch) = Except.ok (y,t) at h
  cases h
  exact ⟨rfl, write_ok o a hi hy (by simp [blk]) (by simp [blk]) rfl⟩

private theorem pend_out {ch : Cfg} (e : ch.sk = [.out b (live.map .var)])
    (hm : MergeOk cx sf b (live.map .var)) : Pend cx ch sf := by
  intro i vs hi
  rw [e, List.mem_singleton] at hi
  cases hi
  exact hm

private theorem low_out {ch : Cfg} (e : ch.sk = [.out b (live.map .var)]) :
    ∀ i vs, SFrame.out i vs ∈ ch.sk → i.toNat < b.toNat + 1 := by
  intro i vs hi
  rw [e, List.mem_singleton] at hi
  cases hi
  exact Nat.lt_succ_self _

-- A suffix of the loop can fill only the slots in `zs`. This lets the
-- preceding iteration use its induction hypothesis in the final state.
-- The merge record at `b` can change until the body has run.
private structure Loop (cx : LCx) (c : Cfg) (ks : Taken) (b : BlockId) (live : List VarId)
    (rs : List Raw) (zs : List (Defn × Raw)) (s t : GS) : Prop where
  ok : t.Ok
  grow : Grows s t
  cfg : t.cfgs[b.toNat]? = s.cfgs[b.toNat]?
  same : ∀ j, b.toNat < j → j < s.blocks.size → j ∉ zs.map slot → Unchanged s t j
  done : ∀ sf, Grows t sf → Same (b.toNat + 1) t.blocks.size t sf → MergeOk cx sf b (live.map .var) →
    (∀ z ∈ zs, Installed cx sf (slot z) (defStart c ks b live rs z) (plan z.2).ys) ∧
    ValidRange cx sf s.blocks.size t.blocks.size

private theorem loop_cons {z : Defn × Raw} {zs : List (Defn × Raw)}
    (hb : b.toNat < s.blocks.size) (hz : b.toNat < slot z) (hi : slot z < s.blocks.size)
    (lt : ∀ j ∈ zs.map slot, j < s.blocks.size) (ne : slot z ∉ zs.map slot)
    (a : Emitted cx (defStart c ks b live rs z) s u (b.toNat + 1) (slot z) (plan z.2).ys)
    (l : Loop cx c ks b live rs zs u t) : Loop cx c ks b live rs (z :: zs) s t := by
  have hu := a.grow.blocks
  have ht := l.grow.blocks
  refine ⟨l.ok, a.grow.trans l.grow, l.cfg.trans (a.cfg _ hb (Nat.ne_of_lt hz)), ?_, ?_⟩
  · intro j hj hj' hm
    rw [List.map_cons, List.mem_cons, not_or] at hm
    exact (a.same j hj hj' hm.1).trans (l.same j hj (by omega) hm.2)
  · intro sf g sm hm
    obtain ⟨tail, rest⟩ := l.done sf g sm hm
    have keep : Same s.blocks.size u.blocks.size u sf := by
      intro j hj hj'
      exact (l.same j (by omega) hj' (fun he => Nat.not_le.mpr (lt _ he) hj)).trans
        (sm j (by omega) (by omega))
    have kept := (l.same _ hz (by omega) ne).trans (sm _ hz (by omega))
    obtain ⟨head, first⟩ := a.done sf (l.grow.trans g) keep kept (pend_out rfl hm)
    exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun e => e.symm ▸ head) (tail p), first.join rest⟩

private theorem loop_ok {s₀ sp : GS} {zs : List (Defn × Raw)}
    (hf : GenFreshGoal) (p : Plans cx c ks b live s₀ sp ds rs) (w : WF c s₀)
    (hb : b.toNat < s₀.blocks.size) (hl : Bound sp live) (nd : live.Nodup)
    (ih : ∀ z ∈ ds.zip rs, GenOk cx (defStart c ks b live rs z))
    (o : s.Ok) (g : Grows sp s) (sub : ∀ z ∈ zs, z ∈ ds.zip rs) (ns : (zs.map slot).Nodup)
    (h : forIn zs PUnit.unit (runDef cx c ks b live rs) s = .ok (PUnit.unit, t)) :
    Loop cx c ks b live rs zs s t := by
  induction zs generalizing s with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨_, rfl⟩ := pure_ok h
    exact ⟨o, grows_refl _, rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ =>
      ⟨by simp, by intro i hi hi'; omega⟩⟩
  | cons z zs rec =>
    rw [List.forIn_cons] at h
    obtain ⟨step, u, he, h⟩ := bind_ok h
    have hz := sub z List.mem_cons_self
    have a := p.each z hz
    have hb' := Nat.lt_of_lt_of_le hb p.grow.blocks
    have w' := (p.wf_def w hl nd hb' hz).mono g.names_le g.blocks
    have hi : slot z < s.blocks.size := Nat.lt_of_lt_of_le a.block.2 g.blocks
    unfold runDef at he
    obtain ⟨rfl, head⟩ := emit_ok hf (ih z hz) o w' (by trivial)
      (low_out (b := b) (live := live) rfl) hi (a.vars.mono g) he
    have sub' := fun y hy => sub y (List.mem_cons_of_mem z hy)
    rw [List.map_cons, List.nodup_cons] at ns
    have tail := rec head.ok (g.trans head.grow) sub' ns.2 h
    refine loop_cons (Nat.lt_of_lt_of_le hb' g.blocks) (Nat.lt_of_lt_of_le hb a.block.1)
      hi ?_ ns.1 head tail
    intro j hj
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
    exact Nat.lt_of_lt_of_le (p.each _ (sub' y hy)).block.2 g.blocks

private theorem held_merge {r : OutRec} {ys : List VarId} (a : r.Ok s.names.size)
    (f : FreshVars s t ys (r.tys ++ r.hide)) :
    Holdings t (mergeHeld r (r.uses ++ ys)) := by
  let vs := r.uses ++ ys
  have bnd : Bound t vs := by
    intro v hv
    exact (List.mem_append.mp hv).elim (Bound.mono (s := s) a.uses f.grow v) (f.hi v)
  have nd : vs.Nodup := by
    refine List.nodup_append.mpr ⟨a.nodup, f.nd, ?_⟩
    rintro x hx y hy rfl
    exact Nat.not_le.mpr (a.uses _ hx) (f.lo _ hy)
  have len : ys.length = r.tys.length + r.hide.length := by simpa using congrArg List.length f.types
  have pos : ∀ p ∈ r.holds, p.2 < vs.length := by
    intro p hp
    simpa [vs, len, Nat.add_assoc] using a.pos p hp
  have get : ∀ i (hi : i < vs.length), vs.getD i 0 = vs[i] := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  unfold Holdings mergeHeld
  rw [List.map_map]
  change Bound t (r.holds.map fun p => vs.getD p.2 0) ∧ (r.holds.map fun p => vs.getD p.2 0).Nodup
  constructor
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    rw [get _ (pos _ hp)]
    exact bnd _ (List.getElem_mem _)
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp a.holds)
    intro p q hp hq ne he
    rw [get _ (pos _ hp), get _ (pos _ hq)] at he
    exact ne (nd.eq_of_getElem_eq _ _ he)

private theorem wf_merge {base : Cfg} {r : OutRec} {xs hs : List VarId} (w : WF base s)
    (a : r.Ok s.names.size) (f : FreshVars s t (xs ++ hs) (r.tys ++ r.hide)) :
    WF (mergeCfg base r xs hs) t := by
  have w' := w.mono f.grow.names_le f.grow.blocks
  have hh : Holdings t (mergeCfg base r xs hs).held := by
    simp only [mergeCfg, List.append_assoc]
    exact held_merge a f
  refine ⟨wf_kept ((wf_names w').forgetting _) hh w'.joins (wf_stack (c := base) w') ?_,
    w'.joins, hh.2, w'.outs⟩
  simp only [mergeCfg, SCtl.vars, atomVars_map_var]
  exact fun v hv => f.hi v (List.mem_append_left _ hv)

-- The continuation has the outer stack, whose merge blocks precede `b`.
-- It preserves every block above `b` and supplies the pending merge
-- obligation for both the definitions and the body.
private structure Merged (cx : LCx) (base : Cfg) (b : BlockId) (s t : GS) : Prop where
  ok : t.Ok
  done : ∀ sf, Grows t sf → Same b.toNat t.blocks.size t sf → Pend cx base sf →
    Grows s sf ∧ Same (b.toNat + 1) s.blocks.size s sf ∧
    MergeOk cx sf b (base.live.map .var) ∧
    (∀ co, sf.W b.toNat = some co → SameBase co base) ∧
    Valid cx sf b.toNat ∧ ValidRange cx sf s.blocks.size t.blocks.size

private theorem merge_none {base : Cfg} (o : s.Ok) (hb : b.toNat < s.blocks.size)
    (ec : s.cfgs[b.toNat]? = some none) (en : (s.outs[b.toNat]?).join = none) :
    Merged cx base b s s := by
  refine ⟨o, ?_⟩
  intro sf g sm _
  obtain ⟨_, hc, hr⟩ := sm _ (Nat.le_refl _) hb
  refine ⟨g, sm.mono (by omega) (Nat.le_refl _), ?_, ?_, ?_, ?_⟩
  · intro r er
    rw [← hr, er] at en
    cases en
  · simp [GS.W, hc, ec]
  · simp [Valid, hc, ec]
  · intro i hi hi'
    omega

private theorem merge_some {base : Cfg} {r : OutRec} {xs hs : List VarId}
    (w : WF base s) (hb : b.toNat < s.blocks.size) (er : s.outs[b.toNat]? = some (some r))
    (f : FreshVars s u (xs ++ hs) (r.tys ++ r.hide)) (len : xs.length = r.tys.length)
    (a : Emitted cx (mergeCfg base r xs hs) u t (b.toNat + 1) b.toNat (xs ++ hs)) :
    Merged cx base b s t := by
  have sz := f.size
  have ht := a.grow.blocks
  refine ⟨a.ok, ?_⟩
  intro sf g sm pend
  have g' := a.grow.trans g
  have grow := f.grow.trans g'
  have p := a.done sf g (sm.mono (by omega) (Nat.le_refl _))
    (sm _ (Nat.le_refl _) (by omega)) pend
  obtain ⟨⟨params, ew, valid⟩, rest⟩ := p
  refine ⟨grow, ?_, ?_, ?_, valid, by rwa [← sz]⟩
  · intro j hj hj'
    have same := (a.same j hj (by omega) (by omega)).trans (sm j (by omega) (by omega))
    exact ⟨same.1.trans (by rw [f.blocks]), same.2.1.trans (by rw [f.cfgs]),
      same.2.2.trans (by rw [f.outs])⟩
  · intro r' er'
    rw [grow.outs _ _ er] at er'
    cases er'
    refine ⟨_, _, ew, params, (f.hi.types f.ok g').trans f.types, f.nd, ?_, ?_, ?_⟩
    · rw [atomVars_map_var]
      exact fun y hy hm => Nat.not_le.mpr (wf_live w y hm) (f.lo y hy)
    · simp only [mergeCfg, ← len, List.take_left]
    · simp only [mergeCfg, List.append_assoc]
  · intro co he
    rw [ew] at he
    cases he
    exact ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩

private theorem merge_ok {base : Cfg} {body code : Code}
    (hf : GenFreshGoal) (o : s.Ok) (w : WF base s) (hb : b.toNat < s.blocks.size)
    (ec : s.cfgs[b.toNat]? = some none)
    (low : ∀ i vs, SFrame.out i vs ∈ base.sk → i.toNat < b.toNat)
    (ih : ∀ r xs hs, GenOk cx (mergeCfg base r xs hs))
    (h : merge cx base b body s = .ok (code,t)) : body = code ∧ Merged cx base b s t := by
  unfold merge at h
  obtain ⟨st, _, hs, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok hs
  cases en : (s.outs[b.toNat]?).join with
  | none =>
    rw [en] at h
    obtain ⟨rfl, rfl⟩ := pure_ok (x := body) h
    exact ⟨rfl, merge_none o hb ec en⟩
  | some r =>
    rw [en] at h
    have er : s.outs[b.toNat]? = some (some r) := by
      cases e : s.outs[b.toNat]? with
      | none => rw [e] at en; cases en
      | some a => rw [e] at en; exact congrArg some en
    obtain ⟨xs, s₁, hx, h⟩ := bind_ok h
    obtain ⟨hs, s₂, hh, h⟩ := bind_ok h
    have f : FreshVars s s₁ xs r.tys := by
      simpa using fresh_many (fun _ => "r") (id : TyId → TyId) o hx
    have f' : FreshVars s₁ s₂ hs r.hide := by
      simpa using fresh_many (fun _ => "h") (id : TyId → TyId) f.ok hh
    have a := f.append f'
    have w' := wf_merge w (o.recs _ _ er) a
    obtain ⟨e, out⟩ := emit_ok (lo := b.toNat + 1) hf (ih r xs hs) a.ok w' (by simp [CtlOk, mergeCfg])
      (fun i vs hi => Nat.lt_succ_of_lt (low i vs hi)) (by rwa [a.size]) a.hi h
    exact ⟨e, merge_some w hb er a (by simpa using congrArg List.length f.types) out⟩

private theorem typed_zip {ys : List VarId} {ps : List JParam}
    (h : ys.map sf.T = ps.map (·.2.1)) :
    ∀ p ∈ ys.zip ps, sf.T p.1 = p.2.2.1 := by
  have len : ys.length = ps.length := by simpa using congrArg List.length h
  have e : ((ys.zip ps).map Prod.fst).map sf.T = ((ys.zip ps).map Prod.snd).map (·.2.1) := by
    rw [List.map_fst_zip (Nat.le_of_eq len), List.map_snd_zip (Nat.le_of_eq len.symm), h]
  rw [List.map_map, List.map_map] at e
  exact List.map_inj_left.mp e

private theorem start_eq {z : Defn × Raw} (p : Planned cx c ks b live s t z.1 z.2) :
    defStart c ks b live rs z =
      defCfg c ks z.1.2.1 z.1.2.2 (plan z.2) (rs.map plan) b live := by
  unfold defStart defCfg
  rw [List.map_map, p.held]
  rfl

private theorem join_ok (w : WF c s) (p : Plans cx c ks b live s t ds rs)
    (ak : AtHeld c ks) (all : ks.map Prod.fst = atNames ds) (un : ds.all (uniqueAt ks) = true)
    (el : live = (baseOut c ks).live) (g : Grows t sf)
    (out : ∀ co, sf.W b.toNat = some co → SameBase co (baseOut c ks))
    (fill : ∀ z ∈ ds.zip rs, Installed cx sf (slot z) (defStart c ks b live rs z) (plan z.2).ys) :
    JoinOk cx (sf.entry cx) sf.T sf.W c ds b live ks (rs.map plan) := by
  refine ⟨ak, all, el, out, by simp [p.len], ?_, p.apart, ?_, ?_, ?_⟩
  · intro d hd
    rw [List.zip_map_right] at hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
    have a := p.each _ hz
    obtain ⟨params, ew, _⟩ := fill z hz
    rw [start_eq a] at ew
    exact ⟨a.label, a.lvl, a.entry, a.mode, a.params, params, a.len, typed_zip (a.types sf g),
      fun y hy hm => Nat.not_le.mpr (wf_live w y hm) (a.lo y hy), a.nd, ew⟩
  · intro d hd v
    rw [List.zip_map_right] at hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
    have h := (List.of_mem_zip hz).1
    change (plan z.2).info.modes.count (.at v) ≤ 1
    rw [(p.each _ hz).mode]
    exact once all h (List.all_eq_true.mp un _ h) v
  · intro d hd
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
    obtain ⟨_, a⟩ := p.forRaw hr
    exact a.after
  · intro d hd
    rw [List.zip_map_right] at hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
    exact (p.each _ hz).used sf g

private theorem valid_return {i : Nat} {co : Cfg} (hk : Keep s t sf)
    (lo : s.blocks.size ≤ i) (ec : t.cfgs[i]? = some (some co)) (o : t.Ok)
    (a : ValidRange cx sf s.blocks.size t.blocks.size) :
    ∃ blk, t.blocks[i]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp ec
  rw [o.cfgs] at hi
  obtain ⟨eb, ec', _⟩ := hk.same i lo hi
  rw [← eb]
  exact a i lo hi co (ec'.trans ec)

private theorem join_post {s₀ sp sl sb : GS} {x : Expr} {code : Code}
    (hc : c.ctl = .eval (.join ds x)) (w : WF c s₀) (en : b.toNat = s.blocks.size)
    (es : s₀.blocks.size = b.toNat + 1)
    (ak : AtHeld c ks) (all : ks.map Prod.fst = atNames ds) (un : ds.all (uniqueAt ks) = true)
    (el : live = (baseOut c ks).live) (p : Plans cx c ks b live s₀ sp ds rs)
    (l : Loop cx c ks b live rs (ds.zip rs) sp sl)
    (a : Call cx (bodyCfg c x rs b live) sl sb code (b.toNat + 1))
    (m : Merged cx (baseOut c ks) b sb t)
    (hk : Keep s t sf) (pend : Pend cx c sf) :
    Impl cx (sf.entry cx) sf.T sf.W c code.1 code.2 ∧ ValidRange cx sf s.blocks.size t.blocks.size := by
  have hsp := p.grow.blocks
  have hsl := l.grow.blocks
  have hsb := a.grow.blocks
  obtain ⟨g, sm, hm, out, vb, vm⟩ := m.done sf hk.toGrows (by rw [en]; exact hk.same) pend
  rw [← el] at hm
  obtain ⟨imp, va⟩ := a.done sf g (sm.mono (by omega) (Nat.le_refl _)) (pend_out rfl hm)
  have g' := a.grow.trans g
  obtain ⟨fill, vl⟩ := l.done sf g' (a.same.trans (sm.mono (Nat.le_refl _) hsb)) hm
  have j := join_ok w p ak all un el (l.grow.trans g') out fill
  have step := SStep.join hc j
  rw [List.map_map] at step
  refine ⟨.silent step imp, ?_⟩
  have vp : ValidRange cx sf s.blocks.size sp.blocks.size := by
    intro i lo hi
    by_cases he : i = b.toNat
    · exact he.symm ▸ vb
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (p.cover i (by omega) hi)
      exact (fill z hz).2.2
  exact ((vp.join vl).join va).join vm

private theorem gen_join_ok {x : Expr} (hf : GenFreshGoal) (hc : c.ctl = .eval (.join ds x))
    (ih : ∀ ch, GenLt cx ch c → GenOk cx ch) : GenOk cx c := by
  intro s ss ed t o w _ h
  rw [gen_join hc] at h
  unfold genJoin at h
  obtain ⟨⟨⟩, _, ht, h⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := need_ok ht
  obtain ⟨ks, _, hks, h⟩ := bind_ok h
  obtain ⟨ak, all, rfl⟩ := resolve_all hks
  obtain ⟨⟨⟩, _, hu, h⟩ := bind_ok h
  obtain ⟨un, rfl⟩ := need_ok hu
  obtain ⟨b, s₀, hb, h⟩ := bind_ok h
  obtain ⟨rs, sp, hp, h⟩ := bind_ok h
  obtain ⟨⟨⟩, sl, hl, h⟩ := bind_ok h
  obtain ⟨code, sb, ha, hm⟩ := bind_ok h
  let live := (baseOut c ks).live
  have r := reserved o hb
  have es : s₀.blocks.size = b.toNat + 1 := by rw [r.num, r.size]
  have lt : b.toNat < s₀.blocks.size := by omega
  have w₀ := w.mono r.grow.names_le r.grow.blocks
  have wl := wf_live (wf_base w₀ ks)
  have nd : live.Nodup := (dedup _).2
  have p := plan_all r.ok w₀ wl hp
  have wp := w₀.mono p.grow.names_le p.grow.blocks
  have bound := wl.mono p.grow
  have defs : ∀ z ∈ ds.zip rs, GenOk cx (defStart c ks b live rs z) := by
    intro z hz
    apply ih
    have := Expr.sz_le_defs (List.of_mem_zip hz).1
    simp only [GenLt, Prod.lex_def, Cfg.msr, defStart, hc, SCtl.sz, skSz, SFrame.sz, Expr.sz]
    omega
  have loop : forIn (ds.zip rs) PUnit.unit (runDef cx c ks b live rs) sp = .ok (PUnit.unit, sl) := by
    have eq : forIn (ds.zip rs) PUnit.unit (runDef cx c ks b live rs) =
        forIn (ds.zip rs).attach PUnit.unit (fun z => runDef cx c ks b live rs z.val) := by
      simpa only [List.attach_map_subtype_val] using
        (List.forIn_map (l := (ds.zip rs).attach) (g := Subtype.val)
          (init := PUnit.unit) (f := runDef cx c ks b live rs))
    rw [eq]
    exact hl
  have l := loop_ok hf p w₀ lt bound nd defs p.ok (grows_refl _) (fun _ hz => hz) p.slots loop
  have body : GenOk cx (bodyCfg c x rs b live) := by
    apply ih
    simp only [GenLt, Prod.lex_def, Cfg.msr, bodyCfg, hc, SCtl.sz, skSz, SFrame.sz, Expr.sz]
    omega
  have bp := Nat.lt_of_lt_of_le lt p.grow.blocks
  have wb : WF (bodyCfg c x rs b live) sp :=
    wf_out (wf_names (c := c) wp) (wf_held (c := c) wp) (p.joins wp bound) rfl bp bound nd rfl
  have a := call_ok hf body l.ok (wb.mono l.grow.names_le l.grow.blocks) (by trivial)
    (low_out (b := b) (live := live) rfl) ha
  have g := (p.grow.trans l.grow).trans a.grow
  have ec : sb.cfgs[b.toNat]? = some none := by
    rw [a.cfg _ (Nat.lt_of_lt_of_le bp l.grow.blocks), l.cfg, p.old _ lt, r.empty]
  have low : ∀ i vs, SFrame.out i vs ∈ (baseOut c ks).sk → i.toNat < b.toNat := by
    intro i vs hi
    rw [r.num]
    exact (w.outs i vs hi).1
  have cont : ∀ rec xs hs, GenOk cx (mergeCfg (baseOut c ks) rec xs hs) := by
    intro rec xs hs
    apply ih
    simp only [GenLt, Prod.lex_def, Cfg.msr, mergeCfg, baseOut, joinBase, hc, SCtl.sz, Expr.sz]
    omega
  obtain ⟨rfl, m⟩ := merge_ok hf a.ok ((wf_base w₀ ks).mono g.names_le g.blocks)
    (Nat.lt_of_lt_of_le lt g.blocks) ec low cont hm
  refine ⟨m.ok, fun sf hk pend => ?_⟩
  obtain ⟨impl, valid⟩ := join_post hc w₀ r.num es ak all un rfl p l a m hk pend
  exact ⟨impl, fun _ _ hi he => valid_return hk hi he m.ok valid⟩

theorem p32 : GenJoinGoal := by
  intro hf cx c _ h ih
  unfold JoinCfg at h
  split at h
  · rename_i ds x hc
    exact gen_join_ok hf hc ih
  · cases h

end CoreE.Problems
