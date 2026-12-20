import Problems.P02
import CoreK.Proof.Edge

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event} {blk : Block}
  {o : Op} {l : String} {as : List Atom} {args : List EV} {x : VarId} {v : Value}

private def single (fr : CoreK.Frame) (store : Store) (tr : List Event) : CoreK.State × List Event :=
  (⟨[fr], store, .run⟩, tr)

/-- The positive number of Core-K steps in SimOne, with Core-E's target fixed. -/
private def Follows (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (eid : Nat) (es : Array Entry) (h : THost) (dst : State × List Event) (y : CoreK.State × List Event) : Prop :=
  ∃ k, SimRel cx ke T W eid dst (iter (tK (kprog cx es) h) (k + 1) y) ∧
    ∀ i ≤ k, (obsY (iter (tK (kprog cx es) h) i y) = obsY y ∨
        obsY (iter (tK (kprog cx es) h) i y) = obsX dst) ∧
      ((iter (tK (kprog cx es) h) i y).1.status = .run → (iter (tK (kprog cx es) h) i y).1.stack.length = 1)

variable {dst : State × List Event} {store : Store}

private theorem one (rel : SimRel cx ke T W eid dst (tK (kprog cx es) h (single fr store tr))) :
    Follows cx ke T W eid es h dst (single fr store tr) := by
  refine ⟨0, rel, ?_⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact ⟨Or.inl rfl, fun _ => rfl⟩

private theorem prepend {fr' : CoreK.Frame} {tr' : List Event}
    (step : tK (kprog cx es) h (single fr store tr) = single fr' store tr')
    (obs : tr' = tr ∨ obsY (single fr' store tr') = obsX dst)
    (next : Follows cx ke T W eid es h dst (single fr' store tr')) :
    Follows cx ke T W eid es h dst (single fr store tr) := by
  obtain ⟨k, rel, intermediate⟩ := next
  refine ⟨k + 1, by rw [iter, step]; exact rel, ?_⟩
  rintro (_ | i) hi
  · exact ⟨Or.inl rfl, fun _ => rfl⟩
  rw [iter, step]
  obtain ⟨ho, hs⟩ := intermediate i (Nat.le_of_succ_le_succ hi)
  refine ⟨?_, hs⟩
  rcases ho with e | e
  · rw [e]
    exact obs.imp_left (fun eq => Prod.ext rfl eq)
  · exact Or.inr e

private theorem bind_var (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as)
    (hx : x ∉ c.live) (hin : ∀ b, ke.blocks[0]? = some b → x ∉ b.params.toList.map (·.1))
    (v : Value) :
    Agrees cx ke T W eid σ st c { fr with env := Env.bind fr.env [x] [v] } vs := by
  have hk := keeps_bindK (x := Match.ctx σ st c fr) (ys := [x]) (ws := [v])
    (V := c.live) (n := st.tags) (vsE := vs) (by simpa using hx)
    (fun y _ ev he t ht => A.envTags y.toNat ev t he ht)
  refine { A with
    agree := Agree.keep hk A.agree (fun _ hv => hv) (fun _ _ _ hz => mem_live_gam hz)
    vals := ?_
    envSize := by simp [A.envSize]
    kont := ?_
    runCtx := ?_ }
  · intro a ha
    have hm : σ a.tag ∈ c.live := by
      apply mem_live_held
      rw [← A.held.vars]
      exact List.mem_map_of_mem (List.mem_map_of_mem ha)
    have hne : σ a.tag ≠ x := fun e => hx (e ▸ hm)
    simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using A.vals a ha
  · have k := A.kont
    simp only [KontOk, hc] at k ⊢
    obtain ⟨vf, sub, kr⟩ := k
    exact ⟨vf, sub, KontRel.keep hk kr (fun _ hz => mem_live_sk hz) sub A.kontTags⟩
  · intro cv hcv
    obtain ⟨⟨b, hb, hm⟩, k, n, he, hv, hctx⟩ := A.runCtx cv hcv
    have hne : cv ≠ x := fun e => hin b hb (e ▸ hm)
    exact ⟨⟨b, hb, hm⟩, k, n, he, by simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using hv, hctx⟩

private def written (fr : CoreK.Frame) (x : VarId) (v : Value) : CoreK.Frame :=
  { fr with env := Env.bind fr.env [x] [v], pc := fr.pc + 1 }

private theorem statement {q : Stmt} {rest : List Stmt}
    (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec o l as) (hb : ke.blocks[fr.block]? = some blk)
    (hs : blk.stmts.toList.drop fr.pc = q :: rest) (hx : q.dst ∉ c.live) (v : Value) :
    Agrees cx ke T W eid σ st c (written fr q.dst v) vs ∧
    evalAtom (written fr q.dst v).env (.var q.dst) = some v ∧
    blk.stmts.toList.drop (fr.pc + 1) = rest ∧
    tK (kprog cx es) h (single fr st.store tr) =
      (execStmt (kprog cx es) ⟨[fr], st.store, .run⟩ fr [] q,
        tr ++ (eventK (kprog cx es) ⟨[fr], st.store, .run⟩).toList) ∧
    fr.blk (kprog cx es) = blk ∧ ∃ hp : fr.pc < blk.stmts.size, blk.stmts[fr.pc] = q := by
  obtain ⟨hp, he, hrest⟩ := stmt_at hs
  have hm : q ∈ blk.stmts.toList := he ▸ Array.getElem_mem_toList hp
  have hbound : q.dst.toNat < fr.env.size := by
    rw [A.envSize]; exact (S.lowered.binds _ _ hb).2.1 _ hm
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have A' := bind_var A hc hx (fun _ h0 => (S.lowered.inputs _ _ _ hb h0).2.2.1 _ hm) v
  refine ⟨{ A' with }, Env.get_set_eq hbound, hrest, ?_, hblk, hp, he⟩
  simp [single, tK, tstep, traced, waitsK, step, hblk, hp, he]

private theorem agree_forget {u : CoreE.Ctx} {gam : Array (Option Atom)} (a : Agree u gam vs)
    (ks : List VarId) : Agree u (forget gam ks) vs := by
  intro y hy b hb
  rw [forget, Array.getElem?_map] at hb
  obtain ⟨val, he, hv⟩ := Option.map_eq_some_iff.mp hb
  apply a y hy b
  rw [he]
  match val with
  | none => contradiction
  | some (.lit _) => exact congrArg some hv
  | some (.var z) =>
    by_cases hz : z ∈ ks
    · simp [hz] at hv
    · simpa [hz] using hv

private theorem error_rel {r : UInt32}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (hr : st.status = .run)
    (code : CodeAt cx ke T W st.store { c with ctl := .exec (.ask r) l [.lit (.loc l)] } fr) :
    SimRel cx ke T W eid ({ st with ctl := .exec (.ask r) [{ v := .site }] }, tr)
      (single fr st.store tr) := by
  refine ⟨rfl, hr, rfl, fun _ => ⟨{ c with ctl := .exec (.ask r) l [.lit (.loc l)] },
    fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with kont := by simpa only [KontOk, hc, Match.ctx] using A.kont }
          code := code
          ctl := ⟨rfl, LRel.cons ⟨rfl, (fun _ ht => by cases ht), fun _ hz => by cases hz⟩ LRel.nil⟩
          wellScoped := by intro _ he; cases he
          todo := fun _ _ e => by cases e
          ctlTags := by intro ev hev t ht; simp [Ctl.evs] at hev; subst hev; cases ht }

private theorem ret_rel {ev : EV} {gam : Array (Option Atom)}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (hr : st.status = .run)
    (hv : VAgree (Match.ctx σ st c fr) ev (.var x)) (ht : ev.Below st.tags)
    (hg : Agree (Match.ctx σ st c fr) gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam } fr) :
    SimRel cx ke T W eid ({ st with ctl := .ret [ev], store }, tr) (single fr store tr) := by
  refine ⟨rfl, hr, rfl, fun _ => ⟨{ c with ctl := .ret [.var x], gam }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with agree := hg, kont := by simpa only [KontOk, hc, Match.ctx] using A.kont }
          code := code
          ctl := LRel.cons hv LRel.nil
          wellScoped := by intro _ he; cases he
          todo := fun _ _ e => by cases e
          ctlTags := by simpa only [Ctl.evs, List.forall_mem_singleton] using ht }

private theorem plain {gam : Array (Option Atom)}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (hr : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v)
    (hg : Agree (Match.ctx σ st c fr) gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam } fr) :
    SimRel cx ke T W eid ({ st with ctl := .ret [{ v }], store }, tr) (single fr store tr) := by
  refine ret_rel A hc hr ⟨hv, (fun _ ht => by cases ht), ?_⟩ (fun _ ht => by cases ht) hg code
  intro z hz held
  cases hz
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp held
  exact absurd (mem_live_held (List.mem_map.mpr ⟨a, ha, beq_iff_eq.mp he⟩)) hx

/- The new holding is either appended or put in the position of the operand.
In both cases every other holding comes from the old list. -/
private theorem keep_held {he : List HoldE} {hs : List (Nat × VarId)}
    (A : Agrees cx ke T W eid σ st c fr vs) (hx : x ∉ c.live)
    (rel : LRel (HoldRel (renameAt σ st.tags x)) he hs)
    (old : ∀ a ∈ he, a.tag = st.tags ∨ a ∈ st.held) :
    Keeps (Match.ctx σ st c fr) ⟨renameAt σ st.tags x, he, hs, st.env, fr.env⟩ c.live st.tags vs := by
  refine ⟨?_, fun _ _ => rfl, fun y _ ev hy t => A.envTags y.toNat ev t hy⟩
  intro ev b live below hv
  refine ⟨hv.1, ?_, ?_⟩
  · intro t ht hm
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ he, a.tag = t := by simpa using hm
    have ne := Nat.ne_of_lt (below a.tag ht)
    have ha' := (old a ha).resolve_left ne
    have hvar := hv.2.1 _ ht (List.any_eq_true.mpr ⟨a, ha', by simp⟩)
    simpa only [renameAt, ne, ite_false, Match.ctx] using hvar
  · intro z hz hm
    obtain ⟨a, ha, heq⟩ := rel.any_var hm
    have ha' : a ∈ st.held := by
      rcases old a ha with e | e
      · simp [renameAt, e] at heq
        exact absurd (heq ▸ live z hz : x ∈ c.live) hx
      · exact e
    have ne := Nat.ne_of_lt (A.tags a ha')
    simp only [renameAt, ne, ite_false] at heq
    have held := A.held.any_tag (t := a.tag) (List.any_eq_true.mpr ⟨a, ha', by simp⟩)
    obtain ⟨t, ht, eq, ht'⟩ := hv.2.2 z hz (heq ▸ held)
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ st.held, u.tag = t := by simpa [Match.ctx] using ht'
    have eqt := A.distinct u hu a ha' (eq.trans heq.symm)
    exact ⟨a.tag, eqt ▸ ht, by simpa only [Match.ctx, renameAt, ne, ite_false] using heq,
      List.any_eq_true.mpr ⟨a, ha, by simp⟩⟩

private theorem held_result {ty : TyId} {level : Nat} {rem he : List HoldE} {hs : List (Nat × VarId)}
    {tokens : List UInt64} {gam : Array (Option Atom)}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v) (ht : T x = ty)
    (sub : rem.Sublist st.held) (perm : he.Perm (⟨level, st.tags, v, ty⟩ :: rem))
    (rel : LRel (HoldRel (renameAt σ st.tags x)) he hs)
    (ledger : tokens.Perm (he.flatMap (·.val.tokens)))
    (hg : ∀ u, Agree u c.gam vs → Agree u gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam, held := hs } { fr with held := tokens }) :
    SimRel cx ke T W eid
      ({ st with ctl := .ret [{ v, tag := some st.tags }], store, held := he, tags := st.tags + 1 }, tr)
      (single { fr with held := tokens } store tr) := by
  let fresh : HoldE := ⟨level, st.tags, v, ty⟩
  have src (a : HoldE) (ha : a ∈ he) : a = fresh ∨ a ∈ st.held :=
    (List.mem_cons.mp (perm.mem_iff.mp ha)).imp_right (fun h => sub.subset h)
  have old (a : HoldE) (ha : a ∈ st.held) : renameAt σ st.tags x a.tag = σ a.tag :=
    ite_eq_right (Nat.ne_of_lt (A.tags a ha))
  have new : renameAt σ st.tags x st.tags = x := ite_eq_left rfl
  have ne (a : HoldE) (ha : a ∈ st.held) : σ a.tag ≠ x := by
    intro e
    apply hx
    apply mem_live_held
    rw [← A.held.vars, ← e]
    exact List.mem_map_of_mem (List.mem_map_of_mem ha)
  have keep := keep_held A hx rel (fun a ha => (src a ha).imp_left (fun e => congrArg HoldE.tag e))
  have A' : Agrees cx ke T W eid (renameAt σ st.tags x) { st with held := he, tags := st.tags + 1 }
      { c with held := hs } { fr with held := tokens } vs := by
    refine { A with
      agree := Agree.keep keep A.agree (fun _ h => h) (fun _ _ _ h => mem_live_gam h)
      held := rel
      distinct := ?_
      unique := (perm.map HoldE.tag).symm.nodup ?_
      vals := ?_
      ledger := ledger
      tags := ?_
      envTags := fun y ev t hy h => Nat.lt_succ_of_lt (A.envTags y ev t hy h)
      kontTags := fun f hf ev hev t h => Nat.lt_succ_of_lt (A.kontTags f hf ev hev t h)
      kont := ?_ }
    · intro a ha b hb
      rcases src a ha with rfl | ha <;> rcases src b hb with rfl | hb
      · exact fun _ => rfl
      · simp [fresh, new, old b hb, (ne b hb).symm]
      · simp [fresh, new, old a ha, ne a ha]
      · rw [old a ha, old b hb]; exact A.distinct a ha b hb
    · refine List.nodup_cons.mpr ⟨?_, A.unique.sublist (sub.map _)⟩
      rintro hmem
      obtain ⟨a, ha, e⟩ := List.mem_map.mp hmem
      exact Nat.ne_of_lt (A.tags a (sub.subset ha)) e
    · intro a ha
      rcases src a ha with rfl | ha
      · simpa only [fresh, new] using And.intro hv ht
      · rw [old a ha]; exact A.vals a ha
    · intro a ha
      rcases src a ha with rfl | ha
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (A.tags a ha)
    · have k := A.kont
      simp only [KontOk, hc] at k ⊢
      obtain ⟨vf, hvf, kr⟩ := k
      exact ⟨vf, hvf, KontRel.keep keep kr (fun _ hz => mem_live_sk hz) hvf A.kontTags⟩
  refine ret_rel A' hc run ⟨hv, ?_, ?_⟩ ?_ (hg _ A'.agree) code
  · intro t e _; cases e; exact congrArg Atom.var new.symm
  · intro z e _; cases e
    exact ⟨st.tags, rfl, new, List.any_eq_true.mpr ⟨fresh, perm.mem_iff.mpr (by simp [fresh]), by simp [fresh]⟩⟩
  · intro t e; cases e; exact Nat.lt_succ_self _

private theorem snoc_rel {α β : Type} {R : α → β → Prop} {us : List α} {ws : List β} {a : α} {b : β}
    (rel : LRel R us ws) (last : R a b) : LRel R (us ++ [a]) (ws ++ [b]) := by
  induction rel with
  | nil => exact .cons last .nil
  | cons h _ ih => exact .cons h ih

private theorem acquired {ty : TyId} {rem : List HoldE} {hs : List (Nat × VarId)}
    {tokens : List UInt64} {gam : Array (Option Atom)}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v) (ht : T x = ty)
    (sub : rem.Sublist st.held) (rel : LRel (HoldRel σ) rem hs) (ledger : tokens.Perm (rem.flatMap (·.val.tokens)))
    (hg : ∀ u, Agree u c.gam vs → Agree u gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam, held := hs ++ [(c.lvl, x)] }
      { fr with held := tokens ++ v.tokens }) :
    let res := acquire { st with store, held := rem } v ty
    SimRel cx ke T W eid ({ res.1 with ctl := .ret [res.2] }, tr) (single { fr with held := tokens ++ v.tokens } store tr) := by
  let a : HoldE := ⟨depth st.kont, st.tags, v, ty⟩
  refine held_result (st := st) (he := rem ++ [a]) (rem := rem) (level := a.level) A hc run hx hv ht sub
    List.perm_append_comm ?_ ?_ hg code
  · refine snoc_rel (rel.imp ?_) ⟨A.depth, ite_eq_left rfl⟩
    intro u hu b _ h
    exact ⟨h.1, (ite_eq_right (Nat.ne_of_lt (A.tags u (sub.subset hu)))).trans h.2⟩
  · simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, a]
      using ledger.append_right v.tokens

private theorem split_tag {held : List HoldE} {a : HoldE} (ha : a ∈ held)
    (hu : (held.map HoldE.tag).Nodup) : held.Perm (a :: held.filter (·.tag != a.tag)) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  have hp : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
  have hn := (List.nodup_cons.mp ((hp.map HoldE.tag).nodup hu)).1
  have hf : (l ++ r).filter (·.tag != a.tag) = l ++ r := by
    refine List.filter_eq_self.mpr fun b hb => bne_iff_ne.mpr fun e => ?_
    exact hn (List.mem_map.mpr ⟨b, hb, e⟩)
  rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), ← List.filter_append, hf]
  exact hp

private theorem args_written (hc : c.ctl = .exec o l as) (hx : x ∉ c.live)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) args as) (v : Value) :
    LRel (VAgree (Match.ctx σ st c (written fr x v))) args as := by
  refine ha.imp fun ev _ a hm h => ⟨?_, h.2⟩
  change evalAtom (Env.bind fr.env [x] [v]) a = _
  rw [evalAtom_bind_not_mem]
  · exact h.1
  rintro z rfl hz
  obtain rfl := List.mem_singleton.mp hz
  apply hx
  rw [Cfg.live, List.mem_eraseDups, hc]
  exact List.mem_append_right _ (mem_atomVars.mpr hm)

/-- Full and an owning view change the type and tag of an operand's holding,
but preserve its position, level and object tokens. -/
private theorem moved {ty : TyId} {a : Atom} {ev : EV}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v) (ht : T x = ty)
    (ha : VAgree (Match.ctx σ st c fr) ev a) (tokens : v.tokens = ev.v.tokens)
    (code : CodeAt cx ke T W st.store { c with
      ctl := .ret [.var x], held := fullHeld c.held x a, gam := forget c.gam (movedVars c.held [a]) } fr) :
    SimRel cx ke T W eid
      ((match heldTag st.held ev with
        | some t => { st with
            ctl := .ret [{ v, tag := some st.tags }], tags := st.tags + 1
            held := rerecord st.held t st.tags v fun _ => ty }
        | none => { st with ctl := .ret [{ v }] }), tr)
      (single fr st.store tr) := by
  split
  next t h =>
    obtain ⟨htag, hh⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ st.held, b.tag = t := by simpa using hh
    have eq : a = .var (σ b.tag) := ha.2.1 _ htag hh
    subst a
    have val : ev.v = b.val := Option.some.inj (ha.1.symm.trans (A.vals b hb).1)
    have rel := (p02 σ st.held c.held b.tag st.tags v (fun _ => ty) (σ b.tag) x A.held A.distinct
      hh rfl A.tags (fun hm => hx (mem_live_held hm))).1
    have hp := split_tag hb A.unique
    have pm : (rerecord st.held b.tag st.tags v (fun _ => ty)).Perm
        (⟨b.level, st.tags, v, ty⟩ :: st.held.filter (·.tag != b.tag)) := by
      unfold rerecord
      apply (hp.map _).trans
      rw [List.map_cons, ite_eq_left (by simp)]
      apply List.Perm.cons
      have eq := List.map_congr_left (l := st.held.filter (·.tag != b.tag))
        (f := fun u => if u.tag == b.tag then { u with tag := st.tags, val := v, ty } else u)
        (g := id) (fun u hu => ite_eq_right (by simpa using (List.mem_filter.mp hu).2))
      rw [eq, List.map_id]
    refine held_result (tokens := fr.held) A hc run hx hv ht List.filter_sublist pm rel ?_
      (fun _ ag => agree_forget ag _) code
    apply A.ledger.trans
    apply (hp.flatMap_right (·.val.tokens)).trans
    apply List.Perm.trans _ (pm.flatMap_right (·.val.tokens)).symm
    simp only [List.flatMap_cons, tokens, val]
    exact .refl _
  next h =>
    have same : fullHeld c.held x a = c.held := by
      cases a with
      | lit => rfl
      | var y =>
        have hn : ¬ c.held.any (·.2 == y) = true := by
          intro hm
          obtain ⟨t, ht, _, hh⟩ := ha.2.2 _ rfl hm
          have : heldTag st.held ev = some t := Option.filter_eq_some_iff.mpr ⟨ht, hh⟩
          rw [h] at this; cases this
        unfold fullHeld refineS
        conv => rhs; rw [← List.map_id (l := c.held)]
        exact List.map_congr_left fun b hb => by
          have ne : b.2 ≠ y := fun e => hn (List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr e⟩)
          simp [ne]
    rw [same] at code
    exact plain A hc run hx hv (agree_forget A.agree _) code

private theorem case_step {p : Program} {a : Atom} {arms : Array Arm} {arm : Arm}
    {payload : List Value} {f : CoreK.Frame}
    (hb : fr.blk p = blk) (endpc : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .case a arms) (hv : evalAtom fr.env a = some v)
    (ht : caseTag v = some (arm.tag, payload)) (hf : findArm arms arm.tag = some arm)
    (ha : takeArm p fr arm payload [] = .ok f) :
    tK p h (single fr store tr) = single f store tr := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp endpc
  simp [single, tK, tstep, traced, eventK, waitsK, step, hb, hn, execEdge, hed, hv, ht, hf, ha]

private theorem inst_vars {env : Env} {vals : List Value} (ha : evalAtoms env as = some vals) (pr : Pre) :
    ((pr.inst as.toArray).vars.all fun z => (env.get z).isSome) = true := by
  let atom : PArg → Atom
    | .arg i => as.toArray[i]?.getD (.lit .none)
    | .lit lit => .lit lit
  have bound (a : PArg) (z : VarId) (eq : atom a = .var z) : (env.get z).isSome = true := by
    cases a with
    | lit => cases eq
    | arg i =>
      obtain ⟨len, eval⟩ := evalAtoms_spec ha
      by_cases hi : i < as.length
      · simp [atom, hi] at eq
        have e := eval i hi (by omega)
        rw [eq] at e
        exact Option.isSome_iff_exists.mpr ⟨_, e⟩
      · simp [atom, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at eq
  apply List.all_eq_true.mpr
  intro z hz
  rw [Fact.mem_vars] at hz
  simp only [Pre.inst, List.toList_toArray, List.mem_map] at hz
  rcases hz with ⟨leaf, _, e⟩ | ⟨s, ls, ⟨leaf, _, e⟩, hm⟩
  · cases leaf with
    | read => cases e
    | val a =>
      change CArg.ofAtom (atom a) = .var z at e
      cases he : atom a <;> rw [he] at e <;> cases e
      exact bound a z he
  · cases leaf with
    | val a =>
      change CArg.ofAtom (atom a) = .read s ls at e
      cases he : atom a <;> rw [he] at e <;> cases e
    | read s' locs =>
      change CArg.read s' (locs.map atom).toArray = .read s ls at e
      cases e
      rw [List.toList_toArray] at hm
      obtain ⟨a, _, eq⟩ := List.mem_map.mp hm
      exact bound a z eq

private def branch (tag : String) (b : BlockId) : Arm :=
  { tag, binds := #[], target := { block := b, args := #[] } }

private def enterBlock (fr : CoreK.Frame) (b : BlockId) : CoreK.Frame :=
  { fr with block := b.toNat, pc := 0 }

private theorem branch_step {arms : Array Arm} {tag : String} {b : BlockId} {dest : Block}
    (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hb : fr.blk (kprog cx es) = blk) (endpc : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .case (.var x) arms) (hv : evalAtom fr.env (.var x) = some v)
    (ht : caseTag v = some (tag, [])) (hf : findArm arms tag = some (branch tag b))
    (hd : ke.blocks[b.toNat]? = some dest) :
    tK (kprog cx es) h (single fr store tr) = single (enterBlock fr b) store tr := by
  refine case_step (arm := branch tag b) hb endpc hed hv ht hf ?_
  simp [takeArm, goto, branch, Program.entry, A.entry, S.entry, hd, evalAtoms, Env.bind_nil_right, enterBlock]

private def checksFor (as : List Atom) (pres : List Pre) : List (Fact × String) :=
  (pres.map fun pr => (pr.inst as.toArray, pr.fault)).filter (!·.1.ground)

private def firstFailure (cx : LCx) (st : State) (args : List EV) (pres : List Pre) : Option Pre :=
  pres.find? fun pr => !pr.holds cx.sig st.store (args.map EV.v)

/-- A true check continues with the same operands, even when its destination
is reused by another check. A false one reaches the first failing request. -/
private theorem checks (S : Setting cx ke T W eid es h)
    (run : st.status = .run) (hc : c.ctl = .exec o l as) (pres : List Pre)
    (A : Agrees cx ke T W eid σ st c fr vs) (ha : LRel (VAgree (Match.ctx σ st c fr)) args as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c (checksFor as pres) (blk.stmts.toList.drop fr.pc) blk.edge)
    (bad : ∀ pr, firstFailure cx st args pres = some pr → dst = (raise cx.p st pr, tr))
    (good : firstFailure cx st args pres = none → ∀ f b,
      Agrees cx ke T W eid σ st c f vs → LRel (VAgree (Match.ctx σ st c f)) args as →
      ke.blocks[f.block]? = some b → OpImpl cx ke T W c [] (b.stmts.toList.drop f.pc) b.edge →
      Follows cx ke T W eid es h dst (single f st.store tr)) :
    Follows cx ke T W eid es h dst (single fr st.store tr) := by
  induction pres generalizing fr blk with
  | nil => exact good rfl fr blk A ha hb hi
  | cons pr ps ih =>
    let fact := pr.inst as.toArray
    let val := pr.holds cx.sig st.store (args.map EV.v)
    have ev : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
    have test : fact.test (kprog cx es) st.store fr.env = val :=
      Pre.test_inst (as := as.toArray) (by simpa using ev) pr _ _
    have tail (ok : val = true) : firstFailure cx st args (pr :: ps) = firstFailure cx st args ps := by
      simp [firstFailure, show pr.holds _ _ _ = true from ok]
    simp only [checksFor, List.map_cons, List.filter_cons] at hi
    change OpImpl _ _ _ _ _ (if (!fact.ground) = true then (fact, pr.fault) :: checksFor as ps
      else checksFor as ps) _ _ at hi
    split at hi
    next notGround =>
      generalize hss : blk.stmts.toList.drop fr.pc = ss, hedge : blk.edge = ed at hi
      cases hi with
      | @check _ _ _ _ _ _ _ r ok yes no dest hc' hfail _ _ fresh _ hy _ rest _ hn =>
        rw [hc] at hc'
        cases hc'
        obtain ⟨err, he, impl⟩ := S.lowered.blocks _ _ hn
        obtain ⟨A1, hv, hend, hs, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss fresh (.bool val)
        let f := written fr ok (.bool val)
        have step1 : tK (kprog cx es) h (single fr st.store tr) = single f st.store tr := by
          rw [hs]
          have vars : (fact.vars.all fun z => (fr.env.get z).isSome) = true := inst_vars ev pr
          simp [eventK, hblk, hp, hq, execStmt, vars, test, f, written, single]
        refine prepend step1 (Or.inl rfl) ?_
        cases hvb : val with
        | false =>
          have step2 : tK (kprog cx es) h (single f st.store tr) = single (enterBlock f no) st.store tr :=
            branch_step (tag := "false") S A1 hblk hend hedge hv (by simp [hvb, caseTag]) rfl he
          have fail : firstFailure cx st args (pr :: ps) = some pr := by
            simp [firstFailure, show pr.holds _ _ _ = false from hvb]
          apply one
          rw [step2, bad pr fail, raise, hfail]
          exact error_rel (fr := enterBlock f no) { A1 with } hc run (Or.inl ⟨err, he, impl⟩)
        | true =>
          have step2 : tK (kprog cx es) h (single f st.store tr) = single (enterBlock f yes) st.store tr :=
            branch_step (tag := "true") S A1 hblk hend hedge hv (by simp [hvb, caseTag]) rfl hy
          rw [tail hvb] at bad good
          refine prepend step2 (Or.inl rfl) ?_
          exact ih { A1 with } (args_written hc fresh ha (.bool val)) hy rest bad good
    next ground =>
      have ok : val = true := test.symm.trans (Fact.ground_holds (by simpa using ground) _ _ _)
      rw [tail ok] at bad good
      exact ih A ha hb hi bad good

variable {s : UInt32} {sto : Storage}

/-- Storage preconditions see only locators. For swapIn the last value
is the new content, included in Core-E's arguments but absent in Core-K's. -/
private theorem locator_test {p : Program} {pr : Pre} {vals : List Value}
    (ok : p.preOk sto.locators pr = true) (len : vals.length = sto.locators.size + 1) :
    pr.holds p store vals.dropLast = pr.holds p store vals := by
  let arg (vs : List Value) : PArg → Option Value
    | .arg i => vs[i]?
    | .lit lit => lit.value
  let leaf (vs : List Value) : PLeaf → Option Value
    | .val a => arg vs a
    | .read name ls => (ls.mapM (arg vs)).bind (p.readSlot store name)
  have same (a : PArg) (k : Kind) (ha : p.pargOk sto.locators k a = true) :
      arg vals.dropLast a = arg vals a := by
    cases a with
    | lit => rfl
    | arg i =>
      have hi : i < sto.locators.size := by
        apply Nat.lt_of_not_ge
        intro ge
        simp [Program.pargOk, Array.getElem?_eq_none ge] at ha
      simp [arg, len, hi]
  have hok (a : PLeaf) (ha : a ∈ pr.args) : ∃ k, p.leafOk sto.locators k a = true := by
    unfold Program.preOk at ok
    split at ok
    · split at ok
      next b heq =>
        simp [heq] at ha
        exact ⟨.bool, ha.symm ▸ ok⟩
      next => contradiction
    · split at ok
      next q _ =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
        rw [← List.map_snd_zip (Nat.le_of_eq ok.1.2.symm)] at ha
        obtain ⟨⟨k,b⟩, hm, rfl⟩ := List.mem_map.mp ha
        exact ⟨k, ok.2 _ hm⟩
      next => contradiction
  have map : pr.args.mapM (leaf vals.dropLast) = pr.args.mapM (leaf vals) := by
    apply CoreK.mapM_congr
    intro a ha
    obtain ⟨k, hk⟩ := hok a ha
    cases a with
    | val a => exact same a k hk
    | read name ls =>
      simp only [Program.leafOk] at hk
      split at hk
      next family _ =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
        apply congrArg (fun ws : Option (List Value) => ws.bind (p.readSlot store name))
        apply CoreK.mapM_congr
        intro a ha
        have le : ls.length ≤ family.locators.toList.length := by simp [hk.1.2]
        rw [← List.map_fst_zip le] at ha
        obtain ⟨⟨b,t⟩, hm, rfl⟩ := List.mem_map.mp ha
        exact same b (p.kindOf t) (hk.2 _ hm)
      next => contradiction
  unfold Pre.holds
  change (match pr.args.mapM (leaf vals.dropLast) with
    | some ws => predHolds pr.check ws
    | none => false) = _
  rw [map]
  rfl

private theorem swap_pres (S : Setting cx ke T W eid es h)
    (hs : cx.sig.storages[s.toNat]? = some sto) (len : args.length = sto.locators.size + 1)
    (passed : firstFailure cx st args sto.pres = none) :
    sto.pres.all (·.holds (kprog cx es) st.store (args.dropLast.map EV.v)) = true := by
  have sig := S.sigma
  simp only [checkSigma, Except.bind_unit_ok, req_ok] at sig
  obtain ⟨_, _, _, _, rows, _⟩ := sig
  have row := forIdx_ok rows s.toNat (Array.getElem?_eq_some_iff.mp hs).choose
  simp only [Except.bind_unit_ok, req_ok, hs, Option.getD_some] at row
  change sto.pres.all (·.holds cx.sig st.store (args.dropLast.map EV.v)) = true
  apply List.all_eq_true.mpr
  intro pr hp
  rw [List.map_dropLast, locator_test (List.all_eq_true.mp row.2 pr hp) (by simpa using len)]
  simpa using List.find?_eq_none.mp passed pr hp

private theorem last_arg {u : CoreE.Ctx} {a : Atom} (ha : LRel (VAgree u) args as)
    (hl : as.getLast? = some a) :
    ∃ ev, args.getLast? = some ev ∧ VAgree u ev a ∧ LRel (VAgree u) args.dropLast as.dropLast := by
  induction ha with
  | nil => contradiction
  | @cons v b vs bs hv tail ih =>
    cases tail with
    | nil =>
      cases hl
      exact ⟨v, rfl, hv, .nil⟩
    | cons h t =>
      obtain ⟨ev, he, ha, hd⟩ := ih hl
      exact ⟨ev, he, ha, .cons hv hd⟩

private theorem full_arm {arm : Arm} {bad : BlockId} {ty : TyId}
    (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hb : ke.blocks[fr.block]? = some blk) (endpc : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .case (.var x) #[branch "Empty" bad, arm]) (hv : evalAtom fr.env (.var x) = some (.full v))
    (ha : ArmTo ke T W c.live arm "Full" [ty] fun ps => { c with ctl := .ret (ps.map .var) }) :
    SimRel cx ke T W eid ({ st with ctl := .ret [{ v }] }, tr)
      (tK (kprog cx es) h (single fr st.store tr)) := by
  obtain ⟨zs, ps, tag, binds, argv, lz, lp, _, hz, hy, _, _, ⟨dest, hd, hps⟩, hw⟩ := ha
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp lz
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp lp
  obtain ⟨b, hb', impl⟩ := S.lowered.blocks _ _ hw
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hm : arm.binds ∈ blk.edge.armBinds.toList := by simp [hed, Edge.armBinds]
  have htarget : arm.target ∈ blk.edge.targets.toList := by simp [hed, Edge.targets]
  have hym : (y, T y) ∈ dest.params.toList := by simp [hps]
  have hzv : z.toNat < fr.env.size := by
    rw [A.envSize]
    exact (S.lowered.binds _ _ hb).2.2 _ hm _ (by simp [binds])
  have hyv : y.toNat < (Env.bind fr.env [z] [v]).size := by
    simp only [Env.size_bind, A.envSize]
    exact (S.lowered.binds _ _ hd).1 _ hym
  have Az := bind_var A hc (hz z (by simp))
    (fun _ h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hm _ (by simp [binds])) v
  have Ay := bind_var Az hc (hy y (by simp)) (by
    intro b0 h0
    have ne := (S.lowered.inputs _ _ _ hb h0).1 _ htarget
    exact (S.lowered.inputs _ _ _ hd h0).2.1 (fun e => ne (UInt32.toNat_inj.mp e)) _ hym) v
  let f : CoreK.Frame := { fr with
    block := arm.target.block.toNat, pc := 0, env := Env.bind (Env.bind fr.env [z] [v]) [y] [v] }
  have take : takeArm (kprog cx es) fr arm [v] [] = .ok f := by
    simp [takeArm, goto, Program.entry, A.entry, S.entry, hd, hps, binds, argv, evalAtoms,
      evalAtom, Env.bind_one, Env.get_set_eq hzv, f]
  have find : findArm #[branch "Empty" bad, arm] arm.tag = some arm := by
    cases arm
    simp only at tag
    subst tag
    rfl
  rw [case_step hblk endpc hed hv (by simp [caseTag, tag]) find take]
  exact plain (fr := f) { Ay with } hc run (hy y (by simp)) (Env.get_set_eq hyv) Ay.agree
    (Or.inl ⟨b, hb', impl⟩)

private theorem pres_hold (es : Array Entry) (passed : firstFailure cx st args sto.pres = none) :
    sto.pres.all (·.holds (kprog cx es) st.store (args.map EV.v)) = true := by
  change sto.pres.all (·.holds cx.sig st.store (args.map EV.v)) = true
  simpa [firstFailure] using passed

private theorem load_step {k : String} {r : UInt32} {bad : BlockId} {arm : Arm}
    (S : Setting cx ke T W eid es h) (run : st.status = .run) (he : st.ctl = .exec (.load s) args)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.load s) l as)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) args as) (pass : failedPre cx.p st (.load s) args = none)
    (hb : ke.blocks[fr.block]? = some blk)
    (hss : blk.stmts.toList.drop fr.pc = [.load x (slotTy cx.sig s) (opRef sto.name s) as.toArray])
    (hed : blk.edge = .case (.var x) #[branch "Empty" bad, arm])
    (hs : cx.sig.storages[s.toNat]? = some sto) (empty : sto.empty = some k) (fail : cx.p.failOf k = some r)
    (hx : x ∉ c.live) (har : ArmTo ke T W c.live arm "Full" [sto.content] fun ps => { c with ctl := .ret (ps.map .var) })
    (hw : W bad.toNat = some { c with ctl := .exec (.ask r) l [.lit (.loc l)] }) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  let old := oldAt st.store (slotKey s args)
  let f := written fr x old
  let tr' := tr ++ [.load s (args.map EV.v) old]
  have hsE : cx.p.sigma.storages[s.toNat]? = some sto := hs
  have hsK : (kprog cx es).storages[s.toNat]? = some sto := hs
  have ok := pres_hold es (cx := cx) (st := st) (args := args) (sto := sto)
    (by simpa [failedPre, hsE, firstFailure, LCx.sig] using pass)
  have ev : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
  obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx old
  have load : tK (kprog cx es) h (single fr st.store tr) = single f st.store tr' := by
    rw [step]
    simp [eventK, hblk, hp, hq, opRef, execStmt, hsK, ev, ok, single, written, f, tr', old, slotKey, oldAt]
    rfl
  rw [show tE cx.p cx.e h (st, tr) = (execE cx.p cx.e st (h tr') (.load s) args, tr') by
    simp [tE, tstep, traced, eventE, waitsE, stepE, run, he, pass, tr', old]]
  change evalAtom f.env (.var x) = some (oldAt st.store (slotKey s args)) at hv
  simp only [execE, hsE, Option.bind_some, empty, fail]
  cases read : st.store[slotKey s args]? with
  | none =>
    simp only [oldAt, read] at hv
    obtain ⟨err, herr, impl⟩ := S.lowered.blocks _ _ hw
    refine prepend load (Or.inr (Prod.ext run.symm rfl)) (one ?_)
    rw [branch_step (fr := f) (tag := "Empty") S A1 hblk hend hed hv rfl rfl herr]
    exact error_rel (fr := enterBlock f bad) { A1 with } hc run (Or.inl ⟨err, herr, impl⟩)
  | some w =>
    simp only [oldAt, read] at hv
    exact prepend load (Or.inr (Prod.ext run.symm rfl)) (one (full_arm S A1 hc run hb hend hed hv har))

private theorem owns_kprog (cx : LCx) (es : Array Entry) (ty : TyId) :
    (kprog cx es).owns ty = cx.sig.owns ty := by
  have chain (k : Nat) (name : String) :
      Program.chain.go (kprog cx es) k name = Program.chain.go cx.sig k name := by
    induction k generalizing name with
    | zero => rfl
    | succ n ih => simp only [Program.chain.go, funext ih]; rfl
  simp only [Program.owns, Program.chain, chain]
  rfl

private theorem swap_out_step {rest : List Stmt}
    (S : Setting cx ke T W eid es h) (run : st.status = .run) (he : st.ctl = .exec (.swapOut s) args)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.swapOut s) l as)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) args as) (pass : failedPre cx.p st (.swapOut s) args = none)
    (hb : ke.blocks[fr.block]? = some blk)
    (hss : blk.stmts.toList.drop fr.pc = .swap x (slotTy cx.sig s) (opRef sto.name s) as.toArray none :: rest)
    (hs : cx.sig.storages[s.toNat]? = some sto) (hx : x ∉ c.live) (ht : T x = slotTy cx.sig s)
    (next : Impl cx ke T W { c with
      ctl := .ret [.var x], held := if cx.sig.owns sto.content then c.held ++ [(c.lvl, x)] else c.held } rest blk.edge) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  let old := oldAt st.store (slotKey s args)
  let f := written fr x old
  let tr' := tr ++ [.swap s (args.map EV.v) none old]
  let store' := st.store.erase (slotKey s args)
  have hsE : cx.p.sigma.storages[s.toNat]? = some sto := hs
  have hsK : (kprog cx es).storages[s.toNat]? = some sto := hs
  have ok := pres_hold es (cx := cx) (st := st) (args := args) (sto := sto)
    (by simpa [failedPre, hsE, firstFailure, LCx.sig] using pass)
  have ev : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
  obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx old
  have swap : tK (kprog cx es) h (single fr st.store tr) = single
      { f with held := if cx.sig.owns sto.content then fr.held ++ old.tokens else fr.held } store' tr' := by
    rw [step]
    simp [eventK, hblk, hp, hq, opRef, execStmt, hsK, ev, ok, single, written, f, tr', store', old, slotKey, oldAt,
      owns_kprog]
    exact ⟨rfl, rfl⟩
  apply one
  rw [swap, show tE cx.p cx.e h (st, tr) = (execE cx.p cx.e st (h tr') (.swapOut s) args, tr') by
    simp [tE, tstep, traced, eventE, waitsE, stepE, run, he, pass, tr', old]]
  simp only [execE, hsE]
  change Agrees cx ke T W eid σ st c f vs at A1
  have own : cx.p.sigma.owns sto.content = cx.sig.owns sto.content := rfl
  rw [own]
  rw [← hend] at next
  split <;> rename_i ho <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at next ⊢
  · exact acquired (st := st) (store := store') A1 hc run hx hv ht (.refl _) A1.held A1.ledger
      (fun _ ag => ag) (Or.inl ⟨blk, hb, next⟩)
  · exact plain A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)

private theorem swap_in_step {rest : List Stmt} {a : Atom}
    (S : Setting cx ke T W eid es h) (run : st.status = .run) (he : st.ctl = .exec (.swapIn s) args)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.swapIn s) l as)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) args as) (pass : failedPre cx.p st (.swapIn s) args = none)
    (hb : ke.blocks[fr.block]? = some blk)
    (hss : blk.stmts.toList.drop fr.pc =
      .swap x (slotTy cx.sig s) (opRef sto.name s) as.dropLast.toArray (some a) :: rest)
    (hs : cx.sig.storages[s.toNat]? = some sto) (last : as.getLast? = some a)
    (held : cx.sig.owns sto.content = true → heldVar c.held a = true)
    (hx : x ∉ c.live) (ht : T x = slotTy cx.sig s)
    (next : Impl cx ke T W { c with
      ctl := .ret [.var x], gam := forget c.gam (movedVars c.held [a])
      held := if cx.sig.owns sto.content then
        (c.held.filter (·.2 != match (generalizing := false) a with | .var y => y | _ => 0)) ++ [(c.lvl, x)]
        else c.held } rest blk.edge)
    (len : as.length = sto.locators.size + 1) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  obtain ⟨ev, lastE, arg, locs⟩ := last_arg ha last
  let old := oldAt st.store (slotKey s args.dropLast)
  let f := written fr x old
  let tr' := tr ++ [.swap s (args.dropLast.map EV.v) (some ev.v) old]
  let store' := st.store.insert (slotKey s args.dropLast) ev.v
  have hsE : cx.p.sigma.storages[s.toNat]? = some sto := hs
  have hsK : (kprog cx es).storages[s.toNat]? = some sto := hs
  have lenE : args.length = sto.locators.size + 1 := by
    simpa [len] using (evalAtoms_spec (evalAtoms_of_lrel ha)).1
  have ok := swap_pres (st := st) S hs lenE (by simpa [failedPre, hsE, firstFailure, LCx.sig] using pass)
  rw [List.map_dropLast] at ok
  have eval : evalAtoms fr.env as.dropLast = some (args.dropLast.map EV.v) := evalAtoms_of_lrel locs
  have val : evalAtom fr.env a = some ev.v := arg.1
  obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx old
  have swap (ts : List UInt64)
      (take : (if cx.sig.owns sto.content then eraseAll fr.held ev.v.tokens else some fr.held) = some ts) :
      tK (kprog cx es) h (single fr st.store tr) = single
        { f with held := if cx.sig.owns sto.content then ts ++ old.tokens else ts } store' tr' := by
    rw [step]
    simp [eventK, hblk, hp, hq, opRef, execStmt, hsK, eval, val, ok, owns_kprog, take, single, written, f,
      tr', store', old, slotKey, oldAt]
    exact ⟨rfl, rfl⟩
  apply one
  rw [show tE cx.p cx.e h (st, tr) = (execE cx.p cx.e st (h tr') (.swapIn s) args, tr') by
    simp [tE, tstep, traced, eventE, waitsE, stepE, run, he, pass, tr', old, lastE]]
  have own : cx.p.sigma.owns sto.content = cx.sig.owns sto.content := rfl
  simp only [execE, hsE, lastE, own]
  change Agrees cx ke T W eid σ st c f vs at A1
  rw [← hend] at next
  by_cases ho : cx.sig.owns sto.content = true
  · obtain ⟨b, hm, tag, eq⟩ : ∃ b ∈ st.held, ev.tag = some b.tag ∧ a = .var (σ b.tag) := by
      have ha := held ho
      cases a with
      | lit => contradiction
      | var y =>
        obtain ⟨t, tag, eq, hh⟩ := arg.2.2 y rfl ha
        obtain ⟨b, hm, rfl⟩ : ∃ b ∈ st.held, b.tag = t := by simpa [Match.ctx] using hh
        exact ⟨b, hm, tag, congrArg Atom.var eq.symm⟩
    subst a
    have e : ev.v = b.val := Option.some.inj (val.symm.trans (A.vals b hm).1)
    have hp := A.ledger.trans ((split_tag hm A.unique).flatMap_right (·.val.tokens))
    rw [List.flatMap_cons, ← e] at hp
    obtain ⟨ts, take, ledger⟩ := eraseAll_perm hp
    have hh : st.held.any (·.tag == b.tag) = true := List.any_eq_true.mpr ⟨b, hm, by simp⟩
    rw [swap ts (by rw [ite_eq_left ho]; exact take)]
    simp only [ho, ite_true, tag, Option.bind_some, takeTag, hh] at next ⊢
    exact acquired (st := st) (store := store') A1 hc run hx hv ht List.filter_sublist
      (takeTag_rel A.held A.distinct hh) ledger (fun _ ag => agree_forget ag _) (Or.inl ⟨blk, hb, next⟩)
  · rw [swap fr.held (ite_eq_right ho)]
    simp only [ho] at next ⊢
    exact plain A1 hc run hx hv (agree_forget A1.agree _) (Or.inl ⟨blk, hb, next⟩)

private def slotOrValue : Op → Prop
  | .load _ | .swapIn _ | .swapOut _ | .full _ | .empty _ | .view _ => True
  | _ => False

private theorem execute (S : Setting cx ke T W eid es h) (run : st.status = .run)
    (he : st.ctl = .exec o args) (hc : c.ctl = .exec o l as) (op : slotOrValue o)
    (pass : failedPre cx.p st o args = none)
    (A : Agrees cx ke T W eid σ st c fr vs) (ha : LRel (VAgree (Match.ctx σ st c fr)) args as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c [] (blk.stmts.toList.drop fr.pc) blk.edge) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  generalize hss : blk.stmts.toList.drop fr.pc = ss, hed : blk.edge = ed at hi
  cases hi with
  | load hc' hs empty fail hx _ har _ hw _ =>
    rw [hc] at hc'; cases hc'
    exact load_step S run he A hc ha pass hb hss hed hs empty fail hx har hw
  | swapOut hc' hs hx ht next _ =>
    rw [hc] at hc'; cases hc'; subst ed
    exact swap_out_step S run he A hc ha pass hb hss hs hx ht next
  | swapIn hc' hs last held hx ht next len =>
    rw [hc] at hc'; cases hc'; subst ed
    exact swap_in_step S run he A hc ha pass hb hss hs last held hx ht next len
  | @full _ ty b _ a x _ _ hc' kind hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha with
    | @cons ev _ _ _ arg tail =>
      cases tail
      have val : evalAtom fr.env a = some ev.v := arg.1
      have hk : (kprog cx es).kindOf ty = .opt b := kind
      obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx (.full ev.v)
      have ha' := args_written hc hx (LRel.cons arg LRel.nil) (.full ev.v)
      cases ha' with
      | cons arg' =>
        apply one
        rw [step]
        rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
        simp [eventK, hblk, hp, hq, execStmt, hk, opRef, evalAtoms, val, stepE, run, he, pass]
        rw [← hend] at next
        exact moved A1 hc run hx hv ht arg' rfl (Or.inl ⟨blk, hb, next⟩)
  | @view _ ty _ a x _ _ hc' kind hx ht _ next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha with
    | @cons ev _ _ _ arg tail =>
      cases tail
      have val : evalAtom fr.env a = some ev.v := arg.1
      have hk : (kprog cx es).kindOf ty = .cls := kind
      obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx ev.v
      have ha' := args_written hc hx (LRel.cons arg LRel.nil) ev.v
      cases ha' with
      | cons arg' =>
        apply one
        rw [step]
        rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
        simp [eventK, hblk, hp, hq, execStmt, hk, opRef, evalAtoms, val, stepE, run, he, pass]
        rw [← hend] at next
        simp only [execE, viewCfg, LCx.sig] at next ⊢
        by_cases ho : cx.p.sigma.owns ty = true <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at next ⊢
        · exact moved A1 hc run hx hv ht arg' rfl (Or.inl ⟨blk, hb, next⟩)
        · exact plain A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
  | @empty _ ty b _ x _ _ hc' kind hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha
    have hk : (kprog cx es).kindOf ty = .opt b := kind
    obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx .empty
    apply one
    rw [step]
    rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
    simp [eventK, hblk, hp, hq, execStmt, hk, opRef, evalAtoms, stepE, run, he, pass]
    rw [← hend] at next
    simp only [execE, LCx.sig] at next ⊢
    split <;> rename_i ho <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at next ⊢
    · have rel := acquired (st := st) (store := st.store) (tr := tr) A1 hc run hx hv ht
        (.refl _) A1.held A1.ledger (fun _ ag => ag) (Or.inl ⟨blk, hb, next⟩)
      simp only [Value.tokens, List.append_nil] at rel
      exact rel
    · exact plain A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
  | prim hc' | ask hc' | direct hc' =>
    rw [hc] at hc'
    cases hc'
    contradiction

private theorem impl_exec {ss : List Stmt} {ed : Edge}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .exec o l as) :
    OpImpl cx ke T W c (opChecks cx o as) ss ed := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | op hc' hop => rw [hc] at hc'; cases hc'; exact hop
  | _ => simp_all

theorem p21 : SlotOpGoal := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨⟨stack, store, status⟩, tr'⟩ S
    ⟨htr, hst, hstore, hm⟩ run ⟨o, args, he, pick⟩
  simp only at htr hst hstore hm run he
  subst tr' store status
  have op : slotOrValue o := by
    rcases pick with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> trivial
  obtain ⟨c, fr, hs, matched⟩ := hm run
  subst stack
  rcases matched with ⟨σ, vs, M⟩ | exit
  case inr =>
    obtain ⟨_, _, _, _, _, _, hnext, _⟩ := exit.next
    rw [he] at hnext
    cases hnext
  obtain ⟨l, as, hc, ha⟩ : ∃ l as, c.ctl = .exec o l as ∧
      LRel (VAgree (Match.ctx σ st c fr)) args as := by
    have ctl := M.ctl
    rw [he] at ctl
    cases e : c.ctl with
    | exec o' l as =>
      rw [e] at ctl
      obtain ⟨rfl, ha⟩ := ctl
      exact ⟨l, as, rfl, ha⟩
    | _ => rw [e] at ctl; contradiction
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc]) (by
    intro r l' as' eq
    rw [hc] at eq
    cases eq
    contradiction)
  have hop := impl_exec hi hc
  obtain ⟨pres, chk, fail⟩ : ∃ pres, opChecks cx o as = checksFor as pres ∧
      failedPre cx.p st o args = firstFailure cx st args pres := by
    cases o with
    | load s | swapIn s | swapOut s =>
      exact ⟨((cx.sig.storages[s.toNat]?).map Storage.pres).getD [], rfl, rfl⟩
    | full | empty | view => exact ⟨[], rfl, rfl⟩
    | _ => contradiction
  rw [chk] at hop
  right
  rw [run]
  refine checks S run hc pres M.toAgrees ha hb hop ?_ ?_
  · intro pr bad
    have wait : waitsE cx.p st = false := by
      cases o <;> first | contradiction | simp [waitsE, run, he]
    rw [tE_quiet run (by simp [eventE, run, he, fail, bad]) wait]
    simp [stepE, run, he, fail, bad]
  · intro good f b A ha' hb' hi'
    exact execute S run he hc op (fail.trans good) A ha' hb' hi'

end CoreE.Problems
