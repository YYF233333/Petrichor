/-
Theorem 2, step 3: slot ops (`load`, `swapIn`, `swapOut`) and value ops
(`Full`, `Empty`, `view`).
-/
import CoreE.Proof.Lends
import CoreE.Proof.Join

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event} {blk : Block}
  {o : Op} {l : Loc} {as : List Atom} {args : List EV} {x : VarId} {v : Value}

variable {dst : State × List Event} {store : Store}

private def written (fr : CoreK.Frame) (x : VarId) (v : Value) : CoreK.Frame :=
  { fr with env := Env.bind fr.env [x] [v], pc := fr.pc + 1 }

private theorem statement {q : Stmt} {rest : List Stmt}
    (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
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
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  obtain ⟨hbound, A', _⟩ := bind_result (evs := []) S.lowered A hc hb hm hx v fr.block (fr.pc + 1)
  refine ⟨A', Env.get_set_eq hbound, hrest, ?_, hblk, hp, he⟩
  simp [single, tK, tstep, traced, waitsK, step, hblk, hp, he]

private theorem error_rel {r : UInt32}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (hr : st.status = .run)
    (code : CodeAt cx ke T W st.store { c with ctl := .exec (.ask r) l [.lit (.loc l)] } fr) :
    SimRel cx ke T W eid ({ st with ctl := .exec (.ask r) [{ v := .site }] }, tr)
      (single fr st.store tr) := by
  refine ⟨rfl, hr, rfl, fun _ => ⟨{ c with ctl := .exec (.ask r) l [.lit (.loc l)] },
    fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with kont := by simpa only [KontOk, hc, Match.ctx] using A.kont }
          code := code
          ctl := ⟨rfl, LRel.cons ⟨rfl, (fun _ ht => by cases ht), (fun _ hz => by cases hz), fun _ _ => .inr rfl⟩ LRel.nil⟩
          wellScoped := by intro _ he; cases he
          todo := fun _ _ e => by cases e
          ctlTags := by intro ev hev t ht; simp [Ctl.evs] at hev; subst hev; cases ht }

private theorem ret_rel {ev : EV} {gam : Array (Option Atom)} {loans : Loans}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (hr : st.status = .run)
    (hv : VAgree (Match.ctx σ st c fr) ev (.var x)) (ht : ev.Below st.tags)
    (hg : Agree (Match.ctx σ st c fr) gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam, loans } fr) :
    SimRel cx ke T W eid ({ st with ctl := .ret [ev], store }, tr) (single fr store tr) := by
  refine ⟨rfl, hr, rfl, fun _ => ⟨{ c with ctl := .ret [.var x], gam, loans }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with agree := hg, kont := by simpa only [KontOk, hc, Match.ctx] using A.kont }
          code := code
          ctl := LRel.cons hv LRel.nil
          wellScoped := by intro _ he; cases he
          todo := fun _ _ e => by cases e
          ctlTags := by simpa only [Ctl.evs, List.forall_mem_singleton] using ht }

private theorem plain {gam : Array (Option Atom)} {loans : Loans}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (hr : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v)
    (hg : Agree (Match.ctx σ st c fr) gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam, loans } fr) :
    SimRel cx ke T W eid ({ st with ctl := .ret [{ v }], store }, tr) (single fr store tr) := by
  exact ret_rel A hc hr (.plain hv hx) (fun _ ht => by cases ht) hg code

/- The new holding is either appended or put in the position of the operand.
In both cases every other holding comes from the old list. -/

private theorem keep_held {he : List HoldE} {hs : List (Nat × VarId)}
    (A : Agrees cx ke T W eid σ st c fr vs) (hx : x ∉ c.live)
    (rel : LRel (HoldRel (renameAt σ st.tags x)) he hs)
    (old : ∀ a ∈ he, a.tag = st.tags ∨ a ∈ st.held) :
    Keeps (Match.ctx σ st c fr) ⟨renameAt σ st.tags x, he, hs, st.env, fr.env⟩ c.live st.tags vs := by
  refine ⟨?_, fun _ _ => rfl, fun y _ ev hy t => A.envTags y.toNat ev t hy⟩
  intro ev b live below hv
  refine ⟨hv.1, ?_, ?_, hv.2.3⟩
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

private theorem fresh_result {ty : TyId} {level : Nat} {rem he : List HoldE} {hs : List (Nat × VarId)}
    {tokens : List Value} {gam : Array (Option Atom)} {loans : Loans}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v) (ht : T x = ty)
    (sub : rem.Sublist st.held) (perm : he.Perm (⟨level, st.tags, v, ty⟩ :: rem))
    (rel : LRel (HoldRel (renameAt σ st.tags x)) he hs)
    (ledger : tokens.Perm (he.flatMap (·.val.tokens)))
    (hg : ∀ u, Agree u c.gam vs → Agree u gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam, held := hs, loans } { fr with held := tokens }) :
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
  refine ret_rel A' hc run ⟨hv, ?_, ?_, fun _ h => by cases h⟩ ?_ (hg _ A'.agree) code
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
    {tokens : List Value} {gam : Array (Option Atom)} {loans : Loans}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v) (ht : T x = ty)
    (sub : rem.Sublist st.held) (rel : LRel (HoldRel σ) rem hs) (ledger : tokens.Perm (rem.flatMap (·.val.tokens)))
    (hg : ∀ u, Agree u c.gam vs → Agree u gam vs)
    (code : CodeAt cx ke T W store { c with ctl := .ret [.var x], gam, held := hs ++ [(c.lvl, x)], loans }
      { fr with held := tokens ++ v.tokens }) :
    let res := acquire { st with store, held := rem } v ty
    SimRel cx ke T W eid ({ res.1 with ctl := .ret [res.2] }, tr) (single { fr with held := tokens ++ v.tokens } store tr) := by
  let a : HoldE := ⟨depth st.kont, st.tags, v, ty⟩
  refine fresh_result (st := st) (he := rem ++ [a]) (rem := rem) (level := a.level) A hc run hx hv ht sub
    List.perm_append_comm ?_ ?_ hg code
  · refine snoc_rel (rel.imp ?_) ⟨A.depth, ite_eq_left rfl⟩
    intro u hu b _ h
    exact ⟨h.1, (ite_eq_right (Nat.ne_of_lt (A.tags u (sub.subset hu)))).trans h.2⟩
  · simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, a]
      using ledger.append_right v.tokens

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
    have rel := (rerecord_held σ st.held c.held b.tag st.tags v (fun _ => ty) (σ b.tag) x A.held A.distinct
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
    refine fresh_result (tokens := fr.held) A hc run hx hv ht List.filter_sublist pm rel ?_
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
        change refineS c.held y [x] = c.held
        rw [refineS_one]
        conv => rhs; rw [← List.map_id (l := c.held)]
        exact List.map_congr_left fun b hb => by
          have ne : b.2 ≠ y := fun e => hn (List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr e⟩)
          simp [ne]
    rw [same] at code
    exact plain A hc run hx hv (agree_forget A.agree _) code

/-- After `make` the value has the place of the last holding that its parts
brought, or a new one where its type carries a holding and no part brought any. -/
private theorem make_rel {ty : TyId} {evs : List EV} {h1 : List Value}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hx : x ∉ c.live) (hv : evalAtom fr.env (.var x) = some v) (ht : T x = ty)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (rest : h1.Perm ((st.held.filter fun a => !(gone st evs).contains a.tag).flatMap (·.val.tokens)))
    (free : cx.sig.owns ty = false → v.tokens = [])
    (code : CodeAt cx ke T W st.store (makeCfg cx c ty x as) { fr with held := h1 ++ v.tokens }) :
    SimRel cx ke T W eid (makeE cx.p st ty v evs, tr) (single { fr with held := h1 ++ v.tokens } st.store tr) := by
  have hm := movedVars_gone A.held ha
  unfold makeCfg at code
  simp only [hm, List.getLast?_map] at code
  unfold makeE
  simp only [show evs.filterMap (heldTag st.held) = gone st evs from rfl]
  cases hl : (gone st evs).getLast? with
  | some t =>
    simp only [hl, Option.map_some] at code ⊢
    have mem := List.mem_of_getLast? hl
    have held (u : Nat) (hu : u ∈ gone st evs) : ∃ a ∈ st.held, a.tag = u := by
      obtain ⟨ev, -, h⟩ := List.mem_filterMap.mp hu
      exact (heldTag_some h).2
    obtain ⟨b, hb, rfl⟩ := held t mem
    let stay := st.held.filter fun h => h.tag == b.tag || !(gone st evs).contains h.tag
    have sub : stay.Sublist st.held := List.filter_sublist
    have hbs : b ∈ stay := List.mem_filter.mpr ⟨hb, by simp⟩
    have rel : LRel (HoldRel σ) stay
        (c.held.filter fun h => h.2 == σ b.tag || !((gone st evs).map σ).contains h.2) := by
      refine A.held.filterMem fun a ha s hs => ?_
      have e1 : (a.tag == b.tag) = (s.2 == σ b.tag) := by
        rw [← hs.2]
        by_cases e : a.tag = b.tag
        · rw [beq_iff_eq.mpr e, beq_iff_eq.mpr (congrArg σ e)]
        · rw [beq_false_of_ne e, beq_false_of_ne fun h => e (A.distinct a ha b hb h)]
      have e2 : (gone st evs).contains a.tag = ((gone st evs).map σ).contains s.2 := by
        rw [← hs.2, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
        refine ⟨fun h => ⟨_, h, rfl⟩, fun ⟨u, hu, e⟩ => ?_⟩
        obtain ⟨d, hd, rfl⟩ := held u hu
        rwa [← A.distinct d hd a ha e]
      rw [e1, e2]
    have rr := (rerecord_held σ stay _ b.tag st.tags v (fun _ => ty) (σ b.tag) x rel
      (fun a ha d hd => A.distinct a (sub.subset ha) d (sub.subset hd)) (List.any_eq_true.mpr ⟨b, hbs, by simp⟩) rfl
      (fun a ha => A.tags a (sub.subset ha))
      (fun hm => hx (mem_live_held ((List.filter_sublist.map _).subset hm)))).1
    have only : stay.filter (·.tag != b.tag) = st.held.filter fun a => !(gone st evs).contains a.tag := by
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      by_cases e : a.tag = b.tag
      · simp [e, mem]
      · simp [bne, beq_false_of_ne e]
    have pm : (rerecord stay b.tag st.tags v (fun _ => ty)).Perm (⟨b.level, st.tags, v, ty⟩ ::
        st.held.filter fun a => !(gone st evs).contains a.tag) := by
      unfold rerecord
      apply ((split_tag hbs (A.unique.sublist (sub.map _))).map _).trans
      rw [List.map_cons, ite_eq_left (by simp), only]
      apply List.Perm.cons
      have eq := List.map_congr_left (l := st.held.filter fun a => !(gone st evs).contains a.tag)
        (f := fun u => if u.tag == b.tag then { u with tag := st.tags, val := v, ty } else u)
        (g := id) (fun u hu => ite_eq_right fun e => by
          have := (List.mem_filter.mp hu).2
          rw [beq_iff_eq.mp e] at this
          simp [mem] at this)
      rw [eq, List.map_id]
    rw [refineS_one] at rr
    refine fresh_result (tokens := h1 ++ v.tokens) A hc run hx hv ht List.filter_sublist pm rr ?_
      (fun _ ag => agree_forget ag _) code
    refine List.Perm.trans ?_ (pm.flatMap_right _).symm
    rw [List.flatMap_cons]
    exact List.perm_append_comm.trans (rest.append_left _)
  | none =>
    have nil := List.getLast?_eq_none_iff.mp hl
    simp only [hl, Option.map_none] at code ⊢
    rw [nil, List.filter_eq_self.mpr (by simp)] at rest
    by_cases ho : cx.sig.owns ty = true
    · simp only [ho, ite_true] at code
      rw [ite_eq_left (show cx.p.sigma.owns ty = true from ho)]
      exact acquired (st := st) (store := st.store) (tr := tr) (rem := st.held) A hc run hx hv ht (.refl _) A.held rest
        (fun _ ag => agree_forget ag _) code
    · simp only [ho, Bool.false_eq_true, ite_false] at code
      rw [ite_eq_right (show ¬cx.p.sigma.owns ty = true from ho)]
      have same : (h1 ++ v.tokens).Perm (st.held.flatMap (·.val.tokens)) := by
        rw [free (by simpa using ho), List.append_nil]; exact rest
      exact plain (store := st.store) (fr := { fr with held := h1 ++ v.tokens }) { A with ledger := same } hc run hx hv
        (agree_forget A.agree _) code

private def branch (tag : String) (b : BlockId) : Arm :=
  { tag, binds := #[], target := { block := b, args := #[] } }

private def enterBlock (fr : CoreK.Frame) (b : BlockId) : CoreK.Frame :=
  { fr with block := b.toNat, pc := 0 }

private theorem branch_step {arms : Array Arm} {tag : String} {b : BlockId} {dest : Block}
    (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    (hb : fr.blk (kprog cx es) = blk) (endpc : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .case (.var x) arms) (hv : evalAtom fr.env (.var x) = some v)
    (ht : caseTag v = some (tag, [])) (hf : findArm arms tag = some (branch tag b))
    (hd : ke.blocks[b.toNat]? = some dest) :
    tK (kprog cx es) h (single fr store tr) = single (enterBlock fr b) store tr := by
  refine case_step (arm := branch tag b) rfl rfl hb endpc hed hv ht hf ?_
  simp [takeArm, goto, branch, Program.entry, A.entry, S.entry, hd, evalAtoms, Env.bind_nil_right, enterBlock]

private def checksFor (as : List Atom) (pres : List Pre) : List (Fact × String) :=
  (pres.map fun pr => (pr.inst as.toArray, pr.fault)).filter (!·.1.ground)

private def firstFailure (cx : LCx) (st : State) (args : List EV) (pres : List Pre) : Option Pre :=
  pres.find? fun pr => !pr.holds cx.sig st.store (args.map EV.v)

/-- A true check continues with the same operands, even when its destination
is reused by another check. A false one reaches the first failing request. -/
private theorem checks (S : Setting cx ke T W eid es)
    (run : st.status = .run) (hc : c.ctl = .exec o l as) (pres : List Pre)
    (A : Agrees cx ke T W eid σ st c fr vs) (ha : LRel (VAgree (Match.ctx σ st c fr)) args as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c (checksFor as pres) (blk.stmts.toList.drop fr.pc) blk.edge)
    (bad : ∀ pr, firstFailure cx st args pres = some pr → dst = (raise cx.p st pr, tr))
    (good : firstFailure cx st args pres = none → ∀ f b,
      Agrees cx ke T W eid σ st c f vs → LRel (VAgree (Match.ctx σ st c f)) args as →
      ke.blocks[f.block]? = some b → OpImpl cx ke T W c [] (b.stmts.toList.drop f.pc) b.edge →
      Fair (kprog cx es) h (single f st.store tr) → Follows cx ke T W eid es h dst (single f st.store tr))
    (F : Fair (kprog cx es) h (single fr st.store tr)) :
    Follows cx ke T W eid es h dst (single fr st.store tr) := by
  induction pres generalizing fr blk with
  | nil => exact good rfl fr blk A ha hb hi F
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
          have reach : fact.reaches fr = true := F.guard rfl fun hg inp => by
            simp [step, single, hblk, hp, hq, execStmt, vars, hg, CoreK.State.stuck]
          simp [eventK, hblk, hp, hq, execStmt, vars, reach, test, f, written, single]
        refine .prepend (fun _ => rfl) step1 (Or.inl rfl) ?_
        cases hvb : val with
        | false =>
          have step2 : tK (kprog cx es) h (single f st.store tr) = single (enterBlock f no) st.store tr :=
            branch_step (tag := "false") S A1 hblk hend hedge hv (by simp [hvb, caseTag]) rfl he
          have fail : firstFailure cx st args (pr :: ps) = some pr := by
            simp [firstFailure, show pr.holds _ _ _ = false from hvb]
          refine .one (fun _ => rfl) ?_
          rw [step2, bad pr fail, raise, hfail]
          exact error_rel (fr := enterBlock f no) { A1 with } hc run (Or.inl ⟨err, he, impl⟩)
        | true =>
          have step2 : tK (kprog cx es) h (single f st.store tr) = single (enterBlock f yes) st.store tr :=
            branch_step (tag := "true") S A1 hblk hend hedge hv (by simp [hvb, caseTag]) rfl hy
          rw [tail hvb] at bad good
          refine .prepend (fun _ => rfl) step2 (Or.inl rfl) ?_
          exact ih { A1 with } (args_written hc fresh ha (.bool val)) hy rest bad good (step2 ▸ (step1 ▸ F.step).step)
    next ground =>
      have ok : val = true := test.symm.trans (Fact.ground_holds (by simpa using ground) _ _ _)
      rw [tail ok] at bad good
      exact ih A ha hb hi bad good F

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
    | .read name ts ls => (ls.mapM (arg vs)).bind (p.readSlot store name ts)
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
    | read name ts ls =>
      simp only [Program.leafOk] at hk
      split at hk
      next family _ =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
        apply congrArg (fun ws : Option (List Value) => ws.bind (p.readSlot store name ts))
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

private theorem swap_pres (S : Setting cx ke T W eid es)
    (hs : cx.sig.storages[s.toNat]? = some sto) (len : args.length = sto.locators.size + 1)
    (passed : firstFailure cx st args sto.writePres = none) :
    sto.writePres.all (·.holds (kprog cx es) st.store (args.dropLast.map EV.v)) = true := by
  have row := forIdx_ok (sigma_rows S.sigma).storages s.toNat (Array.getElem?_eq_some_iff.mp hs).choose
  simp only [Except.bind_unit_ok, req_ok, hs, Option.getD_some] at row
  change sto.writePres.all (·.holds cx.sig st.store (args.dropLast.map EV.v)) = true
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

private theorem zero_value {k : Kind} {lit : Lit} (h : k.zero = some lit) : ∃ v, lit.value = some v := by
  cases k <;> cases h <;> exact ⟨_, rfl⟩

private theorem full_arm {arm first : Arm} {ty t : TyId}
    (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hb : ke.blocks[fr.block]? = some blk) (endpc : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .case (.var x) #[first, arm]) (hfirst : first.tag = "Empty")
    (hv : evalAtom fr.env (.var x) = some (.full v))
    (ha : ArmTo ke T W c.live arm "Full" [ty] (loadCfg cx c t)) :
    SimRel cx ke T W eid ({ st with ctl := .ret [{ v }] }, tr)
      (tK (kprog cx es) h (single fr st.store tr)) := by
  obtain ⟨zs, ps, tag, hz, ha, lz, lp, _, hzf, hpf, hzn, hpn, hp, hw⟩ := ha
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp lp
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  obtain ⟨f, take, hfb, hpc, Af, _, hev⟩ := arm_lands (vals := [v]) S A (by simp [hc]) hb
    (by simp [hed, Edge.armBinds]) (by simp [hed, Edge.targets]) hz ha hp hzf hpf hzn hpn lz rfl fr.held []
  have find : findArm #[first, arm] arm.tag = some arm := by simp [findArm, hfirst, tag]
  rw [single, case_step rfl rfl hblk endpc hed hv (by simp [caseTag, tag]) find take]
  exact plain (fr := { f with held := fr.held ++ [] }) { Af with ledger := by simpa using A.ledger } hc run (hpf y (by simp))
    (by simpa [evalAtoms, Option.bind_eq_some_iff] using hev) Af.agree
    (Or.inl (at_target (fr := { f with held := fr.held ++ [] }) S.lowered (hfb ▸ hw) hpc))

private theorem pres_hold (es : Array Entry) {pres : List Pre} (passed : firstFailure cx st args pres = none) :
    pres.all (·.holds (kprog cx es) st.store (args.map EV.v)) = true := by
  change pres.all (·.holds cx.sig st.store (args.map EV.v)) = true
  simpa [firstFailure] using passed

/-- A load that finds an empty slot where its family names no error goes on with a zero. -/
private theorem zero_arm {arm first : Arm} {ty t : TyId} {lit : Lit}
    (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec o l as) (run : st.status = .run)
    (hb : ke.blocks[fr.block]? = some blk) (endpc : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .case (.var x) #[first, arm])
    (hfirst : first = { tag := "Empty", binds := #[], target := { block := arm.target.block, args := #[.lit lit] } })
    (hv : evalAtom fr.env (.var x) = some .empty) (hl : lit.value = some v)
    (ha : ArmTo ke T W c.live arm "Full" [ty] (loadCfg cx c t)) :
    SimRel cx ke T W eid ({ st with ctl := .ret [{ v }] }, tr)
      (tK (kprog cx es) h (single fr st.store tr)) := by
  obtain ⟨_, ps, _, _, _, _, lp, _, _, hpf, _, _, hp, hw⟩ := ha
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp lp
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  subst hfirst
  obtain ⟨f, take, hfb, hpc, Af, hev⟩ := lit_lands (t := { block := arm.target.block, args := #[.lit lit] }) S A
    (by simp [hc]) hb (by simp [hed, Edge.targets]) rfl hl hp (hpf y (by simp)) "Empty"
  rw [single, case_step rfl rfl hblk endpc hed hv (by simp [caseTag]) (by simp [findArm]) take]
  exact plain Af hc run (hpf y (by simp)) hev Af.agree (Or.inl (at_target S.lowered (hfb ▸ hw) hpc))

private theorem load_step {none_ : Target} {arm : Arm}
    (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (run : st.status = .run) (he : st.ctl = .exec (.load s) args)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.load s) l as)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) args as) (pass : failedPre cx.p st (.load s) args = none)
    (hb : ke.blocks[fr.block]? = some blk)
    (hss : blk.stmts.toList.drop fr.pc = [.load x (loadTy cx.sig s) (opRef sto.name s sto.targs) as.toArray])
    (hed : blk.edge = .case (.var x) #[{ tag := "Empty", binds := #[], target := none_ }, arm])
    (hs : cx.sig.storages[s.toNat]? = some sto)
    (hx : x ∉ c.live) (har : ArmTo ke T W c.live arm "Full" [cx.sig.lentTy sto.content] (loadCfg cx c sto.content))
    (goes : EmptyTo cx ke T W c l sto arm none_) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  let old := oldAt st.store (slotKey s args)
  let f := written fr x old
  let tr' := tr ++ [.load s (args.map EV.v) old]
  have hsE : cx.p.sigma.storages[s.toNat]? = some sto := hs
  have hsK : (kprog cx es).storages[s.toNat]? = some sto := hs
  have ok := pres_hold es (cx := cx) (st := st) (args := args) (pres := sto.pres)
    (by simpa [failedPre, hsE, firstFailure, LCx.sig] using pass)
  have ev : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
  obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx old
  have dead : fr.lends true as.toArray (args.map EV.v) (List.range as.length) = true := F.guard rfl fun hg inp => by
    simp [CoreK.step, single, hblk, hp, hq, opRef, execStmt, hsK, ev, ok, hg, CoreK.State.stuck]
  have lends := lends_of A.lent A.loans A.ledger ha dead
  rw [← ha.length_eq] at lends
  let g : CoreK.Frame := { f with loans := fr.loans ++ old.tokens }
  have load : tK (kprog cx es) h (single fr st.store tr) = single g st.store tr' := by
    rw [step]
    simp [eventK, hblk, hp, hq, opRef, execStmt, hsK, ev, ok, dead, single, written, f, g, tr', old, slotKey, oldAt]
    exact ⟨rfl, rfl⟩
  rw [show tE cx.p cx.e h (st, tr) = (execE cx.p cx.e st (h tr') (.load s) args, tr') by
    simp [tE, tstep, traced, eventE, waitsE, stepE, run, he, pass, tr', old]]
  change evalAtom g.env (.var x) = some (oldAt st.store (slotKey s args)) at hv
  replace A1 : Agrees cx ke T W eid σ { st with loans := st.loans ++ old.tokens } c g vs :=
    { A1 with loans := congrArg (· ++ old.tokens) A.loans }
  simp only [execE, lends, Bool.not_true, Bool.false_eq_true, ite_false, hsE]
  cases read : st.store[slotKey s args]? with
  | none =>
    simp only [oldAt, read] at hv
    replace A1 : Agrees cx ke T W eid σ st c g vs := by simpa [old, oldAt, read, Value.tokens] using A1
    cases hemp : sto.empty with
    | some k =>
      simp only [EmptyTo, hemp] at goes
      obtain ⟨r, fail, hargs, -, hw⟩ := goes
      obtain ⟨bad, args'⟩ := none_
      obtain rfl : args' = #[] := hargs
      obtain ⟨err, herr, impl⟩ := S.lowered.blocks _ _ hw
      simp only [fail]
      refine .prepend (fun _ => rfl) load (Or.inr (Prod.ext run.symm rfl)) (.one (fun _ => rfl) ?_)
      rw [branch_step (fr := g) (tag := "Empty") S A1 hblk hend hed hv rfl rfl herr]
      exact error_rel (fr := enterBlock g bad) { A1 with } hc run (Or.inl ⟨err, herr, impl⟩)
    | none =>
      simp only [EmptyTo, hemp] at goes
      obtain ⟨zero, hzero, rfl⟩ := goes
      obtain ⟨v, hval⟩ := zero_value hzero
      simp only [show (cx.p.sigma.kindOf sto.content).zero = some zero from hzero, Option.bind_some, hval]
      refine .prepend (fun _ => rfl) load (Or.inr (Prod.ext run.symm rfl)) (.one (fun _ => rfl) ?_)
      exact zero_arm S A1 hc run hb hend hed rfl hv hval har
  | some w =>
    simp only [oldAt, read] at hv
    replace A1 : Agrees cx ke T W eid σ { st with loans := st.loans ++ w.tokens } c g vs := by
      simpa [old, oldAt, read, Value.tokens] using A1
    exact .prepend (fun _ => rfl) load (Or.inr (Prod.ext run.symm rfl))
      (.one (fun _ => rfl) (full_arm S A1 hc run hb hend hed rfl hv har))

private theorem owns_kprog (cx : LCx) (es : Array Entry) (ty : TyId) : (kprog cx es).owns ty = cx.sig.owns ty :=
  owns_entries es ty

private theorem swap_out_step {rest : List Stmt}
    (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (run : st.status = .run) (he : st.ctl = .exec (.swapOut s) args)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.swapOut s) l as)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) args as) (pass : failedPre cx.p st (.swapOut s) args = none)
    (hb : ke.blocks[fr.block]? = some blk)
    (hss : blk.stmts.toList.drop fr.pc = .swap x (slotTy cx.sig s) (opRef sto.name s sto.targs) as.toArray none :: rest)
    (hs : cx.sig.storages[s.toNat]? = some sto) (hx : x ∉ c.live) (ht : T x = slotTy cx.sig s)
    (next : Impl cx ke T W { c.passed with
      ctl := .ret [.var x], held := if cx.sig.owns sto.content then c.held ++ [(c.lvl, x)] else c.held } rest blk.edge) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  let old := oldAt st.store (slotKey s args)
  let f := written fr x old
  let tr' := tr ++ [.swap s (args.map EV.v) none old]
  let store' := st.store.erase (slotKey s args)
  have hsE : cx.p.sigma.storages[s.toNat]? = some sto := hs
  have hsK : (kprog cx es).storages[s.toNat]? = some sto := hs
  have ok := pres_hold es (cx := cx) (st := st) (args := args) (pres := sto.writePres)
    (by simpa [failedPre, hsE, firstFailure, LCx.sig] using pass)
  have ev : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
  obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx old
  have dead : fr.lends true as.toArray (args.map EV.v) (List.range as.length) = true := F.guard rfl fun hg inp => by
    simp [CoreK.step, single, hblk, hp, hq, opRef, execStmt, hsK, ev, ok, hg, CoreK.State.stuck]
  have lends := lends_of A.lent A.loans A.ledger ha dead
  rw [← ha.length_eq] at lends
  have swap : tK (kprog cx es) h (single fr st.store tr) = single
      { f with held := if cx.sig.owns sto.content then fr.held ++ old.tokens else fr.held, loans := [] } store' tr' := by
    rw [step]
    simp [eventK, hblk, hp, hq, opRef, execStmt, hsK, ev, ok, dead, single, written, f, tr', store', old, slotKey,
      oldAt, owns_kprog]
    exact ⟨rfl, rfl⟩
  refine .one (fun _ => rfl) ?_
  rw [swap, show tE cx.p cx.e h (st, tr) = (execE cx.p cx.e st (h tr') (.swapOut s) args, tr') by
    simp [tE, tstep, traced, eventE, waitsE, stepE, run, he, pass, tr', old]]
  simp only [execE, hsE, lends, Bool.not_true, Bool.false_eq_true, ite_false]
  replace A1 : Agrees cx ke T W eid σ { st with loans := [] } c { f with loans := [] } vs := { A1 with loans := rfl }
  have own : cx.p.sigma.owns sto.content = cx.sig.owns sto.content := rfl
  rw [own]
  rw [← hend] at next
  split <;> rename_i ho <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at next ⊢
  · exact acquired (st := { st with loans := [] }) (store := store') A1 hc run hx hv ht (.refl _) A1.held A1.ledger
      (fun _ ag => agree_forget ag _) (Or.inl ⟨blk, hb, next⟩)
  · exact plain A1 hc run hx hv (agree_forget A1.agree _) (Or.inl ⟨blk, hb, next⟩)

private theorem swap_in_step {rest : List Stmt} {a : Atom}
    (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (run : st.status = .run) (he : st.ctl = .exec (.swapIn s) args)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.swapIn s) l as)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) args as) (pass : failedPre cx.p st (.swapIn s) args = none)
    (hb : ke.blocks[fr.block]? = some blk)
    (hss : blk.stmts.toList.drop fr.pc =
      .swap x (slotTy cx.sig s) (opRef sto.name s sto.targs) as.dropLast.toArray (some a) :: rest)
    (hs : cx.sig.storages[s.toNat]? = some sto) (last : as.getLast? = some a)
    (held : cx.sig.owns sto.content = true → heldVar c.held a = true)
    (hx : x ∉ c.live) (ht : T x = slotTy cx.sig s)
    (next : Impl cx ke T W { c.passed with
      ctl := .ret [.var x], gam := forget c.passed.gam (movedVars c.held [a])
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
  have dead : fr.lends true as.dropLast.toArray (args.map EV.v).dropLast (List.range (as.length - 1)) = true :=
    F.guard rfl fun hg inp => by
      simp [CoreK.step, single, hblk, hp, hq, opRef, execStmt, hsK, eval, ok, hg, CoreK.State.stuck]
  have lends := lends_of (pos := List.range as.dropLast.length) A.lent A.loans A.ledger locs (by simpa using dead)
  rw [← locs.length_eq] at lends
  have swap (ts : List Value)
      (take : (if cx.sig.owns sto.content then eraseAll fr.held ev.v.tokens else some fr.held) = some ts) :
      tK (kprog cx es) h (single fr st.store tr) = single
        { f with held := if cx.sig.owns sto.content then ts ++ old.tokens else ts, loans := [] } store' tr' := by
    rw [step]
    simp [eventK, hblk, hp, hq, opRef, execStmt, hsK, eval, val, ok, dead, owns_kprog, take, single, written, f,
      tr', store', old, slotKey, oldAt]
    exact ⟨rfl, rfl⟩
  refine .one (fun _ => rfl) ?_
  rw [show tE cx.p cx.e h (st, tr) = (execE cx.p cx.e st (h tr') (.swapIn s) args, tr') by
    simp [tE, tstep, traced, eventE, waitsE, stepE, run, he, pass, tr', old, lastE]]
  have own : cx.p.sigma.owns sto.content = cx.sig.owns sto.content := rfl
  simp only [execE, hsE, lastE, own, lends, Bool.not_true, Bool.false_eq_true, ite_false]
  replace A1 : Agrees cx ke T W eid σ { st with loans := [] } c { f with loans := [] } vs := { A1 with loans := rfl }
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
    exact acquired (st := { st with loans := [] }) (store := store') A1 hc run hx hv ht List.filter_sublist
      (takeTag_rel A.held A.distinct hh) ledger (fun _ ag => agree_forget (agree_forget ag _) _) (Or.inl ⟨blk, hb, next⟩)
  · rw [swap fr.held (ite_eq_right ho)]
    simp only [ho] at next ⊢
    exact plain A1 hc run hx hv (agree_forget (agree_forget A1.agree _) _) (Or.inl ⟨blk, hb, next⟩)

/-- An operand that the lowering has among its holdings has one in Core-E. -/
private theorem heldTag_of {ev : EV} {a : Atom} (ha : VAgree (Match.ctx σ st c fr) ev a)
    (held : heldVar c.held a = true) : ∃ t, heldTag st.held ev = some t := by
  cases a with
  | lit => cases held
  | var y =>
    obtain ⟨t, tag, -, hh⟩ := ha.2.2 y rfl held
    exact ⟨t, Option.filter_eq_some_iff.mpr ⟨tag, by simpa [Match.ctx] using hh⟩⟩

/-- The ops that `step_slot_op` steps over. -/
def slotOrValue : Op → Prop
  | .row _ | .rep _ | .load _ | .swapIn _ | .swapOut _ | .full _ | .empty _ | .view _ | .make .. | .field .. | .borrow => True
  | _ => False

private theorem execute (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (run : st.status = .run)
    (he : st.ctl = .exec o args) (hc : c.ctl = .exec o l as) (op : slotOrValue o)
    (pass : failedPre cx.p st o args = none)
    (A : Agrees cx ke T W eid σ st c fr vs) (ha : LRel (VAgree (Match.ctx σ st c fr)) args as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c [] (blk.stmts.toList.drop fr.pc) blk.edge) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  generalize hss : blk.stmts.toList.drop fr.pc = ss, hed : blk.edge = ed at hi
  cases hi with
  | load hc' hs hx _ har goes _ =>
    rw [hc] at hc'; cases hc'
    exact load_step S F run he A hc ha pass hb hss hed hs hx har goes
  | swapOut hc' hs hx ht next _ =>
    rw [hc] at hc'; cases hc'; subst ed
    exact swap_out_step S F run he A hc ha pass hb hss hs hx ht next
  | swapIn hc' hs last held hx ht next len =>
    rw [hc] at hc'; cases hc'; subst ed
    exact swap_in_step S F run he A hc ha pass hb hss hs last held hx ht next len
  | @row _ q r _ _ x _ _ hc' hr at_ hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    have hrE : cx.p.sigma.prims[q.toNat]? = some r := hr
    have hrK : (kprog cx es).rowAt (rowRef r q).ref = some r := at_
    have ok := pres_hold es (cx := cx) (st := st) (args := args) (pres := r.pres)
      (by simpa [failedPre, hrE, firstFailure, LCx.sig] using pass)
    have ev : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
    obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ :=
      statement (tr := tr) S A hc hb hss hx ((cx.p.sigma.rowVal r (args.map EV.v)).getD default)
    have dead : fr.lends true as.toArray (args.map EV.v) (List.range as.length) = true := F.guard rfl fun hg inp => by
      simp [CoreK.step, single, hblk, hp, hq, execStmt, hrK, ev, ok, hg, CoreK.State.stuck]
    have lends := lends_of A.lent A.loans A.ledger ha dead
    rw [← ha.length_eq] at lends
    refine .one (fun _ => rfl) ?_
    rw [step]
    rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
    have value : (kprog cx es).rowVal r (args.map EV.v) = cx.p.sigma.rowVal r (args.map EV.v) := rowVal_entries es r _
    rw [← hend] at next
    cases found : cx.p.sigma.rowVal r (args.map EV.v) with
    | none =>
      simp [eventK, hblk, hp, hq, execStmt, hrK, ev, ok, dead, value, found, stepE, run, he, pass, execE, lends, hrE]
      exact ⟨rfl, rfl, rfl, fun e => by cases e⟩
    | some v =>
      simp [eventK, hblk, hp, hq, execStmt, hrK, ev, ok, dead, value, found, stepE, run, he, pass, execE, lends, hrE]
      simp only [found, Option.getD_some] at A1 hv
      have rel := plain (store := st.store) (tr := tr) A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
      rw [run] at rel
      exact rel
  | @rep _ ty t _ x _ _ hc' at_ hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha
    have hd : (kprog cx es).described ty = some t := at_
    have hk : (kprog cx es).kindOf ty = .type := described_kind hd
    let v := Value.type (showTy cx.sig.types t)
    obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx v
    refine .one (fun _ => rfl) ?_
    rw [step]
    rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
    simp [eventK, hblk, hp, hq, execStmt, Program.making, hk, hd, opRef, evalAtoms, stepE, run, he, pass, execE]
    rw [← hend] at next
    have rel := plain (store := st.store) (tr := tr) A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
    rw [run] at rel
    exact rel
  | @full _ ty b _ a x _ _ hc' kind hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha with
    | @cons ev _ _ _ arg tail =>
      cases tail
      have val : evalAtom fr.env a = some ev.v := arg.1
      have hk : (kprog cx es).kindOf ty = .opt b := (kindOf_entries es ty).trans kind
      obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx (.full ev.v)
      have ha' := args_written hc hx (LRel.cons arg LRel.nil) (.full ev.v)
      cases ha' with
      | cons arg' =>
        refine .one (fun _ => rfl) ?_
        rw [step]
        rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
        simp [eventK, hblk, hp, hq, execStmt, Program.making, hk, opRef, evalAtoms, val, stepE, run, he, pass]
        rw [← hend] at next
        exact moved A1 hc run hx hv ht arg' rfl (Or.inl ⟨blk, hb, next⟩)
  | @view _ ty _ a x _ _ hc' hx ht held next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha with
    | @cons ev _ _ _ arg tail =>
      cases tail
      have val : evalAtom fr.env a = some ev.v := arg.1
      have hk : (∃ b, (kprog cx es).kindOf ty = .unowned b) ∨ ∀ b, (kprog cx es).kindOf ty ≠ .unowned b := by
        cases (kprog cx es).kindOf ty <;> simp
      obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ :=
        statement (tr := tr) S A hc hb hss hx (cx.sig.viewVal ty ev.v)
      have ha' := args_written hc hx (LRel.cons arg LRel.nil) (cx.sig.viewVal ty ev.v)
      cases ha' with
      | cons arg' =>
        refine .one (fun _ => rfl) ?_
        rw [step]
        rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
        rw [← hend] at next
        simp only [viewCfg, LCx.sig] at next
        rcases hk with ⟨b, hk⟩ | hk
        · -- What the frame has as an `Unowned` counts as lent to it from then on.
          have hkE : cx.p.sigma.kindOf ty = .unowned b := (kindOf_entries es ty).symm.trans hk
          have ho : cx.p.sigma.owns ty = false := by
            rw [owns_of_no_parts (by rw [hkE]; rfl), Program.ownLeaf, hkE]
          have pure : execStmt (kprog cx es) ⟨[fr], st.store, .run⟩ fr [] (.pure x ty (opRef "view" noRef) #[a]) =
              (single { written fr x (cx.sig.viewVal ty ev.v) with
                lent := fr.lent ++ (cx.sig.viewVal ty ev.v).tokens } st.store tr).1 := by
            simp [execStmt, making_view, hk, opRef, evalAtoms, val, viewVal_entries, single, written]
          rw [pure]
          simp [eventK, hblk, hp, hq, stepE, run, he, pass]
          simp only [execE, ho, hkE, Bool.false_eq_true, ↓reduceIte] at next ⊢
          replace A1 : Agrees cx ke T W eid σ { st with lent := st.lent ++ (cx.sig.viewVal ty ev.v).tokens } c
              { written fr x (cx.sig.viewVal ty ev.v) with lent := fr.lent ++ (cx.sig.viewVal ty ev.v).tokens } vs :=
            { A1 with lent := congrArg (· ++ _) A.lent }
          exact plain A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
        have hkE : ∀ b, cx.p.sigma.kindOf ty ≠ .unowned b := fun b e => by
          rw [show (kprog cx es).kindOf ty = cx.p.sigma.kindOf ty from kindOf_entries es ty] at hk; exact hk b e
        have pure : execStmt (kprog cx es) ⟨[fr], st.store, .run⟩ fr [] (.pure x ty (opRef "view" noRef) #[a]) =
            (single (written fr x (cx.sig.viewVal ty ev.v)) st.store tr).1 := by
          cases e : (kprog cx es).kindOf ty <;>
            first
            | exact absurd e (hk _)
            | simp [execStmt, making_view, e, opRef, evalAtoms, val, viewVal_entries, single, written]
        rw [pure]
        simp [eventK, hblk, hp, hq, stepE, run, he, pass]
        simp only [execE] at ⊢
        by_cases ho : cx.p.sigma.owns ty = true <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at next ⊢
        · cases hh : heldVar c.held a with
          | true =>
            simp only [hh, ↓reduceIte] at next
            have moves := moved (tr := tr) A1 hc run hx hv ht arg' (viewVal_tokens _ _) (Or.inl ⟨blk, hb, next⟩)
            obtain ⟨t, tag⟩ : ∃ t, heldTag st.held ev = some t := heldTag_of arg hh
            rw [tag] at moves ⊢
            exact moves
          | false =>
            -- The operand's type carries none, so its object is one that nobody releases.
            obtain ⟨hcls, z, rfl, hz⟩ := (held ho).resolve_left (by rw [hh]; simp)
            obtain ⟨_, hkc⟩ : ∃ r, (kprog cx es).kindOf ty = .cls r := by
              rw [show (kprog cx es).kindOf ty = cx.sig.kindOf ty from kindOf_entries es ty]
              cases e : cx.sig.kindOf ty <;> simp_all [Kind.isCls]
            have tagless : heldTag st.held ev = none := by
              cases e : heldTag st.held ev with
              | none => rfl
              | some t => exact absurd ((heldTag_atom A.held arg).1 t e).2 (by rw [hh]; simp)
            have free : ev.v.tokens = [] := F.view hblk hp hq rfl rfl rfl hkc
              (by simp [Program.entry, A.entry, S.entry]) S.lowered.types val ((owns_entries es _).trans hz)
            simp only [hh, Bool.false_eq_true, ↓reduceIte] at next
            rw [tagless]
            have rel := acquired (st := st) (store := st.store) (tr := tr) A1 hc run hx hv ht
              (.refl _) A1.held A1.ledger (fun _ ag => agree_forget ag _) (Or.inl ⟨blk, hb, by
                rw [viewVal_tokens, free, List.append_nil]; exact next⟩)
            rw [viewVal_tokens, free, List.append_nil] at rel
            exact rel
        · exact plain A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
  | @empty _ ty b _ x _ _ hc' kind hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha
    have hk : (kprog cx es).kindOf ty = .opt b := (kindOf_entries es ty).trans kind
    obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx .empty
    refine .one (fun _ => rfl) ?_
    rw [step]
    rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
    simp [eventK, hblk, hp, hq, execStmt, Program.making, hk, opRef, evalAtoms, stepE, run, he, pass]
    rw [← hend] at next
    simp only [execE, LCx.sig] at next ⊢
    split <;> rename_i ho <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at next ⊢
    · have rel := acquired (st := st) (store := st.store) (tr := tr) A1 hc run hx hv ht
        (.refl _) A1.held A1.ledger (fun _ ag => ag) (Or.inl ⟨blk, hb, next⟩)
      simp only [Value.tokens, List.append_nil] at rel
      exact rel
    · exact plain A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
  | @make _ ty tag tagK tys _ _ x _ _ hc' making len parts hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    let v := cx.sig.made ty tagK (args.map EV.v)
    have hlen : args.length = as.length := ha.length_eq
    have hvals : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
    have making' : (kprog cx es).making ty (makeName tag) as.length = some (tagK, tys) :=
      (making_entries es ty _ _).trans making
    have howns : (kprog cx es).owns = cx.sig.owns := funext (owns_entries es)
    obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx v
    obtain ⟨typed, lent, facts, free⟩ := F.make hblk hp hq rfl rfl (by simpa [opRef] using making') (by simpa using hvals)
    obtain ⟨-, perm⟩ := joined A ha parts facts typed lent howns
    obtain ⟨h1, erase, rest⟩ := eraseAll_perm perm
    rw [howns, made_entries] at free
    refine .one (fun _ => rfl) ?_
    rw [step]
    rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
    have pure : execStmt (kprog cx es) ⟨[fr], st.store, .run⟩ fr [] (.pure x ty (opRef (makeName tag) noRef) as.toArray) =
        (single { written fr x v with held := h1 ++ v.tokens } st.store tr).1 := by
      simp [execStmt, opRef, hvals, hlen, len ▸ making', len, erase, made_entries, single, written, v]
    rw [pure]
    have quiet : (eventK (kprog cx es) ⟨[fr], st.store, .run⟩).toList = [] := by simp [eventK, hblk, hp, hq]
    rw [quiet, List.append_nil]
    have making2 : cx.p.sigma.making ty (makeName tag) args.length = some (tagK, tys) := by rw [hlen]; exact making
    have made : stepE cx.p cx.e st (h tr) = makeE cx.p st ty v args := by
      simp only [stepE, run, he, pass, execE, making2]
      rw [ite_eq_right (by simp [hlen, len])]
      rfl
    rw [made]
    rw [← hend] at next
    exact make_rel (st := st) (tr := tr) A1 hc run hx hv ht (args_written hc hx ha v) rest free (Or.inl ⟨blk, hb, next⟩)
  | @field _ t part f k _ a x _ _ hc' field hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha with
    | @cons ev _ _ _ arg tail =>
      cases tail
      have val : evalAtom fr.env a = some ev.v := arg.1
      have field' : (kprog cx es).fieldAt t (fieldOp f) = some (k, part) := (fieldAt_entries es t _).trans field
      let value := ev.v.items[k]?
      obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx (value.getD default)
      refine .one (fun _ => rfl) ?_
      rw [step]
      rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
      simp [eventK, hblk, hp, hq, execStmt, field', evalAtoms, val, stepE, run, he, pass, execE,
        show cx.p.sigma.fieldAt t (fieldOp f) = some (k, part) from field]
      rw [← hend] at next
      cases found : ev.v.items[k]? with
      | none => exact ⟨rfl, rfl, rfl, fun e => by cases e⟩
      | some v =>
        simp only [value, found, Option.getD_some] at A1 hv
        have rel := plain (store := st.store) (tr := tr) A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
        rw [run] at rel
        exact rel
  | @borrow _ ty b _ a x _ _ hc' kind hx ht next =>
    rw [hc] at hc'; cases hc'; subst ed
    cases ha with
    | @cons ev _ _ _ arg tail =>
      cases tail
      have val : evalAtom fr.env a = some ev.v := arg.1
      have hk : (kprog cx es).kindOf ty = .ref b := (kindOf_entries es ty).trans kind
      obtain ⟨A1, hv, hend, step, hblk, hp, hq⟩ := statement (tr := tr) S A hc hb hss hx ev.v
      refine .one (fun _ => rfl) ?_
      rw [step]
      rw [tE_quiet run (by simp [eventE, run, he, pass]) (by simp [waitsE, he])]
      simp [eventK, hblk, hp, hq, execStmt, Program.making, hk, opRef, evalAtoms, val, stepE, run, he, pass, execE]
      rw [← hend] at next
      have rel := plain (store := st.store) (tr := tr) A1 hc run hx hv A1.agree (Or.inl ⟨blk, hb, next⟩)
      rw [run] at rel
      exact rel
  | prim hc' | ask hc' | direct hc' =>
    rw [hc] at hc'
    cases hc'
    contradiction

/-- Slot and value ops. -/
theorem step_slot_op :
    CaseGoal fun _ st => ∃ o args, st.ctl = .exec o args ∧ slotOrValue o := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨⟨stack, store, status⟩, tr'⟩ S F
    ⟨htr, hst, hstore, hm⟩ run ⟨o, args, he, op⟩
  simp only at htr hst hstore hm run he
  subst tr' store status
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
    | row q => exact ⟨((cx.sig.prims[q.toNat]?).map PrimDecl.pres).getD [], rfl, rfl⟩
    | load s => exact ⟨((cx.sig.storages[s.toNat]?).map Storage.pres).getD [], rfl, rfl⟩
    | swapIn s | swapOut s => exact ⟨((cx.sig.storages[s.toNat]?).map Storage.writePres).getD [], rfl, rfl⟩
    | rep | full | empty | view | make | field | borrow => exact ⟨[], rfl, rfl⟩
    | _ => contradiction
  rw [chk] at hop
  right
  rw [run]
  refine checks S run hc pres M.toAgrees ha hb hop ?_ ?_ (by rw [run] at F; exact F)
  · intro pr bad
    have wait : waitsE cx.p st = false := by
      cases o <;> first | contradiction | simp [waitsE, run, he]
    rw [tE_quiet run (by simp [eventE, run, he, fail, bad]) wait]
    simp [stepE, run, he, fail, bad]
  · intro good f b A ha' hb' hi' F'
    exact execute S F' run he hc op (fail.trans good) A ha' hb' hi'

end CoreE
