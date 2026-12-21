import Problems.Goals
import CoreK.Proof.Soundness

/-!
P23: a callee's last step, which returns to its caller. From Codex's
conditional proof of the third posing (`p23_under`), with its two extra
premises taken from the relation: the ledger at a finished exit from
`Match.todo`, the count of an `ok` exit's values from `Impl.endOk`.
-/

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply}
  {tail : List CoreK.Frame} {ks : CoreK.State} {k : ExitKind} {given handed : List UInt64}
  {ce : Contract} {arms : List Arm} {arm : Arm} {hs : List (Nat × VarId)}

/-! As in P20, the arm binds the payload and the target block binds it
again. The suspended caller has already retired its moved inputs. -/

private theorem rel_of_getElem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (hlen : as.length = bs.length) (h : ∀ i (ha : i < as.length) (hb : i < bs.length), R as[i] bs[i]) :
    LRel R as bs := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => exact .nil
    | cons => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      exact .cons (h 0 (by simp) (by simp))
        (ih (by simpa using hlen) fun i ha hb => h (i + 1) (by simpa) (by simpa))

private theorem live_tag (A : Agrees cx ke T W eid σ st c fr vs)
    {a : HoldE} (ha : a ∈ st.held) : σ a.tag ∈ c.live := by
  apply mem_live_held
  rw [← LRel.vars A.held]
  exact List.mem_map_of_mem (List.mem_map_of_mem ha)

/-- Writes of statement results, arm bindings and block parameters all
preserve the live variables and the entry's context input. -/
private theorem bind_fresh (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : ∀ todo n, c.ctl ≠ .clean todo n) {zs : List VarId} (hz : ∀ z ∈ zs, z ∉ c.live)
    (hin : ∀ b, ke.blocks[0]? = some b → ∀ z ∈ zs, z ∉ b.params.toList.map (·.1)) (ws : List Value) :
    let f := { fr with env := Env.bind fr.env zs ws }
    Agrees cx ke T W eid σ st c f vs ∧
      Keeps (Match.ctx σ st c fr) (Match.ctx σ st c f) c.live st.tags vs := by
  have keep := keeps_bindK (x := Match.ctx σ st c fr) (ws := ws) (n := st.tags) (vsE := vs) hz
    (fun x _ ev he t ht => A.envTags x.toNat ev t he ht)
  refine ⟨?_, keep⟩
  refine { A with
    agree := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => mem_live_gam ha)
    vals := ?_
    envSize := by simp [A.envSize]
    kont := ?_
    runCtx := ?_ }
  · intro a ha
    have hne : σ a.tag ∉ zs := fun hm => hz _ hm (live_tag A ha)
    simpa [evalAtom, Env.get_bind_not_mem hne] using A.vals a ha
  · have hk := A.kont
    unfold KontOk at hk ⊢
    cases e : c.ctl <;> rw [e] at hk
    case clean todo n => exact absurd e (hc todo n)
    all_goals
      obtain ⟨vf, hvf, kr⟩ := hk
      exact ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩
  · intro cv hcv
    obtain ⟨⟨b, hb, hm⟩, k, n, he, hv, hk⟩ := A.runCtx cv hcv
    have hne : cv ∉ zs := fun hmem => hin b hb _ hmem hm
    exact ⟨⟨b, hb, hm⟩, k, n, he, by simpa [evalAtom, Env.get_bind_not_mem hne] using hv, hk⟩

private theorem eval_bound {env : Env} (hn : ps.Nodup) (hl : ps.length = vals.length)
    (hb : ∀ z ∈ ps, z.toNat < env.size) :
    evalAtoms (Env.bind env ps vals) (ps.map .var) = some vals := by
  have hget (i : Nat) (hi : i < ps.length) (hv : i < vals.length) :
      (Env.bind env ps vals).get ps[i] = some vals[i] :=
    Env.get_bind_at hi hv hb (fun _ _ e => hn.getElem_inj.mp e)
  obtain ⟨ws, hw⟩ := evalAtoms_of_get (env := Env.bind env ps vals) (as := ps.map .var)
    (fun i hi => by
      have hi' : i < ps.length := by simpa using hi
      rw [List.getElem_map]
      exact ⟨_, hget i hi' (by omega)⟩)
  obtain ⟨hlen, hg⟩ := evalAtoms_spec hw
  rw [List.length_map] at hlen
  rw [hw]
  congr 1
  apply List.ext_getElem (hlen.trans hl)
  intro i hi hv
  have hi' := hg i (by simp; omega) hi
  rw [List.getElem_map] at hi'
  exact Option.some.inj (hi'.symm.trans (hget i (by omega) hv))

private theorem reply_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret []) (hb : ke.blocks[fr.block]? = some blk)
    {cb : List VarId → Cfg}
    (hzB : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmTo ke T W c.live arm y.tag y.payload.toList cb) (hlen : vals.length = y.payload.size)
    (acquired : List UInt64) :
    ∃ ps f, takeArm (kprog cx es) fr arm vals acquired =
        .ok { f with held := f.held ++ acquired } ∧
      f.pc = 0 ∧ W f.block = some (cb ps) ∧ Agrees cx ke T W eid σ st c f vs ∧
      evalAtoms f.env (ps.map .var) = some vals ∧ ps.Nodup ∧ (∀ p ∈ ps, p ∉ c.live) ∧
      (∀ yt ∈ ps.zip y.payload.toList, T yt.1 = yt.2) := by
  obtain ⟨zs, ps, _, hz, ha, hlz, hlp, hty, hzf, hpf, hzn, hpn, ⟨b, htb, hps⟩, hw⟩ := ha
  have hym (p) (hp : p ∈ ps) : (p, T p) ∈ b.params.toList := by rw [hps]; exact List.mem_map_of_mem hp
  have hzv : ∀ z ∈ zs, z.toNat < fr.env.size := by
    rw [A.envSize, ← hz]
    exact (S.lowered.binds _ _ hb).2.2 _ hzB
  have hpv : ∀ p ∈ ps, p.toNat < (Env.bind fr.env zs vals).size := by
    rw [Env.size_bind, A.envSize]
    exact fun p hp => (S.lowered.binds _ _ htb).1 _ (hym p hp)
  have hreg : ∀ todo n, c.ctl ≠ .clean todo n := by simp [hc]
  obtain ⟨Az, _⟩ := bind_fresh A hreg hzf (by
    rw [← hz]
    exact fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hzB) vals
  obtain ⟨Ap, _⟩ := bind_fresh Az hreg hpf (by
    intro b0 h0 p hp
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    exact (S.lowered.inputs _ _ _ htb h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ (hym p hp)) vals
  let f := { fr with block := arm.target.block.toNat, pc := 0, env := Env.bind (Env.bind fr.env zs vals) ps vals }
  have hev := eval_bound hzn (hlz.trans (Array.length_toList.trans hlen.symm)) hzv
  refine ⟨ps, f, ?_, rfl, hw, { Ap with }, eval_bound hpn (by simpa [hlen] using hlp) hpv, hpn, hpf, hty⟩
  simp [takeArm, goto, Program.entry, A.entry, S.entry, htb, hz, ha, hev, hps, Function.comp_def, f]

/-! ## Acquiring the owning positions of a normal reply -/

-- A distinct list of UInt32 variables has room for every parameter index.
private theorem param_bound {xs : List VarId} (hn : xs.Nodup) : xs.length ≤ 2 ^ 32 := by
  have nd : (xs.map UInt32.toNat).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (UInt32.toNat_inj.mp e)) hn)
  have sub : xs.map UInt32.toNat ⊆ List.range (2 ^ 32) := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (UInt32.toNat_lt x)
  simpa using nd.length_le_of_subset sub

private theorem give_positions {p : Program} (hn : ps.Nodup) (hl : ps.length = y.payload.size) :
    let js := (p.ownPos y.payload).toList.map UInt32.toNat
    js.Nodup ∧ ∀ j ∈ js, j < ps.length := by
  let js := (List.range y.payload.size).filter fun j => p.owns (y.payload[j]?.getD noRef)
  have lt (j) (hj : j ∈ js) := List.mem_range.mp (List.mem_filter.mp hj).1
  have eq : (p.ownPos y.payload).toList.map UInt32.toNat = js := by
    simp only [Program.ownPos, Array.toList_map, List.map_map]
    change js.map _ = js
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro j hj
    rw [Function.comp_apply, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := param_bound hn
      have := lt j hj
      omega)]
    rfl
  rw [eq]
  exact ⟨List.Pairwise.filter _ List.nodup_range, fun j hj => hl.symm ▸ lt j hj⟩

private def acquired (st : State) (y : Reply) (vals : List Value) (js : List Nat) : List HoldE :=
  js.zipIdx.map fun (j, i) =>
    { level := depth st.kont, tag := st.tags + i, val := vals.getD j default, ty := y.payload.getD j noRef }

private def givenVars (c : Cfg) (ps : List VarId) (js : List Nat) :=
  js.map fun j => (c.lvl, ps.getD j 0)

private def results (st : State) (vals : List Value) (js : List Nat) : List EV :=
  vals.zipIdx.map fun (v, j) => { v, tag := (js.idxOf? j).map (st.tags + ·) }

/-- New tags number the owning positions only. Recover the payload index
before looking up the corresponding block parameter. -/
private def extendTags (σ : Nat → VarId) (n : Nat) (ps : List VarId) (js : List Nat) (t : Nat) :=
  if t < n then σ t else ps.getD (js.getD (t - n) 0) 0

variable {js : List Nat}

private theorem acquired_info (hn : js.Nodup) (hl : ∀ j ∈ js, j < ps.length)
    {a : HoldE} (ha : a ∈ acquired st y vals js) :
    st.tags ≤ a.tag ∧ a.tag < st.tags + js.length ∧
    ∃ j, ∃ hj : j < ps.length, (js.idxOf? j).map (st.tags + ·) = some a.tag ∧
      extendTags σ st.tags ps js a.tag = ps[j] ∧
      a.val = vals.getD j default ∧ a.ty = y.payload.getD j noRef := by
  obtain ⟨⟨j, i⟩, hm, rfl⟩ := List.mem_map.mp ha
  have hj := hl j (List.fst_mem_of_mem_zipIdx hm)
  obtain ⟨hi, he⟩ := List.mem_zipIdx' hm
  have hx : js.idxOf? j = some i := List.idxOf?_eq_some_iff.mpr ⟨hi, he.symm,
    fun k hk h => Nat.ne_of_lt hk (hn.getElem_inj.mp (h.trans he))⟩
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _, j, hj, by simp [hx],
    by simp [extendTags, Nat.not_lt.mpr (Nat.le_add_right st.tags i), List.getD_eq_getElem?_getD, hi, ← he, hj], rfl, rfl⟩

private theorem acquired_ledger {gs : Array UInt32} (hl : ∀ j ∈ gs.toList.map UInt32.toNat, j < vals.length) :
    pickTokens vals gs = (acquired st y vals (gs.toList.map UInt32.toNat)).flatMap (·.val.tokens) := by
  let js := gs.toList.map UInt32.toNat
  let tok := fun j : Nat => (vals.getD j default).tokens
  calc
    _ = js.flatMap tok := by
      rw [pickTokens, List.flatMap_map]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro j hj
      have hlt := hl j.toNat (List.mem_map_of_mem hj)
      simp [tok, List.getD_eq_getElem?_getD, hlt]
    _ = _ := by
      conv => lhs; rw [← List.zipIdx_map_fst 0 js, List.flatMap_map]
      rw [acquired, List.flatMap_map]

private theorem held_append {xs : List HoldE} {ys : List (Nat × VarId)}
    (hr : LRel (HoldRel σ) xs ys) (hd : depth st.kont = c.lvl) (ht : ∀ a ∈ xs, a.tag < st.tags) :
    LRel (HoldRel (extendTags σ st.tags ps js))
      (xs ++ acquired st y vals js) (ys ++ givenVars c ps js) := by
  induction hr with
  | nil =>
    apply rel_of_getElem (by simp [acquired, givenVars])
    intro i hi _
    have h : i < js.length := by simpa [acquired] using hi
    simp only [List.nil_append, acquired, givenVars, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hd, by simp [extendTags, Nat.not_lt.mpr (Nat.le_add_right st.tags i), List.getD_eq_getElem?_getD, h]⟩
  | @cons a b _ _ hab _ ih =>
    exact .cons ⟨hab.1, by simpa [extendTags, ht a (by simp)] using hab.2⟩
      (ih (fun _ h => ht _ (List.mem_cons_of_mem _ h)))

private theorem results_agree (A : Agrees cx ke T W eid σ st c fr vs)
    (he : evalAtoms fr.env (ps.map .var) = some vals)
    (hn : ps.Nodup) (hf : ∀ p ∈ ps, p ∉ c.live) (hj : js.Nodup) (hl : ∀ j ∈ js, j < ps.length) :
    LRel (VAgree ⟨extendTags σ st.tags ps js, st.held ++ acquired st y vals js,
        c.held ++ givenVars c ps js, st.env, fr.env⟩) (results st vals js) (ps.map .var) ∧
    ∀ v ∈ results st vals js, v.Below (st.tags + js.length) := by
  constructor
  · obtain ⟨hlen, hg⟩ := evalAtoms_spec he
    apply rel_of_getElem (by simp [results, hlen])
    intro j hi hi'
    have hp : j < ps.length := by simpa using hi'
    have hv : j < vals.length := by simpa [results] using hi
    have hev := hg j hi' hv
    simp only [results, List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at hev ⊢
    refine ⟨hev, ?_, ?_⟩
    · intro t ht _
      obtain ⟨i, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨hlt, heq, _⟩ := List.idxOf?_eq_some_iff.mp hx
      simp [extendTags, Nat.not_lt.mpr (Nat.le_add_right st.tags i), List.getD_eq_getElem?_getD, hlt, heq, hp]
    · intro z hz hm
      cases hz
      obtain ⟨a, ha, eq⟩ := LRel.any_var (held_append A.held A.depth A.tags) hm
      refine ⟨a.tag, ?_, eq, List.any_eq_true.mpr ⟨a, ha, by simp⟩⟩
      rcases List.mem_append.mp ha with ha | ha
      · simp only [extendTags, A.tags a ha, ite_true] at eq
        exact absurd (eq ▸ live_tag A ha) (hf _ (List.getElem_mem hp))
      · obtain ⟨_, _, i, _, ht, hv', _, _⟩ := acquired_info (σ := σ) hj hl ha
        have hij := hn.getElem_inj.mp (hv'.symm.trans eq)
        subst i
        exact ht
  · intro v hv t ht
    obtain ⟨⟨w, j⟩, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact Nat.add_lt_add_left (List.idxOf?_eq_some_iff.mp hi).choose _

private theorem acquire_agrees (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret []) (he : evalAtoms fr.env (ps.map .var) = some vals)
    (hn : ps.Nodup) (hf : ∀ p ∈ ps, p ∉ c.live) (hlen : vals.length = y.payload.size)
    (hty : ∀ yt ∈ ps.zip y.payload.toList, T yt.1 = yt.2) :
    let gs := cx.sig.ownPos y.payload
    let out := acquireAll st y gs vals
    let go := { c with ctl := .ret (ps.map .var),
                       held := c.held ++ gs.toList.map fun j => (c.lvl, ps.getD j.toNat 0) }
    let f := { fr with held := fr.held ++ pickTokens vals gs }
    ∃ σ', Agrees cx ke T W eid σ' out.1 go f vs ∧
      LRel (VAgree (Match.ctx σ' out.1 go f)) out.2 (ps.map .var) ∧
      ∀ v ∈ out.2, v.Below out.1.tags := by
  let gs := cx.sig.ownPos y.payload
  let js := gs.toList.map UInt32.toNat
  let σ' := extendTags σ st.tags ps js
  let new := acquired st y vals js
  let x : CoreE.Ctx := ⟨σ', st.held ++ new, c.held ++ givenVars c ps js, st.env, fr.env⟩
  have hps : ps.length = y.payload.size := by simpa [hlen] using (evalAtoms_spec he).1.symm
  obtain ⟨(hj : js.Nodup), (hl : ∀ j ∈ js, j < ps.length)⟩ := give_positions (p := cx.sig) hn hps
  have old (a) (ha : a ∈ st.held) : σ' a.tag = σ a.tag := ite_eq_left (A.tags a ha)
  have info (a) (ha : a ∈ new) := acquired_info (σ := σ) hj hl ha
  have fresh (a) (ha : a ∈ new) : σ' a.tag ∉ c.live := by
    obtain ⟨_, _, j, hi, _, e, _⟩ := info a ha
    rw [show σ' a.tag = _ from e]
    exact hf _ (List.getElem_mem hi)
  have rel : LRel (HoldRel σ') x.hE x.hS := held_append A.held A.depth A.tags
  have keep : Keeps (Match.ctx σ st c fr) x c.live st.tags vs := by
    refine ⟨?_, fun _ _ => rfl, fun v _ ev h t ht => A.envTags v.toNat ev t h ht⟩
    intro ev a hV hb hv
    refine ⟨hv.1, ?_, ?_⟩
    · intro t ht hm
      obtain ⟨b, ha, e⟩ := List.any_eq_true.mp hm
      have et := beq_iff_eq.mp e
      rcases List.mem_append.mp ha with ha | ha
      · rw [show x.σ t = σ t from ite_eq_left (hb _ ht)]
        exact hv.2.1 _ ht (List.any_eq_true.mpr ⟨b, ha, e⟩)
      · exact absurd (et ▸ hb _ ht : b.tag < st.tags) (Nat.not_lt.mpr (info _ ha).1)
    · intro z hz hm
      obtain ⟨b, ha, e⟩ := LRel.any_var rel hm
      rcases List.mem_append.mp ha with ha | ha
      · rw [old _ ha] at e
        have hm' := LRel.any_tag A.held (t := b.tag) (List.any_eq_true.mpr ⟨b, ha, by simp⟩)
        obtain ⟨t, ht, eq, ht'⟩ := hv.2.2 _ hz (e ▸ hm')
        exact ⟨t, ht, (ite_eq_left (hb _ ht) : σ' t = σ t).trans eq,
          by simp [x, List.any_append, show st.held.any (·.tag == t) = true from ht']⟩
      · exact absurd (e.symm ▸ hV _ hz) (fresh _ ha)
  have hk := A.kont
  simp only [KontOk, hc] at hk
  obtain ⟨vf, hvf, kr⟩ := hk
  have agre := Agree.keep keep A.agree (fun _ h => h) (fun _ _ _ hz => mem_live_gam hz)
  obtain ⟨hv, hb⟩ := results_agree (y := y) A he hn hf hj hl
  have tags : ∀ a ∈ st.held ++ new, a.tag < st.tags + js.length := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.lt_of_lt_of_le (A.tags a ha) (Nat.le_add_right ..)
    · exact (info a ha).2.1
  have hvars : gs.toList.map (fun j => (c.lvl, ps.getD j.toNat 0)) = givenVars c ps js := by
    simp [givenVars, js, Function.comp_def]
  dsimp only
  rw [show (cx.sig.ownPos y.payload).toList.map (fun j => (c.lvl, ps.getD j.toNat 0)) = _ from hvars]
  refine ⟨σ', ?_, hv, hb⟩
  refine { A with
    agree := agre
    held := rel
    distinct := ?_
    unique := ?_
    vals := ?_
    ledger := ?_
    tags := tags
    envTags := fun v ev t h ht => Nat.lt_of_lt_of_le (A.envTags v ev t h ht) (Nat.le_add_right ..)
    kontTags := fun f ha ev hev t ht => Nat.lt_of_lt_of_le (A.kontTags f ha ev hev t ht) (Nat.le_add_right ..)
    kont := ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩ }
  · intro a ha b hb e
    change a ∈ st.held ++ new at ha
    change b ∈ st.held ++ new at hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · rw [old a ha, old b hb] at e
      exact A.distinct _ ha _ hb e
    · rw [old a ha] at e
      exact absurd (e ▸ live_tag A ha) (fresh _ hb)
    · rw [old b hb] at e
      exact absurd (e.symm ▸ live_tag A hb) (fresh _ ha)
    · obtain ⟨_, _, i, _, hi, ea, _⟩ := info a ha
      obtain ⟨_, _, j, _, hj, eb, _⟩ := info b hb
      have hij := hn.getElem_inj.mp (ea.symm.trans (e.trans eb))
      subst j
      exact Option.some.inj (hi.symm.trans hj)
  · change ((st.held ++ new).map HoldE.tag).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨A.unique, ?_, ?_⟩
    · change (new.map (·.tag)).Nodup
      have et : new.map HoldE.tag = (js.zipIdx.map Prod.snd).map (st.tags + ·) := by
        simp only [new, acquired, List.map_map, Function.comp_def]
      rw [et, List.zipIdx_map_snd]
      exact (List.nodup_range' 1).map _ (fun _ _ h e => h (Nat.add_left_cancel e))
    · intro i hi j hj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (A.tags a ha) (info _ hb).1)
  · intro a ha
    change a ∈ st.held ++ new at ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [old a ha]
      exact A.vals a ha
    obtain ⟨_, _, i, hi, _, e, hv', ht⟩ := info _ ha
    have hi' : i < y.payload.size := hps ▸ hi
    have hi'' : i < vals.length := hlen.symm ▸ hi'
    have hm := List.getElem_mem (l := ps.zip y.payload.toList) (n := i) (by simp; omega)
    have ty := hty _ hm
    have val := (evalAtoms_spec he).2 i (by simpa using hi) hi''
    rw [show σ' a.tag = _ from e, hv', ht]
    simp only [List.getElem_zip, Array.getElem_toList] at ty
    simp only [List.getElem_map] at val
    exact ⟨by simpa [List.getD_eq_getElem?_getD, hi''] using val, by simpa [Array.getD, hi'] using ty⟩
  · change (fr.held ++ pickTokens vals gs).Perm ((st.held ++ new).flatMap (·.val.tokens))
    rw [List.flatMap_append, acquired_ledger (st := st) (y := y) (gs := gs)
      (fun i hi => by rw [hlen, ← hps]; exact hl _ hi)]
    exact A.ledger.append_right _

/-! ## Exits and the stop self-check -/

private def single (store : Store) (fr : CoreK.Frame) : CoreK.State := ⟨[fr], store, .run⟩

/-- The caller at the top of the stack after delivery. The older frames
matter only if execution continues. -/
private def Together (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (tail : List CoreK.Frame) (tr : List Event) (st : State) (s : CoreK.State) : Prop :=
  SimRel cx ke T W eid (st, tr) ({ s with stack := s.stack.take 1 }, tr) ∧
    (st.status = .run → s.stack.drop 1 = tail)

/-- A caller in sync(i) may need one silent context test after delivery. -/
private def After (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (es : Array Entry) (h : THost) (tail : List CoreK.Frame) (tr : List Event) (st : State) (s : CoreK.State) : Prop :=
  Together cx ke T W eid tail tr st s ∨
    (s.status = .run ∧ ∃ s', tK (kprog cx es) h (s, tr) = (s', tr) ∧ Together cx ke T W eid tail tr st s')

private theorem contract_eq (S : Setting cx ke T W eid es h) : contract cx.p cx.e = cx.c := by
  unfold contract
  rw [show cx.p.sigma.contractOf cx.e.name = some cx.c from S.contract]
  rfl

private theorem at_target (L : Lowered cx ke T W) (hw : W fr.block = some c) (hpc : fr.pc = 0) :
    ∃ b, ke.blocks[fr.block]? = some b ∧ Impl cx ke T W c (b.stmts.toList.drop fr.pc) b.edge := by
  rw [hpc]
  exact L.blocks _ _ hw

private theorem eval_held {held : List HoldE} {env : Env}
    (hv : ∀ a ∈ held, evalAtom env (.var (σ a.tag)) = some a.val) :
    evalAtoms env (((held.map (·.tag)).map σ).map Atom.var) = some (held.map (·.val)) := by
  induction held with
  | nil => rfl
  | cons a rest ih =>
    simp [evalAtoms, -List.map_map, hv a (by simp), ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))]

private theorem exit_reply (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) {v : Value} {k : ExitKind} (hk : k ≠ .ok)
    (hvals : evalAtoms fr.env as = some [v]) (hpc : fr.pc = 0)
    (hw : W fr.block = some (exitBy cx c k as c.held)) :
    SimRel cx ke T W eid (exitAll cx.p cx.e st k v, tr) (single st.store fr, tr) := by
  have code := at_target S.lowered hw hpc
  unfold exitBy at code
  unfold exitAll exitWith
  rw [contract_eq S]
  cases hf : cx.c.final <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at code ⊢
  · refine ⟨rfl, hs, rfl, fun _ =>
      ⟨exitCfg c (c.held.map (·.2)).reverse (.exit k as []), fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with
              agree := by intro _ _ _ ha; simp [exitCfg] at ha
              kont := trivial
              labels := List.nodup_nil }
            code := Or.inl code
            ctl := ⟨exitAll_rel A.held, rfl, hvals, by simp [hk], rfl⟩
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h; exact ⟨(todo_sublist A.unique (List.Sublist.refl _)).1, (todo_sublist A.unique (List.Sublist.refl _)).2, fun _ _ _ _ hn => by cases hn; dsimp only; rw [todo_tokens A.unique (List.Sublist.refl _)]; simpa using A.ledger⟩
            ctlTags := by simp [Ctl.evs] }
  · refine ⟨rfl, hs, rfl, fun _ => ⟨exitCfg c [] (.exit k as (c.held.map (·.2))), fr, rfl, Or.inr ?_⟩⟩
    refine ⟨A.entry, code, k, [v], [], _, as, c.held.map (·.2), rfl, rfl, hvals, by simp [hk], ?_, A.ledger⟩
    rw [← LRel.vars A.held, eval_held (fun a ha => (A.vals a ha).1)]
    simp [List.flatMap_map]

private theorem returned (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags)
    (hpc : fr.pc = 0) (hw : W fr.block = some c) :
    SimRel cx ke T W eid ({ st with ctl := .ret evs }, tr) (single st.store fr, tr) := by
  refine ⟨rfl, hs, rfl, fun _ => ⟨c, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with }
          code := Or.inl (at_target L hw hpc)
          ctl := by rw [hc]; exact hv
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := ht }

private theorem plan_cases (A : Agrees cx ke T W eid σ st c fr vs) :
    (planVar cx c = none ∧ planOf cx.p st = none) ∨
    ∃ cv s n, planVar cx c = some (cv, s) ∧
      ((planOf cx.p st = none ∧ evalAtom fr.env (.var cv) = some (.ctx .sync n)) ∨
       (planOf cx.p st = some (s, n) ∧ evalAtom fr.env (.var cv) = some (.ctx .run n))) := by
  cases hcv : c.ctxVar with
  | none => left; simp [planVar, hcv, planOf, A.noCtx hcv]
  | some cv =>
    obtain ⟨_, k, n, he, hv, hk⟩ := A.runCtx cv hcv
    cases hslot : cx.p.sigma.storageId? "rt.task_plan" with
    | none => left; simp [planVar, LCx.sig, planOf, hslot]
    | some i =>
      cases k with
      | run =>
        exact Or.inr ⟨cv, UInt32.ofNat i, n, by simp [planVar, LCx.sig, hslot, hcv, hk],
          Or.inr ⟨by simp [planOf, hslot, he], hv⟩⟩
      | sync =>
        have hno : planOf cx.p st = none := by simp [planOf, hslot, he]
        by_cases hr : ExecCtx.run ∈ cx.c.ctxs
        · exact Or.inr ⟨cv, UInt32.ofNat i, n, by simp [planVar, LCx.sig, hslot, hcv, hr], Or.inl ⟨hno, hv⟩⟩
        · exact Or.inl ⟨by simp [planVar, hr], hno⟩

private theorem impl_plan_ret {ss : List Stmt} {ed : Edge} {cv : VarId} {s : UInt32} {as : List Atom}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .plan cv s (.ret as)) :
    ss = [] ∧ ∃ i go t chk, ed = .case (.var cv)
      #[{ tag := "sync", binds := #[i], target := { block := go, args := #[] } },
        { tag := "run", binds := #[t], target := { block := chk, args := #[.var t] } }] ∧
      i ∉ c.live ∧ Params ke T go.toNat [] ∧ W go.toNat = some { c with ctl := .ret as } := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | plan he _ _ _ hi _ _ _ _ _ _ _ _ _ hp hw hgo _ _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, _, rfl, hi, hp, hw.trans (congrArg some hgo)⟩
  | _ => simp_all

/-- For sync(i) the generated case reaches the return block silently. -/
private theorem sync_return (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags)
    {cv : VarId} {s : UInt32} {n : Nat}
    (hw : W fr.block = some { c with ctl := .plan cv s (.ret as) })
    (hcv : evalAtom fr.env (.var cv) = some (.ctx .sync n)) :
    After cx ke T W eid es h tail tr { st with ctl := .ret evs } ⟨fr :: tail, st.store, .run⟩ := by
  obtain ⟨b, hb, himpl⟩ := S.lowered.blocks _ _ hw
  obtain ⟨hss, i, go, t, chk, hed, hi, ⟨bg, hg, hps⟩, hgo⟩ := impl_plan_ret himpl rfl
  have hi' : ∀ z ∈ [i], z ∉ c.live := by simpa [Cfg.live, hc, SCtl.vars, SPlanNext.vars] using hi
  have hib : #[i] ∈ b.edge.armBinds.toList := by simp [hed, Edge.armBinds]
  obtain ⟨Ai, keep⟩ := bind_fresh A (by simp [hc]) hi'
    (fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hib) [.int (Int64.ofNat n)]
  let f : CoreK.Frame :=
    { fr with block := go.toNat, pc := 0, env := Env.bind fr.env [i] [.int (Int64.ofNat n)] }
  have Af : Agrees cx ke T W eid σ st c f vs := { Ai with }
  have hv' : LRel (VAgree (Match.ctx σ st c f)) evs as := LRel.keep keep hv
    (fun z hz => by rw [Cfg.live, List.mem_eraseDups, hc]; exact List.mem_append_right _ hz) ht
  have hw' : W f.block = some c := by rw [← hc] at hgo; exact hgo
  have hblk : fr.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hsz : b.stmts.size = 0 := by simpa using congrArg List.length hss
  refine Or.inr ⟨rfl, ⟨f :: tail, st.store, .run⟩, ?_, returned S.lowered Af hc hs hv' ht rfl hw', fun _ => rfl⟩
  rw [tK_quiet rfl (by simp [eventK, hblk, hsz, hed]) (by simp [waitsK, hblk, hsz, hed])]
  simp [step, hblk, hsz, execEdge, hed, hcv, caseTag, findArm, takeArm, goto, Program.entry,
    A.entry, S.entry, hg, hps, evalAtoms, Env.bind, f]

private theorem checked_reply (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags) (hpc : fr.pc = 0)
    (hw : W fr.block = some (checkedCfg cx c (.ret as) c)) :
    After cx ke T W eid es h tail tr (checked cx.p cx.e st (.ret evs)) ⟨fr :: tail, st.store, .run⟩ := by
  unfold checkedCfg at hw
  unfold checked
  rcases plan_cases A with ⟨hk, he⟩ | ⟨cv, s, n, hk, ⟨he, hcv⟩ | ⟨he, hcv⟩⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inl ⟨returned S.lowered A hc hs hv ht hpc hw, fun _ => rfl⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact sync_return S A hc hs hv ht hw hcv
  · simp only [hk] at hw
    simp only [he]
    have kont := A.kont
    simp only [KontOk, hc] at kont
    refine Or.inl ⟨⟨rfl, hs, rfl, fun _ =>
      ⟨{ c with ctl := .plan cv s (.ret as) }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩, fun _ => rfl⟩
    exact { toAgrees := { A with kont := kont }
            code := Or.inl (at_target S.lowered hw hpc)
            ctl := ⟨rfl, hcv, hv⟩
            wellScoped := by intro _ e; cases e
            todo := fun _ _ h => by cases h
            ctlTags := ht }

/-! ## The callee's end edge -/

-- Computing ownership follows base classes. Changing the entries leaves
-- every step of that search unchanged.
private theorem ownPos_entries (p : Program) (es : Array Entry) :
    { p with entries := es }.ownPos = p.ownPos := by
  have go (n : Nat) : Program.chain.go { p with entries := es } n = Program.chain.go p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext name
      simp only [Program.chain.go, ih]
      rfl
  funext tys
  simp only [Program.ownPos, Program.owns, Program.chain, go]
  rfl

private theorem exit_match (M : Match cx ke T W eid σ st c fr vs)
    (he : st.ctl = .clean [] (.exit k vals given handed)) (hp : fr.held.Perm (given ++ handed)) :
    MatchExit cx ke T W eid st c fr := by
  have hr := M.ctl
  rw [he] at hr
  cases hc : c.ctl <;> rw [hc] at hr <;> simp only [CtlRel] at hr
  case clean todo next =>
    obtain ⟨rfl, hn⟩ := hr
    cases next with
    | exit k' as hand =>
      obtain ⟨rfl, hv, hg, hh⟩ := hn
      exact ⟨M.entry, codeAt_first M.code (by simp [hc]), k, vals, given, handed,
        as, hand, he, hc, hv, hg, hh, hp⟩
    | _ => cases hn
  all_goals contradiction

private theorem impl_end {ss : List Stmt} {ed : Edge} {hand : List VarId}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .clean [] (.exit k as hand)) :
    ss = [] ∧ (exitOf cx k).isSome ∧ (k ≠ .ok → as.length = 1) ∧ (k = .ok → as.length = cx.c.outputs.size) ∧
      ed = match k with
        | .ok => .endOk as.toArray hand.toArray
        | .fault => .endFault (as.headD (.lit .none)) hand.toArray
        | .stop => .endStop (as.headD (.lit .none)) hand.toArray := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | endOk he hx hn =>
    rw [hc] at he; cases he
    exact ⟨rfl, hx, by simp, fun _ => hn, rfl⟩
  | endFault he hl hx | endStop he hl hx =>
    rw [hc] at he; cases he
    exact ⟨rfl, hx, fun _ => hl, by simp, rfl⟩
  | _ => simp_all

private inductive Payload (p : Program) (ce : Contract) : ExitKind → List Value → List UInt64 → Prop
  | ok {vals : List Value} : vals.length = ce.outputs.size →
      Payload p ce .ok vals (pickTokens vals (p.ownPos ce.outputs))
  | fault (v : Value) : Payload p ce .fault [v] []
  | stop (v : Value) : Payload p ce .stop [v] []

private theorem end_step (S : Setting cx ke T W eid es h) (E : MatchExit cx ke T W eid st c fr)
    (he : st.ctl = .clean [] (.exit k vals given handed))
    (hr : ks.status = .run) (hs : ks.stack = fr :: tail) :
    cx.c.exits.any (·.kind == k) = true ∧ Payload cx.sig cx.c k vals given ∧
    tK (kprog cx es) h (ks, tr) = (deliver (kprog cx es) ks tail k vals given handed, tr) := by
  obtain ⟨_, _, _, _, as, hand, hn, hc, hv, hg, hh, hp⟩ := E.next
  rw [he] at hn; cases hn
  obtain ⟨blk, hb, hi⟩ := E.code
  obtain ⟨hss, hx, hl, hn, hed⟩ := impl_end hi hc
  obtain ⟨e, hex⟩ := Option.isSome_iff_exists.mp hx
  have found : cx.c.exits.find? (·.kind == k) = some e := hex
  constructor
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
    have test := Array.find?_some found
    exact Array.any_eq_true.mpr ⟨i, hi, test⟩
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, E.entry, S.entry, hb]
  have hpc : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hhand : handOf fr hand.toArray = some handed := by simpa [handOf] using hh
  have erase := eraseAll_self hp
  rw [tK_quiet hr (by cases k <;> simp [eventK, hr, hs, hblk, hpc, hed])
    (by cases k <;> simp [waitsK, hr, hs, hblk, hpc, hed])]
  cases k with
  | ok =>
    have hcon : (kprog cx es).contractOf ((kprog cx es).entry fr.entry).name = some cx.c := by
      simp only [Program.entry, kprog, E.entry, S.entry, Option.getD_some, S.lowered.name]
      exact S.contract
    simp only [ite_true, hex, Option.map_some, Option.getD_some] at hg
    subst given
    refine ⟨.ok ((evalAtoms_spec hv).1.trans (hn rfl)), ?_⟩
    simp [step, hr, hs, hblk, hpc, execEdge, hed, hcon, found, hv, hhand,
      show (kprog cx es).ownPos = cx.sig.ownPos from ownPos_entries cx.sig es, erase]
  | fault | stop =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hl (by simp))
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (evalAtoms_spec hv).1
    have ha := (evalAtoms_spec hv).2 0 (by simp) (by simp)
    change evalAtom fr.env a = some v at ha
    simp at hg
    subst given
    simp only [List.nil_append] at erase
    constructor
    · constructor
    · simp [step, hr, hs, hblk, hpc, execEdge, hed, finish, ha, hhand, erase]

/-! ## The suspended caller's arm -/

private theorem live_call (ht : takeS c.held as (cx.sig.ownPos ce.inputs).toList = some hs) :
    ∀ z ∈ (callCfg cx c as ce hs).live, z ∈ c.live := by
  have sub := (takeS_sublist ht).map Prod.snd
  simp only [callCfg, Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars,
    atomVars, List.filterMap_nil, List.not_mem_nil, or_false]
  rintro z (((hz | hz) | hz) | hz)
  · refine .inl (.inl (.inl (.inl ?_)))
    have hm : Atom.var z ∈ (callCfg cx c as ce hs).gam.toList.filterMap id := mem_atomVars.mp hz
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hm
    change a = _ at he
    subst a
    simp only [callCfg, forget, Array.toList_map, List.mem_map] at ha
    obtain ⟨a, ha, h⟩ := ha
    apply mem_atomVars.mpr
    refine List.mem_filterMap.mpr ⟨a, ha, ?_⟩
    cases a with
    | none => cases h
    | some a => cases a with
      | lit => cases h
      | var => split at h <;> simp_all
  · exact .inl (.inl (.inl (.inr (sub.subset hz))))
  · exact .inl (.inl (.inr hz))
  · exact .inl (.inr hz)

private def ArmFor (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (as : List Atom) (ce : Contract) (a : Arm) (k : ExitKind) : Prop :=
  ArmTo ke T W c.live a k.tag (exitReply cx ce ⟨k⟩).payload.toList
    (replyCfg cx (callArm cx c as ce k) c.held (exitReply cx ce ⟨k⟩))

private theorem call_arms {f : UInt32} {l : String} {fe : EEntry} {ss : List Stmt} {ed : Edge}
    (hi : OpImpl cx ke T W c [] ss ed) (hc : c.ctl = .exec (.direct f) l as)
    (he : cx.p.entries[f.toNat]? = some fe) (hcon : cx.sig.contractOf fe.name = some ce)
    (ht : takeS c.held as (cx.sig.ownPos ce.inputs).toList = some hs) :
    ∃ arms : List Arm, ed = .call (.op (opRef fe.name f)) as.toArray l arms.toArray ∧
      arms.length = (callExits cx ce).length ∧
      ∀ ax ∈ arms.zip (callExits cx ce), ArmFor cx ke T W (callCfg cx c as ce hs) as ce ax.1 ax.2.kind := by
  cases hi with
  | direct hc' he' hcon' _ _ _ ht' hl ha _ =>
    rw [hc] at hc'; cases hc'
    rw [he] at he'; cases he'
    rw [hcon] at hcon'; cases hcon'
    rw [ht] at ht'; cases ht'
    refine ⟨_, rfl, hl, ?_⟩
    rintro ⟨a, ⟨k⟩⟩ hm
    obtain ⟨zs, ps, tag, binds, args, nz, np, ty, fz, fp, dz, dp, par, hw⟩ := ha _ hm
    have sub := live_call ht
    refine ⟨zs, ps, tag, binds, args, nz, np, ty, fun z hz h => fz _ hz (sub z h),
      fun p hp h => fp _ hp (sub p h), dz, dp, par, ?_⟩
    cases k <;> exact hw
  | _ => simp_all

private theorem return_arm (decl : ce.exits.any (·.kind == k) = true)
    (hl : arms.length = (callExits cx ce).length)
    (ha : ∀ ax ∈ arms.zip (callExits cx ce), ArmFor cx ke T W c as ce ax.1 ax.2.kind) :
    (findArm arms.toArray k.tag = none ∧ (k != .stop || cx.c.ctxs.contains .run) = false) ∨
    ∃ a ∈ arms, findArm arms.toArray k.tag = some a ∧ (k != .stop || cx.c.ctxs.contains .run) = true ∧
      ArmFor cx ke T W c as ce a k := by
  rw [← Array.any_toList, List.any_eq_true] at decl
  obtain ⟨⟨kind⟩, hm, he⟩ := decl
  change (kind == k) = true at he
  obtain rfl := beq_iff_eq.mp he
  cases hf : findArm arms.toArray kind.tag with
  | none =>
    refine Or.inl ⟨rfl, Bool.eq_false_iff.mpr fun allowed => ?_⟩
    have hx : (⟨kind⟩ : ExitSpec) ∈ (arms.zip (callExits cx ce)).map Prod.snd := by
      rw [List.map_snd_zip (Nat.le_of_eq hl.symm)]
      exact List.mem_filter.mpr ⟨hm, allowed⟩
    obtain ⟨⟨a, x⟩, haz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, tag, _⟩ := ha _ haz
    exact Array.find?_eq_none.mp hf a (by simpa using (List.of_mem_zip haz).1) (beq_iff_eq.mpr tag)
  | some a =>
    obtain ⟨ham, htag⟩ := findArm_mem hf
    have ha' : a ∈ arms := by simpa using ham
    have hm' : a ∈ (arms.zip (callExits cx ce)).map Prod.fst := by
      rw [List.map_fst_zip (Nat.le_of_eq hl)]
      exact ha'
    obtain ⟨⟨b, ⟨j⟩⟩, hbx, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨_, _, tag, _⟩ := ha _ hbx
    have eq : j = kind := by
      have eq : j.tag = kind.tag := tag.symm.trans htag
      cases j <;> cases kind <;> first | rfl | exact absurd eq (by decide)
    subst j
    exact Or.inr ⟨b, ha', rfl, (List.mem_filter.mp (List.of_mem_zip hbx).2).2, ha _ hbx⟩

variable {cl : Caller} {rest : List Caller} {callee : Nat} {done : State}

private theorem take_exit (S : Setting cx ke T W cl.entry es h)
    (A : Agrees cx ke T W cl.entry σ { cl.st with store := done.store } c fr vs)
    (hc : c.ctl = .ret []) (hr : cl.st.status = .run) (he : cx.p.entry cl.entry = cx.e)
    (hce : contract cx.p (cx.p.entry callee) = ce)
    (armed : (ce.exits.any (·.kind == k) && (k != .stop || cx.c.ctxs.contains .run)) = true)
    (data : Payload cx.sig ce k vals given) (hb : ke.blocks[fr.block]? = some blk)
    (hz : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmFor cx ke T W c as ce arm k) :
    ∃ f, takeArm (kprog cx es) fr arm vals given = .ok f ∧
      After cx ke T W cl.entry es h tail tr (returnE cx.p callee cl rest done k vals []).top
        ⟨f :: tail, done.store, .run⟩ := by
  let r := exitReply cx ce ⟨k⟩
  have htag : r.tag = k.tag := by cases k <;> rfl
  have hlen : vals.length = r.payload.size := by
    cases data with
    | ok hl => exact hl
    | fault | stop => rfl
  obtain ⟨r0, hr0⟩ := callArm_eq cx c as ce k
  simp only [ArmFor, hr0] at ha
  have harm : ArmTo ke T W ({ c with runCtx := r0 } : Cfg).live arm r.tag r.payload.toList
      (replyCfg cx { c with runCtx := r0 } ({ c with runCtx := r0 } : Cfg).held r) := by
    rw [htag]; exact ha
  have A' : Agrees cx ke T W cl.entry σ { cl.st with store := done.store } { c with runCtx := r0 } fr vs :=
    { A with }
  obtain ⟨ps, f, htake, hpc, hw, Af, hev, hn, hf, hty⟩ := reply_arm S A' hc hb hz ht harm hlen given
  refine ⟨_, htake, ?_⟩
  simp only [returnE, he, contract_eq S, hce, armed, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  cases data with
  | ok hl =>
    obtain ⟨σ', Ag, hv, tags⟩ := acquire_agrees (y := r) Af hc hev hn hf hlen hty
    exact checked_reply S Ag rfl hr hv tags hpc hw
  | fault v | stop v =>
    have same : ({ { c with runCtx := r0 } with ctl := .ret [], held := c.held } : Cfg) = { c with runCtx := r0 } := by
      rw [← hc]
    simp only [r, exitReply, replyCfg, same] at hw
    simp only [List.append_nil]
    exact Or.inl ⟨exit_reply S Af hr (by simp) hev hpc hw, fun _ => rfl⟩

/-- The call edge in the suspended frame is a call of this callee.
Delivery uses the callee's store even when the caller cannot continue. -/
private theorem delivery {w : Wit} (S : Setting w.cx w.ke w.T w.W cl.entry es h)
    (M : CallerMatch w cl.entry callee cl.st fr) (he : w.cx.p.entry cl.entry = w.cx.e)
    (decl : (contract w.cx.p (w.cx.p.entry callee)).exits.any (·.kind == k) = true)
    (data : Payload w.cx.sig (contract w.cx.p (w.cx.p.entry callee)) k vals given)
    (hstore : done.store = ks.store) (hr : ks.status = .run) :
    After w.cx w.ke w.T w.W cl.entry es h tail tr (returnE w.cx.p callee cl rest done k vals handed).top
      (deliver (kprog w.cx es) ks (fr :: tail) k vals given handed) := by
  cases handed with
  | cons a handed =>
    exact Or.inl ⟨⟨rfl, rfl, hstore, fun e => by cases e⟩, fun e => by cases e⟩
  | nil =>
    obtain ⟨f, args, c, l, as, fe, ce, hs, blk, σ, vs, hctl, hc, hfe, hcon, ht, hb, hi, A⟩ := M.call
    have hce : contract w.cx.p (w.cx.p.entry callee) = ce := by
      rw [← M.target f args hctl]
      have hcon' : w.cx.p.sigma.contractOf fe.name = some ce := hcon
      simp only [EProgram.entry, hfe, Option.getD_some, contract, hcon']
    rw [hce] at decl data
    obtain ⟨arms, hed, hl, ha⟩ := call_arms hi hc hfe hcon ht
    have hblk : fr.blk (kprog w.cx es) = blk := by
      simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
    simp only [deliver, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, hblk, hed]
    rcases return_arm decl hl ha with ⟨hf, hno⟩ | ⟨a, hm, hf, hy, harm⟩
    · simp only [hf, returnE, he, contract_eq S, hce, hno, Bool.and_false, List.isEmpty_nil,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      exact Or.inl ⟨⟨rfl, rfl, hstore, fun e => by cases e⟩, fun e => by cases e⟩
    · have A' : Agrees w.cx w.ke w.T w.W cl.entry σ { cl.st with store := done.store }
          (callCfg w.cx c as ce hs) fr vs := { A with }
      obtain ⟨g, htake, ok⟩ := take_exit (tail := tail) (tr := tr) (rest := rest)
        S A' rfl M.run he hce (by rw [decl, hy]; rfl) data hb
        (by simp [hed, Edge.armBinds]; exact ⟨a, hm, rfl⟩)
        (by simp [hed, Edge.targets]; exact ⟨a, hm, rfl⟩) harm
      simp only [hf, htake, hr, ← hstore]
      exact ok

/-! ## Returning with older callers still on the stack -/

variable {p : EProgram} {wit : Nat → Wit}

private theorem entry_setting (H : StackSetting p es wit h) (hi : eid < p.entries.size) :
    (wit eid).cx.p = p ∧ p.entry eid = (wit eid).cx.e ∧ contract p (p.entry eid) = (wit eid).cx.c ∧
      Setting (wit eid).cx (wit eid).ke (wit eid).T (wit eid).W eid es h := by
  obtain ⟨hp, he, hc, hk, hl⟩ := H.wit eid hi
  have ent : p.entry eid = p.entries[eid] := by simp [EProgram.entry, hi]
  refine ⟨hp, ent.trans he.symm, by rw [ent, contract, hc]; rfl, hl, hk, ?_, ?_, ?_⟩
  · rw [LCx.sig, hp, he]; exact hc
  · rw [LCx.sig, hp]; exact H.sigma
  · rw [LCx.sig, hp]; exact H.host

private theorem return_step (hr : st.status = .run) (hc : st.ctl = .clean [] (.exit k vals given handed)) :
    tP p h (⟨callee, st, cl :: rest⟩, tr) = (returnE p callee cl rest st k vals handed, tr) := by
  simp [tP, tstep, traced, eventE, waitsE, stepP, stepE, hr, hc, cleanE]
  rfl

private theorem lift_after {x : Run × List Event} {s : CoreK.State} {u : Run}
    (hP : tP p h x = (u, tr)) (hK : tK { p.sigma with entries := es } h (s, tr) = (ks, tr))
    (hr : s.status = .run) (hi : u.entry < p.entries.size) (hp : (wit u.entry).cx.p = p)
    (prev : LRel (fun (a : Caller × Nat) f => a.1.entry < p.entries.size ∧
        CallerMatch (wit a.1.entry) a.1.entry a.2 a.1.st f)
      (u.calls.zip (u.entry :: u.calls.map (·.entry))) tail)
    (next : After (wit u.entry).cx (wit u.entry).ke (wit u.entry).T (wit u.entry).W u.entry es h tail tr u.top ks) :
    SimOneP p es wit h x (s, tr) := by
  have lift {z : CoreK.State} (hz : Together (wit u.entry).cx (wit u.entry).ke (wit u.entry).T
      (wit u.entry).W u.entry tail tr u.top z) : SimRelP p wit (u, tr) (z, tr) := by
    refine ⟨hi, hz.1, fun hrun => ?_⟩
    simp only [hz.2 hrun]
    exact prev
  right
  rw [hP]
  rcases next with now | ⟨run, z, step, later⟩
  · refine ⟨0, ?_, ?_⟩
    · rw [iter, hK]; exact lift now
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact .inl rfl
  · simp only [kprog, LCx.sig, hp] at step
    refine ⟨1, ?_, ?_⟩
    · rw [iter, hK, iter, step]; exact lift later
    · intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact .inl rfl
      · left
        rw [iter, hK]
        exact Prod.ext (run.trans hr.symm) rfl

theorem p23 : ReturnGoal := by
  intro p es wit h x y H R hrun calls exit
  rcases x with ⟨⟨i, st, cs⟩, tr⟩
  rcases y with ⟨s, tr'⟩
  obtain ⟨hi, ⟨ht, hstatus, hstore, top⟩, prev⟩ := R
  obtain ⟨k, vals, given, handed, hc⟩ := exit
  simp only at hi ht hstatus hstore top prev hrun calls hc
  subst tr'
  obtain ⟨cl, rest, rfl⟩ := List.exists_cons_of_ne_nil calls
  obtain ⟨c, fr, htop, hm⟩ := top hrun
  have E : MatchExit (wit i).cx (wit i).ke (wit i).T (wit i).W i st c fr := by
    rcases hm with ⟨_, _, M⟩ | E
    · have none : st.held.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
      exact exit_match M hc (by simpa [none] using (M.todo _ _ hc).2.2 _ _ _ _ rfl)
    · exact E
  have suspended := prev hrun
  simp only [List.map_cons, List.zip_cons_cons] at suspended
  generalize hd : s.stack.drop 1 = fs at suspended
  cases suspended with
  | @cons _ cf _ tail first older =>
    obtain ⟨hcl, M⟩ := first
    have stack : s.stack = fr :: cf :: tail := by
      have e := List.take_append_drop 1 s.stack
      rw [htop, hd] at e
      exact e.symm
    have hr := hstatus.symm.trans hrun
    obtain ⟨hp, _, hcon, S⟩ := entry_setting H hi
    obtain ⟨decl, data, hK⟩ := end_step (tr := tr) S E hc hr stack
    simp only [kprog, LCx.sig, hp, ← hcon] at decl data hK
    obtain ⟨hp', he', _, S'⟩ := entry_setting H hcl
    have next := delivery (rest := rest) (handed := handed) (tail := tail) (tr := tr) (done := st)
      S' M (by rw [hp', he']) (by rw [hp']; exact decl) (by rw [LCx.sig, hp']; exact data) hstore hr
    simp only [kprog, LCx.sig, hp'] at next
    exact lift_after (return_step hrun hc) hK hr hcl hp' older next

end CoreE.Problems
