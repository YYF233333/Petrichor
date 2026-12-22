/-
Theorem 2: what a frame does with an answer, a host's reply to a request or
a callee's results. The arm binds the payload to fresh variables, Core-E
records a holding for each value the contract gives, under new tags, and the
frame takes the tokens; the relation is renewed under the extended renaming.
-/
import CoreE.Proof.Exits

namespace CoreE
open CoreK

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply} {rq : Request}
  {r : UInt32} {l : String} {store : Store}

theorem live_tag (A : Agrees cx ke T W eid σ st c fr vs)
    {a : HoldE} (ha : a ∈ st.held) : σ a.tag ∈ c.live := by
  apply mem_live_held
  rw [← LRel.vars A.held]
  exact List.mem_map_of_mem (List.mem_map_of_mem ha)

/-- Writes of statement results, arm bindings and block parameters all
preserve the live variables and the entry's context input. -/
theorem bind_fresh (A : Agrees cx ke T W eid σ st c fr vs)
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

theorem eval_bound {env : Env} (hn : ps.Nodup) (hl : ps.length = vals.length)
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

-- A distinct list of UInt32 variables has room for every parameter index.
theorem give_positions {p : Program} (hn : ps.Nodup) (hl : ps.length = y.payload.size) :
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

def single (store : Store) (fr : CoreK.Frame) : CoreK.State := ⟨[fr], store, .run⟩

/-- An arm binds the payload and the target block binds it again. -/
theorem reply_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hreg : ∀ todo n, c.ctl ≠ .clean todo n) (hb : ke.blocks[fr.block]? = some blk)
    {arm : Arm} {cb : List VarId → Cfg}
    (hzB : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmTo ke T W c.live arm y.tag y.payload.toList cb) (hlen : vals.length = y.payload.size)
    (ids acquired : List UInt64) :
    ∃ ps f, takeArm (kprog cx es) { fr with held := ids } arm vals acquired =
        .ok { f with held := ids ++ acquired } ∧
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

def acquired (st : State) (y : Reply) (vals : List Value) (js : List Nat) : List HoldE :=
  js.zipIdx.map fun (j, i) =>
    { level := depth st.kont, tag := st.tags + i, val := vals.getD j default, ty := y.payload.getD j noRef }

def givenVars (c : Cfg) (ps : List VarId) (js : List Nat) :=
  js.map fun j => (c.lvl, ps.getD j 0)

def results (st : State) (vals : List Value) (js : List Nat) : List EV :=
  vals.zipIdx.map fun (v, j) => { v, tag := (js.idxOf? j).map (st.tags + ·) }

/-- New tags number the owning positions only. Recover the payload index
before looking up the corresponding block parameter. -/
def extendTags (σ : Nat → VarId) (n : Nat) (ps : List VarId) (js : List Nat) (t : Nat) :=
  if t < n then σ t else ps.getD (js.getD (t - n) 0) 0

variable {js : List Nat}

theorem acquired_info (hn : js.Nodup) (hl : ∀ j ∈ js, j < ps.length)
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

theorem acquired_ledger {gs : Array UInt32} (hl : ∀ j ∈ gs.toList.map UInt32.toNat, j < vals.length) :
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

theorem held_append {xs : List HoldE} {ys : List (Nat × VarId)}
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

theorem results_agree (A : Agrees cx ke T W eid σ st c fr vs)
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

/-- Forgetting no variable keeps every binding. -/
theorem forget_nil (gam : Array (Option Atom)) : forget gam [] = gam := by
  unfold forget
  conv => rhs; rw [← Array.map_id gam]
  congr 1
  funext a
  split <;> simp

/-- A normal answer: the arm's parameters take the payload, Core-E records a
holding under a new tag for each owning position, and the frame takes the
tokens. The arm's configuration forgets the `retired` names. -/
theorem acquire_agrees (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret []) (he : evalAtoms fr.env (ps.map .var) = some vals)
    (hn : ps.Nodup) (hf : ∀ p ∈ ps, p ∉ c.live) (hlen : vals.length = y.payload.size)
    (hty : ∀ yt ∈ ps.zip y.payload.toList, T yt.1 = yt.2) (retired : List VarId) :
    let gs := cx.sig.ownPos y.payload
    let out := acquireAll st y gs vals
    let go := { c with ctl := .ret (ps.map .var), gam := forget c.gam retired,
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
    agree := agree_forget agre retired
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

end

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event} {evs : List EV} {as : List Atom}
  {tail : List CoreK.Frame}

/-- The caller at the top of the stack after delivery. The older frames
matter only if execution continues. -/
def Together (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (tail : List CoreK.Frame) (tr : List Event) (st : State) (s : CoreK.State) : Prop :=
  SimRel cx ke T W eid (st, tr) ({ s with stack := s.stack.take 1 }, tr) ∧
    (st.status = .run → s.stack.drop 1 = tail)

/-- A caller in sync(i) may need one silent context test after delivery. -/
def After (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (es : Array Entry) (h : THost) (tail : List CoreK.Frame) (tr : List Event) (st : State) (s : CoreK.State) : Prop :=
  Together cx ke T W eid tail tr st s ∨
    (s.status = .run ∧ ∃ s', tK (kprog cx es) h (s, tr) = (s', tr) ∧ Together cx ke T W eid tail tr st s')

/-- For sync(i) the generated case reaches the return block silently. -/
theorem sync_return (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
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
  refine Or.inr ⟨rfl, ⟨f :: tail, st.store, .run⟩, ?_, returned S.lowered Af hc hs rfl rfl hv' ht rfl hw', fun _ => rfl⟩
  rw [tK_quiet rfl (by simp [eventK, hblk, hsz, hed]) (by simp [waitsK, hblk, hsz, hed])]
  simp [step, hblk, hsz, execEdge, hed, hcv, caseTag, findArm, takeArm, goto, Program.entry,
    A.entry, S.entry, hg, hps, evalAtoms, Env.bind, f]

theorem checked_reply (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags) (hpc : fr.pc = 0)
    (hw : W fr.block = some (checkedCfg cx c (.ret as) c)) :
    After cx ke T W eid es h tail tr (checked cx.p cx.e st (.ret evs)) ⟨fr :: tail, st.store, .run⟩ := by
  unfold checkedCfg at hw
  unfold checked
  rcases plan_cases A with ⟨hk, he⟩ | ⟨cv, s, n, hk, ⟨he, hcv⟩ | ⟨he, hcv⟩⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inl ⟨returned S.lowered A hc hs rfl rfl hv ht hpc hw, fun _ => rfl⟩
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

/-- With no frame below. -/
theorem After.soon {s : CoreK.State} (hr : st.status = .run)
    (H : After cx ke T W eid es h [] tr st s) (hs : s.stack.length = 1) :
    SimRelSoon cx ke T W eid es h (st, tr) (s, tr) := by
  have whole {s : CoreK.State} (d : s.stack.drop 1 = []) : { s with stack := s.stack.take 1 } = s := by
    rw [List.take_of_length_le (List.drop_eq_nil_iff.mp d)]
  rcases H with ⟨rel, _⟩ | ⟨run, s', step, rel, d⟩
  · exact Or.inl (by rwa [whole (List.drop_eq_nil_iff.mpr (Nat.le_of_eq hs))] at rel)
  · exact Or.inr ⟨Prod.ext (run.trans hr.symm) rfl, hs, by rw [step]; rwa [whole (d hr)] at rel⟩

theorem checked_soon (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags) (hpc : fr.pc = 0)
    (hw : W fr.block = some (checkedCfg cx c (.ret as) c)) :
    SimRelSoon cx ke T W eid es h (checked cx.p cx.e st (.ret evs), tr) (single st.store fr, tr) :=
  (checked_reply (tail := []) S A hc hs hv ht hpc hw).soon
    (by unfold checked; split <;> exact hs) rfl

end CoreE
