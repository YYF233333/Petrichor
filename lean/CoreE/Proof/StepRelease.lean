/-
Theorem 2, step 3: one release of a cleanup. A release's new variables
avoid `Cfg.kept`, which adds what each `join` in scope records as read after
it (`JInfo.after`). An exit's cleanup keeps `Match.todo`'s account of the
frame through the release.
-/
module

public import CoreE.Proof.Lends
public import CoreE.Proof.Case
import all CoreK.Syntax
import all CoreK.Check
import all CoreK.Value
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event} {blk : Block}
  {todo : List Nat} {next : Next} {sn : SNext}
  {r : UInt32} {rq : Request} {y : Reply} {n : BlockId} {w : Value} {a : HoldE}

private theorem before_forget {gam : Array (Option Atom)} {ks : List VarId} {i : Nat} {a : Atom}
    (ha : (forget gam ks)[i]? = some (some a)) : gam[i]? = some (some a) := by
  rw [forget, Array.getElem?_map] at ha
  obtain ⟨val, he, hv⟩ := Option.map_eq_some_iff.mp ha
  rw [he]
  match val with
  | none => contradiction
  | some (.lit _) => exact congrArg some hv
  | some (.var z) =>
    by_cases hz : z ∈ ks
    · simp [hz] at hv
    · simpa [hz] using hv

/-- While a jump's cleanup runs, what the code after the target `join` reads
is among what a release leaves as it is: the `join`'s plans record it. -/
private theorem jump_live {l : Label} {defs : List (Label × List JParam × Expr)} {d : Cfg} {b : BlockId}
    {live : List VarId} {atK : List (EVar × VarId)} {plans : List Plan} {rest : List JInfo}
    (hl : l ∈ defs.map Prod.fst) (hj : c.joins = (d.joins ++ plans.map Plan.info) ++ rest)
    (ok : JoinOk cx ke T W d defs b live atK plans) : ∀ z ∈ live, z ∈ c.kept := by
  intro z hz
  have hne : plans ≠ [] := by
    intro e
    have hlen := ok.len
    rw [e, List.length_nil] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen.symm] at hl
    cases hl
  obtain ⟨pl, hp⟩ := List.exists_mem_of_ne_nil plans hne
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨pl.info, ?_, by rw [ok.after pl hp]; exact hz⟩)
  rw [hj]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp))

/-- The request that releases a `ty` takes a `ty`, or a class it derives from. -/
private theorem release_mark {p : EProgram} {ty : TyId}
    (hs : checkSigma p.sigma = .ok ()) (hr : p.releaseOf ty = some r)
    (hq : p.sigma.requests[r.toNat]? = some rq) : rq.releases = true ∧
      (relClass p.sigma ty = rq.params[0]?.getD noRef ∨ (p.sigma.kindOf (rq.params[0]?.getD noRef)).isCls = true) := by
  have hsize : p.sigma.requests.size < noRef.toNat :=
    (sigma_rows hs).sizes ("Σ⑤", p.sigma.requests.size) (by simp [Program.tableSizes])
  unfold EProgram.releaseOf at hr
  dsimp only at hr
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hr
  have at_ {f : Request → Bool} (hm : p.sigma.requests.findIdx? f = some i) : f rq = true := by
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hm
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hlt (Nat.lt_trans hsize (UInt32.toNat_lt noRef))),
      Array.getElem?_eq_getElem hlt] at hq
    cases hq
    exact hp
  split at hi
  · obtain ⟨m, _, hm⟩ := List.exists_of_findSome?_eq_some hi
    have := Bool.and_eq_true_iff.mp (at_ hm)
    refine ⟨this.1, .inr ?_⟩
    obtain ⟨t, ht, hn⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp this.2)
    rw [ht, Option.getD_some]
    unfold Program.className at hn
    split at hn
    · assumption
    · cases hn
  · have := Bool.and_eq_true_iff.mp (at_ hi)
    refine ⟨this.1, .inl ?_⟩
    rw [beq_iff_eq.mp this.2, Option.getD_some]

private theorem release_facts {ty : TyId}
    (hs : checkSigma cx.sig = .ok ()) (hr : cx.p.releaseOf ty = some r)
    (hq : cx.sig.requests[r.toNat]? = some rq) (hy : rq.replies[0]? = some y) :
    rq.take = #[0] ∧
      (relClass cx.sig ty = rq.params[0]?.getD noRef ∨ (cx.sig.kindOf (rq.params[0]?.getD noRef)).isCls = true) ∧
      rq.replies.size = 1 ∧ y.payload.size = 0 ∧ rq.pres = [] := by
  obtain ⟨rel, target⟩ := release_mark hs hr hq
  have hm := forIdx_ok (sigma_rows hs).marks _ (Array.getElem?_eq_some_iff.mp hq).choose
  simp only [hq, Option.getD_some, Except.bind_unit_ok, rel, ite_true, req_ok] at hm
  have row := hm.2.1
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at row
  obtain ⟨⟨⟨⟨⟨⟨_, ht⟩, _⟩, _⟩, hl⟩, hall⟩, hp⟩ := row
  exact ⟨by simpa using ht, target, by simpa using hl,
    by simpa using (hall y (Array.mem_of_getElem? hy)).1, by simpa using hp⟩

/-- During a case and a view Core-E stays at the same cleanup. The code
position is needed again when Core-K reaches the ask. -/
private structure Cleaning (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (eid : Nat) (σ : Nat → VarId) (st : State) (c : Cfg) (fr : CoreK.Frame) (vs : List EVar)
    (a : HoldE) (todo : List Nat) (next : Next) (sn : SNext) : Prop
    extends Agrees cx ke T W eid σ st c fr vs where
  run : st.status = .run
  he : st.ctl = .clean (a.tag :: todo) next
  hc : c.ctl = .clean (σ a.tag :: todo.map σ) sn
  found : st.held.find? (·.tag == a.tag) = some a
  remaining : (a.tag :: todo).Nodup ∧ (∀ u ∈ a.tag :: todo, st.held.any (·.tag == u) = true) ∧
    ∀ k vals «given» handed, next = .exit k vals «given» handed →
      fr.held.Perm («given» ++ handed ++ (st.held.filter ((a.tag :: todo).contains ·.tag)).flatMap (·.val.tokens))
  follows : NextRel cx (Match.ctx σ st c fr) next sn
  below : ∀ ev ∈ (Ctl.clean [] next).evs, ev.Below st.tags

private theorem Cleaning.value (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn) :
    evalAtom fr.env (.var (σ a.tag)) = some a.val ∧ T (σ a.tag) = a.ty :=
  A.vals a (List.mem_of_find?_eq_some A.found)

private theorem eval_same {e e' : Env} {as : List Atom}
    (hv : ∀ z ∈ atomVars as, e'.get z = e.get z) : evalAtoms e' as = evalAtoms e as := by
  induction as with
  | nil => rfl
  | cons b bs ih =>
    have he : evalAtom e' b = evalAtom e b := by
      cases b with
      | lit => rfl
      | var z => exact hv z (mem_atomVars.mpr (List.mem_cons_self ..))
    rw [evalAtoms, evalAtoms, he, ih (fun z hz =>
      hv z (mem_atomVars.mpr (List.mem_cons_of_mem _ (mem_atomVars.mp hz))))]

private theorem Cleaning.keep (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    {u : CoreE.Ctx} (keep : Keeps (Match.ctx σ st c fr) u c.kept st.tags vs)
    (same : ∀ z ∈ c.kept, u.envK.get z = fr.env.get z) :
    KontOk cx ke T W u st.kont c vs ∧ NextRel cx u next sn := by
  constructor
  · have hk := A.kont
    unfold KontOk at hk ⊢
    rw [A.hc] at hk ⊢
    cases sn with
    | exit => trivial
    | ret =>
      obtain ⟨vf, hsub, kr⟩ := hk
      exact ⟨vf, hsub, KontRel.keep keep kr (fun _ hz => List.mem_append_left _ (mem_live_sk hz)) hsub A.kontTags⟩
    | jump l as =>
      obtain ⟨defs, k, b, live, joins, rest, vf, he, hl, hj, hsub, kr,
        d, atK, plans, live₀, ok, rfl, rfl⟩ := hk
      refine ⟨defs, k, b, _, _, rest, vf, he, hl, hj, hsub,
        KontRel.keep keep kr ?_ hsub A.kontTags, d, atK, plans, live₀, ok, rfl, rfl⟩
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SFrame.vars, atomVars_map_var]
        using jump_live hl hj ok
  · have live : ∀ z ∈ sn.vars, z ∈ c.kept := by
      intro z hz
      refine List.mem_append_left _ ?_
      rw [Cfg.live, List.mem_eraseDups, A.hc]
      exact List.mem_append_right _ (List.mem_append_right _ hz)
    have hn := A.follows
    have ht := A.below
    cases next <;> cases sn <;> simp only [NextRel] at hn ⊢
    all_goals try contradiction
    · exact LRel.keep keep hn live ht
    · exact ⟨hn.1, LRel.keep keep hn.2 live ht⟩
    · rename_i k vals given handed k' as hand
      have h1 : evalAtoms u.envK as = evalAtoms fr.env as :=
        eval_same fun z hz => same z (live z (List.mem_append_left _ hz))
      have h2 : evalAtoms u.envK (hand.map .var) = evalAtoms fr.env (hand.map .var) :=
        eval_same fun z hz => same z (live z (List.mem_append_right _ (by rwa [atomVars_map_var] at hz)))
      rw [h1, h2]
      exact hn

private theorem Cleaning.bind (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    {z : VarId} (hz : z ∉ c.kept)
    (hin : ∀ b, ke.blocks[0]? = some b → z ∉ b.params.toList.map (·.1)) (v : Value) :
    Cleaning cx ke T W eid σ st c { fr with env := Env.bind fr.env [z] [v] } vs a todo next sn := by
  have keep := keeps_bindK (x := Match.ctx σ st c fr) (ys := [z]) (ws := [v])
    (V := c.kept) (n := st.tags) (vsE := vs) (by simpa using hz)
    (fun y _ ev he t ht => A.envTags y.toNat ev t he ht)
  have same (x : VarId) (hx : x ∈ c.kept) : (Env.bind fr.env [z] [v]).get x = fr.env.get x :=
    Env.get_bind_not_mem (by simpa using show x ≠ z from fun e => hz (e ▸ hx))
  obtain ⟨hk, hn⟩ := A.keep keep same
  refine { A with
    agree := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => List.mem_append_left _ (mem_live_gam ha))
    vals := ?_
    envSize := by simp [A.envSize]
    kont := hk
    follows := hn
    runCtx := ?_ }
  · intro b hb
    have live : σ b.tag ∈ c.live := by
      apply mem_live_held
      rw [← A.held.vars]
      exact List.mem_map_of_mem (List.mem_map_of_mem hb)
    exact ⟨(same _ (List.mem_append_left _ live)).trans (A.vals b hb).1, (A.vals b hb).2⟩
  · intro cv hcv
    obtain ⟨⟨b, hb, hm⟩, k, i, he, hv, hk⟩ := A.runCtx cv hcv
    have ne : cv ≠ z := fun e => hin b hb (e ▸ hm)
    exact ⟨⟨b, hb, hm⟩, k, i, he, by simpa [evalAtom, Env.bind_one, Env.get_set_ne ne] using hv, hk⟩

private theorem Cleaning.waiting (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (code : CodeAt cx ke T W st.store c fr) :
    SimRel cx ke T W eid (st, tr) (single fr st.store tr) := by
  refine ⟨rfl, A.run, rfl, fun _ => ⟨c, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := A.toAgrees
          code := code
          ctl := by rw [A.he, A.hc]; exact ⟨rfl, A.follows⟩
          todo := by
            intro ts n e
            rw [A.he] at e
            cases e
            exact A.remaining
          wellScoped := by simp [A.he]
          ctlTags := by rw [A.he]; cases next <;> exact A.below }

private def afterCfg (c : Cfg) (x : VarId) (ts : List VarId) (sn : SNext) : Cfg :=
  { c.passed with ctl := .clean ts sn, held := c.held.filter (·.2 != x), gam := forget c.passed.gam [x] }

private theorem Cleaning.split (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn) :
    st.held.Perm (a :: st.held.filter (·.tag != a.tag)) :=
  split_tag (List.mem_of_find?_eq_some A.found) A.unique

private theorem Cleaning.tokens (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn) :
    fr.held.Perm (a.val.tokens ++ (st.held.filter (·.tag != a.tag)).flatMap (·.val.tokens)) :=
  A.ledger.trans (A.split.flatMap_right (·.val.tokens))

/-- After releasing `a`, an exit's cleanup still accounts for the frame: what
the exit gives and hands, and what is still to release. -/
private theorem Cleaning.exit_ledger {ids : List Value}
    (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (hp : ids.Perm ((st.held.filter (·.tag != a.tag)).flatMap (·.val.tokens)))
    {k : ExitKind} {vals : List Value} {given handed : List Value} (hn : next = .exit k vals given handed) :
    ids.Perm (given ++ handed ++
      ((st.held.filter (·.tag != a.tag)).filter (todo.contains ·.tag)).flatMap (·.val.tokens)) := by
  let R := st.held.filter (·.tag != a.tag)
  have pick : (st.held.filter ((a.tag :: todo).contains ·.tag)).Perm (a :: R.filter (todo.contains ·.tag)) := by
    refine (A.split.filter _).trans ?_
    have hc : (a.tag :: todo).contains a.tag = true := by simp
    simp only [List.filter_cons, hc, ↓reduceIte]
    refine List.Perm.cons _ (List.Perm.of_eq (List.filter_congr fun b hb => ?_))
    have ne : b.tag ≠ a.tag := bne_iff_ne.mp (List.mem_filter.mp hb).2
    simp [ne]
  have whole := (A.remaining.2.2 _ _ _ _ hn).trans
    (List.Perm.append_left _ (pick.flatMap_right (·.val.tokens)))
  rw [List.flatMap_cons, ← List.append_assoc] at whole
  have both := A.tokens.symm.trans (whole.trans (List.perm_append_comm.append_right _))
  rw [List.append_assoc] at both
  exact hp.trans ((List.perm_append_left_iff _).mp both)

/-- Both the Empty arm and a successful release reach this block. -/
private theorem Cleaning.dropped {ids : List Value} {store : Store}
    (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (L : Lowered cx ke T W)
    (hw : W n.toNat = some (afterCfg c (σ a.tag) (todo.map σ) sn))
    (hp : ids.Perm ((st.held.filter (·.tag != a.tag)).flatMap (·.val.tokens))) :
    SimRel cx ke T W eid
      ({ st with ctl := .clean todo next, held := st.held.filter (·.tag != a.tag), store }, tr)
      (single { fr with block := n.toNat, pc := 0, held := ids } store tr) := by
  let d := afterCfg c (σ a.tag) (todo.map σ) sn
  obtain ⟨b, hb, impl⟩ := L.blocks _ _ hw
  obtain ⟨hnd, hheld, _⟩ := A.remaining
  obtain ⟨hout, htail⟩ := List.nodup_cons.mp hnd
  have sub : (st.held.filter (·.tag != a.tag)).Sublist st.held := List.filter_sublist
  have keep := keeps_drop (x := Match.ctx σ st c fr) (t := a.tag) (V := c.kept)
    (n := st.tags) (vsE := vs) (fun y _ ev he t ht => A.envTags y.toNat ev t he ht)
  obtain ⟨hk, hn⟩ := A.keep keep (fun _ _ => rfl)
  have ag := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => List.mem_append_left _ (mem_live_gam ha))
  refine ⟨rfl, A.run, rfl, fun _ => ⟨d, { fr with block := n.toNat, pc := 0, held := ids },
    rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  refine { A.toAgrees with
    agree := fun v hv b hvb => ag v hv b (before_forget (before_forget hvb))
    held := takeTag_rel A.held A.distinct (hheld _ (List.mem_cons_self ..))
    distinct := fun _ hi _ hj => A.distinct _ (sub.subset hi) _ (sub.subset hj)
    unique := A.unique.sublist (sub.map _)
    vals := fun _ hi => A.vals _ (sub.subset hi)
    ledger := hp
    tags := fun _ hi => A.tags _ (sub.subset hi)
    kont := ?_
    code := Or.inl ⟨b, hb, impl⟩
    ctl := ⟨rfl, hn⟩
    todo := ?_
    wellScoped := fun _ e => by cases e
    ctlTags := by cases next <;> exact A.below }
  · unfold KontOk at hk
    rw [A.hc] at hk
    cases sn <;> exact hk
  · intro ts n e
    cases e
    refine ⟨htail, fun u hu => ?_, fun _ _ _ _ hn => A.exit_ledger hp hn⟩
    obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp (hheld u (List.mem_cons_of_mem _ hu))
    refine List.any_eq_true.mpr ⟨b, List.mem_filter.mpr ⟨hb, bne_iff_ne.mpr ?_⟩, eq⟩
    exact fun e => hout (((beq_iff_eq.mp eq).symm.trans e) ▸ hu)

private structure ReleaseSpec (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (x : VarId) (ts : List VarId) (sn : SNext) (r : UInt32) (rq : Request)
    (y : Reply) (n : BlockId) : Prop where
  rel : cx.p.releaseOf (T x) = some r
  req : cx.sig.requests[r.toNat]? = some rq
  reply : rq.replies[0]? = some y
  params : Params ke T n.toNat []
  target : W n.toNat = some (afterCfg c x ts sn)

private def askEdge (r : UInt32) (rq : Request) (y : Reply) (n : BlockId) (o : VarId) : Edge :=
  .ask (opRef rq.name r rq.targs) #[.var o] .none
    #[{ tag := y.tag, binds := #[], target := { block := n, args := #[] } }]

private theorem ask_step {o : VarId}
    (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (R : ReleaseSpec cx ke T W c (σ a.tag) (todo.map σ) sn r rq y n)
    (req : releaseReq cx.p st a.tag = .ok (some (r, w))) (ht : a.val.tokens = w.tokens)
    (code : CodeAt cx ke T W st.store c fr)
    (hb : ke.blocks[fr.block]? = some blk) (endpc : ¬fr.pc < blk.stmts.size)
    (ed : blk.edge = askEdge r rq y n o) (hv : evalAtom fr.env (.var o) = some w) :
    SimOne cx ke T W eid es h (st, tr) (single fr st.store tr) := by
  obtain ⟨take, _, size, payload, pres⟩ := release_facts S.sigma R.rel R.req R.reply
  have hp := A.tokens
  rw [ht] at hp
  obtain ⟨ids, erase, perm⟩ := eraseAll_perm hp
  have tokens : pickTokens [w] rq.take = w.tokens := by rw [take]; simp [pickTokens]
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hev : eventK (kprog cx es) (single fr st.store tr).1 = some (.ask r [w]) := by
    simp [single, eventK, hblk, endpc, ed, askEdge, opRef, evalAtoms, hv]
  have hw : waitsK (kprog cx es) (single fr st.store tr).1 = true := by
    simp [single, waitsK, hblk, endpc, ed, askEdge]
  have hstep (inp : Input) : step (kprog cx es) (single fr st.store tr).1 inp =
      execEdge (kprog cx es) (single fr st.store tr).1 fr [] inp := by
    simp [step, single, hblk, endpc]
  let pending := tr ++ [Event.ask r [w]]
  refine .inr (.one (fun _ => rfl) ?_)
  suffices both : ∀ tr', SimRel cx ke T W eid
      (cleanE cx.p st (h pending) (a.tag :: todo) next, tr')
      (execEdge (kprog cx es) (single fr st.store tr).1 fr [] (h pending), tr') by
    have run : (single fr st.store tr).1.status = .run := rfl
    simp [tE, tK, tstep, traced, A.run, run, A.he, eventE, waitsE, hev, hw, hstep, stepE, req]
    exact both _
  intro tr'
  have host := F.reply hblk endpc ed R.req (vals := [w]) (by simp [evalAtoms, hv])
  rw [show tr ++ [Event.ask (opRef rq.name r rq.targs).ref [w]] = pending from rfl] at host
  generalize h pending = inp at host ⊢
  have hq : cx.p.sigma.requests[r.toNat]? = some rq := R.req
  have hq' : (kprog cx es).requests[r.toNat]? = some rq := R.req
  have args : evalAtoms fr.env #[Atom.var o].toList = some [w] := by simp [evalAtoms, hv]
  have dead : ({ fr with held := ids } : CoreK.Frame).lends (!rq.yields) #[.var o] [w]
      (rq.borrows.toList.map (·.toNat)) = true := F.guard rfl fun hg inp => by
    rw [hstep]
    simp [execEdge, single, hblk, ed, askEdge, opRef, args, hq', pres, tokens, erase, hg, CoreK.State.stuck]
  simp only [cleanE, req, execEdge, hblk, ed, askEdge, opRef, args, hq', pres, List.all_nil,
    Bool.not_true, Bool.false_eq_true, ite_false, tokens, erase, dead]
  cases inp with
  | none => exact A.waiting code
  | stop | resume => exact ⟨rfl, rfl, rfl, fun e => by cases e⟩
  | reply idx vals store =>
    obtain ⟨reply, hy, hlen⟩ := host
    have lt := (Array.getElem?_eq_some_iff.mp hy).choose
    have zero : idx = 0 := by omega
    subst idx
    rw [R.reply] at hy
    cases hy
    obtain rfl := List.eq_nil_of_length_eq_zero (hlen.trans payload)
    obtain ⟨dest, hd, hps⟩ := R.params
    have hd' : ((kprog cx es).entry fr.entry).blocks[n.toNat]? = some dest := by
      simp [Program.entry, A.entry, S.entry, hd]
    have find : findArm #[{ tag := y.tag, binds := #[], target := { block := n, args := #[] } }] y.tag =
        some { tag := y.tag, binds := #[], target := { block := n, args := #[] } } := by
      simp [findArm, ← Array.find?_toList]
    have empty : (kprog cx es).ownPos y.payload = #[] := by simp [Program.ownPos, payload]
    simp only [hq, Option.bind_some, R.reply, find, empty]
    simp [takeArm, goto, single, pickTokens, Program.lentTokens, hd', hps, evalAtoms, Env.bind]
    have A' : Cleaning cx ke T W eid σ { st with loans := [] } c { fr with loans := [] } vs a todo next sn :=
      { A with loans := rfl }
    exact A'.dropped S.lowered R.target perm

theorem releaseArg_tokens (p : EProgram) (r : UInt32) (ty : TyId) (w : Value) :
    (releaseArg p r ty w).tokens = w.tokens := by
  simp only [releaseArg]
  split
  · rfl
  · exact viewVal_tokens _ _

private theorem at_ask {o : VarId}
    (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (R : ReleaseSpec cx ke T W c (σ a.tag) (todo.map σ) sn r rq y n)
    (hw : ReleasedOn (cx.sig.kindOf (T (σ a.tag))) a.val w)
    (hb : ke.blocks[fr.block]? = some blk) (endpc : ¬fr.pc < blk.stmts.size)
    (here : CodeAt cx ke T W st.store c fr ∨ fr.pc = blk.stmts.size)
    (ed : blk.edge = askEdge r rq y n o)
    (hv : evalAtom fr.env (.var o) = some (releaseArg cx.p r (T (σ a.tag)) w)) :
    SimOne cx ke T W eid es h (st, tr) (single fr st.store tr) := by
  refine ask_step S F A R ?_ ?_ ?_ hb endpc ed hv
  · simp only [releaseReq, A.found, ← A.value.2, R.rel]
    unfold LCx.sig ReleasedOn at hw
    cases hk : cx.p.sigma.kindOf (T (σ a.tag)) <;> rw [hk] at hw <;> simp only at hw ⊢ <;>
      first | (rw [hw]; done) | simp only [hw.1]
  · rw [releaseArg_tokens]
    unfold ReleasedOn at hw
    cases hk : cx.sig.kindOf (T (σ a.tag)) <;> rw [hk] at hw <;> first | exact hw.2 | exact congrArg Value.tokens hw
  · rcases here with code | hpc
    · exact code
    refine Or.inr ⟨blk, hb, hpc, Or.inr ⟨_, _, _, _, _, _, _, o, w, A.hc,
      R.rel, R.req, R.reply, R.params, R.target, ed, hv, a.val, A.value.1, hw⟩⟩

/-- A direct ask can keep the initial CodeAt even if the pc is past the
end. After a case or view the pc reaches the end exactly, giving WaitAt. -/
private theorem rel_code {o : VarId} {ty : TyId}
    (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (R : ReleaseSpec cx ke T W c (σ a.tag) (todo.map σ) sn r rq y n)
    (hcls : relClass cx.sig (T (σ a.tag)) = ty)
    (hw : ReleasedOn (cx.sig.kindOf (T (σ a.tag))) a.val w)
    (hb : ke.blocks[fr.block]? = some blk) (hv : evalAtom fr.env (.var o) = some w)
    (here : CodeAt cx ke T W st.store c fr ∨ fr.pc = 0)
    (code : RelCode T c.kept r rq y n o ty (blk.stmts.toList.drop fr.pc) blk.edge) :
    SimOne cx ke T W eid es h (st, tr) (single fr st.store tr) := by
  have harg : releaseArg cx.p r (T (σ a.tag)) w =
      if ty = (rq.params[0]?).getD noRef then w else cx.sig.viewVal ((rq.params[0]?).getD noRef) w := by
    have hreq : cx.p.sigma.requests[r.toNat]? = some rq := R.req
    have hcls' : relClass cx.p.sigma (T (σ a.tag)) = ty := hcls
    simp only [releaseArg, hcls', hreq, Option.bind_some, beq_iff_eq, LCx.sig]
  dsimp only [RelCode] at code
  split at code
  · rename_i same
    obtain ⟨hss, ed⟩ := code
    apply at_ask S F A R hw hb (by simpa using List.drop_eq_nil_iff.mp hss) _ ed (by rw [harg]; simp only [same, ↓reduceIte]; exact hv)
    exact here.imp_right fun hpc => by simpa [hpc, eq_comm] using congrArg List.length hss
  rename_i differ
  obtain ⟨v, hfresh, _, hss, ed⟩ := code
  obtain ⟨hpc, stmt, hend⟩ := stmt_at hss
  have hm : Stmt.pure v (rq.params[0]?.getD noRef) (opRef "view" noRef) #[.var o] ∈
      blk.stmts.toList := stmt ▸ Array.getElem_mem_toList hpc
  have hbound : v.toNat < fr.env.size := by
    rw [A.envSize]
    exact (S.lowered.binds _ _ hb).2.1 _ hm
  let w' := cx.sig.viewVal (rq.params[0]?.getD noRef) w
  have Av := A.bind hfresh (fun _ h0 => (S.lowered.inputs _ _ _ hb h0).2.2.1 _ hm) w'
  let f := { fr with pc := fr.pc + 1, env := Env.bind fr.env [v] [w'] }
  have Af : Cleaning cx ke T W eid σ st c f vs a todo next sn := { Av with }
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  obtain ⟨bt, target⟩ : ∃ bt, (kprog cx es).kindOf (rq.params[0]?.getD noRef) = .cls bt := by
    have := (release_facts S.sigma R.rel R.req R.reply).2.1.resolve_left fun e => differ (hcls ▸ e)
    change (cx.sig.kindOf _).isCls = true at this
    rw [show (kprog cx es).kindOf = cx.sig.kindOf from funext (kindOf_entries es)]
    cases e : cx.sig.kindOf (rq.params[0]?.getD noRef) <;> simp_all [Kind.isCls]
  have reached : f.pc = blk.stmts.size := by
    have := List.drop_eq_nil_iff.mp hend
    rw [Array.length_toList] at this
    exact Nat.le_antisymm hpc this
  have moved : tK (kprog cx es) h (single fr st.store tr) = single f st.store tr := by
    have run : (single fr st.store tr).1.status = .run := rfl
    rw [show single fr st.store tr = ((single fr st.store tr).1, tr) from rfl,
      tK_quiet run (by simp [single, eventK, hblk, hpc, stmt]) (by simp [single, waitsK, hblk, hpc])]
    simp [single, step, hblk, hpc, stmt, execStmt, Program.making, evalAtoms, hv, target, opRef, f, w', Env.bind_one, viewVal_entries]
  exact .prepend (fun _ => rfl) moved rfl (at_ask (o := v) S (moved ▸ F.step) Af R hw hb (by simp [reached]) (Or.inr reached) ed
    (by rw [harg]; simp only [differ, ↓reduceIte]; exact Env.get_set_eq hbound))

private def releaseArms (n br : BlockId) (z : VarId) : Array Arm :=
  #[{ tag := "Empty", binds := #[], target := { block := n, args := #[] } },
    { tag := "Full", binds := #[z], target := { block := br, args := #[.var z] } }]

private theorem option_step {br : BlockId} {z o : VarId} {cls : TyId} {dest : Block}
    (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (R : ReleaseSpec cx ke T W c (σ a.tag) (todo.map σ) sn r rq y n)
    (kind : cx.sig.kindOf (T (σ a.tag)) = .opt cls)
    (hb : ke.blocks[fr.block]? = some blk) (hend : blk.stmts.toList.drop fr.pc = [])
    (ed : blk.edge = .case (.var (σ a.tag)) (releaseArms n br z))
    (hz : z ∉ c.kept) (ho : o ∉ c.kept)
    (hd : ke.blocks[br.toNat]? = some dest) (hps : dest.params = #[(o, cls)])
    (code : RelCode T c.kept r rq y n o cls dest.stmts.toList dest.edge) :
    SimOne cx ke T W eid es h (st, tr) (single fr st.store tr) := by
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hpc : ¬fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  let ks := (single fr st.store tr).1
  have stepK : tK (kprog cx es) h (single fr st.store tr) =
      (execEdge (kprog cx es) ks fr [] (h tr), tr) := by
    simp [single, tK, tstep, traced, eventK, waitsK, step, hblk, hpc, ed, ks]
  have hk : cx.p.sigma.kindOf (T (σ a.tag)) = .opt cls := kind
  have fit := (F.scrutinee hblk hpc ed (by simp [Program.entry, A.entry, S.entry]) S.lowered.types A.value.1).2
  have shell : a.val.shell = [] := by
    rcases fits_opt (p := kprog cx es) (by rw [kindOf_entries]; exact hk) fit with e | ⟨_, e, -⟩ <;> rw [e] <;> rfl
  -- What theorem 1 says of a `case` leaves two shapes.
  have casesVal : (caseTag a.val = some ("Empty", []) ∧ a.val.tokens = []) ∨
      ∃ v, caseTag a.val = some ("Full", [v]) ∧ a.val.tokens = v.tokens := by
    obtain ⟨v, tag, ws, arm, hv, hct, hf, hn, htok⟩ := F.case hblk hpc ed
    obtain rfl : a.val = v := Option.some.inj (A.value.1.symm.trans hv)
    have shape : (tag = "Empty" ∧ ws.length = 0) ∨ (tag = "Full" ∧ ws.length = 1) := by
      simp only [findArm, releaseArms, ← Array.find?_toList, List.find?_cons] at hf
      split at hf
      · rename_i e; cases hf; exact .inl ⟨(beq_iff_eq.mp e).symm, hn⟩
      split at hf
      · rename_i e; cases hf; exact .inr ⟨(beq_iff_eq.mp e).symm, hn⟩
      · cases hf
    have htok : a.val.tokens = ws.flatMap Value.tokens := by
      rw [shell, List.nil_append] at htok
      refine htok.resolve_right fun ⟨⟨i, e⟩, _⟩ => ?_
      rw [e] at hct
      cases hct
      rcases shape with ⟨e, -⟩ | ⟨e, -⟩ <;> exact absurd e (by decide)
    rcases shape with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero hl
      exact .inl ⟨hct, htok⟩
    · obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
      exact .inr ⟨w, hct, by simpa using htok⟩
  rcases casesVal with ⟨empty, notok⟩ | ⟨v, full, htok⟩
  · have none : releaseReq cx.p st a.tag = .ok none := by
      simp only [releaseReq, A.found, ← A.value.2, R.rel, hk, empty]
    obtain ⟨b, hb', ps⟩ := R.params
    have hn : ((kprog cx es).entry fr.entry).blocks[n.toNat]? = some b := by
      simp [Program.entry, A.entry, S.entry, hb']
    have find : findArm (releaseArms n br z) "Empty" =
        some { tag := "Empty", binds := #[], target := { block := n, args := #[] } } := rfl
    have perm := A.tokens
    rw [notok, List.nil_append] at perm
    refine .inr (.one (fun _ => rfl) ?_)
    rw [tE_quiet A.run (by simp [eventE, A.run, A.he, none]) (by simp [waitsE, A.run, A.he, none]), stepK]
    simp only [stepE, A.run, A.he, cleanE, none]
    simp [execEdge, hblk, ed, A.value.1, empty, caseHeld, shell, eraseAll,
      find, takeArm, goto, hn, ps, evalAtoms, Env.bind, ks, single]
    simpa only [A.run, single] using A.dropped (store := st.store) (tr := tr) S.lowered R.target perm
  · have arm : #[z] ∈ blk.edge.armBinds.toList := by simp [ed, releaseArms, Edge.armBinds]
    have tgt : Target.mk br #[.var z] ∈ blk.edge.targets.toList := by simp [ed, releaseArms, Edge.targets]
    have param : (o, cls) ∈ dest.params.toList := by simp [hps]
    have zb : z.toNat < fr.env.size := by
      rw [A.envSize]
      exact (S.lowered.binds _ _ hb).2.2 _ arm _ (by simp)
    have ob : o.toNat < (Env.bind fr.env [z] [v]).size := by
      rw [Env.size_bind, A.envSize]
      exact (S.lowered.binds _ _ hd).1 _ param
    have Az := A.bind hz (fun _ h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ arm _ (by simp)) v
    have Ao := Az.bind ho (by
      intro b h0
      have ne := (S.lowered.inputs _ _ _ hb h0).1 _ tgt
      exact (S.lowered.inputs _ _ _ hd h0).2.1 (fun e => ne (UInt32.toNat_inj.mp e)) _ param) v
    let f := { fr with block := br.toNat, pc := 0, env := Env.bind (Env.bind fr.env [z] [v]) [o] [v] }
    have Af : Cleaning cx ke T W eid σ st c f vs a todo next sn := { Ao with }
    have find : findArm (releaseArms n br z) "Full" =
        some { tag := "Full", binds := #[z], target := { block := br, args := #[.var z] } } := rfl
    have hd' : ((kprog cx es).entry fr.entry).blocks[br.toNat]? = some dest := by
      simp [Program.entry, A.entry, S.entry, hd]
    have moved : tK (kprog cx es) h (single fr st.store tr) = single f st.store tr := by
      rw [stepK]
      simp only [execEdge, hblk, ed, A.value.1, full, caseHeld, shell, eraseAll, ite_self, find]
      simp [takeArm, goto, hd', hps, evalAtoms, evalAtom, Env.bind_one, Env.get_set_eq zb, ks, single, f]
    exact .prepend (fun _ => rfl) moved rfl (rel_code (o := o) (w := v) S (moved ▸ F.step) Af R (by simp [relClass, LCx.sig] at kind ⊢; simp [kind]) (by rw [kind]; exact ⟨full, htok⟩) hd
        (Env.get_set_eq ob) (Or.inr rfl) code)

private theorem release_step (S : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (single fr st.store tr))
    (A : Cleaning cx ke T W eid σ st c fr vs a todo next sn)
    (code : CodeAt cx ke T W st.store c fr) :
    SimOne cx ke T W eid es h (st, tr) (single fr st.store tr) := by
  rcases code with ⟨blk, hb, hi⟩ | ⟨blk, hb, hpc, wait⟩
  · have here : CodeAt cx ke T W st.store c fr := Or.inl ⟨blk, hb, hi⟩
    have ctl := A.hc
    generalize hss : blk.stmts.toList.drop fr.pc = ss, hed : blk.edge = ed at hi
    cases hi with
    | silent hs _ => cases hs <;> simp_all
    | @release _ x ts next' r rq y n _ _ hc hr hq hy hp hw body =>
      rw [ctl] at hc
      cases hc
      have R : ReleaseSpec cx ke T W c (σ a.tag) (todo.map σ) sn r rq y n :=
        ⟨hr, hq, hy, hp, hw⟩
      subst ss ed
      split at body
      · rename_i cls kind
        obtain ⟨br, z, o, hz, ho, hend, edge, dest, hd, hps, rel⟩ := body
        exact option_step S F A R kind hb hend edge hz ho hd hps rel
      · rename_i other
        refine rel_code S F A R ?_ ?_ hb A.value.1 (Or.inl here) body
        · unfold relClass
          split
          · exact (other _ (by assumption)).elim
          · rfl
        unfold ReleasedOn
        split
        · exact (other _ (by assumption)).elim
        · rfl
    | _ => simp_all
  · rcases wait with ⟨_, _, _, _, _, he, _⟩ |
      ⟨x, ts, next', r, rq, y, n, o, w, hc, hr, hq, hy, hp, hw, edge, hv, v, hx, arg⟩
    · rw [A.hc] at he
      cases he
    rw [A.hc] at hc
    cases hc
    have R : ReleaseSpec cx ke T W c (σ a.tag) (todo.map σ) sn r rq y n :=
      ⟨hr, hq, hy, hp, hw⟩
    obtain rfl : a.val = v := Option.some.inj (A.value.1.symm.trans hx)
    exact at_ask S F A R arg hb (by simp [hpc]) (Or.inr hpc) edge hv

/-- One release of a cleanup. -/
theorem step_release : CaseGoal fun _ st => ∃ t todo next, st.ctl = .clean (t :: todo) next := by
  intro cx ke T W eid es h x y S F rel run clean
  obtain ⟨st, tr⟩ := x
  obtain ⟨ks, tr'⟩ := y
  obtain ⟨t, todo, next, he⟩ := clean
  obtain ⟨htr, hst, hsto, hm⟩ := rel
  simp only at htr hst hsto hm run he
  subst tr'
  obtain ⟨c, fr, hstack, hm⟩ := hm run
  have hks : (ks, tr) = single fr st.store tr := by
    rw [hsto, single, ← hstack, ← run, hst]
  rw [hks] at F ⊢
  rcases hm with ⟨σ, vs, M⟩ | E
  case inr =>
    obtain ⟨_, _, _, _, _, _, hn, _⟩ := E.next
    rw [he] at hn
    cases hn
  have rem := M.todo _ _ he
  have held := rem.2.1 t (List.mem_cons_self ..)
  obtain ⟨a, found⟩ : ∃ a, st.held.find? (·.tag == t) = some a :=
    Option.isSome_iff_exists.mp (by simpa using held)
  have tag : a.tag = t := beq_iff_eq.mp (List.find?_some (p := fun a : HoldE => a.tag == t) found)
  subst t
  obtain ⟨sn, hc, hn⟩ : ∃ sn, c.ctl = .clean (σ a.tag :: todo.map σ) sn ∧
      NextRel cx (Match.ctx σ st c fr) next sn := by
    have hv := M.ctl
    rw [he] at hv
    cases e : c.ctl <;> rw [e] at hv <;> simp only [CtlRel] at hv
    all_goals try contradiction
    obtain ⟨rfl, hn⟩ := hv
    exact ⟨_, rfl, hn⟩
  have below := M.ctlTags
  rw [he] at below
  exact release_step S F ⟨M.toAgrees, run, he, hc, found, rem, hn, by cases next <;> exact below⟩ M.code

end CoreE
