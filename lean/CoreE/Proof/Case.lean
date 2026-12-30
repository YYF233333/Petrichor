/-
Theorem 2, step 3: what a single-frame case of the simulation shows, and
what the cases share.

A case (`CaseGoal`) takes a related pair whose running Core-E state it picks
and shows `SimOne`: Core-E steps alone and the measure falls, or Core-K
follows with steps that show only what Core-E showed before or after its
step. A pop case (`PopGoal`) starts from a `Match` whose static continuation
does not begin with a jump to a merge block. The lemmas here relate holdings,
values and the code at a block's start for every case that needs them.
-/
module

public import CoreE.Proof.StepStmt
public import CoreE.Proof.Fair
import all CoreK.Check
import all CoreK.Value
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

/-- The Core-K program of a lowered entry list: Σ with the lowered entries. -/
abbrev kprog (cx : LCx) (es : Array Entry) : Program := { cx.sig with entries := es }

/-- What is observed of a traced Core-K state. -/
@[expose] def obsY (y : CoreK.State × List Event) : Status × List Event := (y.1.status, y.2)

/-- What is observed of a traced Core-E state. -/
@[expose] def obsX (x : State × List Event) : Status × List Event := (x.1.status, x.2)

/-- Core-K follows a step to `x` with `k + 1` steps, each of whose first `k` shows
what was shown before the step or after it and, while running, keeps one
frame. -/
@[expose] def Follows (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  ∃ k, SimRel cx ke T W eid x (iter (tK (kprog cx es) h) (k + 1) y) ∧
    ∀ i ≤ k, (obsY (iter (tK (kprog cx es) h) i y) = obsY y ∨ obsY (iter (tK (kprog cx es) h) i y) = obsX x) ∧
      ((iter (tK (kprog cx es) h) i y).1.status = .run → (iter (tK (kprog cx es) h) i y).1.stack.length = 1)

/-- What `SimStep` asks of one related pair: Core-E steps alone and the measure
falls, or Core-K follows. -/
@[expose] def SimOne (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  (SimRel cx ke T W eid (tE cx.p cx.e h x) y ∧ μE (tE cx.p cx.e h x) < μE x) ∨
  Follows cx ke T W eid es h (tE cx.p cx.e h x) y

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat} {es : Array Entry}
  {h : THost} {x : State × List Event} {y y' : CoreK.State × List Event}

theorem Follows.one (len : y.1.status = .run → y.1.stack.length = 1)
    (rel : SimRel cx ke T W eid x (tK (kprog cx es) h y)) : Follows cx ke T W eid es h x y :=
  ⟨0, rel, fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; exact ⟨Or.inl rfl, len⟩⟩

theorem Follows.prepend (len : y.1.status = .run → y.1.stack.length = 1) (step : tK (kprog cx es) h y = y')
    (obs : obsY y' = obsY y ∨ obsY y' = obsX x) (next : Follows cx ke T W eid es h x y') :
    Follows cx ke T W eid es h x y := by
  obtain ⟨k, rel, between⟩ := next
  refine ⟨k + 1, by rw [iter, step]; exact rel, ?_⟩
  rintro (_ | i) hi
  · exact ⟨Or.inl rfl, len⟩
  rw [iter, step]
  obtain ⟨shown, one⟩ := between i (Nat.le_of_succ_le_succ hi)
  exact ⟨shown.elim (fun e => obs.imp e.trans e.trans) Or.inr, one⟩

/-- Core-K steps of which nothing shows come before. -/
theorem Follows.after {n : Nat} (hn : iter (tK (kprog cx es) h) n y = y')
    (quiet : ∀ i ≤ n, obsY (iter (tK (kprog cx es) h) i y) = obsY y ∧
      (iter (tK (kprog cx es) h) i y).1.stack.length = 1)
    (next : Follows cx ke T W eid es h x y') : Follows cx ke T W eid es h x y := by
  induction n generalizing y with
  | zero => cases hn; exact next
  | succ n ih =>
    have first := (quiet 1 (by omega)).1
    refine .prepend (fun _ => (quiet 0 (Nat.zero_le _)).2) rfl (.inl first) (ih hn fun i hi => ?_)
    obtain ⟨shown, one⟩ := quiet (i + 1) (by omega)
    exact ⟨shown.trans first.symm, one⟩

/-- A Core-K step that shows nothing new. -/
theorem SimOne.prepend (len : y.1.status = .run → y.1.stack.length = 1) (step : tK (kprog cx es) h y = y')
    (obs : obsY y' = obsY y) (next : SimOne cx ke T W eid es h x y') : SimOne cx ke T W eid es h x y :=
  .inr (next.elim (fun r => .one len (step ▸ r.1)) (.prepend len step (.inl obs)))

end

/-- A traced run of one frame. -/
@[expose] def single (fr : CoreK.Frame) (store : Store) (tr : List Event) : CoreK.State × List Event :=
  (⟨[fr], store, .run⟩, tr)

/-- What the host answers to a request in a fair run: one of the replies that Σ
declares for it, with a payload of that reply's length. -/
theorem Fair.reply {cx : LCx} {es : Array Entry} {h : THost} {fr : CoreK.Frame} {store : Store} {tr : List Event}
    {blk : Block} {o : OpRef} {args : Array Atom} {l : Loc} {arms : Array Arm} {vals : List Value} {rq : Request}
    (F : Fair (kprog cx es) h (single fr store tr)) (hblk : fr.blk (kprog cx es) = blk)
    (hpc : ¬fr.pc < blk.stmts.size) (hed : blk.edge = .ask o args l arms)
    (hr : cx.sig.requests[o.ref.toNat]? = some rq) (hvals : evalAtoms fr.env args.toList = some vals) :
    match h (tr ++ [.ask o.ref vals]) with
    | .reply idx vs _ => ∃ y, rq.replies[idx]? = some y ∧ vs.length = y.payload.size
    | _ => True := by
  have ha := F.host 0
  have he : answerAt (kprog cx es) h (iter (tK (kprog cx es) h) 0 (single fr store tr)) =
      h (tr ++ [.ask o.ref vals]) := by
    simp [answerAt, iter, single, eventK, hblk, hpc, hed, hvals]
  rw [he] at ha
  generalize h (tr ++ [.ask o.ref vals]) = inp at ha ⊢
  cases inp with
  | reply idx vs s =>
    simp only [answerOk, awaits, iter, single, hblk, hpc, hed, ite_false] at ha
    rw [show (kprog cx es).requests[o.ref.toNat]? = some rq from hr] at ha
    obtain ⟨⟨y, hy, ht⟩, -⟩ := ha
    exact ⟨y, hy, by simpa using hasTys_length ht⟩
  | _ => trivial

/-- Related now, or after one Core-K step that shows what Core-E already
shows (the stop self-check's context test after an answer). -/
@[expose] def SimRelSoon (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (eid : Nat) (es : Array Entry) (h : THost) (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  SimRel cx ke T W eid x y ∨
    (obsY y = obsX x ∧ y.1.stack.length = 1 ∧ SimRel cx ke T W eid x (tK (kprog cx es) h y))

/-- The holdings Core-E keeps after `replace(x, e)` returns: the new holding
(tag `tn`, found as `hn`) takes the position and level of `x`'s (tag `to`,
found as `ho`), and `ho` goes last, to be released. (`retTo` on a `.replace`
frame.) -/
@[expose] def replaceHeldE (held : List HoldE) (tn to : Nat) (hn ho : HoldE) : List HoldE :=
  ((held.filter (·.tag != tn)).map fun h => if h.tag == to then { hn with level := ho.level } else h) ++ [ho]

/-- The renaming after a holding with tag `t` is re-recorded under the fresh
tag `t'` and the static side moves it to variable `z`. -/
@[expose] def renameAt (σ : Nat → VarId) (t' : Nat) (z : VarId) : Nat → VarId := fun u => if u = t' then z else σ u

/-- What a single-frame case assumes: `ke`, entry `eid` of `es`, is the
lowering of `cx.e` with witness `W` and types `T`; `cx.c` is the entry's
contract; Σ passes its check. -/
structure Setting (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (es : Array Entry) : Prop where
  lowered : Lowered cx ke T W
  entry : es[eid]? = some ke
  contract : cx.sig.contractOf cx.e.name = some cx.c
  sigma : checkSigma cx.sig = .ok ()

/-- A single-frame case: every related pair whose running Core-E state `P`
picks, in a run that theorem 1 covers, allows one step of the simulation. -/
@[expose] def CaseGoal (P : LCx → State → Prop) : Prop :=
  ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (x : State × List Event) (y : CoreK.State × List Event),
    Setting cx ke T W eid es → Fair (kprog cx es) h y → SimRel cx ke T W eid x y → x.1.status = .run → P cx x.1 →
    SimOne cx ke T W eid es h x y

/-- A pop case: from a `Match` whose static continuation does not start with
a merge jump, which `step_single` first runs (`step_merge`). -/
@[expose] def PopGoal (P : LCx → State → Prop) : Prop :=
  ∀ (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat) (es : Array Entry)
    (h : THost) (σ : Nat → VarId) (sE : State) (tr : List Event) (c : Cfg) (fr : CoreK.Frame) (vs : List EVar)
    (y : CoreK.State × List Event),
    Setting cx ke T W eid es → Fair (kprog cx es) h y → Match cx ke T W eid σ sE c fr vs → y.1.stack = [fr] → y.2 = tr →
    y.1.status = .run → y.1.store = sE.store → sE.status = .run → (∀ b l k, c.sk ≠ .out b l :: k) →
    P cx sE → SimOne cx ke T W eid es h (sE, tr) y

/-- What one related pair of runs must allow, as `SimStep` asks. -/
@[expose] def SimOneP (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) (x : Run × List Event)
    (y : CoreK.State × List Event) : Prop :=
  (SimRelP p wit (tP p h x) y ∧ μP (tP p h x) < μP x) ∨
  ∃ k, SimRelP p wit (tP p h x) (iter (tK { p.sigma with entries := es } h) (k + 1) y) ∧
    ∀ i ≤ k, obsY (iter (tK { p.sigma with entries := es } h) i y) = obsY y ∨
      obsY (iter (tK { p.sigma with entries := es } h) i y) = ((tP p h x).1.top.status, (tP p h x).2)

/-- What a stack case assumes. -/
structure StackSetting (p : EProgram) (es : Array Entry) (wit : Nat → Wit) : Prop where
  wit : WitOk p es wit
  size : es.size = p.entries.size
  sigma : checkSigma p.sigma = .ok ()

section

theorem rel_of_getElem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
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

end

section

variable {T : VarId → TyId} {args : List Atom} {ps V : List VarId}

/-- Where a block entered with `args` for its parameters `ps` reads an atom of
the arriving frame: in place where the atom is kept (`V`), else at the
parameter it went to. Fresh, distinct parameters give each place one source. -/
inductive Arrives (V : List VarId) (args : List Atom) (ps : List VarId) : Atom → Atom → Prop
  | keep {a : Atom} : (∀ z, a = .var z → z ∈ V) → Arrives V args ps a a
  | param {a : Atom} {y : VarId} : (a, y) ∈ args.zip ps → Arrives V args ps a (.var y)

theorem arrive_source (fresh : ∀ y ∈ ps, y ∉ V) (nd : ps.Nodup) {a a' d : Atom}
    (h : Arrives V args ps a d) (h' : Arrives V args ps a' d) : a = a' := by
  cases h with
  | keep hk =>
    cases h' with
    | keep => rfl
    | param hp => exact absurd (hk _ rfl) (fresh _ (List.of_mem_zip hp).2)
  | param hp =>
    cases h' with
    | keep hk => exact absurd (hk _ rfl) (fresh _ (List.of_mem_zip hp).2)
    | param hp' =>
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hp'
      rw [List.getElem_zip, Prod.mk.injEq] at ei ej
      have e := nd.eq_of_getElem_eq _ _ (ei.2.trans ej.2.symm)
      subst j
      exact ei.1.symm.trans ej.1

theorem arrive_eval {env : Env} {ws : List Value} (he : evalAtoms env args = some ws)
    (bound : ∀ y ∈ ps, y.toNat < env.size) (fresh : ∀ y ∈ ps, y ∉ V) (nd : ps.Nodup)
    {a d : Atom} (h : Arrives V args ps a d) :
    evalAtom (env.bind ps ws) d = evalAtom env a := by
  cases h with
  | keep hk => exact evalAtom_bind_not_mem fun z hz hm => fresh z hm (hk z hz)
  | param hp =>
    obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, Prod.mk.injEq] at ei
    obtain ⟨hlen, hval⟩ := evalAtoms_spec he
    simp only [List.length_zip, Nat.lt_min] at hi
    have hw : i < ws.length := hlen.symm ▸ hi.1
    rw [← ei.1, ← ei.2, evalAtom, hval i hi.1 hw]
    exact Env.get_bind_at hi.2 hw bound fun _ hj => nd.eq_of_getElem_eq hj hi.2

theorem arrive_type (ht : VarsTyped T args (ps.map T)) {x y : VarId}
    (h : Arrives V args ps (.var x) (.var y)) : T x = T y := by
  cases h with
  | keep => rfl
  | param hp =>
    refine ht.2 (.var x, T y) ?_ x rfl
    rw [List.zip_map_right]
    exact List.mem_map_of_mem hp

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {c co : Cfg} {sE : State} {fr : CoreK.Frame} {σ : Nat → VarId} {vs : List EVar}
  {b : BlockId} {live0 as args : List Atom} {ps V : List VarId}

/-- With fewer names it agrees as well. -/
theorem agree_sub {x : CoreE.Ctx} {gam gam' : Array (Option Atom)} (h : Agree x gam vs)
    (sub : ∀ (i : Nat) (a : Atom), gam'[i]? = some (some a) → gam[i]? = some (some a)) : Agree x gam' vs :=
  fun v hv a ha => h v hv a (sub _ a ha)

theorem forget_swap {gam : Array (Option Atom)} {ks ls : List VarId} {i : Nat} {a : Atom}
    (h : (forget (forget gam ks) ls)[i]? = some (some a)) : (forget gam ls)[i]? = some (some a) := by
  simp only [forget, Array.getElem?_map, Option.map_eq_some_iff] at h ⊢
  obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := h
  refine ⟨b, hb, ?_⟩
  cases b with
  | none => cases h
  | some b =>
    cases b with
    | lit => exact h
    | var z =>
      by_cases hz : ks.contains z = true
      · simp only [hz, ite_true] at h; cases h
      · simp only [hz, Bool.false_eq_true, ite_false] at h; exact h

theorem agree_forget {x : CoreE.Ctx} {gam : Array (Option Atom)} (h : Agree x gam vs)
    (ks : List VarId) : Agree x (forget gam ks) vs := by
  intro v hv a ha
  rw [forget, Array.getElem?_map] at ha
  obtain ⟨val, he, hv'⟩ := Option.map_eq_some_iff.mp ha
  apply h v hv a
  rw [he]
  cases val with
  | none => contradiction
  | some t =>
    cases t with
    | lit => exact congrArg some hv'
    | var z =>
      by_cases hz : z ∈ ks
      · simp [hz] at hv'
      · simpa [hz] using hv'

theorem quiet_jump {p : Program} {st : CoreK.State} {tr : List Event} {h : THost}
    {blk dest : Block} {ws : List Value} (hr : st.status = .run) (hs : st.stack = [fr])
    (hb : fr.blk p = blk) (hend : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .jump { block := b, args := args.toArray })
    (hd : (p.entry fr.entry).blocks[b.toNat]? = some dest)
    (hps : dest.params.toList = ps.map fun y => (y, T y)) (he : evalAtoms fr.env args = some ws) :
    tK p h (st, tr) =
      ({ st with stack := [{ fr with block := b.toNat, pc := 0, env := fr.env.bind ps ws }] }, tr) := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  rw [tK_quiet hr (by simp [eventK, hr, hs, hb, hn, hed]) (by simp [waitsK, hr, hs, hb, hn, hed])]
  simp [step, hr, hs, hb, hn, execEdge, hed, goto, hd, he, hps, Function.comp_def]

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {c : Cfg} {fr : CoreK.Frame} {blk : Block}
  {st : State} {σ : Nat → VarId} {vs : List EVar} {q : Prim} {args : List EV} {l : Loc} {as : List Atom}
  {s : CoreK.State} {tr : List Event}

theorem impl_exec {ss : List Stmt} {ed : Edge} {o : Op}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .exec o l as) :
    OpImpl cx ke T W c (opChecks cx o as) ss ed := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | op hc' hop => rw [hc] at hc'; cases hc'; exact hop
  | _ => simp_all

@[expose] def checkArms (good bad : BlockId) : Array Arm :=
  #[{ tag := "false", binds := #[], target := { block := bad, args := #[] } },
    { tag := "true", binds := #[], target := { block := good, args := #[] } }]

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

/-- Filtering out a tag removes just its one holding, even if other holdings
carry the same object id. -/
theorem split_tag {held : List HoldE} {a : HoldE} (ha : a ∈ held)
    (hu : (held.map HoldE.tag).Nodup) : held.Perm (a :: held.filter (·.tag != a.tag)) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  have hp : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
  have hn := (List.nodup_cons.mp ((hp.map HoldE.tag).nodup hu)).1
  have hf : (l ++ r).filter (·.tag != a.tag) = l ++ r := by
    refine List.filter_eq_self.mpr fun b hb => bne_iff_ne.mpr fun e => ?_
    exact hn (List.mem_map.mpr ⟨b, hb, e⟩)
  rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), ← List.filter_append, hf]
  exact hp

theorem held_result (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {a : HoldE} (ha : a ∈ st.held) {k : Nat} (hk : as[k]? = some (.var (σ a.tag))) :
    ∃ v, evs[k]? = some v ∧ v.tag = some a.tag ∧ v.v = a.val := by
  induction hv generalizing k with
  | nil => simp at hk
  | @cons v b _ _ hv _ ih =>
    cases k with
    | succ k => exact ih hk
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst b
      have hm := LRel.any_tag (t := a.tag) A.held (List.any_eq_true.mpr ⟨a, ha, by simp⟩)
      obtain ⟨t, ht, he, hh⟩ := hv.2.2 _ rfl hm
      obtain ⟨a', ha', rfl⟩ : ∃ a' ∈ st.held, a'.tag = t := by simpa [Match.ctx] using hh
      exact ⟨v, rfl, ht.trans (congrArg some (A.distinct a' ha' a ha he)),
        Option.some.inj (hv.1.symm.trans (A.vals a ha).1)⟩

/-- Follow the static takes in order. Each owning input contributes the
tokens of the holding removed at that step. -/
theorem take_results (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {held : List HoldE} {hs rest : List (Nat × VarId)} {pos : List UInt32}
    (sub : held.Sublist st.held) (hr : LRel (HoldRel σ) held hs) (ht : takeS hs as pos = some rest) :
    ∃ rem, takeAt held evs pos = some rem ∧ rem.Sublist st.held ∧ LRel (HoldRel σ) rem rest ∧
      Keeps ⟨σ, held, hs, st.env, fr.env⟩ ⟨σ, rem, rest, st.env, fr.env⟩ c.live st.tags vs ∧
      (held.flatMap (·.val.tokens)).Perm
        (pos.flatMap (fun k => ((evs.map EV.v)[k.toNat]?.map Value.tokens).getD []) ++
          rem.flatMap (·.val.tokens)) := by
  have tags (v : EVar) (_ : v ∈ vs) (ev : EV) (e : (st.env[v.toNat]?).join = some ev) : ev.Below st.tags :=
    fun t => A.envTags v.toNat ev t e
  unfold takeS at ht
  unfold takeAt
  induction pos generalizing held hs with
  | nil =>
    simp at ht
    subst rest
    exact ⟨held, rfl, sub, hr, ⟨fun _ _ _ _ h => h, fun _ _ => rfl, tags⟩, List.Perm.refl _⟩
  | cons k ks ih =>
    simp only [List.foldlM_cons] at ht ⊢
    match hk : as[k.toNat]? with
    | none | some (.lit _) => rw [hk] at ht; simp at ht
    | some (.var x) =>
      rw [hk] at ht
      by_cases hx : hs.any (·.2 == x)
      · simp only [hx, ite_true, Option.bind_eq_bind, Option.bind_some] at ht
        obtain ⟨a, ha, rfl⟩ := LRel.any_var hr hx
        obtain ⟨v, hvk, htag, hval⟩ := held_result A hv (sub.subset ha) hk
        have hm : held.any (·.tag == a.tag) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
        have hd : Distinct σ held := fun _ hi _ hj => A.distinct _ (sub.subset hi) _ (sub.subset hj)
        obtain ⟨rem, hrem, hsub, hrel, keep, hp⟩ :=
          ih (List.filter_sublist.trans sub) (takeTag_rel hr hd hm) ht
        refine ⟨rem, ?_, hsub, hrel, ?_, ?_⟩
        · simpa only [hvk, Option.bind_some, htag, takeTag, hm, ite_true, Option.bind_eq_bind] using hrem
        · exact (keeps_drop (x := ⟨σ, held, hs, st.env, fr.env⟩) (t := a.tag) tags).trans keep
        · have split := split_tag ha (A.unique.sublist (sub.map HoldE.tag))
          apply (split.flatMap_right (·.val.tokens)).trans
          rw [List.flatMap_cons, List.flatMap_cons, List.getElem?_map, hvk, Option.map_some,
            hval, Option.map_some, Option.getD_some, List.append_assoc]
          exact hp.append_left _
      · simp [hx] at ht

theorem contract_eq (S : Setting cx ke T W eid es) : contract cx.p cx.e = cx.c := by
  unfold contract
  rw [show cx.p.sigma.contractOf cx.e.name = some cx.c from S.contract]
  rfl

theorem at_target (L : Lowered cx ke T W) (hw : W fr.block = some c) (hpc : fr.pc = 0) :
    ∃ b, ke.blocks[fr.block]? = some b ∧ Impl cx ke T W c (b.stmts.toList.drop fr.pc) b.edge := by
  rw [hpc]
  exact L.blocks _ _ hw

theorem eval_held {held : List HoldE} {env : Env}
    (hv : ∀ a ∈ held, evalAtom env (.var (σ a.tag)) = some a.val) :
    evalAtoms env (((held.map (·.tag)).map σ).map Atom.var) = some (held.map (·.val)) := by
  induction held with
  | nil => rfl
  | cons a rest ih =>
    simp [evalAtoms, -List.map_map, hv a (by simp), ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))]

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {blk : Block}

variable {ks : CoreK.State} {tr : List Event} {v : Value} {y : VarId}

theorem plan_cases (A : Agrees cx ke T W eid σ st c fr vs) :
    (planVar cx c = none ∧ planOf cx.p st = none) ∨
    ∃ cv s n, planVar cx c = some (cv, s) ∧
      ((planOf cx.p st = none ∧ evalAtom fr.env (.var cv) = some (.ctx .sync n)) ∨
       (planOf cx.p st = some (s, n) ∧ evalAtom fr.env (.var cv) = some (.ctx .run n))) := by
  cases hcv : c.ctxVar with
  | none => left; simp [planVar, hcv, planOf, A.noCtx hcv]
  | some cv =>
    obtain ⟨_, k, n, he, hv, hk⟩ := A.runCtx cv hcv
    cases hslot : cx.p.sigma.storageId? "rt.task_plan" #[] with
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

theorem impl_plan {cv : VarId} {s : UInt32} {next : SPlanNext} {ss : List Stmt} {ed : Edge}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .plan cv s next) :
    ss = [] ∧ ∃ i go r chk co, ed = .case (.var cv)
      #[{ tag := "sync", binds := #[i], target := { block := go, args := #[] } },
        { tag := "run", binds := #[r], target := { block := chk, args := #[.var r] } }] ∧
      i ∉ c.live ∧ Params ke T go.toNat [] ∧ W go.toNat = some co ∧ PlanGo cx c next co := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | plan he _ _ _ hi _ _ _ _ _ _ _ _ _ hp hw hgo _ _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, _, _, rfl, hi, hp, hw, hgo⟩
  | _ => simp_all

theorem impl_plan_ret {ss : List Stmt} {ed : Edge} {cv : VarId} {s : UInt32} {as : List Atom}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .plan cv s (.ret as)) :
    ss = [] ∧ ∃ i go t chk, ed = .case (.var cv)
      #[{ tag := "sync", binds := #[i], target := { block := go, args := #[] } },
        { tag := "run", binds := #[t], target := { block := chk, args := #[.var t] } }] ∧
      i ∉ c.live ∧ Params ke T go.toNat [] ∧ W go.toNat = some { c with ctl := .ret as } := by
  obtain ⟨h0, i, go, r, chk, _, he, hi, hp, hw, hgo⟩ := impl_plan hi hc
  exact ⟨h0, i, go, r, chk, he, hi, hp, hw.trans (congrArg some hgo)⟩

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar}

theorem join_labels {defs : List (Label × List JParam × Expr)} {b : BlockId}
    {live : List VarId} {atK : List (EVar × VarId)} {plans : List Plan}
    (hj : JoinOk cx ke T W c defs b live atK plans) :
    (c.joins ++ plans.map (·.info)).map (·.label) = c.joins.map (·.label) ++ defs.map (·.1) := by
  rw [List.map_append]
  congr 1
  have h : ((defs.zip plans).map Prod.snd).map (fun p => p.info.label) =
      ((defs.zip plans).map Prod.fst).map Prod.fst := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun d hd => (hj.plan d hd).1
  rw [List.map_snd_zip (Nat.le_of_eq hj.len), List.map_fst_zip (Nat.le_of_eq hj.len.symm)] at h
  rw [List.map_map]
  exact h

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar}
  {evs : List EV} {as : List Atom} {xs : List EVar}

theorem bind_names {e : EEntry} {vs xs vs' : List EVar} (h : bindNames e vs xs = .ok vs') :
    vs' = vs ++ xs ∧ ∀ v ∈ xs, v.toNat < e.vars.size ∧ v ∉ vs := by
  unfold bindNames Scope.bindNames at h
  rw [except_bind_ok] at h
  obtain ⟨check, res⟩ := h
  constructor
  · split at res
    · exact (Except.ok.inj res).symm
    · cases res
  · clear res
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.forIn_cons] at check
      split at check
      · rename_i hx
        split at check
        · cases check
        · rename_i hn
          exact List.forall_mem_cons.mpr ⟨⟨hx, by simpa using hn⟩, ih check⟩
      · cases check

theorem bind_tags {env : Array (Option EV)} {n : Nat}
    (htags : ∀ (i : Nat) (ev : EV) t, (env[i]?).join = some ev → ev.tag = some t → t < n)
    (hb : ∀ ev ∈ evs, ev.Below n) :
    ∀ (i : Nat) (ev : EV) t, ((EEnv.bind env xs evs)[i]?).join = some ev → ev.tag = some t → t < n := by
  induction xs generalizing env evs with
  | nil => exact htags
  | cons v xs ih =>
    cases evs with
    | nil => exact htags
    | cons ev evs =>
      rw [EEnv.bind]
      refine ih ?_ (fun w hw => hb w (List.mem_cons_of_mem ev hw))
      intro i w t he ht
      simp only [Array.getElem?_setIfInBounds] at he
      split at he
      · split at he
        · cases he
          exact hb ev (List.mem_cons_self ..) t ht
        · contradiction
      · exact htags i w t he ht

-- Only a successful static lookup needs a matching value. `hs` ensures the Core-E write fits.
theorem agree_bind {x : CoreE.Ctx} {env : Array (Option EV)} {gam : Array (Option Atom)}
    (ha : Agree { x with envE := env } gam vs) (hr : LRel (VAgree x) evs as)
    (len : xs.length = as.length) (hs : ∀ v ∈ xs, v.toNat < env.size) :
    Agree { x with envE := EEnv.bind env xs evs } (bindG gam xs as) (vs ++ xs) := by
  induction hr generalizing xs env gam vs with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at len
    subst xs
    simpa [EEnv.bind, bindG] using ha
  | @cons ev a _ _ hva _ ih =>
    cases xs with
    | nil => simp at len
    | cons v xs =>
      have hv := hs v (List.mem_cons_self ..)
      rw [show vs ++ v :: xs = (vs ++ [v]) ++ xs by simp, EEnv.bind, bindG]
      refine ih ?_ (by simpa using len) (fun z hz => by simpa using hs z (List.mem_cons_of_mem v hz))
      intro z hz b hb
      by_cases he : z = v
      · subst z
        simp only [Array.getElem?_setIfInBounds, ↓reduceIte] at hb
        split at hb
        · cases hb
          exact ⟨ev, by simp [hv], hva⟩
        · contradiction
      · have ne : v.toNat ≠ z.toNat := fun e => he (UInt32.toNat_inj.mp e).symm
        simp only [Array.getElem?_setIfInBounds, ne, ↓reduceIte] at hb ⊢
        exact ha z (by simpa [he] using hz) b hb

variable {f : CoreE.Frame} {k : List CoreE.Frame} {sf : SFrame} {sk : List SFrame}

theorem append_value {x : CoreE.Ctx} {v : EV} {a : Atom}
    (r : LRel (VAgree x) evs as) (hva : VAgree x v a) :
    LRel (VAgree x) (evs ++ [v]) (as ++ [a]) := by
  induction r with
  | nil => exact .cons hva .nil
  | cons hv _ ih => exact .cons hv ih

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

variable {wit : Nat → Wit} {f : UInt32} {l : Loc} {blk : Block} {tail : List CoreK.Frame}

theorem case_step {p : Program} {a : Atom} {arms : Array Arm} {v : Value} {arm : Arm} {payload : List Value}
    {f : CoreK.Frame} (hr : ks.status = .run) (hs : ks.stack = [fr]) (hb : fr.blk p = blk)
    (hend : blk.stmts.toList.drop fr.pc = []) (hedge : blk.edge = .case a arms)
    (hv : evalAtom fr.env a = some v) (ht : caseTag v = some (arm.tag, payload))
    (hf : findArm arms arm.tag = some arm) (hshell : v.shell = []) (ha : takeArm p fr arm payload [] = .ok f) :
    tK p h (ks, tr) = ({ ks with stack := [f] }, tr) := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  rw [tK_quiet hr (by simp [eventK, hr, hs, hb, hn, hedge]) (by simp [waitsK, hr, hs, hb, hn, hedge])]
  have ch : caseHeld p fr a v = some fr.held := by cases a <;> simp [caseHeld, hshell, eraseAll]
  simp [step, hr, hs, hb, hn, execEdge, hedge, hv, ht, hf, ch, ha]

theorem check_case {p : Program} {ok : VarId} {good bad : BlockId} {b : Bool} {dest : Block}
    (hr : ks.status = .run) (hs : ks.stack = fr :: tail) (hb : fr.blk p = blk)
    (hend : blk.stmts.toList.drop fr.pc = [])
    (hedge : blk.edge = .case (.var ok) (checkArms good bad))
    (hv : fr.env.get ok = some (.bool b))
    (hdest : (p.entry fr.entry).blocks[(if b then good else bad).toNat]? = some dest) :
    tK p h (ks, tr) =
      ({ ks with stack := { fr with block := (if b then good else bad).toNat, pc := 0 } :: tail }, tr) := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  have hfind : findArm (checkArms good bad) (if b then "true" else "false") =
      some { tag := if b then "true" else "false", binds := #[],
             target := { block := if b then good else bad, args := #[] } } := by
    cases b <;> rfl
  rw [tK_quiet hr (by simp [eventK, hr, hs, hb, hn, hedge]) (by simp [waitsK, hr, hs, hb, hn, hedge])]
  simp [step, hr, hs, hb, hn, execEdge, hedge, evalAtom, hv, caseTag, caseHeld, Value.shell, eraseAll, hfind, takeArm, goto, hdest,
    evalAtoms, Env.bind_nil_right]

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply} {rq : Request}
  {r : UInt32} {l : Loc} {store : Store}

variable {js : List Nat}

variable {arms : List Arm} {rem : List HoldE} {rest : List (Nat × VarId)} {ids : List Value}

theorem inst_vars {env : Env} (he : evalAtoms env as = some vals) (pr : Pre) :
    (pr.inst as.toArray).vars.all (fun z => (env.get z).isSome) = true := by
  let atom : PArg → Atom
    | .arg i => as.toArray[i]?.getD (.lit .none)
    | .lit l => .lit l
  have get (a : PArg) (z : VarId) (ha : atom a = .var z) : (env.get z).isSome = true := by
    cases a with
    | lit => contradiction
    | arg i =>
      obtain ⟨hl, hg⟩ := evalAtoms_spec he
      simp only [atom, List.getElem?_toArray] at ha
      cases hi : as[i]? with
      | none => simp [hi] at ha
      | some b =>
        simp only [hi, Option.getD_some] at ha
        subst b
        obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hi
        have hv := hg i hlt (by omega)
        rw [e] at hv
        exact Option.isSome_iff_exists.mpr ⟨_, hv⟩
  apply List.all_eq_true.mpr
  intro z hz
  rw [Fact.vars, List.mem_flatMap] at hz
  obtain ⟨a, hm, hz⟩ := hz
  simp only [Pre.inst, List.toList_toArray, List.mem_map] at hm
  obtain ⟨leaf, _, rfl⟩ := hm
  cases leaf with
  | val a =>
    change z ∈ (match CArg.ofAtom (atom a) with
      | .var x => [x]
      | .read _ _ ls => atomVars ls.toList
      | _ => []) at hz
    cases ha : atom a with
    | lit => simp [ha, CArg.ofAtom] at hz
    | var x =>
      simp [ha, CArg.ofAtom] at hz
      exact get a z (hz.symm ▸ ha)
  | read s ts ls =>
    change z ∈ atomVars (ls.map atom).toArray.toList at hz
    rw [mem_atomVars, List.toList_toArray, List.mem_map] at hz
    obtain ⟨a, _, ha⟩ := hz
    exact get a z ha

end

section

private theorem held_map {σ : Nat → VarId} {hE : List HoldE} {hS : List (Nat × VarId)} :
    LRel (HoldRel σ) hE hS ↔ hS = hE.map (fun h => (h.level, σ h.tag)) := by
  constructor
  · intro hr
    induction hr with
    | nil => rfl
    | cons h _ ih => simp [ih, h.1, h.2]
  · rintro rfl
    induction hE with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ⟨rfl, rfl⟩ ih

/-- Core-E's and the lowering's holdings after `replace` agree. -/
theorem replace_held :
    ∀ (σ : Nat → VarId) (hE : List HoldE) (c : Cfg) (tn to : Nat) (hn ho : HoldE) (r xk : VarId),
      LRel (HoldRel σ) hE c.held → Distinct σ hE →
      hE.find? (·.tag == to) = some ho → hE.find? (·.tag == tn) = some hn →
      σ to = xk → σ tn = r →
      LRel (HoldRel σ) (replaceHeldE hE tn to hn ho) (replaceHeld c r xk) ∧ Distinct σ (replaceHeldE hE tn to hn ho) := by
  intro σ hE c tn to hn ho r xk hr hd hfo hfn hx hrn
  have hmo := List.mem_of_find?_eq_some hfo
  have hmn := List.mem_of_find?_eq_some hfn
  have hto : ho.tag = to := by simpa using List.find?_some hfo
  have htn : hn.tag = tn := by simpa using List.find?_some hfn
  subst xk r to tn
  constructor
  · have matchOld (h : HoldE) (hm : h ∈ hE) : (h.tag == ho.tag) = (σ h.tag == σ ho.tag) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨congrArg σ, hd h hm ho hmo⟩
    have old : LRel (HoldRel σ) (hE.filter (·.tag == ho.tag)) (c.held.filter (·.2 == σ ho.tag)) := by
      refine hr.filterMem fun h hm s hs => ?_
      rw [← hs.2, matchOld h hm]
    have level : (c.held.find? (·.2 == σ ho.tag)).map (·.1) = some ho.level := by
      rw [← List.head?_filter, held_map.mp old, List.head?_map, List.head?_filter, hfo]
      rfl
    have keep := held_map.mp (takeTag_rel hr hd (t := hn.tag) (List.any_eq_true.mpr ⟨hn, hmn, by simp⟩))
    rw [held_map]
    unfold replaceHeld replaceHeldE
    simp only [level, Option.getD_some, keep, List.map_append, List.map_map]
    apply congrArg (· ++ [(ho.level, σ ho.tag)])
    refine List.map_congr_left fun h hm => ?_
    simp only [Function.comp_apply, matchOld h (List.mem_filter.mp hm).1]
    split <;> rfl
  · have source (h : HoldE) (hm : h ∈ replaceHeldE hE hn.tag ho.tag hn ho) : ∃ a ∈ hE, a.tag = h.tag := by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        split
        · exact ⟨hn, hmn, rfl⟩
        · exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩
      · exact ⟨ho, hmo, by rw [List.mem_singleton.mp hm]⟩
    intro a ha b hb
    obtain ⟨a', ha', ea⟩ := source a ha
    obtain ⟨b', hb', eb⟩ := source b hb
    rw [← ea, ← eb]
    exact hd a' ha' b' hb'

end

section

/-- Re-recording a holding (`case` onto its payload, `Full` onto its
result) agrees with the lowering's moving it to the new variable. -/
theorem rerecord_held :
    ∀ (σ : Nat → VarId) (hE : List HoldE) (hS : List (Nat × VarId)) (t t' : Nat) (w : Value)
      (f : TyId → TyId) (x z : VarId),
      LRel (HoldRel σ) hE hS → Distinct σ hE → hE.any (·.tag == t) = true → σ t = x →
      (∀ h ∈ hE, h.tag < t') → z ∉ hS.map (·.2) →
      LRel (HoldRel (renameAt σ t' z)) (rerecord hE t t' w f) (refineS hS x [z]) ∧
        Distinct (renameAt σ t' z) (rerecord hE t t' w f) := by
  intro σ hE hS t t' w f x z hr hd ht hx hlt hz
  have newTag : renameAt σ t' z t' = z := ite_eq_left rfl
  have old (h : HoldE) (hm : h ∈ hE) : renameAt σ t' z h.tag = σ h.tag :=
    ite_eq_right (Nat.ne_of_lt (hlt h hm))
  constructor
  · obtain ⟨h₀, hm₀, rfl⟩ : ∃ h ∈ hE, h.tag = t := by simpa using ht
    have hr' : LRel (fun h s => h ∈ hE ∧ HoldRel σ h s) hE hS :=
      hr.imp fun _ hm _ _ hs => ⟨hm, hs⟩
    rw [refineS_one]
    unfold rerecord
    refine LRel.map ?_ hr'
    rintro h s ⟨hm, hs⟩
    have same : s.2 = x ↔ h.tag = h₀.tag := by
      rw [← hs.2, ← hx]
      exact ⟨hd h hm h₀ hm₀, congrArg σ⟩
    simp only [HoldRel, beq_iff_eq, same]
    split
    · exact ⟨hs.1, newTag⟩
    · exact ⟨hs.1, (old h hm).trans hs.2⟩
  · rw [← hr.vars] at hz
    have fresh (h : HoldE) (hm : h ∈ hE) : σ h.tag ≠ z :=
      fun e => hz (List.mem_map.mpr ⟨h.tag, List.mem_map_of_mem hm, e⟩)
    simp only [Distinct, rerecord, List.forall_mem_map]
    intro a ha b hb
    split <;> split <;> simp [newTag, old a ha, old b hb, fresh a ha, (fresh b hb).symm]
    exact hd a ha b hb

end

theorem param_bound {xs : List VarId} (hn : xs.Nodup) : xs.length ≤ 2 ^ 32 := by
  have nd : (xs.map UInt32.toNat).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (UInt32.toNat_inj.mp e)) hn)
  have sub : xs.map UInt32.toNat ⊆ List.range (2 ^ 32) := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (UInt32.toNat_lt x)
  simpa using nd.length_le_of_subset sub

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

variable {s : UInt32} {t : Nat} {cv z y pl : VarId} {n : PlanNext} {next : SPlanNext} {blk : Block}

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

variable {evs : List EV} {as : List Atom} {blk : Block}

/-- A statement's result is a new variable of the frame, which the operands do not read. -/
theorem bind_result {stmt : Stmt} (hL : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    {o : Op} {l : Loc} (hc : c.ctl = .exec o l as) (hb : ke.blocks[fr.block]? = some blk)
    (hm : stmt ∈ blk.stmts.toList) (hx : stmt.dst ∉ c.live) (v : Value) (block pc : Nat) :
    let f := { fr with block, pc, env := Env.bind fr.env [stmt.dst] [v] }
    stmt.dst.toNat < fr.env.size ∧ Agrees cx ke T W eid σ st c f vs ∧
      (LRel (VAgree (Match.ctx σ st c fr)) evs as → (∀ ev ∈ evs, ev.Below st.tags) →
        LRel (VAgree (Match.ctx σ st c f)) evs as) := by
  obtain ⟨A', keep⟩ := bind_fresh A (by simp [hc]) (zs := [stmt.dst]) (by simpa using hx)
    (fun b h => by simpa using (hL.inputs _ _ _ hb h).2.2.1 _ hm) [v]
  refine ⟨by rw [A.envSize]; exact (hL.binds _ _ hb).2.1 _ hm, { A' with }, fun hv ht => LRel.keep keep hv ?_ ht⟩
  intro z hz
  rw [Cfg.live, List.mem_eraseDups, hc]
  exact List.mem_append_right _ hz

theorem eval_bound {env : Env} {ps : List VarId} {vals : List Value} (hn : ps.Nodup) (hl : ps.length = vals.length)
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

/-- An arm binds its payload, and its block binds it again: the frame lands there
with the payload in the block's parameters. -/
theorem arm_lands (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    (hreg : ∀ todo n, c.ctl ≠ .clean todo n) (hb : ke.blocks[fr.block]? = some blk)
    {arm : Arm} {zs ps : List VarId} {vals : List Value}
    (hzB : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (hz : arm.binds.toList = zs) (ha : arm.target.args.toList = zs.map .var)
    (hp : Params ke T arm.target.block.toNat ps) (hzf : ∀ z ∈ zs, z ∉ c.live) (hpf : ∀ p ∈ ps, p ∉ c.live)
    (hzn : zs.Nodup) (hpn : ps.Nodup) (hlz : zs.length = vals.length) (hlp : ps.length = vals.length)
    (ids acquired : List Value) :
    ∃ f, takeArm (kprog cx es) { fr with held := ids } arm vals acquired =
        .ok { f with held := ids ++ acquired } ∧
      f.block = arm.target.block.toNat ∧ f.pc = 0 ∧ Agrees cx ke T W eid σ st c f vs ∧
      Keeps (Match.ctx σ st c fr) (Match.ctx σ st c f) c.live st.tags vs ∧
      evalAtoms f.env (ps.map .var) = some vals := by
  obtain ⟨b, htb, hps⟩ := hp
  have hym (p) (hp : p ∈ ps) : (p, T p) ∈ b.params.toList := by rw [hps]; exact List.mem_map_of_mem hp
  have hzv : ∀ z ∈ zs, z.toNat < fr.env.size := by
    rw [A.envSize, ← hz]
    exact (S.lowered.binds _ _ hb).2.2 _ hzB
  have hpv : ∀ p ∈ ps, p.toNat < (Env.bind fr.env zs vals).size := by
    rw [Env.size_bind, A.envSize]
    exact fun p hp => (S.lowered.binds _ _ htb).1 _ (hym p hp)
  obtain ⟨Az, kz⟩ := bind_fresh A hreg hzf (by
    rw [← hz]
    exact fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hzB) vals
  obtain ⟨Ap, kp⟩ := bind_fresh Az hreg hpf (by
    intro b0 h0 p hp
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    exact (S.lowered.inputs _ _ _ htb h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ (hym p hp)) vals
  have hev := eval_bound hzn hlz hzv
  refine ⟨{ fr with block := arm.target.block.toNat, pc := 0, env := Env.bind (Env.bind fr.env zs vals) ps vals },
    ?_, rfl, rfl, { Ap with }, kz.trans kp, eval_bound hpn hlp hpv⟩
  simp [takeArm, goto, Program.entry, A.entry, S.entry, htb, hz, ha, hev, hps, Function.comp_def]

/-- An arm without payload that gives its block a literal. -/
theorem lit_lands (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    (hreg : ∀ todo n, c.ctl ≠ .clean todo n) (hb : ke.blocks[fr.block]? = some blk)
    {y : VarId} {t : Target} {lit : Lit} {v : Value} (ht : t ∈ blk.edge.targets.toList)
    (ha : t.args = #[.lit lit]) (hl : lit.value = some v) (hp : Params ke T t.block.toNat [y]) (hy : y ∉ c.live)
    (tag : String) :
    ∃ f, takeArm (kprog cx es) fr { tag, binds := #[], target := t } [] [] = .ok f ∧
      f.block = t.block.toNat ∧ f.pc = 0 ∧ Agrees cx ke T W eid σ st c f vs ∧ evalAtom f.env (.var y) = some v := by
  obtain ⟨b, htb, hps⟩ := hp
  have hym : (y, T y) ∈ b.params.toList := by rw [hps]; simp
  have hyv : y.toNat < fr.env.size := by rw [A.envSize]; exact (S.lowered.binds _ _ htb).1 _ hym
  obtain ⟨Ap, -⟩ := bind_fresh A hreg (zs := [y]) (by simpa using hy) (by
    intro b0 h0 p hp
    obtain rfl := List.mem_singleton.mp hp
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    exact (S.lowered.inputs _ _ _ htb h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ hym) [v]
  refine ⟨{ fr with block := t.block.toNat, pc := 0, env := Env.bind fr.env [y] [v] }, ?_, rfl, rfl, { Ap with }, ?_⟩
  · simp [takeArm, goto, Program.entry, A.entry, S.entry, htb, ha, evalAtoms, evalAtom, hl, hps, Env.bind]
  · simp [evalAtom, Env.bind_one, Env.get_set_eq hyv]

/-- A value that brings no holding, in a variable the frame no longer reads. -/
theorem VAgree.plain {x : VarId} {v : Value} (hv : evalAtom fr.env (.var x) = some v) (hx : x ∉ c.live) :
    VAgree (Match.ctx σ st c fr) { v } (.var x) := by
  refine ⟨hv, (fun _ ht => by cases ht), ?_, fun _ h => by cases h⟩
  intro z hz held
  cases hz
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp held
  exact absurd (mem_live_held (List.mem_map.mpr ⟨a, ha, beq_iff_eq.mp he⟩)) hx

/-- An arm with one payload value, which takes no holding. -/
theorem arm_lands_one (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    (hreg : ∀ todo n, c.ctl ≠ .clean todo n) (hb : ke.blocks[fr.block]? = some blk)
    {z y : VarId} {t : Target} (hzB : #[z] ∈ blk.edge.armBinds.toList) (ht : t ∈ blk.edge.targets.toList)
    (ha : t.args = #[.var z]) (hp : Params ke T t.block.toNat [y]) (hz : z ∉ c.live) (hy : y ∉ c.live)
    (tag : String) (v : Value) :
    ∃ f, takeArm (kprog cx es) fr { tag, binds := #[z], target := t } [v] [] = .ok f ∧
      f.block = t.block.toNat ∧ f.pc = 0 ∧ Agrees cx ke T W eid σ st c f vs ∧
      Keeps (Match.ctx σ st c fr) (Match.ctx σ st c f) c.live st.tags vs ∧ evalAtom f.env (.var y) = some v := by
  obtain ⟨f, hf, hb, hpc, Af, keep, hv⟩ := arm_lands (arm := { tag, binds := #[z], target := t }) (zs := [z])
    (vals := [v]) S A hreg hb hzB ht rfl (by simp [ha]) hp (by simpa using hz) (by simpa using hy)
    (by simp) (by simp) rfl rfl fr.held []
  refine ⟨{ f with held := fr.held ++ [] }, hf, hb, hpc, { Af with ledger := by simpa using A.ledger }, keep, ?_⟩
  simpa [evalAtoms, Option.bind_eq_some_iff] using hv

/-- The code at this position implements the configuration, including any
leading steps of the lowering that emit no instructions. -/
@[expose] def Direct (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (fr : CoreK.Frame) : Prop :=
  ∃ b, ke.blocks[fr.block]? = some b ∧ Impl cx ke T W c (b.stmts.toList.drop fr.pc) b.edge

/-! ## A value and the frame that takes it -/

theorem one_value (M : Match cx ke T W eid σ st c fr vs) (he : st.ctl = .ret evs) {a : Atom} (hc : c.ctl = .ret [a]) :
    ∃ v, evs = [v] ∧ VAgree (Match.ctx σ st c fr) v a ∧ v.Below st.tags := by
  have hv := M.ctl
  rw [he, hc, CtlRel] at hv
  cases hv with
  | cons r tail =>
    cases tail
    exact ⟨_, rfl, r, M.ctlTags _ (by rw [he]; exact List.mem_cons_self ..)⟩

/-- The step that takes a value, where no merge does. -/
theorem ret_code {store : Store} (code : CodeAt cx ke T W store c fr) (hc : c.ctl = .ret as)
    (hcase : ∀ arms k, c.sk ≠ .case arms :: k) (hout : ∀ b l k, c.sk ≠ .out b l :: k) :
    ∃ c', SStep cx ke T W c c' ∧ Direct cx ke T W c' fr := by
  obtain ⟨blk, hb, hi⟩ := codeAt_first code (by simp [hc])
  generalize he : blk.edge = ed at hi
  generalize hs : blk.stmts.toList.drop fr.pc = ss at hi
  cases hi with
  | silent step more => exact ⟨_, step, blk, hb, by rw [he, hs]; exact more⟩
  | case _ hsk => exact absurd hsk (hcase _ _)
  | out _ hsk => exact absurd hsk (hout _ _ _)
  | _ => simp only [hc, reduceCtorEq] at *

/-- `c` without its top frame `sf`. -/
@[expose] def popCfg (c : Cfg) (sf : SFrame) (sk : List SFrame) : Cfg :=
  { c with ctl := .ret [], sk, lvl := match sf with | .scope => c.lvl - 1 | _ => c.lvl }

/-- The top frames go together, and below them the frame agrees on the variables
that the popped one sees. -/
theorem pop_frame (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret as)
    (hn : ∀ b l k, c.sk ≠ .out b l :: k) (ne : st.kont ≠ [] ∨ c.sk ≠ []) :
    ∃ f k sf sk vf, st.kont = f :: k ∧ c.sk = sf :: sk ∧ FrameRel (Match.ctx σ st c fr) f sf ∧
      FrameOk cx.e vf (c.joins.map (·.label)) f ∧ (∀ v ∈ vf, v ∈ vs) ∧
      Agrees cx ke T W eid σ { st with kont := k } (popCfg c sf sk) fr vf := by
  have hk := A.kont
  simp only [KontOk, hc] at hk
  obtain ⟨vf, sub, kr⟩ := hk
  have dep := A.depth
  have tags := A.kontTags
  generalize st.kont = kont at kr dep tags ne
  generalize esk : c.sk = frames at kr ne
  generalize ej : c.joins = joins at kr
  cases kr with
  | nil => simp at ne
  | outCase | outJoin => exact absurd esk (hn _ _ _)
  | @frame f sf k sk _ _ vk rel ok sub' tail =>
    subst joins
    refine ⟨f, k, sf, sk, vf, rfl, rfl, rel, ok, sub, { A with
      agree := fun v hv => A.agree v (sub v hv)
      depth := ?_
      kontTags := fun g hg => tags g (List.mem_cons_of_mem _ hg)
      kont := ⟨vk, sub', tail⟩ }⟩
    simp only [popCfg, ← dep]
    cases f <;> cases sf <;> first | rfl | contradiction

/-- The operands of what follows a stop self-check keep their values too. -/
theorem PlanRel.keep {x x' : Ctx} {cv : VarId} {s : UInt32} {t : Nat} {n : PlanNext} {next : SPlanNext}
    (hn : PlanRel x n next) (hc : c.ctl = .plan cv s next) (keep : Keeps x x' c.live st.tags vs)
    (tags : ∀ ev ∈ (Ctl.plan s t n).evs, ev.Below st.tags) : PlanRel x' n next := by
  have live : ∀ x ∈ next.vars, x ∈ c.live := by
    intro x hx
    simp [Cfg.live, hc, SCtl.vars, hx]
  cases n <;> cases next <;> simp only [PlanRel] at hn ⊢ <;> try contradiction
  · exact LRel.keep keep hn live tags
  · exact ⟨keep.agree _ _ (fun x hx => live x (mem_atomVars.mpr (by simp [hx]))) (tags _ (by simp [Ctl.evs])) hn.1, hn.2⟩
  · exact LRel.keep keep hn live tags

/-- A pair that `SimRelSoon` relates is simulated while Core-K keeps one frame. -/
theorem Follows.soon {x : State × List Event} {k : CoreK.State × List Event}
    (hlen : k.1.stack.length = 1)
    (step : SimRelSoon cx ke T W eid es h x (tK (kprog cx es) h k)) : Follows cx ke T W eid es h x k := by
  rcases step with hr | ⟨ho, hl, hr⟩
  · refine ⟨0, hr, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨Or.inl rfl, fun _ => hlen⟩
  · refine ⟨1, hr, ?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact ⟨Or.inl rfl, fun _ => hlen⟩
    · exact ⟨Or.inr ho, fun _ => hl⟩

end

end CoreE
