/-
Theorem 2, step 4: a run and its lowering's, started together, are related.
-/
module

public import CoreE.Proof.Lends
public import CoreE.Proof.Case
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower
import all CoreK.Statement

public section

namespace CoreE
open CoreK

-- Both bindings overwrite the same slots, including when a name occurs twice.
private theorem bind_related {R : EV → Atom → Prop} {evs : List EV} {atoms : List Atom}
    (h : LRel R evs atoms) (ns : List EVar) (env : Array (Option EV)) (gam : Array (Option Atom))
    (i : Nat) (hs : env.size = gam.size) (hi : Option.Rel R (env[i]?).join (gam[i]?).join) :
    Option.Rel R ((EEnv.bind env ns evs)[i]?).join ((bindG gam ns atoms)[i]?).join := by
  induction h generalizing ns env gam with
  | nil => cases ns <;> exact hi
  | cons hr _ ih =>
    cases ns with
    | nil => exact hi
    | cons n ns =>
      simp only [EEnv.bind, bindG]
      apply ih _ _ _ (by simp [hs])
      simp only [Array.getElem?_setIfInBounds, hs]
      split
      · split
        · exact .some hr
        · exact .none
      · exact hi

-- The two searches for a context stop at the same parameter.
private theorem first_ctx {sig : Program} {ps : List (EVar × TyId)} {xs : List VarId}
    {vs : List Value} {R : VarId → Value → Prop}
    (hx : xs.length = ps.length) (hv : vs.length = ps.length)
    (h : ∀ i (hi : i < ps.length), sig.kindOf ps[i].2 = .ctx →
      R (xs[i]'(by omega)) (vs[i]'(by omega))) :
    Option.Rel R (((xs.zip ps).find? fun (_, _, t) => sig.kindOf t == .ctx).map (·.1))
      (((ps.zip vs).find? fun ((_, t), _) => sig.kindOf t == .ctx).map (·.2)) := by
  induction ps generalizing xs vs with
  | nil => simp
  | cons p ps ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        simp only [List.zip_cons_cons, List.find?_cons]
        split
        · have eq_ctx : ∀ k : Kind, (k == .ctx) = true → k = .ctx := by
            intro k hk
            cases k <;> first | rfl | contradiction
          exact .some (h 0 (by simp) (eq_ctx _ ‹_ = true›))
        · apply ih (by simpa using hx) (by simpa using hv)
          intro i hi
          exact h (i + 1) (by simpa)

-- A distinct list of UInt32 variables has room for every parameter index.
private def owned (cx : LCx) : List Nat :=
  (List.range cx.e.params.length).filter fun j => cx.sig.owns ((cx.e.params[j]?.map (·.2)).getD noRef)

private theorem owned_lt {cx : LCx} {j : Nat} (hj : j ∈ owned cx) : j < cx.e.params.length :=
  List.mem_range.mp (List.mem_filter.mp hj).1

private def inputHold (cx : LCx) (vs : List Value) (jt : Nat × Nat) : HoldE :=
  { level := 0, tag := jt.2, val := vs[jt.1]?.getD default, ty := (cx.e.params[jt.1]?.map (·.2)).getD noRef }

private theorem input_ledger {cx : LCx} {vs : List Value} (hv : vs.length = cx.e.params.length)
    (hb : cx.e.params.length ≤ 2 ^ 32) (hh : cx.e.params.map (·.2) = cx.c.inputs.toList) :
    pickTokens vs (cx.sig.ownPos cx.c.inputs) =
      ((owned cx).zipIdx.map (inputHold cx vs)).flatMap (·.val.tokens) := by
  have hs : cx.c.inputs.size = cx.e.params.length := by
    rw [← Array.length_toList, ← hh, List.length_map]
  have ht (i : Nat) : cx.c.inputs[i]? = cx.e.params[i]?.map (·.2) := by
    rw [← Array.getElem?_toList, ← hh, List.getElem?_map]
  have hp : (cx.sig.ownPos cx.c.inputs).toList = (owned cx).map UInt32.ofNat := by
    simp only [Program.ownPos, Array.toList_map, hs, ht, owned]
  rw [pickTokens, hp, List.flatMap_map, List.flatMap_map]
  let tokens := fun j : Nat => (vs[j]?.getD default).tokens
  calc
    _ = (owned cx).flatMap tokens := by
      apply congrArg List.flatten
      apply List.map_congr_left
      intro j hj
      have hjv : j < vs.length := hv.symm ▸ owned_lt hj
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (owned_lt hj) hb)]
      simp [tokens, hjv]
    _ = _ := by
      conv => lhs; rw [← List.zipIdx_map_fst 0 (owned cx), List.flatMap_map]
      rfl

-- Tags count only the owning inputs. Recover a parameter position before

-- looking up the corresponding block variable.
private def inputVar (cx : LCx) (xs : List VarId) (t : Nat) : VarId :=
  xs.getD ((owned cx).getD t 0) 0

private theorem var_of_tag {cx : LCx} (xs : List VarId) {j t : Nat}
    (ht : (owned cx).idxOf? j = some t) : inputVar cx xs t = xs.getD j 0 := by
  obtain ⟨hlt, he, _⟩ := List.idxOf?_eq_some_iff.mp ht
  simp only [inputVar, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, he]

private theorem hold_info {cx : LCx} {vs : List Value} {h : HoldE}
    (hm : h ∈ (owned cx).zipIdx.map (inputHold cx vs)) :
    ∃ j, j < cx.e.params.length ∧ (owned cx).idxOf? j = some h.tag ∧
      h.val = vs[j]?.getD default ∧ h.ty = (cx.e.params[j]?.map (·.2)).getD noRef := by
  obtain ⟨⟨j, t⟩, hjt, rfl⟩ := List.mem_map.mp hm
  obtain ⟨ht, hj⟩ := List.mem_zipIdx' hjt
  have nd : (owned cx).Nodup := List.Pairwise.filter _ List.nodup_range
  refine ⟨j, owned_lt (List.fst_mem_of_mem_zipIdx hjt),
    List.idxOf?_eq_some_iff.mpr ⟨ht, hj.symm, ?_⟩, rfl, rfl⟩
  exact fun i hi he => Nat.ne_of_lt hi (nd.getElem_inj.mp (he.trans hj))

private theorem input_holds (cx : LCx) (xs : List VarId) (vs : List Value) :
    LRel (HoldRel (inputVar cx xs)) ((owned cx).zipIdx.map (inputHold cx vs))
      ((owned cx).map fun j => (0, xs.getD j 0)) := by
  apply rel_of_getElem (by simp)
  intro i hi _
  have ht : i < (owned cx).length := by simpa using hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  exact ⟨rfl, by simp [inputVar, inputHold, List.getD_eq_getElem?_getD, ht]⟩

private theorem input_val {cx : LCx} {xs : List VarId} (vs : List Value) (v : Value)
    (hx : xs.length = cx.e.params.length) (hn : xs.Nodup) {j : Nat} (hj : j < xs.length) :
    ValRel (inputVar cx xs) ((owned cx).zipIdx.map (inputHold cx vs))
      ((owned cx).map fun i => (0, xs.getD i 0)) { v, tag := (owned cx).idxOf? j } (.var xs[j]) := by
  have hg : xs.getD j 0 = xs[j] := by simp [List.getD_eq_getElem?_getD, hj]
  constructor
  · intro t ht _
    rw [var_of_tag xs ht, hg]
  · rintro x he hh
    cases he
    obtain ⟨h, hm, he⟩ := LRel.any_var (input_holds cx xs vs) hh
    obtain ⟨i, hi, ht, _, _⟩ := hold_info hm
    have hij : i = j := (hn.getD_inj (hx.symm ▸ hi) hj).mp
      ((var_of_tag xs ht).symm.trans (he.trans hg.symm))
    subst i
    exact ⟨h.tag, ht, he, List.any_eq_true.mpr ⟨h, hm, by simp⟩⟩
  · intro l h; cases h

private theorem input_bindings {cx : LCx} {xs : List VarId} {vs : List Value} {env : Env}
    (hx : xs.length = cx.e.params.length) (hv : vs.length = cx.e.params.length) (hn : xs.Nodup)
    (hread : ∀ i (hi : i < xs.length) (hj : i < vs.length), evalAtom env (.var xs[i]) = some vs[i])
    (store : Store) (i : Nat) :
    Option.Rel (fun ev a => ev.Below (owned cx).length ∧ evalAtom env a = some ev.v ∧
        ValRel (inputVar cx xs) ((owned cx).zipIdx.map (inputHold cx vs))
          ((owned cx).map fun j => (0, xs.getD j 0)) ev a)
      ((startE cx.p cx.e vs store).env[i]?).join
      ((bindG (Array.replicate cx.e.vars.size none) (cx.e.params.map (·.1)) (xs.map .var))[i]?).join := by
  unfold startE
  apply bind_related _ _ _ _ _ (by simp)
  · simp only [Array.getElem?_replicate]
    split <;> exact .none
  · apply rel_of_getElem (by simp [hx, hv])
    intro j _ hj
    have hjx : j < xs.length := by simpa using hj
    simp only [List.getElem_zipWith, List.getElem_range, List.getElem_map]
    exact ⟨fun _ ht => (List.idxOf?_eq_some_iff.mp ht).choose,
      hread j hjx (by omega), input_val vs _ hx hn hjx⟩

private theorem input_distinct {cx : LCx} {xs : List VarId} (vs : List Value)
    (hx : xs.length = cx.e.params.length) (hn : xs.Nodup) :
    Distinct (inputVar cx xs) ((owned cx).zipIdx.map (inputHold cx vs)) := by
  intro h hm h' hm' he
  obtain ⟨i, hi, ht, _, _⟩ := hold_info hm
  obtain ⟨j, hj, ht', _, _⟩ := hold_info hm'
  rw [var_of_tag xs ht, var_of_tag xs ht'] at he
  have hij := (hn.getD_inj (hx.symm ▸ hi) (hx.symm ▸ hj)).mp he
  subst j
  exact Option.some.inj (ht.symm.trans ht')

private theorem rel_cases {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) : (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ R x y := by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some h => exact .inr ⟨_, _, rfl, rfl, h⟩

private theorem start_unique (p : EProgram) (e : EEntry) (vs : List Value) (store : Store) :
    ((startE p e vs store).held.map (·.tag)).Nodup := by
  simp only [startE, List.map_map]
  rw [show ∀ (l : List Nat) (f : Nat × Nat → HoldE), (∀ x, (f x).tag = x.2) →
      l.zipIdx.map ((·.tag) ∘ f) = List.range l.length from by
    intro l f hf
    rw [show ((·.tag) ∘ f) = Prod.snd from funext fun x => hf x]
    simp [List.range_eq_range']]
  · exact List.nodup_range
  · intro x; rfl

private theorem start_match {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg}
    {kp : Program} {eid : Nat} {vs : List Value} (store : Store)
    (low : Lowered cx ke T W) (he : kp.entry eid = ke) (hv : vs.length = cx.e.params.length)
    (hfit : ∀ pv ∈ cx.e.params.zip vs, cx.sig.kindOf pv.1.2 = .ctx →
      ∃ k n, pv.2 = .ctx k n ∧ k ∈ cx.c.ctxs)
    (hlent : cx.p.sigma.lentTokens (cx.e.params.map (·.2)) vs =
      kp.lentTokens ((kp.contractOf ke.name).getD default).inputs.toList vs) :
    ∃ c σ, W 0 = some c ∧ Match cx ke T W eid σ (startE cx.p cx.e vs store) c
      (enter kp eid vs (pickTokens vs (cx.sig.ownPos cx.c.inputs))) (cx.e.params.map (·.1)) := by
  obtain ⟨xs, ⟨blk, hb, hp⟩, hx, hn, hty, hw⟩ := low.start
  have hnames : blk.params.toList.map (·.1) = xs := by simp [hp, Function.comp_def]
  let env := Env.bind (Array.replicate ke.vars.size none) xs vs
  have hread (i : Nat) (hi : i < xs.length) (hj : i < vs.length) :
      evalAtom env (.var xs[i]) = some vs[i] := by
    apply Env.get_bind_at hi hj _ (fun _ h => hn.eq_of_getElem_eq h hi)
    intro x h
    have hm : (x, T x) ∈ blk.params.toList := by rw [hp]; exact List.mem_map_of_mem h
    simpa using (low.binds 0 blk hb).1 _ hm
  have henv := input_bindings (cx := cx) hx hv hn hread store
  have hctx := first_ctx (sig := cx.sig) (R := fun x v =>
      x ∈ xs ∧ evalAtom env (.var x) = some v ∧ ∃ k n, v = .ctx k n ∧ k ∈ cx.c.ctxs) hx hv (by
    intro i hi hk
    have hm := List.getElem_mem (l := cx.e.params.zip vs) (n := i) (by simp [hv, hi])
    rw [List.getElem_zip] at hm
    exact ⟨List.getElem_mem (by omega), hread i (by omega) (by omega), hfit _ hm hk⟩)
  obtain ⟨b, hblock, himpl⟩ := low.blocks 0 _ hw
  simp only [enter, he, hb, Option.getD_some, hnames]
  refine ⟨_, inputVar cx xs, hw, {
    entry := rfl
    agree := ?_
    held := input_holds cx xs vs
    distinct := input_distinct vs hx hn
    unique := start_unique _ _ _ _
    envESize := by simp [startE]
    vals := ?_
    ledger := List.Perm.of_eq (input_ledger hv (hx ▸ param_bound hn) low.head.1)
    tags := ?_
    envTags := ?_
    kontTags := by intro f hf; cases hf
    lent := hlent
    loans := rfl
    envSize := by simp
    depth := rfl
    kont := ⟨_, fun _ h => h, .nil⟩
    labels := .nil
    runCtx := ?_
    noCtx := ?_
    ctxStart := fun c0 => low.ctxVar 0 _ c0 hw
    code := Or.inl ⟨b, hblock, by simpa using himpl⟩
    ctl := rfl
    wellScoped := by intro e' he'; cases he'; exact low.wellScoped
    todo := fun _ _ h => by cases h
    ctlTags := by intro ev hev; cases hev
  }⟩
  · intro v _ a ha
    have hr := rel_cases (henv v.toNat)
    simp only at ha
    simp [ha] at hr
    obtain ⟨ev, hev, _, hag⟩ := hr
    exact ⟨ev, hev, hag⟩
  · intro h hm
    obtain ⟨i, hi, ht, hval, htyp⟩ := hold_info (cx := cx) (vs := vs) hm
    have hix : i < xs.length := by omega
    have hiv : i < vs.length := by omega
    have hm' := List.getElem_mem (l := xs.zip cx.e.params) (n := i) (by simp [hx, hi])
    rw [List.getElem_zip] at hm'
    rw [var_of_tag xs ht, hval, htyp]
    simpa [List.getD_eq_getElem?_getD, hix, hiv, hi] using And.intro (hread i hix hiv) (hty _ hm')
  · intro h hm
    obtain ⟨_, _, ht, _, _⟩ := hold_info (cx := cx) (vs := vs) hm
    exact (List.idxOf?_eq_some_iff.mp ht).choose
  · intro i ev t hi ht
    have hr := rel_cases (henv i)
    simp [hi] at hr
    obtain ⟨_, _, h, _⟩ := hr
    exact h t ht
  · intro cv hc
    rcases rel_cases hctx with ⟨h, _⟩ | ⟨x, _, heq, hcv, hin, hget, k, n, rfl, hk⟩
    · cases h.symm.trans hc
    · have hxc := Option.some.inj (heq.symm.trans hc)
      subst cv
      exact ⟨⟨blk, hb, hnames.symm ▸ hin⟩, k, n, hcv, hget, hk⟩
  · intro hc
    rcases rel_cases hctx with ⟨_, h⟩ | ⟨_, _, heq, _⟩
    · exact h
    · cases heq.symm.trans hc

-- Computing ownership follows base classes. Changing the entries leaves

/-- The run's context fits entry `eid`'s contract: each `Ctx` argument is a
context the entry runs in. The lowering omits the stop self-check from an entry
that runs only in sync(i) (§8.2.3 point 5); a `call` passes the caller's context
on, to an entry that accepts every context the caller runs in. -/
@[expose] def CtxFits (p : EProgram) (eid : Nat) (vs : List Value) : Prop :=
  ∀ c, p.sigma.contractOf (p.entry eid).name = some c →
    ∀ pv ∈ (p.entry eid).params.zip vs, p.sigma.kindOf pv.1.2 = .ctx → ∃ k n, pv.2 = .ctx k n ∧ k ∈ c.ctxs

/-- A run and its lowering's, started together, are related. -/
theorem start_rel :
    ∀ (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (eid : Nat) (vs : List Value) (store : Store),
      WitOk p es wit → eid < p.entries.size → vs.length = (p.entry eid).params.length → CtxFits p eid vs →
      SimRelP p wit (startP p eid vs store, []) (start { p.sigma with entries := es } eid vs store, []) := by
  intro p es wit eid vs store hw hid hv hfit
  obtain ⟨hp, he, hc, hke, low⟩ := hw eid hid
  have hent : p.entry eid = (wit eid).cx.e := by simp [EProgram.entry, hid, he]
  have hcon : p.sigma.contractOf (p.entry eid).name = some (wit eid).cx.c := by
    rw [hent, he]
    exact hc
  have fits := hfit _ hcon
  rw [hent] at hv fits hcon
  rw [← hp] at fits
  let kp : Program := { p.sigma with entries := es }
  have hk : kp.entry eid = (wit eid).ke := by simp [Program.entry, kp, hke]
  have hkc : kp.contractOf (kp.entry eid).name = some (wit eid).cx.c := by
    rw [hk, low.name]
    exact hcon
  have hlent : (wit eid).cx.p.sigma.lentTokens ((wit eid).cx.e.params.map (·.2)) vs =
      kp.lentTokens ((kp.contractOf (wit eid).ke.name).getD default).inputs.toList vs := by
    rw [← hk, hkc, hp, low.head.1]
    exact (lentTokens_entries p.sigma es _ vs).symm
  obtain ⟨c, σ, _, hm⟩ := start_match store low hk hv fits hlent
  unfold LCx.sig at hm
  rw [hp] at hm
  refine ⟨hid, ?_, fun _ => .nil⟩
  change SimRel (wit eid).cx (wit eid).ke (wit eid).T (wit eid).W eid
    (startE p (p.entry eid) vs store, []) (start kp eid vs store, [])
  rw [hent]
  simp only [start, hkc, Option.getD_some]
  rw [show kp.ownPos = p.sigma.ownPos from ownPos_entries p.sigma es]
  exact ⟨rfl, rfl, rfl, fun _ => ⟨c, _, rfl, .inl ⟨σ, _, hm⟩⟩⟩

/-- A call within the entry's contract starts as `start_rel` asks. -/
theorem ready_fits {p : EProgram} {es : Array Entry} {wit : Nat → Wit} {eid : Nat} {vs : List Value} {store : Store}
    (hw : WitOk p es wit) (hsize : es.size = p.entries.size)
    (R : Ready { p.sigma with entries := es } eid vs store) :
    eid < p.entries.size ∧ vs.length = (p.entry eid).params.length ∧ CtxFits p eid vs := by
  obtain ⟨hid, ⟨c, hc, hvs, x, hx, hctx⟩, -⟩ := R
  have hid : eid < p.entries.size := hsize ▸ hid
  obtain ⟨hp, he, hcon, hke, low⟩ := hw eid hid
  have hent : p.entry eid = (wit eid).cx.e := by simp [EProgram.entry, hid, he]
  have hk : ({ p.sigma with entries := es } : Program).entry eid = (wit eid).ke := by simp [Program.entry, hke]
  have hc' : c = (wit eid).cx.c := by
    rw [hk, low.name, he] at hc
    exact Option.some.inj (hc.symm.trans hcon)
  have head := low.head.1
  rw [← hc', ← hent] at head
  have hl : vs.length = (p.entry eid).params.length := by
    rw [hasTys_length hvs, ← head, List.length_map]
  refine ⟨hid, hl, fun d hd pv hpv hkind => ?_⟩
  obtain rfl : d = c := by
    rw [hent, he, hcon] at hd
    exact (Option.some.inj hd).symm.trans hc'.symm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpv
  rw [List.length_zip] at hj
  rw [List.getElem_zip] at hkind ⊢
  have hj' : j < d.inputs.toList.length := by rw [← head, List.length_map]; omega
  have ht : d.inputs.toList[j] = (p.entry eid).params[j].2 := by simp [← head]
  have hfit := hasTys_get hvs j (by omega) hj'
  rw [ht] at hfit
  have hkind' : ({ p.sigma with entries := es } : Program).kindOf (p.entry eid).params[j].2 = .ctx :=
    (kindOf_entries es _).trans hkind
  obtain ⟨k, n, hv⟩ := Value.ofKind_ctx (ofKind_of_fits hkind' rfl hfit)
  have := List.all_eq_true.mp hctx _ (List.getElem_mem (by omega : j < vs.length))
  simp only [hv, Value.inCtx, beq_iff_eq] at this
  exact ⟨k, n, hv, this ▸ hx⟩

end CoreE
