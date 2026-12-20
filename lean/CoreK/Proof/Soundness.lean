/-
Soundness of admission on the subset: a program that passes `check`, started
within its entry contract and run against any host that answers within Σ,
never reaches a stuck state. Every `end` it executes hands over exactly the
holdings its contract names and leaves none behind, since an `end` that left
one would be the stuck state `leak`.
-/
import CoreK.Proof.Edge

namespace CoreK
open Std

variable {p : Program}

theorem inv_of {st : State} (hrun : st.status = .run) {f : Frame} {rest : List Frame} {store : Store}
    (hs : p.storeOk store) (hf : FrameOk p f) (hr : CallersOk p f.entry rest) :
    Inv p { st with stack := f :: rest, store } := by
  simp only [Inv, hrun]; exact ⟨hs, hf, hr⟩

theorem ctxOf_ds (p : Program) (e : Nat) : (ctxOf p e).ds = defSites (p.entry e) := rfl

theorem frame_blk {fr : Frame} (hb : fr.block < (p.entry fr.entry).blocks.size) :
    fr.blk p = (p.entry fr.entry).blocks[fr.block] := by
  simp [Frame.blk, hb]

/-- The holdings left after taking positions `pos` of the arguments. -/
theorem take_args {env : Env} {S S' : List VarId} {held : List UInt64} {args : Array Atom} {vs : List Value}
    {pos : Array UInt32} (hheld : held.Perm (flat env S)) (ht : takeAll S (picks args pos) = some S')
    (hvs : evalAtoms env args.toList = some vs) (hpos : ∀ k ∈ pos.toList, k.toNat < args.size) :
    ∃ h', eraseAll held (pickTokens vs pos) = some h' ∧ h'.Perm (flat env S') ∧ ∀ y ∈ S', y ∈ S := by
  obtain ⟨ws, hws, hflat⟩ := eval_picks hvs pos hpos
  obtain ⟨h', he, hp, hsub⟩ := takeAll_spec hheld ht hws
  exact ⟨h', hflat ▸ he, hp, hsub⟩

/-- Variables that all have values evaluate to values holding `flat` of them. -/
theorem evalAtoms_vars {env : Env} : ∀ {ys : List VarId}, (∀ y ∈ ys, ∃ v, env.get y = some v) →
    ∃ vs, evalAtoms env (ys.map Atom.var) = some vs ∧ vs.flatMap Value.tokens = flat env ys
  | [], _ => ⟨[], rfl, rfl⟩
  | y :: ys, h => by
    obtain ⟨v, hv⟩ := h y (by simp)
    obtain ⟨vs, hvs, hf⟩ := evalAtoms_vars (ys := ys) (fun z hz => h z (by simp [hz]))
    refine ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hvs], ?_⟩
    simp only [List.flatMap_cons, hf, flat, hv, Option.map_some, Option.getD_some]

/-- A `hand` list of held variables hands over exactly their holdings. -/
theorem handOf_flat {p : Program} {cx : Ctx} {b i : Nat} {S : List VarId} {fr : Frame} {hand : Array VarId}
    (hrel : Rel p cx b i S fr) (hS : ∀ y ∈ hand.toList, y ∈ S) :
    handOf fr hand = some (flat fr.env hand.toList) := by
  obtain ⟨vs, hvs, hf⟩ := evalAtoms_vars (env := fr.env) (ys := hand.toList) fun y hy => by
    obtain ⟨v, hv, -⟩ := hrel.env y (hrel.scope y (hS y hy))
    exact ⟨v, hv⟩
  simp [handOf, hvs, hf]

theorem eraseAll_self {h l : List UInt64} (hp : h.Perm l) : eraseAll h l = some [] := by
  obtain ⟨h', e, p'⟩ := eraseAll_perm (l := l) (r := []) (by simpa using hp)
  rw [e, List.perm_nil.mp p']

theorem hand_empty {hand : Array VarId} {final : Bool} (h : (final || hand.isEmpty) = true) :
    final = false → hand = #[] := by
  intro hf; subst hf; simpa using h

theorem pos_lt {pos : Array UInt32} {n : Nat} (h : ∀ j (hj : j < pos.size), pos[j].toNat < n) :
    ∀ k ∈ pos.toList, k.toNat < n := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk
  simpa using h j (by simpa using hj)

theorem Value.ofKind_base {v : Value} {k : Kind} (h : v.ofKind k = true) : k.isBase = true := by
  cases v <;> cases k <;> simp_all [Value.ofKind, Kind.isBase]

/-- Dropping a variable whose value holds no object leaves the holdings alone. -/
theorem flat_filter_untok {env : Env} {x : VarId} {v : Value} (hx : env.get x = some v) (ht : v.tokens = []) :
    ∀ S : List VarId, flat env (S.filter (· != x)) = flat env S
  | [] => rfl
  | y :: ys => by
    by_cases hy : y = x
    · subst hy
      have ih := flat_filter_untok hx ht ys
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, flat,
        List.flatMap_cons, hx, Option.map_some, Option.getD_some, ht, List.nil_append]
      exact ih
    · have hne : (y != x) = true := by simpa using hy
      simp only [List.filter_cons, hne, ite_true, flat, List.flatMap_cons]
      congr 1
      exact flat_filter_untok hx ht ys

/-- An arm that passed `checkArm` with no payload types binds nothing. -/
theorem binds_none {cx : Ctx} {b n : Nat} {S : List VarId} {extra : List Fact} {give : Array UInt32} {arm : Arm}
    (h : checkArm cx b n S extra #[] give arm = .ok ()) : arm.binds[0]? = none := by
  simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at h
  have : arm.binds.size = 0 := by simpa using h.1
  simp [this]

theorem exitTys_size_fault (cx : Ctx) (c : Contract) : (exitTys cx c .fault).size = 1 := rfl
theorem exitTys_size_stop (cx : Ctx) (c : Contract) : (exitTys cx c .stop).size = 1 := rfl

/-- What the `true` arm of a `case` on `x` learns holds, when `x` is `true`. -/
theorem armFact_ok {eid : Nat} (G : Good p eid) {b n : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p (ctxOf p eid) b n S fr) {x : VarId} (hx : fr.env.get x = some (.bool true)) :
    ∀ f ∈ (ctxOf p eid).armFact b n x, f.Holds fr.env ∧
      ∀ y, CArg.var y ∈ f.args.toList → ∀ bb jj kk, siteOf (ctxOf p eid).ds y ≠ .arm bb jj kk := by
  intro f hf
  unfold Ctx.armFact at hf
  split at hf
  · rename_i d j hs
    by_cases hc : (d == b && decide (j < n)) = true
    · simp only [hc, ite_true] at hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨rfl, hj⟩ := hc
      split at hf
      · rename_i x' ty op args hst
        by_cases hk : (ctxOf p eid).kind ty = .bool
        · simp only [hk, beq_self_eq_true, ite_true] at hf
          cases hq : Prim.all[op.ref.toNat]? with
          | none => simp [hq] at hf
          | some q =>
            simp only [hq, Option.map_some, Option.getD_some, List.mem_singleton] at hf
            subst hf
            obtain ⟨hsc, vs, hvs, heq⟩ := hrel.vals j hj x' ty op args q hst hk hq
            have hx' : x' = x := by
              have h2 := site_of_stmt G hst
              simp only [Stmt.dst] at h2
              have r1 := (back_real G.entry.back (x := x) (by rw [hs]; simp)).2
              have r2 := (back_real G.entry.back (x := x') (by rw [h2]; simp)).2
              rw [hs] at r1; rw [h2] at r2
              obtain ⟨_, _, e1⟩ := r1; obtain ⟨_, _, e2⟩ := r2
              rw [← e1, ← e2]
            subst hx'
            rw [hx] at heq
            refine ⟨factOf_holds hvs heq, fun y hy => ?_⟩
            rw [factOf_args] at hy
            obtain ⟨a, ha, e⟩ := List.mem_map.mp hy
            cases a with
            | var z =>
              cases e
              exact not_arm_of_scope (hsc _ ha)
            | lit _ => cases e
        · simp [hk] at hf
      · simp at hf
    · simp only [hc] at hf; simp at hf
  · simp at hf

/-- One edge preserves the invariant. -/
theorem edge_ok (hc : check p = .ok ()) {st : State} {fr : Frame} {rest : List Frame} {inp : Input}
    (hrun : st.status = .run) (hstack : st.stack = fr :: rest) (hstore : p.storeOk st.store)
    (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    (hpc : fr.pc = (p.entry fr.entry).blocks[fr.block].stmts.size) {S : List VarId}
    (hchk : checkEdge (ctxOf p fr.entry) fr.block S (p.entry fr.entry).blocks[fr.block].edge
      (p.entry fr.entry).blocks[fr.block].stmts.size = .ok ())
    (hrel : Rel p (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size S fr)
    (hcallers : CallersOk p fr.entry rest) (hinv : Inv p st) (hin : answerOk p st inp) :
    Inv p (execEdge p st fr rest inp) := by
  have G := good hc hfe
  have hcx := ctxOf_p p fr.entry
  have hblk := frame_blk hb
  have hdssize := env_size_ds G hrel
  have hsites : ∀ {edge : Edge}, (p.entry fr.entry).blocks[fr.block].edge = edge →
      ∀ j (hj : j < edge.armBinds.size) k (hk : k < edge.armBinds[j].size),
        siteOf (ctxOf p fr.entry).ds edge.armBinds[j][k] = .arm fr.block j k := by
    intro edge he j hj k hk
    subst he; exact (sites_block G.entry.sites hb).2.2 j hj k hk
  unfold execEdge
  rw [hblk]
  cases hedge : (p.entry fr.entry).blocks[fr.block].edge with
  | jump t =>
    rw [hedge] at hchk
    simp only [checkEdge] at hchk
    obtain ⟨f, hf, hok, he, -⟩ := goto_ok hc hfe hb hchk (by simpa using hrel.facts) hrel.env
      ArmOk.empty hrel.held hrel.size
    simp only [hf]
    exact inv_of hrun hstore hok (he ▸ hcallers)
  | case a arms =>
    rw [hedge] at hchk
    simp only [checkEdge] at hchk
    cases a with
    | lit l => simp at hchk
    | var x =>
      simp only [Except.bind_unit_ok, req_ok] at hchk
      obtain ⟨hx, hchk⟩ := hchk
      obtain ⟨v, hv, hvt⟩ := hrel.env x hx
      have hsite : ∀ j (hj : j < arms.size) k (hk : k < arms[j].binds.size),
          siteOf (ctxOf p fr.entry).ds arms[j].binds[k] = .arm fr.block j k := by
        intro j hj k hk
        have := hsites hedge j (by simp [Edge.armBinds]; exact hj) k (by simpa [Edge.armBinds] using hk)
        simpa [Edge.armBinds] using this
      have harmt : ∀ j (hj : j < arms.size), arms[j].target ∈ (p.entry fr.entry).blocks[fr.block].edge.targets := by
        intro j hj; rw [hedge]; exact Array.mem_map.mpr ⟨arms[j], Array.getElem_mem hj, rfl⟩
      simp only [evalAtom, hv, Option.map_some]
      -- Taking the arm for `tag`, which has no payload: the scrutinee holds no object.
      have plain : ∀ (tag : String) (arm : Arm) (extra : List Fact), findArm arms tag = some arm → v.tokens = [] →
          (∀ j (hj : j < arms.size), arms[j] = arm →
            checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
              (refine S x arm.binds) extra #[] #[] arm = .ok ()) →
          (∀ f ∈ ((ctxOf p fr.entry).facts fr.block).toList ++ extra, f.Holds fr.env ∧
            ∀ y, CArg.var y ∈ f.args.toList → ∀ bb jj kk, siteOf (ctxOf p fr.entry).ds y ≠ .arm bb jj kk) →
          Inv p (match takeArm p fr arm [] [] with
            | .ok f => { st with stack := f :: rest, store := st.store }
            | .error e => st.stuck e) := by
        intro tag arm extra hfind htok hca hext
        obtain ⟨hmem, -⟩ := findArm_mem hfind
        obtain ⟨j, hj, hjeq⟩ := arm_index hmem
        subst hjeq
        have hca' := hca j hj rfl
        simp only [refine, binds_none hca'] at hca'
        obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (hsite j hj) hca'
          (payload := []) (acquired := []) rfl (fun k h1 => by simp at h1) hrel.env
          (by
            simp only [Env.bind_nil_right, pickVars, List.append_nil, List.filterMap_nil]
            exact hrel.held.trans (List.Perm.of_eq (flat_filter_untok hv htok S).symm))
          hrel.size hext
        simp only [hf]
        exact inv_of hrun hstore hok (he ▸ hcallers)
      split at hchk
      · -- `bool`.
        rename_i hk
        simp only [Except.bind_unit_ok] at hchk
        obtain ⟨hcov, harms⟩ := hchk
        have hk' : p.kindOf ((ctxOf p fr.entry).varTy x) = .bool := by simpa [Ctx.kind, hcx] using hk
        have hvk := ofKind_of_hasTy hk' rfl hvt
        have hca : ∀ arm, ∀ j (hj : j < arms.size), arms[j] = arm →
            checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
              (refine S x arm.binds) (if arm.tag == "true" then (ctxOf p fr.entry).armFact fr.block
                (p.entry fr.entry).blocks[fr.block].stmts.size x else []) #[] #[] arm = .ok () := by
          intro arm j hj e
          have := forIdx_ok harms j hj
          rw [Array.getElem?_eq_getElem hj, Option.getD_some, e] at this
          exact this
        cases v with
        | bool bb =>
          cases bb with
          | false =>
            obtain ⟨arm, hfind⟩ := findArm_of_cover hcov (k := 0) (by simp)
            have hfind' : findArm arms "false" = some arm := hfind
            have htag := (findArm_mem hfind').2
            simp only [caseTag, Bool.false_eq_true, ite_false, hfind']
            exact plain _ arm [] hfind' rfl
              (fun j hj e => by have := hca arm j hj e; simp only [htag] at this; exact this)
              (facts_ready G hb hrel.facts)
          | true =>
            obtain ⟨arm, hfind⟩ := findArm_of_cover hcov (k := 1) (by simp)
            have hfind' : findArm arms "true" = some arm := hfind
            have htag := (findArm_mem hfind').2
            simp only [caseTag, ite_true, hfind']
            refine plain _ arm _ hfind' rfl
              (fun j hj e => by have := hca arm j hj e; simp only [htag] at this; exact this) ?_
            intro f hf
            rcases List.mem_append.mp hf with hf | hf
            · exact facts_ready G hb hrel.facts f (List.mem_append_left _ hf)
            · exact armFact_ok G hrel hv f hf
        | _ => simp [Value.ofKind] at hvk
      · -- `Empty+c`.
        rename_i c hk
        simp only [Except.bind_unit_ok] at hchk
        obtain ⟨hcov, harms⟩ := hchk
        have hk' : p.kindOf ((ctxOf p fr.entry).varTy x) = .opt c := by simpa [Ctx.kind, hcx] using hk
        have hvt' := hvt
        simp only [Program.hasTy, hk'] at hvt'
        cases v with
        | empty =>
          obtain ⟨arm, hfind⟩ := findArm_of_cover hcov (k := 0) (by simp)
          have hfind' : findArm arms "Empty" = some arm := hfind
          obtain ⟨hmem, htag⟩ := findArm_mem hfind'
          simp only [caseTag, hfind']
          obtain ⟨j, hj, hjeq⟩ := arm_index hmem
          subst hjeq
          have hca := forIdx_ok harms j hj
          simp only [Array.getElem?_eq_getElem hj, Option.getD_some, htag] at hca
          simp only [refine, binds_none hca] at hca
          obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (hsite j hj) hca
            (payload := []) (acquired := []) rfl (fun k h1 => by simp at h1) hrel.env
            (by
              simp only [Env.bind_nil_right, pickVars, List.append_nil,
                List.filterMap_nil]
              refine hrel.held.trans (List.Perm.of_eq ?_)
              exact (flat_filter_untok hv rfl S).symm)
            hrel.size (facts_ready G hb hrel.facts)
          simp only [hf]
          exact inv_of hrun hstore hok (he ▸ hcallers)
        | full w =>
          obtain ⟨arm, hfind⟩ := findArm_of_cover hcov (k := 1) (by simp)
          have hfind' : findArm arms "Full" = some arm := hfind
          obtain ⟨hmem, htag⟩ := findArm_mem hfind'
          simp only [caseTag, hfind']
          obtain ⟨j, hj, hjeq⟩ := arm_index hmem
          subst hjeq
          have hca := forIdx_ok harms j hj
          simp only [Array.getElem?_eq_getElem hj, Option.getD_some, htag] at hca
          have hbl : arms[j].binds.size = 1 := by
            have := hca; simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at this
            simpa using this.1
          have hz : arms[j].binds[0]? = some arms[j].binds[0] := Array.getElem?_eq_getElem (by omega)
          simp only [refine, hz] at hca
          obtain ⟨hget, hkeep⟩ := bind_binds G.entry.back hdssize (hsite j hj) (payload := [w]) (by simp [hbl])
          obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (hsite j hj) hca
            (payload := [w]) (acquired := []) (by simp)
            (fun k h1 h2 hs => by
              simp at h1; subst h1
              have hka : (p.kindOf c).isBase = true := Value.ofKind_base hvt'
              show p.hasTy w c = true
              rw [hasTy_base hka]; exact hvt')
            hrel.env
            (by
              simp only [pickVars, List.append_nil, List.filterMap_nil]
              refine hrel.held.trans (List.Perm.of_eq ?_)
              simp only [flat, List.flatMap_map]
              apply flatMap_congr'
              intro y hy
              by_cases hyx : y = x
              · subst hyx
                simp only [beq_self_eq_true, ite_true, hv, Option.map_some, Option.getD_some]
                rw [hget 0 (by omega)]
                simp [Value.tokens]
              · have hne : (y == x) = false := by simpa using hyx
                simp only [hne, Bool.false_eq_true, ite_false]
                rw [hkeep y (not_arm_of_scope (hrel.scope y hy))])
            hrel.size (facts_ready G hb hrel.facts)
          simp only [hf]
          exact inv_of hrun hstore hok (he ▸ hcallers)
        | _ => simp [Value.ofKind] at hvt'
      · simp at hchk
  | call callee args loc arms =>
    rw [hedge] at hchk
    cases callee with
    | var _ => simp [checkEdge] at hchk
    | op o =>
      simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
      obtain ⟨-, hchk⟩ := hchk
      cases hce : p.entries[o.ref.toNat]? with
      | none => simp [hcx, hce] at hchk
      | some ce =>
        simp only [hcx, hce] at hchk
        cases hcon : p.contractOf ce.name with
        | none => simp [hcon] at hchk
        | some c =>
          simp only [hcon, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
          obtain ⟨hfin, hlen, hargs, hchk⟩ := hchk
          have hfin : c.final = false := by simpa using hfin
          have CF := contractOf_facts G.sigma hcon
          obtain ⟨vs, hvs, hvty⟩ := atoms_eval hcx hrel.env ArmOk.empty (as := args) (ts := c.inputs)
            hlen CF.inputs (fun j hj => by simpa using forIdx_ok hargs j hj)
          cases htk : takeAll S (picks args c.take) with
          | none => simp [htk] at hchk
          | some S' =>
            simp only [htk, Except.bind_unit_ok] at hchk
            obtain ⟨hcov, hexits⟩ := hchk
            obtain ⟨h', he', hp', hsub'⟩ := take_args hrel.held htk hvs (pos_lt (fun j hj => hlen ▸ CF.take j hj))
            have hlt : o.ref.toNat < p.entries.size := (Array.getElem?_eq_some_iff.mp hce).1
            have hent : p.entry o.ref.toNat = ce := by
              simp [Program.entry, hce]
            simp only [hce, hcon, hvs, he']
            refine inv_of hrun hstore (enter_ok hc hlt (by rw [hent]; exact hcon) hvty) ?_
            refine ⟨⟨hfe, hb, (hblk ▸ hpc : fr.pc = (fr.blk p).stmts.size), o, args, loc, arms, S', c,
              (by show (fr.blk p).edge = _; rw [hblk, hedge]), rfl, hlt,
              (by show p.contractOf (p.entry o.ref.toNat).name = some c; rw [hent]; exact hcon), hfin, ?_, ?_⟩,
              hcallers⟩
            · intro x hx
              obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
              have := forIdx_ok hexits k hk
              simp only [Array.getElem?_eq_getElem hk, Option.getD_some] at this
              split at this
              · rename_i arm hfind
                refine ⟨arm, hfind, ?_⟩
                simp only [hpc]; exact this
              · simp at this
            · show Rel p (ctxOf p fr.entry) fr.block fr.pc S' { fr with held := h' }
              rw [hpc]
              exact ⟨hrel.env, fun y hy => hrel.scope y (hsub' y hy), hp', hrel.size, hrel.facts, hrel.vals⟩
  | ask o args loc arms =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    obtain ⟨-, hchk⟩ := hchk
    cases hr : p.requests[o.ref.toNat]? with
    | none => simp [hcx, hr] at hchk
    | some r =>
      simp only [hcx, hr, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
      obtain ⟨hlen, hargs, hchk⟩ := hchk
      obtain ⟨ri, hri, hreq⟩ : ∃ ri, ∃ h : ri < p.requests.size, p.requests[ri] = r := by
        obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp hr; exact ⟨_, h1, h2⟩
      obtain ⟨vs, hvs, -⟩ := atoms_eval hcx hrel.env ArmOk.empty (as := args) (ts := r.params)
        hlen (fun j hj => by have := G.sigma.reqParams ri hri j (by rw [hreq]; exact hj); simpa [hreq] using this)
        (fun j hj => by simpa using forIdx_ok hargs j hj)
      cases htk : takeAll S (picks args r.take) with
      | none => simp [htk] at hchk
      | some S' =>
        simp only [htk, Except.bind_unit_ok] at hchk
        obtain ⟨hcov, hreplies⟩ := hchk
        obtain ⟨h', he', hp', hsub'⟩ := take_args hrel.held htk hvs
          (pos_lt (fun j hj => by
            have := G.sigma.reqTake ri hri j (by rw [hreq]; exact hj)
            simpa [hreq, hlen] using this))
        have haw : awaits p st = .reply r := by
          simp [awaits, hrun, hstack, hblk, hpc, hedge, hr]
        simp only [answerOk, haw] at hin
        cases inp with
        | reply idx ans store' =>
          obtain ⟨⟨y, hy, hans⟩, hstore'⟩ := hin
          have hidx : idx < r.replies.size := (Array.getElem?_eq_some_iff.mp hy).1
          have := forIdx_ok hreplies idx hidx
          simp only [hy, Option.getD_some] at this
          split at this
          · rename_i arm hfind
            obtain ⟨hmem, -⟩ := findArm_mem hfind
            obtain ⟨j, hj, rfl⟩ := arm_index hmem
            have hsite : ∀ k (hk : k < arms[j].binds.size),
                siteOf (ctxOf p fr.entry).ds arms[j].binds[k] = .arm fr.block j k := by
              intro k hk
              have := hsites hedge j (by simp [Edge.armBinds]; exact hj) k (by simpa [Edge.armBinds] using hk)
              simpa [Edge.armBinds] using this
            have hbl : arms[j].binds.size = y.payload.size := by
              have := this; simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at this; exact this.1
            have hal := hasTys_length hans
            obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (fr := { fr with held := h' })
              hsite this (payload := ans) (acquired := pickTokens ans y.give) (by simpa using hal)
              (fun k h1 h2 _ => by
                have := hasTys_get hans k h1 (by simpa using h2)
                rwa [Array.getElem_toList] at this) hrel.env
              (held_arm G.entry.back hdssize (fr := { fr with held := h' }) hsite (by simpa [hbl] using hal)
                (fun z hz => hrel.scope z (hsub' z hz)) hp' _)
              hrel.size (facts_ready G hb hrel.facts)
            simp only [hr, hvs, he', hy, hfind, hf]
            exact inv_of hrun hstore' hok (he ▸ hcallers)
          · simp at this
        | none => simp only [hr, hvs, he']; exact hinv
        | resume _ _ => exact absurd hin (by simp)
        | stop _ _ => exact absurd hin (by simp)
  | park a z t1 r t2 =>
    rw [hedge] at hchk
    simp only [checkEdge] at hchk
    cases a with
    | lit l => simp at hchk
    | var q =>
      simp only [Except.bind_unit_ok, req_ok] at hchk
      obtain ⟨hq, hchk⟩ := hchk
      split at hchk
      · rename_i ta hk
        simp only [Except.bind_unit_ok] at hchk
        obtain ⟨h1, h2⟩ := hchk
        have hk' : p.kindOf (varTyAt (p.entry fr.entry) (siteOf (defSites (p.entry fr.entry)) q)) = .ticket ta := by
          simpa [Ctx.kind, Ctx.varTy, hcx, ctxOf_e, ctxOf_ds] using hk
        have haw : awaits p st = .park ta := by
          simp [awaits, hrun, hstack, hblk, hpc, hedge, hk']
        simp only [answerOk, haw] at hin
        have hz : siteOf (ctxOf p fr.entry).ds z = .arm fr.block 0 0 := by
          simpa [Edge.armBinds] using hsites hedge 0 (by simp [Edge.armBinds]) 0 (by simp [Edge.armBinds])
        have hr : siteOf (ctxOf p fr.entry).ds r = .arm fr.block 1 0 := by
          simpa [Edge.armBinds] using hsites hedge 1 (by simp [Edge.armBinds]) 0 (by simp [Edge.armBinds])
        cases inp with
        | resume v store' =>
          obtain ⟨hvt, hstore'⟩ := hin
          obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (j := 0)
            (arm := { tag := "resume", binds := #[z], target := t1 })
            (fun k hk => by simp at hk; subst hk; simpa using hz) h1
            (payload := [v]) (acquired := []) rfl
            (fun k h1 h2 _ => by simp at h1; subst h1; simpa using hvt) hrel.env
            (by
              have := held_arm G.entry.back hdssize (fr := fr) (binds := #[z]) (j := 0)
                (fun k hk => by simp at hk; subst hk; simpa using hz) (payload := [v]) rfl hrel.scope hrel.held #[]
              simpa [pickTokens] using this)
            hrel.size (facts_ready G hb hrel.facts)
          simp only [hf]
          exact inv_of hrun hstore' hok (he ▸ hcallers)
        | stop w store' =>
          obtain ⟨⟨n, rfl⟩, hstore'⟩ := hin
          obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (j := 1)
            (arm := { tag := "stop", binds := #[r], target := t2 })
            (fun k hk => by simp at hk; subst hk; simpa using hr) h2
            (payload := [.reason n]) (acquired := []) rfl
            (fun k h1 h2 hs => by
              simp at h1; subst h1
              exact reason_ty_ok G.sigma (by rfl) hs) hrel.env
            (by
              have := held_arm G.entry.back hdssize (fr := fr) (binds := #[r]) (j := 1)
                (fun k hk => by simp at hk; subst hk; simpa using hr) (payload := [.reason n]) rfl hrel.scope
                hrel.held #[]
              simpa [pickTokens] using this)
            hrel.size (facts_ready G hb hrel.facts)
          simp only [hf]
          exact inv_of hrun hstore' hok (he ▸ hcallers)
        | none => exact hinv
        | reply _ _ _ => exact absurd hin (by simp)
      · simp at hchk
  | endOk vals hand =>
    rw [hedge] at hchk
    simp only [checkEdge] at hchk
    cases hx : (ctxOf p fr.entry).c.exits.find? (·.kind == .ok) with
    | none => simp [hx] at hchk
    | some x =>
      simp only [hx, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
      obtain ⟨hlen, hvals, hfin, hchk⟩ := hchk
      have CF := contractOf_facts G.sigma G.entry.contract
      obtain ⟨vs, hvs, hvty⟩ := atoms_eval hcx hrel.env ArmOk.empty (as := vals) (ts := (ctxOf p fr.entry).c.outputs)
        hlen CF.outputs (fun j hj => by simpa using forIdx_ok hvals j hj)
      have hxmem := Array.mem_of_find?_eq_some hx
      have hxk : x.kind = .ok := by simpa using Array.find?_some hx
      obtain ⟨xi, hxi, hxeq⟩ := Array.mem_iff_getElem.mp hxmem
      have hgive : ∀ j (hj : j < x.give.size), x.give[j].toNat < vals.size := by
        intro j hj
        have := (CF.give xi hxi).2 j (by rw [hxeq]; exact hj)
        simpa [hxeq, hlen] using this
      split at hchk
      · rename_i rest' htk
        have hrest : rest'.Perm hand.toList := List.isPerm_iff.mp (by simpa [req_ok] using hchk)
        obtain ⟨h', he', hp', hsub⟩ := take_args hrel.held htk hvs (pos_lt hgive)
        have hh := handOf_flat hrel (fun y hy => hsub y (hrest.symm.subset hy))
        have hp' := hp'.trans (flat_perm hrest)
        have hc0 : ((p.contractOf (p.entry fr.entry).name).getD default) = (ctxOf p fr.entry).c := rfl
        simp only [hc0, hx, hvs, hh, eraseAll_append, he', Option.bind_some, eraseAll_self hp']
        exact deliver_ok hc hrun hstore hcallers G.entry.contract hxmem hxk
          (fun e => by simpa [exitTys] using hasTys_length hvty)
          (fun e j h1 h2 _ => by
            simp only [exitTys] at h2 ⊢
            have := hasTys_get hvty j h1 (by simpa using h2)
            rwa [Array.getElem_toList] at this)
          (by simp [exitGive, hxk])
          (fun hf => by rw [hand_empty hfin hf]; rfl)
      · simp at hchk
  | endFault a hand =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    obtain ⟨hany, ha, hfin, hS⟩ := hchk
    obtain ⟨v, hv, hvk⟩ := atomKindOk_eval hcx hrel.env rfl ha
    have hS : S.Perm hand.toList := List.isPerm_iff.mp (by simpa using hS)
    have hh := handOf_flat hrel (fun y hy => hS.symm.subset hy)
    obtain ⟨xi, hxi, hxk⟩ := Array.any_eq_true.mp hany
    simp only [finish, hv, hh, eraseAll_self (hrel.held.trans (flat_perm hS))]
    exact deliver_ok hc hrun hstore hcallers G.entry.contract (Array.getElem_mem hxi) (by simpa using hxk)
      (fun e => rfl)
      (fun e j h1 h2 hs => by
        simp at h1; subst h1
        exact fault_ty_ok G.sigma hvk hs)
      (by simp [exitGive, show (ctxOf p fr.entry).c.exits[xi].kind = .fault by simpa using hxk, pickTokens])
      (fun hf => by rw [hand_empty hfin hf]; rfl)
  | endStop a hand =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    obtain ⟨hany, ha, hfin, hS⟩ := hchk
    obtain ⟨v, hv, hvk⟩ := atomKindOk_eval hcx hrel.env rfl ha
    have hS : S.Perm hand.toList := List.isPerm_iff.mp (by simpa using hS)
    have hh := handOf_flat hrel (fun y hy => hS.symm.subset hy)
    obtain ⟨xi, hxi, hxk⟩ := Array.any_eq_true.mp hany
    simp only [finish, hv, hh, eraseAll_self (hrel.held.trans (flat_perm hS))]
    exact deliver_ok hc hrun hstore hcallers G.entry.contract (Array.getElem_mem hxi) (by simpa using hxk)
      (fun e => rfl)
      (fun e j h1 h2 hs => by
        simp at h1; subst h1
        exact reason_ty_ok G.sigma hvk hs)
      (by simp [exitGive, show (ctxOf p fr.entry).c.exits[xi].kind = .stop by simpa using hxk, pickTokens])
      (fun hf => by rw [hand_empty hfin hf]; rfl)

/-! ## Steps, runs and the theorem -/

theorem step_inv (hc : check p = .ok ()) {st : State} {inp : Input} (hinv : Inv p st)
    (hin : answerOk p st inp) : Inv p (step p st inp) := by
  unfold step
  cases hs : st.status with
  | done k vs g h => simpa [hs] using hinv
  | stuck why => simp [Inv, hs] at hinv
  | run =>
    simp only [Inv, hs] at hinv
    obtain ⟨hstore, hstack⟩ := hinv
    cases hst : st.stack with
    | nil => simp [hst, StackOk] at hstack
    | cons fr rest =>
      rw [hst] at hstack
      obtain ⟨⟨hfe, hb, hpcle, S, hcheck, hrel⟩, hcallers⟩ := hstack
      simp only
      have hblk := frame_blk hb
      simp only [Frame.blk, Array.getElem?_eq_getElem hb, Option.getD_some] at hcheck hpcle ⊢
      split
      · rename_i hlt
        obtain ⟨S', hst', hnext⟩ := checkFrom_stmt hcheck hlt
        obtain ⟨fr1, store', hexec, he, hbk, hpc1, hrel1, hstore'⟩ := stmt_ok hc hstore hfe hb hlt hrel hst'
        rw [hexec]
        obtain ⟨e1, b1, pc1, env1, held1⟩ := fr1
        simp only at he hbk hpc1
        subst he hbk hpc1
        simp only [Inv, hs, StackOk]
        refine ⟨hstore', ⟨hfe, hb, ?_, S', ?_,
          ⟨hrel1.env, hrel1.scope, hrel1.held, hrel1.size, hrel1.facts, hrel1.vals⟩⟩, hcallers⟩
        · simp [Frame.blk, Array.getElem?_eq_getElem hb]; omega
        · simpa [Frame.blk, Array.getElem?_eq_getElem hb] using hnext
      · rename_i hlt
        have hpc : fr.pc = (p.entry fr.entry).blocks[fr.block].stmts.size := by omega
        have hedge := checkFrom_edge hcheck hlt
        rw [hpc] at hrel
        have hinv : Inv p st := by
          simp only [Inv, hs, hst, StackOk]
          exact ⟨hstore, ⟨hfe, hb, by simpa [Frame.blk, Array.getElem?_eq_getElem hb] using hpcle, S,
            by simpa [Frame.blk, Array.getElem?_eq_getElem hb] using hcheck, hpc ▸ hrel⟩, hcallers⟩
        exact edge_ok hc hs hst hstore hfe hb hpc hedge hrel hcallers hinv hin

theorem run_inv (hc : check p = .ok ()) {host : Host} (hhost : host.ok p) :
    ∀ (fuel : Nat) (st : State), Inv p st → Inv p (run p host fuel st)
  | 0, _, h => h
  | n + 1, st, h => by
    simp only [run]
    split
    · exact run_inv hc hhost n _ (step_inv hc h (hhost st))
    · exact h

/-- The call `eid(vs)` from outside meets the entry contract λ: the arguments
have its input types, and every slot holds a value of its content type. The
frame starts with the holdings λ takes. -/
def Ready (p : Program) (eid : Nat) (vs : List Value) (store : Store) : Prop :=
  eid < p.entries.size ∧
  (∃ c, p.contractOf (p.entry eid).name = some c ∧ p.hasTys vs c.inputs.toList = true) ∧
  p.storeOk store

theorem start_inv (hc : check p = .ok ()) {eid : Nat} {vs : List Value} {store : Store}
    (hready : Ready p eid vs store) : Inv p (start p eid vs store) := by
  obtain ⟨he, ⟨c, hcon, hvs⟩, hstore⟩ := hready
  have G := good hc he
  have hc' : (p.contractOf (p.entry eid).name).getD default = c := by rw [hcon]; rfl
  simp only [start, hc', Inv]
  exact ⟨hstore, enter_ok hc he hcon hvs, trivial⟩

/-- **Soundness of admission on the subset.** A program that passes `check`,
called on an entry within that entry's contract and run for any number of
steps against any host that answers within Σ, is never stuck: it never reads a
variable without a value, never releases, stores or hands over a holding its
frame does not have, and never reaches an `end` with holdings left over. -/
theorem soundness {p : Program} (hc : check p = .ok ()) {eid : Nat} {vs : List Value} {store : Store}
    (hready : Ready p eid vs store) {host : Host} (hhost : host.ok p) (fuel : Nat) (why : Stuck) :
    (run p host fuel (start p eid vs store)).status ≠ .stuck why := by
  intro hstuck
  have := run_inv hc hhost fuel _ (start_inv hc hready)
  simp [Inv, hstuck] at this

/-- The holdings a frame has when it reaches an `end`: exactly those the exit
gives with its results and those its `hand` list hands to the finisher. -/
def ExitClean (p : Program) (fr : Frame) : Prop :=
  let c := (p.contractOf (p.entry fr.entry).name).getD default
  match (fr.blk p).edge with
  | .endOk vals hand => ∃ vs x handed, evalAtoms fr.env vals.toList = some vs ∧
      x ∈ c.exits ∧ x.kind = .ok ∧ handOf fr hand = some handed ∧ (c.final = false → handed = []) ∧
      eraseAll fr.held (pickTokens vs x.give ++ handed) = some []
  | .endFault _ hand | .endStop _ hand => ∃ handed, handOf fr hand = some handed ∧ (c.final = false → handed = []) ∧
      eraseAll fr.held handed = some []
  | _ => True

theorem exit_clean_of_inv (hc : check p = .ok ()) {st : State} {fr : Frame} {rest : List Frame}
    (hinv : Inv p st) (hrun : st.status = .run) (hst : st.stack = fr :: rest)
    (hpc : ¬ fr.pc < (fr.blk p).stmts.size) : ExitClean p fr := by
  simp only [Inv, hrun, hst, StackOk] at hinv
  obtain ⟨-, ⟨hfe, hb, hpcle, S, hcheck, hrel⟩, -⟩ := hinv
  have G := good hc hfe
  have hcx := ctxOf_p p fr.entry
  have hchk := checkFrom_edge hcheck hpc
  have hpc' : fr.pc = (fr.blk p).stmts.size := by omega
  have hblk := frame_blk hb
  rw [hpc', hblk] at hrel
  rw [hblk] at hchk
  unfold ExitClean
  rw [hblk]
  cases hedge : (p.entry fr.entry).blocks[fr.block].edge with
  | endOk vals hand =>
    rw [hedge] at hchk
    simp only [checkEdge] at hchk
    cases hx : (ctxOf p fr.entry).c.exits.find? (·.kind == .ok) with
    | none => simp [hx] at hchk
    | some x =>
      simp only [hx, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
      obtain ⟨hlen, hvals, hfin, hchk⟩ := hchk
      have CF := contractOf_facts G.sigma G.entry.contract
      obtain ⟨vs, hvs, -⟩ := atoms_eval hcx hrel.env ArmOk.empty (as := vals) (ts := (ctxOf p fr.entry).c.outputs)
        hlen CF.outputs (fun j hj => by simpa using forIdx_ok hvals j hj)
      have hxmem := Array.mem_of_find?_eq_some hx
      have hxk : x.kind = .ok := by simpa using Array.find?_some hx
      obtain ⟨xi, hxi, hxeq⟩ := Array.mem_iff_getElem.mp hxmem
      have hgive : ∀ j (hj : j < x.give.size), x.give[j].toNat < vals.size := by
        intro j hj
        have := (CF.give xi hxi).2 j (by rw [hxeq]; exact hj)
        simpa [hxeq, hlen] using this
      split at hchk
      · rename_i rest' htk
        have hrest : rest'.Perm hand.toList := List.isPerm_iff.mp (by simpa [req_ok] using hchk)
        obtain ⟨h', he', hp', hsub⟩ := take_args hrel.held htk hvs (pos_lt hgive)
        have hp' := hp'.trans (flat_perm hrest)
        refine ⟨vs, x, _, hvs, hxmem, hxk, handOf_flat hrel (fun y hy => hsub y (hrest.symm.subset hy)), fun hf => by rw [hand_empty hfin hf]; rfl, ?_⟩
        simp only [eraseAll_append, he', Option.bind_some, eraseAll_self hp']
      · simp at hchk
  | endFault a hand =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    have hS : S.Perm hand.toList := List.isPerm_iff.mp (by simpa using hchk.2.2.2)
    exact ⟨_, handOf_flat hrel (fun y hy => hS.symm.subset hy), fun hf => by rw [hand_empty hchk.2.2.1 hf]; rfl,
      eraseAll_self (hrel.held.trans (flat_perm hS))⟩
  | endStop a hand =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    have hS : S.Perm hand.toList := List.isPerm_iff.mp (by simpa using hchk.2.2.2)
    exact ⟨_, handOf_flat hrel (fun y hy => hS.symm.subset hy), fun hf => by rw [hand_empty hchk.2.2.1 hf]; rfl,
      eraseAll_self (hrel.held.trans (flat_perm hS))⟩
  | _ => trivial

/-- **Exits hand over exactly what their contract names.** Whenever a run of
an admitted program stops at an `end`, the frame holds nothing beyond the
holdings that exit gives with its results (none for `fault` and `stop`) and
those its `hand` list hands to the finisher (none unless the entry is final). -/
theorem exits_clean {p : Program} (hc : check p = .ok ()) {eid : Nat} {vs : List Value} {store : Store}
    (hready : Ready p eid vs store) {host : Host} (hhost : host.ok p) (fuel : Nat)
    {fr : Frame} {rest : List Frame}
    (hrun : (run p host fuel (start p eid vs store)).status = .run)
    (hst : (run p host fuel (start p eid vs store)).stack = fr :: rest)
    (hpc : ¬ fr.pc < (fr.blk p).stmts.size) : ExitClean p fr :=
  exit_clean_of_inv hc (run_inv hc hhost fuel _ (start_inv hc hready)) hrun hst hpc

end CoreK
