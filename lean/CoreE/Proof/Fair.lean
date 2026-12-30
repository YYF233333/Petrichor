/-
Theorem 2: what theorem 1 gives for a Core-K run whose assumptions hold.

A `Fair` state is one that such a run can be in: it satisfies theorem 1's
invariant, so its values have the types of the variables they are bound to, and
from here on the host keeps to Σ. The steps of the simulation take it as an
assumption, and every later state of the run is fair again.
-/
module

public import CoreE.Proof.Simulation
public import CoreK.Proof.Soundness
import all CoreK.Syntax
import all CoreK.Value
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Trace
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-- The answer that the host gives in state `y`. -/
@[expose] def answerAt (k : Program) (h : THost) (y : CoreK.State × List Event) : Input :=
  h (y.2 ++ (eventK k y.1).toList)

structure Fair (k : Program) (h : THost) (y : CoreK.State × List Event) : Prop where
  checked : check k = .ok ()
  inv : ∃ ec, CoreK.Inv k ec y.1
  host : ∀ n, answerOk k (iter (tK k h) n y).1 (answerAt k h (iter (tK k h) n y))

variable {k : Program} {h : THost} {y : CoreK.State × List Event}

theorem tK_run (hr : y.1.status = .run) : (tK k h y).1 = step k y.1 (answerAt k h y) := by
  obtain ⟨st, tr⟩ := y
  simp only at hr
  simp [tstep, traced, hr, answerAt]

theorem tK_halted (hr : y.1.status ≠ .run) : tK k h y = y := by
  obtain ⟨st, tr⟩ := y
  simp only at hr
  cases hs : st.status <;> simp_all [tstep, traced]

theorem Fair.step (F : Fair k h y) : Fair k h (tK k h y) := by
  refine ⟨F.checked, ?_, fun n => F.host (n + 1)⟩
  by_cases hr : y.1.status = .run
  · obtain ⟨ec, hi⟩ := F.inv
    exact ⟨ec, by rw [tK_run hr]; exact step_inv F.checked hi (F.host 0)⟩
  · rw [tK_halted hr]; exact F.inv

theorem Fair.later : ∀ (n : Nat) {y : CoreK.State × List Event}, Fair k h y → Fair k h (iter (tK k h) n y)
  | 0, _, F => F
  | n + 1, _, F => Fair.later n F.step

/-- A call within the assumptions starts fair. -/
theorem fair_start {p : EProgram} {eid : Nat} {vs : List Value} {store : Store} (A : Assumed p eid vs store h) :
    Fair (lowerE p) h (start (lowerE p) eid vs store, []) :=
  ⟨A.lowered, start_inv A.lowered A.ready, fun n => by
    have := A.host n
    simp only [runK, traced_iter] at this
    exact this⟩

/-- Nothing gets stuck in such a run. -/
theorem Fair.not_stuck (F : Fair k h y) (why : Stuck) : y.1.status ≠ .stuck why := by
  obtain ⟨ec, hi⟩ := F.inv
  intro e
  simp [CoreK.Inv, e] at hi

/-- A `make` in a fair run: its operands have the types of the parts, none of
which is only lent, and a value whose type carries no holding has nothing to
release. -/
theorem Fair.make {fr : CoreK.Frame} {store : Store} {tr : List Event} {blk : Block} {x : VarId} {ty : TyId}
    {op : OpRef} {args : Array Atom} {tag : Option String} {ts : List TyId} {vs : List Value}
    (F : Fair k h (⟨[fr], store, .run⟩, tr)) (hblk : fr.blk k = blk) (hpc : fr.pc < blk.stmts.size)
    (hst : blk.stmts[fr.pc] = .pure x ty op args) (hnr : k.rowAt op.ref = none) (hno : op.args[0]? = none)
    (hm : k.making ty op.name args.size = some (tag, ts)) (hvs : evalAtoms fr.env args.toList = some vs) :
    k.hasTys vs ts = true ∧ (∀ u ∈ ts, k.lent u = false) ∧ PartFacts k ∧
      (k.owns ty = false → (k.made ty tag vs).tokens = []) := by
  obtain ⟨ec, hi⟩ := F.inv
  simp only [CoreK.Inv, StackOk] at hi
  obtain ⟨-, ⟨hfe, hb, -, S, hcheck, hrel⟩, -⟩ := hi
  subst hblk
  obtain ⟨S', hchk, -⟩ := checkFrom_stmt hcheck hpc
  have G := good F.checked hfe
  have hcx := ctxOf_p k fr.entry
  rw [hst] at hchk
  simp only [checkStmt, Except.bind_unit_ok, req_ok, hnr, hno, hcx, hm, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, ⟨-, hlen⟩, hargs, -⟩ := hchk
  obtain ⟨ws, hws, hfl⟩ := atoms_eval_of_typed (p := k) (ts := ts.toArray) (by simpa using hlen) fun j hj => by
    have := forIdx_ok hargs j hj
    simp only [req_ok] at this
    simpa [List.getD_eq_getElem?_getD] using atomOk_eval_here hcx hrel.env this
  obtain rfl := Option.some.inj (hws.symm.trans hvs)
  have hv : k.hasTys ws ts = true := hasTys_of_fitsList (by simpa using hfl)
  rw [← Array.length_toList, ← (evalAtoms_spec hvs).1] at hm
  obtain ⟨hfit, hparts, hl, -⟩ := making_ok hm hv
  exact ⟨hv, fun u hu => G.sigma.parts.plain (hparts u hu) hl, G.sigma.parts, tokens_of_free G.sigma.parts hfit hl⟩

/-- A `view` in a fair run of a value whose type carries no holding: it has nothing
to release. -/
theorem Fair.view {fr : CoreK.Frame} {store : Store} {tr : List Event} {blk : Block} {x z : VarId} {ty : TyId}
    {op : OpRef} {T : VarId → TyId} {ke : Entry} {v : Value}
    (F : Fair k h (⟨[fr], store, .run⟩, tr)) (hblk : fr.blk k = blk) (hpc : fr.pc < blk.stmts.size)
    (hst : blk.stmts[fr.pc] = .pure x ty op #[.var z]) (hnr : k.rowAt op.ref = none) (hno : op.args[0]? = none)
    (hn : op.name = "view") (own : k.owns ty = true) (he : k.entry fr.entry = ke) (types : TypesOk ke T)
    (hv : fr.env.get z = some v) (ho : k.owns (T z) = false) : v.tokens = [] := by
  obtain ⟨ec, hi⟩ := F.inv
  simp only [CoreK.Inv, StackOk] at hi
  obtain ⟨-, ⟨hfe, hb, -, S, hcheck, hrel⟩, -⟩ := hi
  subst hblk
  obtain ⟨S', hchk, -⟩ := checkFrom_stmt hcheck hpc
  have G := good F.checked hfe
  have hcx := ctxOf_p k fr.entry
  rw [hst] at hchk
  simp only [checkStmt, Except.bind_unit_ok, req_ok, hnr, hno, hcx, hn, List.size_toArray, List.length_singleton,
    making_view, Ctx.kind, Bool.and_eq_true] at hchk
  obtain ⟨-, -, ⟨-, harg⟩, -⟩ := hchk
  simp at harg
  obtain ⟨scope, view⟩ := harg
  have src : k.viewType ((ctxOf k fr.entry).varTy z) = true := by
    unfold Program.canView at view
    split at view
    · rename_i hk; simp [owns_ref (.inr hk)] at own
    · rename_i hk; simp [owns_ref (.inl hk)] at own
    · exact (view_types view).1
  obtain ⟨w, hw, hwt⟩ := hrel.env z scope
  obtain rfl := Option.some.inj (hw.symm.trans hv)
  have site := types z
  have hty : (ctxOf k fr.entry).varTy z = T z := by
    have e : (ctxOf k fr.entry).varTy z = varTyAt ke (siteOf (defSites ke) z) := by subst he; rfl
    rw [e] at src ⊢
    cases hs : siteOf (defSites ke) z with
    | param b i => rw [hs] at site; exact site
    | stmt b i => rw [hs] at site; exact site
    | none | arm _ _ _ =>
      rw [hs, show varTyAt ke _ = noRef from rfl, Program.viewType, kindOf_noRef G.sigma.types] at src
      cases src
  rw [hty] at hwt src
  exact tokens_of_free G.sigma.parts hwt (viewType_lent src) ho

theorem Fair.resume_type {fr : CoreK.Frame} {store : Store} {tr : List Event} {blk : Block}
    {q z w : VarId} {t₁ t₂ : Target} {deep : Option Target} {T : VarId → TyId} {ke : Entry} {ty : TyId}
    (F : Fair k h (⟨[fr], store, .run⟩, tr)) (hblk : fr.blk k = blk) (hpc : ¬fr.pc < blk.stmts.size)
    (hed : blk.edge = .park (.var q) z t₁ w t₂ deep) (he : k.entry fr.entry = ke) (types : TypesOk ke T)
    (hk : k.kindOf (T q) = .ticket ty) : resumeType k { fr with loans := [] } (.var q) = some ty := by
  obtain ⟨ec, hi⟩ := F.inv
  simp only [CoreK.Inv, StackOk] at hi
  obtain ⟨-, ⟨hfe, _, _, _, hcheck, _⟩, -⟩ := hi
  subst hblk
  have hchk := checkFrom_edge hcheck hpc
  rw [hed] at hchk
  simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
  obtain ⟨_, hchk⟩ := hchk
  split at hchk
  · rename_i t ht
    have actual : k.kindOf (varTyAt ke (siteOf (defSites ke) q)) = .ticket t := by subst he; exact ht
    have site := types q
    have H : k.kindOf (varTyAt ke (siteOf (defSites ke) q)) = .ticket ty := by
      cases hs : siteOf (defSites ke) q with
      | param b i | stmt b i => rw [hs] at site; rw [site, hk]
      | none | arm _ _ _ =>
        rw [hs, show varTyAt ke _ = noRef from rfl, kindOf_noRef (good F.checked hfe).sigma.types] at actual
        cases actual
    simp [resumeType, he, H]
  · cases hchk

theorem Fair.scrutinee {fr : CoreK.Frame} {store : Store} {tr : List Event} {blk : Block} {x : VarId}
    {arms : Array Arm} {T : VarId → TyId} {ke : Entry} {v : Value}
    (F : Fair k h (⟨[fr], store, .run⟩, tr)) (hblk : fr.blk k = blk) (hpc : ¬fr.pc < blk.stmts.size)
    (hed : blk.edge = .case (.var x) arms) (he : k.entry fr.entry = ke) (types : TypesOk ke T)
    (hv : fr.env.get x = some v) : (ctxOf k fr.entry).varTy x = T x ∧ k.Fits v (T x) := by
  obtain ⟨ec, hi⟩ := F.inv
  simp only [CoreK.Inv, StackOk] at hi
  obtain ⟨-, ⟨_, _, hpcle, _, hcheck, hrel⟩, -⟩ := hi
  subst hblk
  have hchk := checkFrom_edge hcheck hpc
  rw [hed] at hchk
  simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
  have hx := hchk.1
  rw [← Nat.le_antisymm hpcle (Nat.le_of_not_lt hpc)] at hx
  obtain ⟨w, hw, hwt⟩ := hrel.env x hx
  obtain rfl := Option.some.inj (hw.symm.trans hv)
  suffices e : (ctxOf k fr.entry).varTy x = T x from ⟨e, by rwa [← e]⟩
  subst he
  have site := types x
  simp only [Ctx.inScope, Ctx.varTy, ctxOf] at hx ⊢
  simp only [Program.entry] at site
  split at hx <;> simp_all only [Bool.false_eq_true]

/-- A `case` in a fair run: the value has a tag, there is an arm for it that
binds as many names as the payload has values. What the value has to release is
what they have, unless it is a context, whose `run` arm lends the running task:
that arm's block takes a borrow. -/
theorem Fair.case {fr : CoreK.Frame} {store : Store} {tr : List Event} {blk : Block} {x : VarId} {arms : Array Arm}
    (F : Fair k h (⟨[fr], store, .run⟩, tr)) (hblk : fr.blk k = blk) (hpc : ¬fr.pc < blk.stmts.size)
    (hed : blk.edge = .case (.var x) arms) :
    ∃ v tag ws arm, fr.env.get x = some v ∧ caseTag v = some (tag, ws) ∧ findArm arms tag = some arm ∧
      ws.length = arm.binds.size ∧
      (v.tokens = v.shell ++ ws.flatMap Value.tokens ∨ (∃ i, v = .ctx .run i) ∧ ∀ z tb y ty, arm.binds = #[z] →
        arm.target.args = #[.var z] → (k.entry fr.entry).blocks[arm.target.block.toNat]? = some tb →
        tb.params = #[(y, ty)] → ∃ a, k.kindOf ty = .ref a) := by
  obtain ⟨ec, hi⟩ := F.inv
  simp only [CoreK.Inv, StackOk] at hi
  obtain ⟨-, ⟨hfe, hb, hpcle, S, hcheck, hrel⟩, -⟩ := hi
  subst hblk
  have hchk := checkFrom_edge hcheck hpc
  have hb' := frame_blk hb
  rw [hed] at hchk
  have G := good F.checked hfe
  have hcx := ctxOf_p k fr.entry
  simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
  obtain ⟨hx, -, hchk⟩ := hchk
  have hle : fr.pc = (fr.blk k).stmts.size := by omega
  rw [← hle] at hx
  obtain ⟨v, hv, hvt⟩ := hrel.env x hx
  -- The arm for a tag binds what its payload has.
  have pick {tag : String} {n : Nat} (cover : ∃ arm, findArm arms tag = some arm)
      (size : ∀ j (hj : j < arms.size), arms[j].tag = tag → arms[j].binds.size = n) :
      ∃ arm, findArm arms tag = some arm ∧ n = arm.binds.size := by
    obtain ⟨arm, hf⟩ := cover
    obtain ⟨hm, ht⟩ := findArm_mem hf
    obtain ⟨j, hj, rfl⟩ := arm_index hm
    exact ⟨_, hf, (size j hj ht).symm⟩
  have arity {n : Nat} {S : List VarId} {known : List Fact} {tys : Array TyId} {give : Array UInt32} {arm : Arm}
      (h : checkArm (ctxOf k fr.entry) fr.block n S known tys give arm = .ok ()) : arm.binds.size = tys.size := by
    simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at h; exact h.1
  split at hchk
  · rename_i hk
    simp only [Except.bind_unit_ok] at hchk
    have hvk := ofKind_of_fits (p := k) (by simpa [Ctx.kind, hcx] using hk) rfl hvt
    cases v <;> first | cases hvk | skip
    rename_i b
    have cover : ∃ arm, findArm arms (if b then "true" else "false") = some arm := by
      cases b
      · exact findArm_of_cover hchk.1 (k := 0) (by simp)
      · exact findArm_of_cover hchk.1 (k := 1) (by simp)
    obtain ⟨arm, hf, hn⟩ := pick (n := 0) cover fun j hj _ => by
      have := forIdx_ok hchk.2 j hj
      rw [Array.getElem?_eq_getElem hj, Option.getD_some] at this
      simpa using arity this
    exact ⟨_, _, [], arm, hv, rfl, hf, hn, .inl rfl⟩
  · rename_i hk
    simp only [Except.bind_unit_ok] at hchk
    obtain ⟨c, i, rfl⟩ := Value.ofKind_ctx (ofKind_of_fits (p := k) (by simpa [Ctx.kind, hcx] using hk) rfl hvt)
    have size (tag : String) : ∀ j (hj : j < arms.size), arms[j].tag = tag → arms[j].binds.size = 1 := fun j hj _ => by
      have := forIdx_ok hchk.2 j hj
      rw [Array.getElem?_eq_getElem hj, Option.getD_some] at this
      split at this <;> simpa using arity this
    cases c
    · obtain ⟨arm, hf, hn⟩ := pick (findArm_of_cover hchk.1 (k := 0) (by simp)) (size "sync")
      exact ⟨_, _, [_], arm, hv, rfl, hf, hn, .inl rfl⟩
    · obtain ⟨arm, hf, hn⟩ := pick (findArm_of_cover hchk.1 (k := 1) (by simp)) (size "run")
      refine ⟨_, _, [_], arm, hv, rfl, hf, hn, .inr ⟨⟨_, rfl⟩, fun z tb y ty hz ha htb hp => ?_⟩⟩
      obtain ⟨hm, ht⟩ := findArm_mem hf
      obtain ⟨j, hj, rfl⟩ := arm_index hm
      have harm := forIdx_ok hchk.2 j hj
      rw [Array.getElem?_eq_getElem hj, Option.getD_some, show arms[j].tag = ExecCtx.run.tag from ht, ite_eq_left (by simp)] at harm
      simp only [checkArm, hz, Except.bind_unit_ok, checkTarget] at harm
      rw [show (ctxOf k fr.entry).e = k.entry fr.entry from rfl, htb] at harm
      simp only [Except.bind_unit_ok, ha, hp] at harm
      have h0 := forIdx_ok harm.2.2.1 0 (by simp)
      simp only [Except.bind_unit_ok, req_ok] at h0
      have he : (ctxOf k fr.entry).taskRefTy = ty := by simpa [Ctx.atomOk, ← Array.find?_toList] using h0.1
      have hb0 : arms[j].target.block.toNat < (k.entry fr.entry).blocks.size := (Array.getElem?_eq_some_iff.mp htb).choose
      have hsub := (G.blocks _ hb0).params 0 (by simp [ctxOf_e, htb, hp])
      simp only [ctxOf_e, htb, Option.getD_some, hp, hcx] at hsub
      subst he
      exact ⟨_, taskRef_kind G.sigma _ hsub⟩
  · rw [hcx] at hchk
    obtain ⟨t, whole, ho⟩ : ∃ t whole, k.opened ((ctxOf k fr.entry).varTy x) = (t, whole) := ⟨_, _, rfl⟩
    have hfit := (opened_ok ho hvt).1
    simp only [ho] at hchk
    cases ha : k.armsOf t with
    | none => simp [ha] at hchk
    | some tags =>
      simp only [ha, Except.bind_unit_ok] at hchk
      obtain ⟨tag, ws, ts, hct, hl, hws, htok, -⟩ := fits_arms ha hfit
      have cover : ∃ arm, findArm arms tag = some arm := by
        obtain ⟨a, b, he, -⟩ := List.lookup_eq_some_iff.mp hl
        obtain ⟨arm, hf⟩ := findArm_of_cover hchk.1 (k := a.length) (by simp [he])
        exact ⟨arm, by simpa [he] using hf⟩
      obtain ⟨arm, hf, hn⟩ := pick (n := ws.length) cover fun j hj ht => by
        have := forIdx_ok hchk.2 j hj
        rw [Array.getElem?_eq_getElem hj, Option.getD_some, ht, hl, Option.getD_some] at this
        rw [arity this, hasTys_length hws]
        split <;> simp
      exact ⟨v, tag, ws, arm, hv, hct, hf, hn, .inl htok⟩

/-- A block just entered in a fair run: the values of its parameters have their
types. -/
theorem Fair.params {fr : CoreK.Frame} {store : Store} {tr : List Event} {tb : Block} {ps : List VarId}
    {T : VarId → TyId} {ws : List Value} (F : Fair k h (⟨[fr], store, .run⟩, tr))
    (htb : (k.entry fr.entry).blocks[fr.block]? = some tb) (hp : tb.params.toList = ps.map fun y => (y, T y))
    (hv : evalAtoms fr.env (ps.map .var) = some ws) : k.hasTys ws (ps.map T) = true := by
  obtain ⟨ec, hi⟩ := F.inv
  simp only [CoreK.Inv, StackOk] at hi
  obtain ⟨-, ⟨hfe, hb, -, S, -, hrel⟩, -⟩ := hi
  have G := good F.checked hfe
  have htb' : (k.entry fr.entry).blocks[fr.block] = tb := (Array.getElem?_eq_some_iff.mp htb).choose_spec
  obtain ⟨hl, hg⟩ := evalAtoms_spec hv
  rw [List.length_map] at hl
  refine hasTys_of_fitsList ⟨by simpa using hl, fun j h1 h2 => ?_⟩
  have hj : j < ps.length := by simpa using h2
  have hj' : j < tb.params.size := by rw [← Array.length_toList, hp]; simpa using hj
  have hget : tb.params[j] = (ps[j], T ps[j]) := by
    rw [← Array.getElem_toList]; simp [hp]
  have site := (sites_block G.entry.sites hb).1 j (by simp only [ctxOf_e, htb']; exact hj')
  simp only [ctxOf_e, htb', hget] at site
  have scope := inScope_le (Nat.zero_le fr.pc) (inScope_param site)
  obtain ⟨w, hw, hwt⟩ := hrel.env _ scope
  have hval := hg j (by simpa using hj) h1
  rw [List.getElem_map] at hval ⊢
  obtain rfl := Option.some.inj (hw.symm.trans hval)
  rw [varTy_param site hb (by simp only [ctxOf_e, htb']; exact hj')] at hwt
  simpa only [ctxOf_e, htb', hget] using hwt

end CoreE
