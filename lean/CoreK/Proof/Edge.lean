/-
Calls, returns and the eight edges preserve the invariant.
-/
module

public import CoreK.Proof.Stmt
import all CoreK.Value
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics
import all CoreK.Statement

public section

namespace CoreK
open Std

variable {p : Program} {ec : ExecCtx}

theorem Env.bind_nil_right (env : Env) (xs : List VarId) : Env.bind env xs [] = env := by
  cases xs <;> rfl

theorem flat_nil (env : Env) : flat env [] = [] := rfl

theorem perm_flat_nil {env : Env} {held : List Value} (h : held.Perm (flat env [])) : held = [] :=
  List.perm_nil.mp h

theorem findTy_ok (hs : SigmaFacts p) {v : Value} {k : Kind} (hv : v.ofKind k = true)
    (hb : k.isBase = true := by rfl) (hc : k.isCls = false := by rfl) :
    p.subsetTy (p.findTy k) = true → p.Fits v (p.findTy k) := by
  intro hsub
  exact fits_plain (findTy_kind (subsetTy_ne_noRef hs.types hsub)) hv (Kind.isLeaf_of_base hb) hc

theorem fault_ty_ok (hs : SigmaFacts p) {v : Value} (hv : v.ofKind .fault = true) :
    p.subsetTy (p.findTy .fault) = true → p.Fits v (p.findTy .fault) :=
  findTy_ok hs hv

theorem reason_ty_ok (hs : SigmaFacts p) {v : Value} (hv : v.ofKind .reason = true) :
    p.subsetTy (p.findTy .reason) = true → p.Fits v (p.findTy .reason) :=
  findTy_ok hs hv

theorem taskRef_kind (hs : SigmaFacts p) (eid : Nat) (h : p.subsetTy (ctxOf p eid).taskRefTy = true) :
    p.kindOf (ctxOf p eid).taskRefTy = .ref (p.tyIdOf (.named "Task" #[])) := by
  have hn : p.tyIdOf (.borrow (p.tyIdOf (.named "Task" #[]))) ≠ noRef := subsetTy_ne_noRef hs.types h
  change p.kindOf (p.tyIdOf (.borrow _)) = _
  rw [Program.kindOf, tyIdOf_get hs hn]

/-- If the run arm's payload is used at a subset type, that type is a borrowed task. -/
theorem taskRef_ty_ok (hs : SigmaFacts p) (eid : Nat) (n : Nat)
    (h : p.subsetTy (ctxOf p eid).taskRefTy = true) : p.Fits (.handle n) (ctxOf p eid).taskRefTy := by
  let t := p.tyIdOf (.named "Task" #[])
  have hk : p.kindOf (ctxOf p eid).taskRefTy = .ref t := taskRef_kind hs eid h
  have htn : t ≠ noRef := by
    intro e
    have : p.isBorrow (ctxOf p eid).taskRefTy = true := by simpa [Program.subsetTy, hk] using h
    simp [Program.isBorrow, hk, e, kindOf_noRef hs.types] at this
  have hc : (p.kindOf t).isCls = true := hs.taskCls htn
  obtain ⟨r, ht⟩ : ∃ r, p.kindOf t = .cls r := by cases e : p.kindOf t <;> simp_all [Kind.isCls]
  have name : p.nameOf t = some "Task" := by
    rw [Program.nameOf, tyIdOf_get hs htn]
  obtain rfl : r = .task := by rw [kindOf_cls ht name]; rfl
  rw [Program.Fits, hasTy_ref (.inl hk) (deref_leaf (by rw [ht]; rfl))]
  exact hasTy_ofKind (by rw [ht]; rfl) (by rw [ht]; rfl) rfl

theorem Value.ofKind_fault {v : Value} (h : v.ofKind .fault = true) : ∃ n, v = .fault n := by
  cases v <;> simp_all [Value.ofKind]

theorem Value.ofKind_ctx {v : Value} (h : v.ofKind .ctx = true) : ∃ k i, v = .ctx k i := by
  cases v <;> simp_all [Value.ofKind]

theorem arm_index {arms : Array Arm} {arm : Arm} (h : arm ∈ arms) : ∃ j, ∃ hj : j < arms.size, arms[j] = arm :=
  Array.mem_iff_getElem.mp h

theorem arm_sites {cx : Ctx} (hsites : validateSites cx = .ok ()) {b : Nat} (hb : b < cx.e.blocks.size)
    {arms : Array Arm} (harms : cx.e.blocks[b].edge.armBinds = arms.map (·.binds))
    {j : Nat} (hj : j < arms.size) :
    ∀ k (hk : k < arms[j].binds.size), siteOf cx.ds arms[j].binds[k] = .arm b j k := by
  intro k hk
  have := (sites_block hsites hb).2.2 j (by rw [harms]; simpa using hj) k (by simp [harms]; exact hk)
  simpa [harms] using this

/-! ## Execution context -/

theorem CArg.value_inCtx (hs : SigmaFacts p) {store : Store} (hstore : p.storeOk store)
    {env : Env} (hctx : env.InCtx ec) {a : CArg} {v : Value} (he : a.value p store env = some v) :
    v.inCtx ec = true := by
  cases a with
  | var y => exact hctx y v he
  | lit l => cases l <;> simp [CArg.value, Lit.value] at he <;> subst v <;> rfl
  | read s ts ls =>
    obtain ⟨vs, -, hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨i, -, hget⟩ := Option.bind_eq_some_iff.mp hr
    apply hs.inCtx (hstore _ _ hget)
    cases h : p.storages[(UInt32.ofNat i).toNat]? with
    | none => simp [kindOf_noRef hs.types]
    | some sto => exact hs.contents sto (Array.mem_of_getElem? h)

/-- A true `isRun` predicate must have consumed the context of this execution. -/
theorem Rel.inRun {store : Store} {cx : Ctx} {b n : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store cx b n S fr) (hs : SigmaFacts p) (hstore : p.storeOk store)
    (h : cx.inRun b = true) : ec = .run := by
  simp only [Ctx.inRun, Bool.or_eq_true, beq_iff_eq, Array.any_eq_true'] at h
  rcases h with hc | ⟨f, hf, hp⟩
  · simpa [hc] using hrel.accepts
  have ht := hrel.facts f (Array.mem_def.mp hf)
  simp only [Fact.Holds, Fact.test, hp] at ht
  split at ht
  · rename_i vs he
    have hv : Prim.isRun.eval vs = some (.bool true) := by
      simpa [predHolds, Prim.name_nonempty, Fn.byName_name, Fn.ofPrim] using ht
    unfold Prim.eval at hv
    split at hv <;> try contradiction
    · rename_i k i _
      have hk : k = .run := by simpa using hv
      cases ha : f.args.toList with
      | nil => simp [ha] at he
      | cons a as =>
        simp only [ha, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq, List.cons.injEq] at he
        obtain ⟨v, hval, _, _, hv', _⟩ := he
        subst v
        have hec : k = ec := beq_iff_eq.mp (CArg.value_inCtx hs hstore hrel.context hval)
        exact hec.symm.trans hk
  · contradiction

theorem isRunOf_ready {eid b n : Nat} {env : Env} {x : VarId} {i : Nat}
    (hx : (ctxOf p eid).inScope b n x = true) (hv : env.get x = some (.ctx .run i)) (store : Store) :
    ArmFacts p eid store env [isRunOf x] := by
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  constructor
  · simp [Fact.Holds, Fact.test, isRunOf, CArg.value, hv, predHolds, Prim.name_nonempty,
      Fn.byName_name, Fn.ofPrim, Prim.eval]
  · intro y hy
    simp [isRunOf, Fact.vars] at hy
    subst y; exact not_arm_of_scope hx

/-- On a stop return every variable passed at a context input witnesses `isRun`. -/
theorem ran_ready {eid b n : Nat} {env : Env} {args : Array Atom} {ts : Array TyId}
    (henv : EnvOk p (ctxOf p eid) b n env) (hctx : env.InCtx .run)
    (hargs : ∀ j, j < args.size →
      (ctxOf p eid).inputOk b n (args[j]?.getD (.lit .none)) (ts[j]?.getD noRef) = true)
    (store : Store) :
    ArmFacts p eid store env ((args.toList.zip ts.toList).filterMap fun
      | (.var y, t) => if (ctxOf p eid).kind t == .ctx then some (isRunOf y) else none
      | _ => none) := by
  intro f hf
  obtain ⟨⟨a, t⟩, hm, he⟩ := List.mem_filterMap.mp hf
  cases a with
  | lit _ => contradiction
  | var y =>
    simp only at he
    split at he
    · rename_i hk
      cases he
      obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp hm
      simp only [List.getElem_zip, Array.getElem_toList, Prod.mk.injEq] at hj'
      simp only [List.length_zip, Array.length_toList] at hj
      have hj : j < args.size ∧ j < ts.size := by omega
      have ha := hargs j hj.1
      simp only [Array.getElem?_eq_getElem hj.1, Array.getElem?_eq_getElem hj.2, Option.getD_some,
        hj'.1, hj'.2, Ctx.inputOk, beq_iff_eq.mp hk, Ctx.atomOk, Array.find?_empty, Bool.and_eq_true,
        beq_iff_eq] at ha
      obtain ⟨v, hv, hty⟩ := henv y ha.1
      rw [ha.2] at hty
      have hvk := ofKind_of_fits (p := p) (t := t) (k := .ctx) (beq_iff_eq.mp hk) rfl hty
      obtain ⟨k, i, rfl⟩ := Value.ofKind_ctx hvk
      have hr : k = .run := by simpa [Value.inCtx] using hctx _ _ hv
      subst k
      exact isRunOf_ready ha.1 hv store _ (List.mem_singleton_self _)
    · contradiction

theorem ArmFacts.append {eid : Nat} {store : Store} {env : Env} {fs gs : List Fact}
    (hf : ArmFacts p eid store env fs) (hg : ArmFacts p eid store env gs) :
    ArmFacts p eid store env (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (hf f) (hg f)

theorem SigmaFacts.reply_inCtx (hs : SigmaFacts p) {r : Request} {y : Reply} {ans : List Value}
    (hr : r ∈ p.requests) (hy : y ∈ r.replies) (h : p.hasTys ans y.payload.toList = true) (ec : ExecCtx) :
    ans.all (·.inCtx ec) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hj' : j < y.payload.toList.length := hasTys_length h ▸ hj
  exact hs.inCtx (hasTys_get h j hj hj') (hs.replies r hr y hy _ (Array.mem_def.mpr (List.getElem_mem hj'))) ec

/-- Context cases and both park arms bind one value. A resume may acquire a holding. -/
theorem takeArm_one (hc : check p = .ok ()) {store store' : Store} {fr : Frame}
    (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    {S : List VarId} {known : List Fact} {t : TyId} {arm : Arm} {j : Nat} {give : Array UInt32}
    {loans : List Value} (hrel : Rel p ec store (ctxOf p fr.entry) fr.block
      (p.entry fr.entry).blocks[fr.block].stmts.size S { fr with loans })
    (hsite : ∀ k (hk : k < arm.binds.size), siteOf (ctxOf p fr.entry).ds arm.binds[k] = .arm fr.block j k)
    (hchk : checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size S known
      #[t] give arm = .ok ())
    (v : Value) (hfit : p.subsetTy t = true → p.Fits v t) (hctx : v.inCtx ec = true)
    (hfacts : ArmFacts p fr.entry store' fr.env known)
    (hpay : Backing (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
      fr.env fr.lent loans True t ((ctxOf p fr.entry).payLender fr.block) v)
    (hslot : (ctxOf p fr.entry).quietEdge fr.block = true → loans = fr.loans) :
    ∃ f, takeArm p fr arm [v] (pickTokens [v] give) = .ok f ∧ FrameOk p ec store' f ∧ f.entry = fr.entry := by
  have G := good hc hfe
  have hl : [v].length = arm.binds.size := by
    have := hchk
    simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at this
    exact this.1.symm
  refine takeArm_ok hc hfe hb hsite hchk rfl (fun k hk _ => ?_)
    hrel.accepts hrel.context (by simp [hctx]) hrel.env ?_ hrel.size hfacts hrel.loans
    (fun k hk _ => by simp at hk; subst k; exact hpay) hslot
  · simp at hk; subst k; exact hfit
  · exact held_arm G.entry.back (env_size_ds G hrel) hsite hl hrel.scope hrel.held give

/-- A park's deep arm binds nothing and leaves holdings unchanged. -/
theorem takeArm_none (hc : check p = .ok ()) {store store' : Store} {fr : Frame}
    (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    {S : List VarId} {known : List Fact} {t : Target} {loans : List Value}
    (hrel : Rel p ec store (ctxOf p fr.entry) fr.block
      (p.entry fr.entry).blocks[fr.block].stmts.size S { fr with loans })
    (hchk : checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size S known
      #[] #[] { tag := "deep", binds := #[], target := t } = .ok ())
    (hfacts : ArmFacts p fr.entry store' fr.env known)
    (hslot : (ctxOf p fr.entry).quietEdge fr.block = true → loans = fr.loans) :
    ∃ f, takeArm p fr { tag := "deep", binds := #[], target := t } [] [] = .ok f ∧ FrameOk p ec store' f ∧
      f.entry = fr.entry := by
  have G := good hc hfe
  refine takeArm_ok hc hfe hb (j := 2) (fun k hk => by simp at hk) hchk rfl (fun k hk _ => by simp at hk)
    hrel.accepts hrel.context (by simp) hrel.env ?_ hrel.size hfacts hrel.loans (fun k hk _ => by simp at hk) hslot
  exact held_arm G.entry.back (env_size_ds G hrel) (j := 2) (fun k hk => by simp at hk) rfl hrel.scope hrel.held #[]

/-! ## Entering an entry -/

/-- Distinct parameter names bound the number of parameters, so converting a
parameter position to UInt32 cannot wrap. -/
theorem params_size {ds : Array Site} {b : Nat} {ps : Array (VarId × TyId)}
    (hsite : ∀ k (hk : k < ps.size), siteOf ds ps[k].1 = .param b k) :
    ps.size ≤ 2 ^ 32 := by
  have hn : (ps.toList.map (fun pr => pr.1.toNat)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [List.getElem_map, Array.getElem_toList] at he
    have h := hsite i (by simpa using hi)
    rw [UInt32.toNat_inj.mp he, hsite j (by simpa using hj)] at h
    exact Nat.ne_of_lt hij (Site.param.inj h).2.symm
  have hs : ps.toList.map (fun pr => pr.1.toNat) ⊆ List.range (2 ^ 32) := by
    intro i hi
    obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (UInt32.toNat_lt _)
  simpa only [List.length_map, Array.length_toList, List.length_range] using hn.length_le_of_subset hs

theorem pickVars_ownPos (p : Program) (ps : Array (VarId × TyId)) (hsize : ps.size ≤ 2 ^ 32) :
    pickVars (ps.map (·.1)) (p.ownPos (ps.map (·.2))) =
      (ps.toList.filter (p.owns ·.2)).map (·.1) := by
  let get := fun i : Nat => ps[i]?.getD default
  have hall : (List.range ps.size).map get = ps.toList := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [get, Array.getElem?_eq_getElem (show i < ps.size by simpa using hi)]
  simp only [pickVars, Program.ownPos, Array.toList_map, Array.size_map]
  rw [← hall]
  have hks : ∀ i ∈ List.range ps.size, i < ps.size := fun _ => List.mem_range.mp
  generalize List.range ps.size = ks at hks ⊢
  induction ks with
  | nil => rfl
  | cons i is ih =>
    have hi := hks i (List.mem_cons_self ..)
    have he : (UInt32.ofNat i).toNat = i := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hsize)]
    have tail := ih (fun j hj => hks j (List.mem_cons_of_mem _ hj))
    simp only [List.filter_cons, List.map_cons, Array.getElem?_map, get, Array.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] at tail ⊢
    split <;> simp only [List.map_cons, List.filterMap_cons, he,
      Array.getElem?_eq_getElem hi, Option.map_some, tail]

theorem lentTokens_mem {ts : List TyId} {vs : List Value} {k : Nat} (h1 : k < ts.length) (h2 : k < vs.length) :
    (∀ a, p.kindOf ts[k] = .ref a ∨ p.kindOf ts[k] = .unowned a → vs[k].tokens ⊆ p.lentTokens ts vs) ∧
    (p.kindOf ts[k] = .ctx → ∀ j, vs[k] = .ctx .run j → .handle j ∈ p.lentTokens ts vs) := by
  have hm : (ts[k], vs[k]) ∈ ts.zip vs := by
    rw [← List.getElem_zip (h := by rw [List.length_zip]; omega)]; exact List.getElem_mem _
  constructor
  · intro a ha t ht
    refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩
    rcases ha with ha | ha <;> simpa [ha] using ht
  · intro hk j hj
    refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩
    simp [hk, hj]

theorem enter_ok {store : Store} (hc : check p = .ok ()) {eid : Nat} (he : eid < p.entries.size) {c : Contract}
    (hcon : p.contractOf (p.entry eid).name = some c) {vs : List Value} (hvs : p.FitsList vs c.inputs.toList)
    (haccept : ec ∈ c.ctxs) (hctx : vs.all (·.inCtx ec) = true) :
    FrameOk p ec store (enter p eid vs (pickTokens vs (p.ownPos c.inputs))) := by
  have G := good hc he
  have hc' : (ctxOf p eid).c = c := by
    have := G.entry.contract; rw [hcon] at this; exact (Option.some.inj this).symm
  have hn := G.entry.nonempty
  obtain ⟨first, hfirst⟩ : ∃ first, (p.entry eid).blocks[0]? = some first := ⟨_, Array.getElem?_eq_getElem hn⟩
  have hfp := G.entry.firstParams
  simp only [hfirst, Option.getD_some, hc'] at hfp
  have hvl : vs.length = first.params.size := by
    have := hvs.1; rw [← hfp] at this; simpa using this
  have hsize : (Array.replicate (p.entry eid).vars.size (none : Option Value)).size = (ctxOf p eid).ds.size := by
    rw [Array.size_replicate]; exact G.entry.dsSize.symm
  obtain ⟨hbind, hkeep⟩ := bind_params (cx := ctxOf p eid) G.entry.sites G.entry.back hsize (b := 0)
    (by simpa [ctxOf_e] using hfirst) hvl
  have BF := G.blocks 0 hn
  have BFs := BF.scope
  have BFb := BF.body
  have h0 := BF.first rfl
  simp only [ctxOf_e, hfirst, Option.getD_some] at BFs BFb h0
  let env0 : Env := Env.bind (Array.replicate (p.entry eid).vars.size none) (first.params.toList.map (·.1)) vs
  have henter : enter p eid vs (pickTokens vs (p.ownPos c.inputs)) =
      { entry := eid, block := 0, pc := 0, env := env0, held := pickTokens vs (p.ownPos c.inputs)
        lent := p.lentTokens c.inputs.toList vs } := by
    simp [enter, hfirst, env0, hcon]
  rw [henter]
  -- The first block carries nothing over, so what it has in scope is an input.
  have input : ∀ x, (ctxOf p eid).inScope 0 0 x = true → ∃ k, ∃ hk : k < first.params.size,
      ∃ hi : k < c.inputs.size, siteOf (ctxOf p eid).ds x = .param 0 k ∧ first.params[k].1 = x ∧
        (ctxOf p eid).varTy x = c.inputs[k] := by
    intro x hx
    have hp : ∃ k, siteOf (ctxOf p eid).ds x = .param 0 k := by
      refine Classical.byContradiction fun hnp => ?_
      have hu := carried (cx := ctxOf p eid) (by simpa [ctxOf_e] using hfirst) hx
        (fun k e => hnp ⟨k, e⟩)
      simp [h0] at hu
    obtain ⟨k, hk⟩ := hp
    have hreal := (back_real G.entry.back (by rw [hk]; simp)).2
    rw [hk] at hreal
    obtain ⟨hb0, hkk, hx'⟩ := hreal
    have hf' : (ctxOf p eid).e.blocks[0] = first := by
      have := Array.getElem?_eq_getElem hb0
      simp only [ctxOf_e] at this
      rw [hfirst] at this; exact (Option.some.inj this).symm
    have hkk' : k < first.params.size := by rw [← hf']; exact hkk
    have hki : k < c.inputs.size := by rw [← hfp]; simpa using hkk'
    refine ⟨k, hkk', hki, hk, by subst hf'; exact hx', ?_⟩
    rw [varTy_param hk hb0 hkk]
    simp only [hf', ← hfp]; simp
  have hinit : Env.InCtx (Array.replicate (p.entry eid).vars.size none) ec := by
    intro y v hv
    by_cases hy : y.toNat < (p.entry eid).vars.size <;> simp [Env.get, hy] at hv
  refine ⟨he, hn, Nat.zero_le _, (ctxOf p eid).blockHolds first, by simpa [Frame.blk, hfirst] using BFb, ?_⟩
  refine ⟨?_, ?_, ?_, by simp only [env0, Env.size_bind, Array.size_replicate]; rfl,
    by simp [BF.firstFacts rfl], fun j hj => absurd hj (Nat.not_lt_zero _),
    by rw [hc']; exact haccept, hinit.bind _ hctx, ?_⟩
  rotate_right
  · -- What the caller lends, or the run, stays for as long as the frame.
    intro x v hx hv
    obtain ⟨k, hkk, hki, hs, rfl, hty⟩ := input x hx
    obtain rfl := Option.some.inj ((hbind k hkk).symm.trans hv)
    rw [hty]
    have hkv : k < vs.length := by omega
    obtain ⟨h1, h2⟩ := lentTokens_mem (p := p) (ts := c.inputs.toList) (vs := vs) (k := k) (by simpa using hki) hkv
    simp only [Array.getElem_toList] at h1 h2
    refine ⟨fun a ha => h1 a (.inr ha), h2, fun hb => ?_⟩
    obtain ⟨a, ha⟩ := (contractOf_facts G.sigma hcon
      (by rw [Option.some.inj (hcon.symm.trans G.entry.contract)]; exact G.entry.closed)).borrows _ (Array.getElem_mem hki) hb
    have L := lender_param hs (by rw [hty]; exact borrowish_lent hb)
    rw [hty, ctxOf_e, hfirst, Option.bind_some, ite_eq_left hb] at L
    rw [L]
    refine Rests.of_lent (h1 a (.inl ha)) (by split <;> simp) fun z hz => ?_
    split at hz
    · rename_i l hl
      have hlo := BF.lender _ l (by rw [ctxOf_e, hfirst]; exact hl)
      have := BF.scope z (hlo.2 z (Option.some.inj hz))
      exact .of_scope this
    · cases hz
  · intro x hx
    obtain ⟨k, hkk, hki, -, rfl, hty⟩ := input x hx
    refine ⟨vs[k]'(by omega), hbind k hkk, ?_⟩
    rw [hty]
    have := hvs.2 k (by omega) (by simpa using hki)
    rwa [Array.getElem_toList] at this
  · exact BFs
  · have hsites := (sites_block G.entry.sites hn).1
    have hfirst' : (p.entry eid).blocks[0] = first := (Array.getElem?_eq_some_iff.mp hfirst).2
    simp only [ctxOf_e, hfirst'] at hsites
    simp only [Ctx.blockHolds, ctxOf_p, h0, Array.toList_empty, List.filter_nil, List.append_nil]
    rw [← pickVars_ownPos p first.params (params_size hsites), hfp]
    apply List.Perm.of_eq
    symm
    apply flat_pick (by simpa using hvl)
    intro k hk hv
    simpa using hbind k (by simpa using hk)

/-! ## Handing an exit to the caller -/

theorem deliver_ok (hc : check p = .ok ()) {st : State} {rest : List Frame} {callee : Nat} {k : ExitKind}
    {vs : List Value} {given : List Value} (hrun : st.status = .run) (hstore : p.storeOk st.store)
    (hcallers : CallersOk p ec callee rest) {c : Contract}
    (hcon : p.contractOf (p.entry callee).name = some c) {x : ExitSpec} (hx : x ∈ c.exits) (hk : x.kind = k)
    (hstop : k = .stop → ec = .run) (hctx : vs.all (·.inCtx ec) = true)
    (hpl : ∀ e, vs.length = (exitTys (ctxOf p e) c k).size)
    (hpty : ∀ e j (h1 : j < vs.length) (h2 : j < (exitTys (ctxOf p e) c k).size),
      p.subsetTy (exitTys (ctxOf p e) c k)[j] = true → p.Fits vs[j] (exitTys (ctxOf p e) c k)[j])
    (hgiven : ∀ e, given = pickTokens vs (exitGive (ctxOf p e) c k))
    (hown : ∀ e j (h1 : j < vs.length) (h2 : j < (exitTys (ctxOf p e) c k).size),
      vs[j].tokens = [] ∧ (∀ i, vs[j] ≠ .ctx .run i) ∨
      p.lent (exitTys (ctxOf p e) c k)[j] = false ∧ p.kindOf (exitTys (ctxOf p e) c k)[j] ≠ .ctx)
    {handed : List Value} (hhand : c.final = false → handed = []) :
    Inv p ec (deliver p st rest k vs given handed) := by
  cases rest with
  | nil => simp [deliver, Inv]
  | cons cf rest' =>
    obtain ⟨⟨hfe, hb, hpc, to, args, loc, arms, S, c', hedge, hlt, hcon', hfin, harms, _, loans₀, hrel⟩, hrest⟩ :=
      hcallers
    rw [hcon] at hcon'; cases hcon'
    have hh := hhand hfin
    subst hh
    obtain ⟨arm, known, hfind, hchk, hfacts⟩ := harms x hx (by rw [hk]; exact hstop)
    rw [hk] at hfind
    have G := good hc hfe
    have hblk : cf.blk p = (p.entry cf.entry).blocks[cf.block] := by simp [Frame.blk, hb]
    rw [hblk] at hedge hpc
    obtain ⟨hmem, -⟩ := findArm_mem hfind
    obtain ⟨j, hj, rfl⟩ := arm_index hmem
    have hsite := arm_sites G.entry.sites hb (arms := arms) (by simp [ctxOf_e, hedge, Edge.armBinds]) hj
    have hbl : arms[j].binds.size = (exitTys (ctxOf p cf.entry) c k).size := by
      have := hchk; simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at this
      rw [← hk]; exact this.1
    rw [hpc] at hchk hrel
    rw [hk] at hchk
    have hdssize := env_size_ds G hrel
    obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (j := j) hsite hchk (payload := vs) (acquired := given)
      (hpl cf.entry) (hpty cf.entry) hrel.accepts hrel.context hctx hrel.env
      (by rw [hgiven cf.entry]; exact held_arm G.entry.back hdssize hsite (by rw [hbl]; exact hpl cf.entry) hrel.scope hrel.held _)
      hrel.size (hfacts st.store) hrel.loans
      (fun j h1 h2 => (hown cf.entry j h1 h2).elim (fun h => .empty h.1 h.2)
        fun h => .plain h.1 fun _ hc => absurd hc h.2)
      (fun hq => by simp [Ctx.quietEdge, ctxOf_e, Array.getElem?_eq_getElem hb, hedge] at hq)
    have : deliver p st (cf :: rest') k vs given [] = { st with stack := f :: rest' } := by
      simp [deliver, hblk, hedge, hfind, hf]
    rw [this]
    simp only [Inv, hrun]
    exact ⟨hstore, hok, he ▸ hrest⟩

end CoreK
