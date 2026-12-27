/-
The invariant on frames, and entering a block along an edge.
-/
module

public import CoreK.Proof.Loans
import all CoreK.Value
import all CoreK.Check
import all CoreK.Semantics
import all CoreK.Statement

public section

namespace CoreK

variable {p : Program}

/-! ## The invariant -/

/-- Every context in the environment agrees with the context chosen at entry. -/
@[expose] def Env.InCtx (env : Env) (ec : ExecCtx) : Prop :=
  ∀ y v, env.get y = some v → v.inCtx ec = true

theorem Env.InCtx.set {env : Env} {ec : ExecCtx} {v : Value} (h : env.InCtx ec)
    (x : VarId) (hv : v.inCtx ec = true) : Env.InCtx (env.setIfInBounds x.toNat (some v)) ec := by
  intro y w hw
  by_cases he : y = x
  · subst y
    by_cases hi : x.toNat < env.size
    · rw [Env.get_set_eq hi] at hw
      cases hw; exact hv
    · simp [Env.get, hi] at hw
  · rw [Env.get_set_ne he] at hw
    exact h y w hw

theorem Env.InCtx.bind {env : Env} {ec : ExecCtx} {vs : List Value} (h : env.InCtx ec)
    (xs : List VarId) (hv : vs.all (·.inCtx ec) = true) : (Env.bind env xs vs).InCtx ec := by
  induction xs generalizing env vs with
  | nil => exact h
  | cons x xs ih =>
    cases vs with
    | nil => exact h
    | cons v vs =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      exact ih (h.set x hv.1) hv.2

theorem Env.InCtx.eval {env : Env} {ec : ExecCtx} {as : List Atom} {vs : List Value}
    (h : env.InCtx ec) (he : evalAtoms env as = some vs) : vs.all (·.inCtx ec) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨hl, hg⟩ := evalAtoms_spec he
  have ha := hg i (by omega) hi
  generalize as[i] = a at ha
  cases a with
  | var y => exact h y _ ha
  | lit l =>
    cases l <;> simp [evalAtom, Lit.value] at ha <;> rw [← ha] <;> rfl

/-- All variable references are available, including locators, and reads
only depend on families that statements cannot write. -/
structure Fact.Scoped (cx : Ctx) (b i : Nat) (f : Fact) : Prop where
  scope : ∀ y ∈ f.vars, cx.inScope b i y = true
  read : ∀ s ts ls, CArg.read s ts ls ∈ f.args.toList →
    ∃ sto, cx.p.storageNamed s ts = some sto ∧ sto.access = .read

theorem Fact.scoped_of {cx : Ctx} {b i : Nat} {f : Fact}
    (hv : ∀ y, CArg.var y ∈ f.args.toList → cx.inScope b i y = true)
    (hr : ∀ s ts ls, CArg.read s ts ls ∈ f.args.toList →
      (∃ sto, cx.p.storageNamed s ts = some sto ∧ sto.access = .read) ∧
      ∀ y, Atom.var y ∈ ls.toList → cx.inScope b i y = true) : f.Scoped cx b i := by
  refine ⟨fun y hy => ?_, fun s ts ls h => (hr s ts ls h).1⟩
  rcases mem_vars.mp hy with h | ⟨s, ts, ls, h, hm⟩
  · exact hv y h
  · exact (hr s ts ls h).2 y hm

/-- The result of an earlier check still describes its fact at the current store. -/
@[expose] def ValAt (cx : Ctx) (b j : Nat) (store : Store) (env : Env) : Prop :=
  ∀ x ty f, (cx.e.blocks[b]?).bind (·.stmts[j]?) = some (.check x ty f) →
    f.Scoped cx b j ∧ env.get x = some (.bool (f.test cx.p store env))

/-- Static state `S` describes frame `fr` at position `i` of block `b`. -/
structure Rel (p : Program) (ec : ExecCtx) (store : Store) (cx : Ctx) (b i : Nat) (S : List VarId) (fr : Frame) : Prop where
  env : EnvOk p cx b i fr.env
  scope : ∀ x ∈ S, cx.inScope b i x = true
  held : fr.held.Perm (flat fr.env S)
  size : fr.env.size = cx.e.vars.size
  facts : ∀ f ∈ (cx.facts b).toList, f.Holds p store fr.env
  vals : ∀ j < i, ValAt cx b j store fr.env
  accepts : ec ∈ cx.c.ctxs
  context : fr.env.InCtx ec
  loans : ∀ x v, cx.inScope b i x = true → fr.env.get x = some v →
    Backing cx b i fr.env fr.lent fr.loans (cx.fresh b i (.var x) = true) (cx.varTy x) (cx.lender x) v

/-- A running frame: its position passed the checker from some static state
that describes it. -/
@[expose] def FrameOk (p : Program) (ec : ExecCtx) (store : Store) (fr : Frame) : Prop :=
  fr.entry < p.entries.size ∧ fr.block < (p.entry fr.entry).blocks.size ∧
  fr.pc ≤ (fr.blk p).stmts.size ∧
  ∃ S, checkFrom (ctxOf p fr.entry) fr.block (fr.blk p) fr.pc S = .ok () ∧
    Rel p ec store (ctxOf p fr.entry) fr.block fr.pc S fr

/-- Facts that hold before the payload is bound and do not mention its names. -/
@[expose] def ArmFacts (p : Program) (eid : Nat) (store : Store) (env : Env) (known : List Fact) : Prop :=
  ∀ f ∈ known, f.Holds p store env ∧
    ∀ y ∈ f.vars, ∀ bb jj kk, siteOf (ctxOf p eid).ds y ≠ .arm bb jj kk

/-- A frame suspended at a call, a direct one or one through a slot, has a checked arm
for every exit that the entry it went into can take in the execution context. Its arm's
facts hold in any store on return, and what it had read of slots before the call counts
no more. -/
@[expose] def CallerOk (p : Program) (ec : ExecCtx) (cf : Frame) (callee : Nat) : Prop :=
  cf.entry < p.entries.size ∧ cf.block < (p.entry cf.entry).blocks.size ∧
  cf.pc = (cf.blk p).stmts.size ∧
  ∃ to args loc arms S c, (cf.blk p).edge = .call to args loc arms ∧
    callee < p.entries.size ∧ p.contractOf (p.entry callee).name = some c ∧ c.final = false ∧
    (∀ x ∈ c.exits, (x.kind = .stop → ec = .run) →
      ∃ arm known, findArm arms x.kind.tag = some arm ∧
      checkArm (ctxOf p cf.entry) cf.block cf.pc S known
        (exitTys (ctxOf p cf.entry) c x.kind)
        (exitGive (ctxOf p cf.entry) c x.kind) arm = .ok () ∧
      ∀ store, ArmFacts p cf.entry store cf.env known) ∧
    ∃ store loans, Rel p ec store (ctxOf p cf.entry) cf.block cf.pc S { cf with loans }

@[expose] def CallersOk (p : Program) (ec : ExecCtx) : Nat → List Frame → Prop
  | _, [] => True
  | callee, cf :: rest => CallerOk p ec cf callee ∧ CallersOk p ec cf.entry rest

@[expose] def StackOk (p : Program) (ec : ExecCtx) (store : Store) : List Frame → Prop
  | [] => False
  | fr :: rest => FrameOk p ec store fr ∧ CallersOk p ec fr.entry rest

@[expose] def Inv (p : Program) (ec : ExecCtx) (st : State) : Prop :=
  match st.status with
  | .run => p.storeOk st.store ∧ StackOk p ec st.store st.stack
  | .done _ _ _ _ => True
  | .stuck _ => False

/-! ## Unfolding the checker -/

theorem checkFrom_stmt {cx : Ctx} {b : Nat} {blk : Block} {i : Nat} {S : List VarId}
    (h : checkFrom cx b blk i S = .ok ()) (hi : i < blk.stmts.size) :
    ∃ S', checkStmt cx b i S blk.stmts[i] = .ok S' ∧ checkFrom cx b blk (i + 1) S' = .ok () := by
  rw [checkFrom] at h
  simp only [hi, ite_true, Array.getElem?_eq_getElem hi, Option.getD_some] at h
  split at h
  · rename_i S' hs; exact ⟨S', hs, h⟩
  · cases h

theorem checkFrom_edge {cx : Ctx} {b : Nat} {blk : Block} {i : Nat} {S : List VarId}
    (h : checkFrom cx b blk i S = .ok ()) (hi : ¬ i < blk.stmts.size) :
    checkEdge cx b S blk.edge blk.stmts.size = .ok () := by
  rw [checkFrom] at h
  simpa [hi] using h

theorem Ctx.facts_eq (cx : Ctx) (b : Nat) : cx.facts b = (cx.e.blocks[b]?.getD default).contract.facts := by
  unfold Ctx.facts; cases cx.e.blocks[b]? <;> rfl

structure BlockFacts (cx : Ctx) (b : Nat) : Prop where
  first : b = 0 → (cx.e.blocks[b]?.getD default).contract.uses = #[]
  firstFacts : b = 0 → cx.facts b = #[]
  factScope : ∀ f ∈ (cx.facts b).toList, f.Scoped cx b 0
  scope : ∀ x ∈ cx.blockHolds (cx.e.blocks[b]?.getD default), cx.inScope b 0 x = true
  params : ∀ k (hk : k < (cx.e.blocks[b]?.getD default).params.size),
    cx.p.subsetTy (cx.e.blocks[b]?.getD default).params[k].2 = true
  body : checkFrom cx b (cx.e.blocks[b]?.getD default) 0 (cx.blockHolds (cx.e.blocks[b]?.getD default)) = .ok ()
  /-- A loan that the contract names rests on a holding of the block, or a slot. -/
  lender : ∀ x l, (cx.e.blocks[b]?.getD default).loan x = some l →
    l ≠ .caller ∧ ∀ h, l = .held h → h ∈ cx.blockHolds (cx.e.blocks[b]?.getD default)

theorem block_facts {cx : Ctx} {b : Nat} (hsites : validateSites cx = .ok ()) (hlt : b < cx.e.blocks.size)
    (h : checkBlock cx b = .ok ()) : BlockFacts cx b := by
  simp only [checkBlock, Except.bind_unit_ok, req_ok] at h
  obtain ⟨hlo, hf, hff, hfs, hu, hp, hb⟩ := h
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun f hf => ?_, fun x hx => ?_, fun k hk => ?_, hb, fun x l hx => ?_⟩
  · subst h0; simpa using hf
  · subst h0; rw [Ctx.facts_eq]; simpa using hff
  · rw [Ctx.facts_eq] at hf
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hf)
    have hall := forIdx_ok hfs k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, req_ok,
      Array.all_eq_true_iff_forall_mem] at hall
    apply Fact.scoped_of
    · intro y hy
      exact hall _ (Array.mem_def.mpr hy)
    · intro s ts ls hm
      have := hall _ (Array.mem_def.mpr hm)
      simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at this
      obtain ⟨sto, hsto, ha⟩ := option_getD_map_true this.1
      exact ⟨⟨sto, hsto, beq_iff_eq.mp ha⟩, fun _ hy => this.2 _ (Array.mem_def.mpr hy)⟩
  · simp only [Ctx.blockHolds, Array.getElem?_eq_getElem hlt, Option.getD_some] at hx hu
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr (List.mem_filter.mp hpr).1)
      exact inScope_param ((sites_block hsites hlt).1 k hk)
    · have hm := Array.mem_def.mpr (List.mem_filter.mp hx).1
      obtain ⟨k, hk, he⟩ := Array.mem_iff_getElem.mp hm
      have := forIdx_ok hu k hk
      simp only [Array.getElem?_eq_getElem hk, Option.getD_some, he, req_ok] at this
      cases hs : siteOf cx.ds x <;> simp [hs] at this <;>
        simp [Ctx.inScope, Ctx.carries, hs, this, Ctx.uses, hlt, hm]
  · have := forIdx_ok hp k hk
    simpa [Array.getElem?_eq_getElem hk] using this
  · obtain ⟨lo, hm, rfl⟩ := Option.map_eq_some_iff.mp hx
    have := Array.all_eq_true_iff_forall_mem.mp hlo lo (Array.mem_of_find?_eq_some hm)
    simp only [Bool.and_eq_true] at this
    constructor
    · intro e; simp [e] at this
    · intro h e; simpa [e] using this.2

/-- Everything `check` says about one entry. -/
structure Good (p : Program) (eid : Nat) : Prop where
  sigma : SigmaFacts p
  entry : EntryFacts p eid
  blocks : ∀ b, b < (p.entry eid).blocks.size → BlockFacts (ctxOf p eid) b

theorem good (hc : check p = .ok ()) {eid : Nat} (he : eid < p.entries.size) : Good p eid :=
  have ef := entry_facts (check_entry hc he)
  ⟨sigma_facts (check_sigma hc), ef, fun b hb => block_facts ef.sites hb (ef.blocks b hb)⟩

theorem findArm_of_cover {w : Where} {tags : Array String} {arms : Array Arm}
    (h : checkCover w tags arms = .ok ()) {k : Nat} (hk : k < tags.size) :
    ∃ arm, findArm arms tags[k] = some arm := by
  simp only [checkCover, Except.bind_unit_ok] at h
  have := forIdx_ok h.1 k hk
  simp only [req_ok, beq_iff_eq, Array.getElem?_eq_getElem hk, Option.getD_some] at this
  have hpos : 0 < (arms.filter (·.tag == tags[k])).size := by omega
  obtain ⟨a, ha⟩ := Array.exists_mem_of_size_pos hpos
  simp only [Array.mem_filter] at ha
  exact Option.isSome_iff_exists.mp (Array.find?_isSome.mpr ⟨a, ha⟩)

theorem findArm_mem {arms : Array Arm} {tag : String} {arm : Arm} (h : findArm arms tag = some arm) :
    arm ∈ arms ∧ arm.tag = tag := by
  exact ⟨Array.mem_of_find?_eq_some h, by simpa using Array.find?_some h⟩

/-- Coverage of the filtered call arms gives a matching arm in the original array. -/
theorem findArm_of_call_cover {w : Where} {needs : Array ExitSpec} {arms : Array Arm}
    (h : checkCover w (needs.map (·.kind.tag)) (arms.filter fun a => needs.any (·.kind.tag == a.tag)) = .ok ())
    {x : ExitSpec} (hx : x ∈ needs) : ∃ arm, findArm arms x.kind.tag = some arm := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
  obtain ⟨a, ha⟩ := findArm_of_cover h (k := k) (by simpa using hk)
  obtain ⟨hmem, htag⟩ := findArm_mem ha
  exact Option.isSome_iff_exists.mp (Array.find?_isSome.mpr
    ⟨a, (Array.mem_filter.mp hmem).1, by simpa using htag⟩)

/-! ## Holdings handed through positions -/

theorem pickVars_cons (xs : Array VarId) (k : UInt32) (ks : List UInt32) :
    (k :: ks).filterMap (fun k => xs[k.toNat]?) = (match xs[k.toNat]? with
      | some z => [z] | none => []) ++ ks.filterMap (fun k => xs[k.toNat]?) := by
  simp only [List.filterMap_cons]
  split <;> simp_all

/-- The holdings named at positions `pos` of bound names are the tokens of the
values at those positions. -/
theorem flat_pick {env : Env} {xs : Array VarId} {vs : List Value} (hl : vs.length = xs.size)
    (hget : ∀ k (hk : k < xs.size) (hv : k < vs.length), env.get xs[k] = some vs[k]) (pos : Array UInt32) :
    flat env (pickVars xs pos) = pickTokens vs pos := by
  unfold pickVars pickTokens
  induction pos.toList with
  | nil => simp [flat]
  | cons k ks ih =>
    rw [pickVars_cons, flat_append, ih, List.flatMap_cons]
    congr 1
    by_cases hk : k.toNat < xs.size
    · rw [Array.getElem?_eq_getElem hk]
      have hv : k.toNat < vs.length := by omega
      simp [flat, hget _ hk hv, List.getElem?_eq_getElem hv]
    · have h1 : xs[k.toNat]? = none := by simp; omega
      have h2 : vs[k.toNat]? = none := by simp; omega
      simp [h1, h2, flat]

/-- `picks` evaluates to the values at the positions. -/
theorem eval_picks {env : Env} {args : Array Atom} {vs : List Value}
    (he : evalAtoms env args.toList = some vs) (pos : Array UInt32) (hpos : ∀ k ∈ pos.toList, k.toNat < args.size) :
    ∃ ws, evalAtoms env (picks args pos) = some ws ∧ ws.flatMap Value.tokens = pickTokens vs pos := by
  obtain ⟨hl, hg⟩ := evalAtoms_spec he
  unfold picks pickTokens
  revert hpos
  induction pos.toList with
  | nil => intro _; exact ⟨[], by simp [evalAtoms], by simp⟩
  | cons k ks ih =>
    intro hpos
    obtain ⟨ws, hws, hflat⟩ := ih (fun k' hk' => hpos k' (by simp [hk']))
    have hk : k.toNat < args.size := hpos k (by simp)
    have hv : k.toNat < vs.length := by simp at hl; omega
    have e1 : evalAtom env args[k.toNat] = some vs[k.toNat] := by
      have := hg k.toNat (by simpa using hk) hv
      simpa using this
    refine ⟨vs[k.toNat] :: ws, ?_, ?_⟩
    · simp [evalAtoms, Array.getElem?_eq_getElem hk, e1, hws]
    · simp [hflat, List.getElem?_eq_getElem hv]

/-! ## Binding names -/

theorem env_get_bind_some {env : Env} {xs : List VarId} {vs : List Value} {x : VarId} {k : Nat}
    (hk : k < xs.length) (hkv : k < vs.length) (hx : xs[k] = x) (hin : ∀ y ∈ xs, y.toNat < env.size)
    (huniq : ∀ j (hj : j < xs.length), xs[j] = x → j = k) :
    (Env.bind env xs vs).get x = some vs[k] := by
  subst hx
  exact Env.get_bind_at hk hkv hin huniq

theorem site_lt {cx : Ctx} (hback : validateSitesBack cx = .ok ()) {x : VarId} (hx : siteOf cx.ds x ≠ .none) :
    x.toNat < cx.ds.size := (back_real hback hx).1

end CoreK
