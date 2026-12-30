/-
Soundness of admission on the subset: a program that passes `check`, started
within its entry contract and run against any host that answers within Σ,
never reaches a stuck state. Every `end` it executes hands over exactly the
holdings its contract names and leaves none behind, since an `end` that left
one would be the stuck state `leak`.
-/
module

public import CoreK.Proof.Edge
public import CoreK.Statement
import all CoreK.Syntax
import all CoreK.Value
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics
import all CoreK.Statement

public section

namespace CoreK
open Std

variable {p : Program} {ec : ExecCtx} {store : Store}

theorem inv_of {st : State} (hrun : st.status = .run) {f : Frame} {rest : List Frame} {store : Store}
    (hs : p.storeOk store) (hf : FrameOk p ec store f) (hr : CallersOk p ec f.entry rest) :
    Inv p ec { st with stack := f :: rest, store } := by
  simp only [Inv, hrun]; exact ⟨hs, hf, hr⟩

theorem ctxOf_ds (p : Program) (e : Nat) : (ctxOf p e).ds = defSites (p.entry e) := by rfl

theorem frame_blk {fr : Frame} (hb : fr.block < (p.entry fr.entry).blocks.size) :
    fr.blk p = (p.entry fr.entry).blocks[fr.block] := by
  simp [Frame.blk, hb]

/-- The holdings left after taking positions `pos` of the arguments. -/
theorem take_args {env : Env} {S S' : List VarId} {held : List Value} {args : Array Atom} {vs : List Value}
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
    (hrel : Rel p ec store cx b i S fr) (hS : ∀ y ∈ hand.toList, y ∈ S) :
    handOf fr hand = some (flat fr.env hand.toList) := by
  obtain ⟨vs, hvs, hf⟩ := evalAtoms_vars (env := fr.env) (ys := hand.toList) fun y hy => by
    obtain ⟨v, hv, -⟩ := hrel.env y (hrel.scope y (hS y hy))
    exact ⟨v, hv⟩
  simp [handOf, hvs, hf]

theorem eraseAll_self {h l : List Value} (hp : h.Perm l) : eraseAll h l = some [] := by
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

theorem ownPos_lt {ts : Array TyId} {n : Nat} (hlen : n = ts.size) :
    ∀ k ∈ (p.ownPos ts).toList, k.toNat < n := by
  intro k hk
  simp only [Program.ownPos, Array.toList_map, List.mem_map] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  rw [hlen, UInt32.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (List.mem_range.mp (List.mem_filter.mp hj).1)

/-- A fault or stop hands over nothing with its payload. -/
theorem pickTokens_plain {v : Value} {k : Kind} (hv : v.ofKind k = true) (hk : k.isBase = true) (hc : k.isCls = false)
    (pos : Array UInt32) : [] = pickTokens [v] pos := by
  have ht : v.tokens = [] := by
    cases v <;> first | rfl | (cases k <;> simp_all [Value.ofKind, Kind.isBase, Kind.isCls])
  symm
  apply List.flatMap_eq_nil_iff.mpr
  intro i _
  cases i.toNat <;> simp [ht]

/-- The results and hand list of a checked ok exit account for every held object. -/
theorem endOk_spec {eid b n : Nat} {S : List VarId} {fr : Frame} {vals : Array Atom} {hand : Array VarId}
    (G : Good p eid) (hrel : Rel p ec store (ctxOf p eid) b n S fr)
    (hchk : checkEdge (ctxOf p eid) b S (.endOk vals hand) n = .ok ()) :
    let c := (ctxOf p eid).c
    ∃ x vs handed, c.exits.find? (·.kind == .ok) = some x ∧
      evalAtoms fr.env vals.toList = some vs ∧ p.FitsList vs c.outputs.toList ∧
      handOf fr hand = some handed ∧ (c.final = false → handed = []) ∧
      eraseAll fr.held (pickTokens vs (p.ownPos c.outputs) ++ handed) = some [] := by
  simp only [checkEdge] at hchk
  cases hx : (ctxOf p eid).c.exits.find? (·.kind == .ok) with
  | none => simp [hx] at hchk
  | some x =>
    have hxk : x.kind = .ok := by simpa using Array.find?_some hx
    simp only [hx, Except.bind_unit_ok, req_ok, beq_iff_eq, exitGive, hxk, exitTys, ctxOf_p] at hchk
    obtain ⟨hlen, hvals, hfin, hchk⟩ := hchk
    have CF := contractOf_facts G.sigma G.entry.contract G.entry.closed
    obtain ⟨vs, hvs, hvty⟩ := atoms_eval (ctxOf_p p eid) hrel.env ArmOk.empty (as := vals)
      (ts := (ctxOf p eid).c.outputs) hlen CF.outputs (fun j hj => by simpa using forIdx_ok hvals j hj)
    split at hchk
    · rename_i rest' htk
      have hrest : rest'.Perm hand.toList := List.isPerm_iff.mp (by simpa using hchk)
      obtain ⟨h', he', hp', hsub⟩ := take_args hrel.held htk hvs (ownPos_lt hlen)
      refine ⟨x, vs, _, hx, hvs, hvty, handOf_flat hrel (fun y hy => hsub y (hrest.symm.subset hy)),
        fun hf => by rw [hand_empty hfin hf]; rfl, ?_⟩
      rw [eraseAll_append, he', Option.bind_some]
      exact eraseAll_self (hp'.trans (flat_perm hrest))
    · simp at hchk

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
theorem binds_none {cx : Ctx} {b n : Nat} {S : List VarId} {known : List Fact} {give : Array UInt32} {arm : Arm}
    (h : checkArm cx b n S known #[] give arm = .ok ()) : arm.binds[0]? = none := by
  simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at h
  have : arm.binds.size = 0 := by simpa using h.1
  simp [this]

theorem exitTys_size_fault (cx : Ctx) (c : Contract) : (exitTys cx c .fault).size = 1 := by rfl
theorem exitTys_size_stop (cx : Ctx) (c : Contract) : (exitTys cx c .stop).size = 1 := by rfl

/-- What the `true` arm of a `case` on `x` learns holds, when `x` is `true`. -/
theorem armFact_ok {eid : Nat} (G : Good p eid) {b n : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store (ctxOf p eid) b n S fr) {x : VarId} (hx : fr.env.get x = some (.bool true)) :
    ArmFacts p eid store fr.env ((ctxOf p eid).armFact b n x) := by
  intro f hf
  unfold Ctx.armFact at hf
  split at hf
  · rename_i d j hs
    by_cases hc : (d == b && decide (j < n)) = true
    · simp only [hc, ite_true] at hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨rfl, hj⟩ := hc
      split at hf
      · rename_i x' ty g hst
        simp only [List.mem_singleton] at hf
        subst g
        have hx' : x' = x := same_stmt_dst G.entry.back (site_of_stmt G hst) hs
        subst x'
        obtain ⟨hsc, heq⟩ := hrel.vals j hj x ty f hst
        rw [hx] at heq
        exact ⟨(Value.bool.inj (Option.some.inj heq)).symm, fun y hy => not_arm_of_scope (hsc.scope y hy)⟩
      · simp at hf
    · simp only [hc] at hf; simp at hf
  · simp at hf

/-! ## Calls

A direct call goes by the entry's own contract, one through a slot by the slot's. What
`checkCall` found by either is enough for the entry that is entered (`Serves`). -/

theorem Serves.refl {c : Contract} (closed : c.typeParams.isEmpty = true) (final : c.final = false) : Serves p c c :=
  ⟨closed, final, rfl, rfl, fun _ h => h, fun x h => ⟨x, h, rfl⟩⟩

/-- The arguments of a checked call have values of the types that its contract says. -/
theorem call_args {eid b n : Nat} {S : List VarId} {fr : Frame} {name : String} {c : Contract} {args : Array Atom}
    {arms : Array Arm} (CF : ContractFacts p c) (hrel : Rel p ec store (ctxOf p eid) b n S fr)
    (hchk : checkCall (ctxOf p eid) b S n name c args arms = .ok ()) :
    ∃ vs, evalAtoms fr.env args.toList = some vs ∧ p.FitsList vs c.inputs.toList := by
  simp only [checkCall, Except.bind_unit_ok, req_ok] at hchk
  obtain ⟨-, -, -, hlen, hargs, -⟩ := hchk
  have hlen := beq_iff_eq.mp hlen
  refine atoms_eval_of_typed (p := p) (env := fr.env) hlen fun j hj => ?_
  refine inputOk_eval (ctxOf_p p eid) hrel.env ?_ (req_ok.mp (forIdx_ok hargs j hj))
  have hi : j < c.inputs.size := hlen ▸ hj
  simpa [Array.getElem?_eq_getElem hi] using CF.inputs j hi

/-- A checked call by contract `c` enters an entry whose own contract serves for it. -/
theorem call_ok (hc : check p = .ok ()) {st : State} {fr : Frame} {rest : List Frame}
    (hrun : st.status = .run) (hstore : p.storeOk st.store)
    (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    (hpc : fr.pc = (p.entry fr.entry).blocks[fr.block].stmts.size) {S : List VarId}
    {to : Callee} {args : Array Atom} {loc : Loc} {arms : Array Arm} {name : String} {c f : Contract}
    (hedge : (p.entry fr.entry).blocks[fr.block].edge = .call to args loc arms)
    (hchk : checkCall (ctxOf p fr.entry) fr.block S (p.entry fr.entry).blocks[fr.block].stmts.size name c args arms = .ok ())
    (hrel : Rel p ec st.store (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size S fr)
    (hcallers : CallersOk p ec fr.entry rest) {vs : List Value} (hvs : evalAtoms fr.env args.toList = some vs)
    {eid : Nat} (hlt : eid < p.entries.size) (hcon : p.contractOf (p.entry eid).name = some f) (sv : Serves p c f)
    (hin : p.FitsList vs f.inputs.toList) : Inv p ec (execCall p st fr rest args c vs (some eid)) := by
  have G := good hc hfe
  have hcx := ctxOf_p p fr.entry
  have hblk := frame_blk hb
  simp only [checkCall, Except.bind_unit_ok, req_ok, hcx] at hchk
  obtain ⟨-, -, hctxs, hlen, hargs, hstable, hpre, hchk⟩ := hchk
  have hlen := beq_iff_eq.mp hlen
  have haccept := List.contains_iff_mem.mp (List.all_eq_true.mp hctxs ec hrel.accepts)
  cases htk : takeAll S (picks args (p.ownPos c.inputs)) with
  | none => simp [htk] at hchk
  | some S' =>
    simp only [htk, Except.bind_unit_ok] at hchk
    obtain ⟨hlentl, hcover, -, hexits⟩ := hchk
    obtain ⟨h', he', hp', hsub'⟩ := take_args hrel.held htk hvs (ownPos_lt hlen)
    have hrel' : Rel p ec st.store (ctxOf p fr.entry) fr.block
        (p.entry fr.entry).blocks[fr.block].stmts.size S' { fr with held := h' } :=
      ⟨hrel.env, fun y hy => hrel.scope y (hsub' y hy), hp', hrel.size, hrel.facts, hrel.vals,
        hrel.accepts, hrel.context, hrel.loans⟩
    have hlentl := req_ok.mp hlentl
    simp only [lentLive, Bool.and_eq_true, List.all_eq_true] at hlentl
    have hdead := hrel'.lends G (slots := false) hvs (pos := (List.range args.size).filter fun j =>
        p.isBorrow (c.inputs[j]?.getD noRef)) fun j hj y hy => by
      have hj1 := List.mem_range.mp (List.mem_filter.mp hj).1
      have hin := req_ok.mp (forIdx_ok hargs j hj1)
      have hl := hlentl.1 j hj
      rw [hy, Option.getD_some] at hin hl
      refine ⟨inputOk_scope hin, hl, .inl ?_⟩
      exact Array.all_eq_true_iff_forall_mem.mp hstable _ (Array.mem_of_getElem? hy)
    simp only [execCall, pres_hold hpre hrel.facts hvs, Bool.not_true, Bool.false_eq_true, ite_false, he', hdead]
    rw [← sv.own]
    refine inv_of hrun hstore (enter_ok hc hlt hcon hin (sv.ctxs ec haccept) (hrel.context.eval hvs)) ?_
    refine ⟨⟨hfe, hb, (hblk ▸ hpc : fr.pc = (fr.blk p).stmts.size), to, args, loc, arms, S', f,
      (by show (fr.blk p).edge = _; rw [hblk, hedge]), hlt, hcon, sv.final, ?_, ?_⟩, hcallers⟩
    · intro z hz hstop
      obtain ⟨x, hx, hkind⟩ := sv.exits z hz
      rw [← hkind] at hstop ⊢
      have hneed : (x.kind != .stop || (ctxOf p fr.entry).c.ctxs.contains .run) = true := by
        by_cases hs : x.kind = .stop
        · simp [hs, ← hstop hs, hrel.accepts]
        · simp [hs]
      obtain ⟨arm, hfind⟩ := findArm_of_call_cover hcover (Array.mem_filter.mpr ⟨hx, hneed⟩)
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
      have := forIdx_ok hexits k hk
      simp only [Array.getElem?_eq_getElem hk, Option.getD_some, hfind] at this
      have tys : exitTys (ctxOf p fr.entry) f = exitTys (ctxOf p fr.entry) c := by
        funext k; cases k <;> simp [exitTys, sv.outputs]
      simp only [hpc, exitGive, tys]
      refine ⟨arm, _, hfind, this, fun store' => ?_⟩
      apply (kept_ready G hb hrel.facts store').append
      split
      · rename_i hs
        have hr := hstop (by simpa using hs)
        exact ran_ready (args := args) (ts := c.inputs)
          hrel.env (hr ▸ hrel.context) (fun j hj => req_ok.mp (forIdx_ok hargs j hj)) store'
      · intro f hf; cases hf
    · refine ⟨st.store, fr.loans, ?_⟩
      show Rel p ec st.store (ctxOf p fr.entry) fr.block fr.pc S' { fr with held := h' }
      rw [hpc]
      exact ⟨hrel'.env, hrel'.scope, hrel'.held, hrel'.size, hrel'.facts, hrel'.vals, hrel'.accepts,
        hrel'.context, hrel'.loans⟩

/-- One edge preserves the invariant. -/
theorem edge_ok (hc : check p = .ok ()) {st : State} {fr : Frame} {rest : List Frame} {inp : Input}
    (hrun : st.status = .run) (hstack : st.stack = fr :: rest) (hstore : p.storeOk st.store)
    (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    (hpc : fr.pc = (p.entry fr.entry).blocks[fr.block].stmts.size) {S : List VarId}
    (hchk : checkEdge (ctxOf p fr.entry) fr.block S (p.entry fr.entry).blocks[fr.block].edge
      (p.entry fr.entry).blocks[fr.block].stmts.size = .ok ())
    (hrel : Rel p ec st.store (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size S fr)
    (hcallers : CallersOk p ec fr.entry rest) (hinv : Inv p ec st) (hin : answerOk p st inp) :
    Inv p ec (execEdge p st fr rest inp) := by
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
    obtain ⟨f, hf, hok, he, -⟩ := goto_ok hc hfe hb hchk hrel.facts hrel.env
      ArmOk.empty hrel.accepts hrel.context hrel.held hrel.size (fun k hk => by simp at hk) hrel.loans
      (fun k hk => by simp at hk) fun _ => rfl
    simp only [hf]
    exact inv_of hrun hstore hok (he ▸ hcallers)
  | case a arms =>
    rw [hedge] at hchk
    simp only [checkEdge] at hchk
    cases a with
    | lit l => simp at hchk
    | var x =>
      simp only [Except.bind_unit_ok, req_ok] at hchk
      obtain ⟨hx, hlive, hchk⟩ := hchk
      obtain ⟨v, hv, hvt⟩ := hrel.env x hx
      have hsite : ∀ j (hj : j < arms.size) k (hk : k < arms[j].binds.size),
          siteOf (ctxOf p fr.entry).ds arms[j].binds[k] = .arm fr.block j k := by
        intro j hj k hk
        have := hsites hedge j (by simp [Edge.armBinds]; exact hj) k (by simpa [Edge.armBinds] using hk)
        simpa [Edge.armBinds] using this
      simp only [evalAtom, hv]
      -- Taking the arm for `tag`, which has no payload: the scrutinee holds no object.
      have plain : ∀ (tag : String) (arm : Arm) (known : List Fact), findArm arms tag = some arm → v.tokens = [] →
          (∀ j (hj : j < arms.size), arms[j] = arm →
            checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
              (refine S x arm.binds) known #[] #[] arm = .ok ()) →
          ArmFacts p fr.entry st.store fr.env known →
          Inv p ec (match takeArm p fr arm [] [] with
            | .ok f => { st with stack := f :: rest, store := st.store }
            | .error e => st.stuck e) := by
        intro tag arm known hfind htok hca hext
        obtain ⟨hmem, -⟩ := findArm_mem hfind
        obtain ⟨j, hj, hjeq⟩ := arm_index hmem
        subst hjeq
        have hca' := hca j hj rfl
        simp only [refine, binds_none hca'] at hca'
        obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (hsite j hj) hca'
          (payload := []) (acquired := []) rfl (fun k h1 => by simp at h1)
          hrel.accepts hrel.context rfl hrel.env
          (by
            simp only [Env.bind_nil_right, pickVars, List.append_nil, List.filterMap_nil]
            exact hrel.held.trans (List.Perm.of_eq (flat_filter_untok hv htok S).symm))
          hrel.size hext hrel.loans (fun k h1 _ => by simp at h1) fun _ => rfl
        simp only [hf]
        exact inv_of hrun hstore hok (he ▸ hcallers)
      split at hchk
      · -- `bool`.
        rename_i hk
        simp only [Except.bind_unit_ok] at hchk
        obtain ⟨hcov, harms⟩ := hchk
        have hk' : p.kindOf ((ctxOf p fr.entry).varTy x) = .bool := by simpa [Ctx.kind, hcx] using hk
        have hvk := ofKind_of_fits hk' rfl hvt
        have hca : ∀ arm, ∀ j (hj : j < arms.size), arms[j] = arm →
            checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
              (refine S x arm.binds) (((ctxOf p fr.entry).facts fr.block).toList ++
                if arm.tag == "true" then (ctxOf p fr.entry).armFact fr.block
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
            simp only [caseHeld, Value.shell, eraseAll, ite_self, caseTag, Bool.false_eq_true, ite_false, hfind']
            exact plain _ arm ((ctxOf p fr.entry).facts fr.block).toList hfind' rfl
              (fun j hj e => by simpa [htag] using hca arm j hj e)
              (facts_ready G hb hrel.facts)
          | true =>
            obtain ⟨arm, hfind⟩ := findArm_of_cover hcov (k := 1) (by simp)
            have hfind' : findArm arms "true" = some arm := hfind
            have htag := (findArm_mem hfind').2
            simp only [caseHeld, Value.shell, eraseAll, ite_self, caseTag, ite_true, hfind']
            refine plain _ arm _ hfind' rfl
              (fun j hj e => by have := hca arm j hj e; simp only [htag] at this; exact this) ?_
            exact (facts_ready G hb hrel.facts).append (armFact_ok G hrel hv)
        | _ => simp [Value.ofKind] at hvk
      · -- A context case keeps the holdings and binds the sync index or the running task.
        rename_i hk
        simp only [Except.bind_unit_ok] at hchk
        obtain ⟨hcov, harms⟩ := hchk
        have hk' : p.kindOf ((ctxOf p fr.entry).varTy x) = .ctx := hk
        obtain ⟨k, i, rfl⟩ := Value.ofKind_ctx (ofKind_of_fits hk' rfl hvt)
        cases k with
        | sync =>
          obtain ⟨arm, hfind⟩ := findArm_of_cover hcov (k := 0) (by simp)
          have hfind' : findArm arms "sync" = some arm := hfind
          obtain ⟨hmem, htag⟩ := findArm_mem hfind'
          obtain ⟨j, hj, rfl⟩ := arm_index hmem
          have hca := forIdx_ok harms j hj
          simp [Array.getElem?_eq_getElem hj, htag, ExecCtx.tag] at hca
          obtain ⟨f, hf, hok, he⟩ := takeArm_one hc hfe hb hrel (hsite j hj) hca (.int (Int64.ofNat i))
            (findTy_ok G.sigma (k := .int) rfl) rfl (facts_ready G hb hrel.facts) (.empty rfl (by simp)) fun _ => rfl
          simp only [pickTokens, List.flatMap_nil] at hf
          simp only [caseHeld, Value.shell, eraseAll, ite_self, caseTag, ExecCtx.tag, hfind', hf]
          exact inv_of hrun hstore hok (he ▸ hcallers)
        | run =>
          obtain ⟨arm, hfind⟩ := findArm_of_cover hcov (k := 1) (by simp)
          have hfind' : findArm arms "run" = some arm := hfind
          obtain ⟨hmem, htag⟩ := findArm_mem hfind'
          obtain ⟨j, hj, rfl⟩ := arm_index hmem
          have hca := forIdx_ok harms j hj
          simp [Array.getElem?_eq_getElem hj, htag, ExecCtx.tag] at hca
          obtain ⟨f, hf, hok, he⟩ := takeArm_one hc hfe hb hrel (hsite j hj) hca (.handle i)
            (taskRef_ty_ok G.sigma fr.entry _) rfl
            ((facts_ready G hb hrel.facts).append (isRunOf_ready hx hv st.store))
            (by
              -- The arm lends the run's own task.
              have lends : (ctxOf p fr.entry).payLender fr.block = some .caller := by
                simp [Ctx.payLender, Ctx.ctxCase, ctxOf_e, Array.getElem?_eq_getElem hb, hedge, hk]
              have mem : Value.handle i ∈ fr.lent := (hrel.loans x _ hx hv).task hk' i rfl
              refine ⟨fun c hc => ?_, fun _ j hj => (by simp at hj), fun _ => Or.inr ?_⟩
              · intro u hu; simp only [Value.tokens, List.mem_singleton] at hu; exact hu ▸ mem
              · rw [lends]; intro u hu; simp only [Value.tokens, List.mem_singleton] at hu; exact hu ▸ mem)
            fun _ => rfl
          simp only [pickTokens, List.flatMap_nil] at hf
          simp only [caseHeld, Value.shell, eraseAll, ite_self, caseTag, ExecCtx.tag, hfind', hf]
          exact inv_of hrun hstore hok (he ▸ hcallers)
      · -- The parts of a value: they take over its holding, or are lent as it is.
        rename_i _ hncx
        rw [hcx] at hchk
        obtain ⟨t, whole, ho⟩ : ∃ t whole, p.opened ((ctxOf p fr.entry).varTy x) = (t, whole) := ⟨_, _, rfl⟩
        obtain ⟨hfit, hwhole⟩ := opened_ok ho hvt
        simp only [ho] at hchk
        cases ha : p.armsOf t with
        | none => simp [ha] at hchk
        | some tags =>
          simp only [ha, Except.bind_unit_ok] at hchk
          obtain ⟨hcov, harms⟩ := hchk
          obtain ⟨tag, ws, ts, hct, hl, hws, htok, hparts⟩ := fits_arms ha hfit
          obtain ⟨arm, hfind⟩ : ∃ arm, findArm arms tag = some arm := by
            obtain ⟨a, b, he, -⟩ := List.lookup_eq_some_iff.mp hl
            obtain ⟨arm, hf⟩ := findArm_of_cover hcov (k := a.length) (by simp [he])
            exact ⟨arm, by simpa [he] using hf⟩
          simp only [hct, hfind]
          obtain ⟨hmem, htag⟩ := findArm_mem hfind
          obtain ⟨j, hj, hjeq⟩ := arm_index hmem
          subst hjeq
          have hca := forIdx_ok harms j hj
          simp only [Array.getElem?_eq_getElem hj, Option.getD_some, htag, hl] at hca
          have hwl := hasTys_length hws
          have pay : (ctxOf p fr.entry).payLender fr.block = (ctxOf p fr.entry).lender x := by
            simp only [Ctx.payLender, Ctx.ctxCase, ctxOf_e, Array.getElem?_eq_getElem hb, hedge, Option.map_some]
            rw [ite_eq_right]
            intro hc; exact hncx (beq_iff_eq.mp hc)
          have hctx : ws.all (·.inCtx ec) = true := by
            refine List.all_eq_true.mpr fun w hw => ?_
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
            refine G.sigma.inCtx (hasTys_get hws k hk (hwl ▸ hk)) (fun hc => ?_) ec
            have := G.sigma.parts.ok t _ (hparts _ (List.getElem_mem (hwl ▸ hk)))
            simp [Program.partOk, hc] at this
          cases whole with
          | false =>
            obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (hsite j hj) hca (payload := ws) (acquired := [])
              (by simpa using hwl)
              (fun k h1 h2 hs => by
                have h3 : k < ts.length := hwl ▸ h1
                simp only [Bool.false_eq_true, ite_false, List.getElem_toArray, List.getElem_map] at hs ⊢
                exact fits_lentTy G.sigma hs (hasTys_get hws k h1 h3))
              hrel.accepts hrel.context hctx hrel.env
              (by
                have hbl : ws.length = arms[j].binds.size := by
                  have := hca; simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at this
                  simpa [hwl] using this.1.symm
                exact held_arm G.entry.back hdssize (hsite j hj) hbl hrel.scope hrel.held #[])
              hrel.size (facts_ready G hb hrel.facts) hrel.loans
              (fun k h1 h2 => by
                have h3 : k < ts.length := hwl ▸ h1
                simp only [Bool.false_eq_true, ite_false, List.getElem_toArray, List.getElem_map]
                obtain ⟨n1, n2⟩ := lentTy_kind G.sigma (hparts _ (List.getElem_mem h3))
                have sub : ws[k].tokens ⊆ v.tokens := fun u hu => by
                  rw [htok]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem h1, hu⟩)
                refine ⟨fun c hc => absurd hc (n2 c), fun hc => absurd hc n1, fun _ => ?_⟩
                rw [pay]
                exact (((hrel.loans x v hx hv).rests (opened_lent ho ha)).trust
                  (Bool.and_eq_true_iff.mp hlive).2).sub sub)
              fun _ => rfl
            simp only [caseHeld, ho, Bool.false_eq_true, ite_false, hf]
            exact inv_of hrun hstore hok (he ▸ hcallers)
          | true =>
            obtain ⟨rfl, hlent⟩ := hwhole rfl
            have hp : fr.held.Perm (v.tokens ++ flat fr.env (S.erase x)) := by
              refine hrel.held.trans ?_
              by_cases hx' : x ∈ S
              · simpa [flat, hv] using flat_perm (env := fr.env) (List.perm_cons_erase hx')
              · have howns : p.owns ((ctxOf p fr.entry).varTy x) = false := by
                  simpa [Ctx.live, hcx, hx'] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hlive).1).1
                rw [List.erase_of_not_mem hx', tokens_of_free G.sigma.parts hvt hlent howns, List.nil_append]
            rw [htok, List.append_assoc] at hp
            obtain ⟨held, erase, left⟩ := eraseAll_perm hp
            obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc (fr := { fr with held }) hfe hb (hsite j hj) hca (payload := ws) (acquired := [])
              (by simpa using hwl) (fun k h1 h2 _ => hasTys_get hws k h1 (hwl ▸ h1))
              hrel.accepts hrel.context hctx hrel.env
              (by
                have hbl : ws.length = arms[j].binds.size := by
                  have := hca; simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at this
                  simpa [hwl] using this.1.symm
                obtain ⟨hget, hkeep⟩ := bind_binds G.entry.back hdssize (hsite j hj) hbl
                rw [List.append_nil, show pickVars arms[j].binds #[] = [] from rfl, List.append_nil, ite_eq_left rfl, flat_append,
                  flat_congr fun y hy => hkeep y (not_arm_of_scope (hrel.scope y (List.mem_of_mem_erase hy))),
                  flat_ownArgs (vs := ws) (ts := ts) (by simpa using hbl) (fun k h1 h2 => by simpa using hget k (by simpa using h1)),
                  ownArgs_tokens G.sigma.parts hws fun u hu => G.sigma.parts.plain (hparts u hu) hlent]
                exact left.trans List.perm_append_comm)
              hrel.size (facts_ready G hb hrel.facts) hrel.loans
              (fun k h1 h2 => by
                have h3 : k < ts.length := hwl ▸ h1
                have hp := hparts _ (List.getElem_mem h3)
                simp only [ite_true, List.getElem_toArray]
                refine .plain (G.sigma.parts.plain hp hlent) fun _ hc => ?_
                have := G.sigma.parts.ok _ _ hp
                rw [ctxOf_p] at hc
                simp [Program.partOk, hc] at this)
              fun _ => rfl
            simp only [caseHeld, ho, ite_true, erase, hf]
            exact inv_of hrun hstore hok (he ▸ hcallers)
  | call callee args loc arms =>
    rw [hedge] at hchk
    have open_ {name : String} {c : Contract} {S : List VarId} {n : Nat}
        (h : checkCall (ctxOf p fr.entry) fr.block S n name c args arms = .ok ()) :
        c.typeParams.isEmpty = true ∧ c.final = false := by
      simp only [checkCall, Except.bind_unit_ok, req_ok] at h
      exact ⟨h.1, by simpa using h.2.1⟩
    cases callee with
    | var _ => simp [checkEdge] at hchk
    | slot o =>
      simp only [checkEdge, Except.bind_unit_ok, req_ok, hcx] at hchk
      obtain ⟨-, hchk⟩ := hchk
      cases hcon : p.contracts[o.ref.toNat]? with
      | none => simp [hcon] at hchk
      | some c =>
        simp only [hcon, Except.bind_unit_ok, req_ok, Bool.and_eq_true] at hchk
        obtain ⟨⟨slot, -⟩, hchk⟩ := hchk
        have closed := (open_ hchk).1
        obtain ⟨vs, hvs, hvty⟩ := call_args (contractOf_facts G.sigma (G.sigma.contract_at hcon) closed) hrel hchk
        obtain ⟨eid, f, hto, hlt, hf, sv, hin⟩ := slot_enters hc hcon (by simp [Contract.isSlot, slot, closed]) hvty
        simp only [hcon, hvs, hto]
        exact call_ok hc hrun hstore hfe hb hpc hedge hchk hrel hcallers hvs hlt hf sv.toServes hin
    | op o =>
      simp only [checkEdge, Except.bind_unit_ok, req_ok, hcx] at hchk
      obtain ⟨-, hchk⟩ := hchk
      cases hce : p.entries[o.ref.toNat]? with
      | none => simp [hce] at hchk
      | some ce =>
        simp only [hce] at hchk
        cases hcon : p.contractOf ce.name with
        | none => simp [hcon] at hchk
        | some c =>
          simp only [hcon] at hchk
          obtain ⟨closed, final⟩ := open_ hchk
          obtain ⟨vs, hvs, hvty⟩ := call_args (contractOf_facts G.sigma hcon closed) hrel hchk
          simp only [hce, hcon, hvs]
          exact call_ok hc hrun hstore hfe hb hpc hedge hchk hrel hcallers hvs (Array.getElem?_eq_some_iff.mp hce).1
            (by simpa [Program.entry, hce] using hcon) (.refl closed final) hvty
  | ask o args loc arms =>
    rw [hedge] at hchk
    simp only [checkEdge] at hchk
    cases hr : p.requests[o.ref.toNat]? with
    | none => simp [hcx, hr] at hchk
    | some r =>
      simp only [hcx, hr, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
      obtain ⟨-, hlen, hargs, hpre, hchk⟩ := hchk
      obtain ⟨ri, hri, hreq⟩ : ∃ ri, ∃ h : ri < p.requests.size, p.requests[ri] = r := by
        obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp hr; exact ⟨_, h1, h2⟩
      obtain ⟨vs, hvs, -⟩ := atoms_eval_of_typed (p := p) (env := fr.env) hlen (fun j hj => by
        have := forIdx_ok hargs j hj
        simp only [Except.bind_unit_ok, req_ok] at this
        have ha := this.1
        apply lendOk_eval hcx hrel.env
        split at ha
        · exact ha
        · exact atomOk_lendOk ha)
      have hpres := pres_hold hpre hrel.facts hvs
      cases htk : takeAll S (picks args r.take) with
      | none => simp [htk] at hchk
      | some S' =>
        simp only [htk, Except.bind_unit_ok] at hchk
        obtain ⟨hlentl, -, hreplies⟩ := hchk
        obtain ⟨h', he', hp', hsub'⟩ := take_args hrel.held htk hvs
          (pos_lt (fun j hj => by
            have := G.sigma.reqTake ri hri j (by rw [hreq]; exact hj)
            simpa [hreq, hlen] using this))
        have hrel' : Rel p ec st.store (ctxOf p fr.entry) fr.block
            (p.entry fr.entry).blocks[fr.block].stmts.size S' { fr with held := h' } :=
          ⟨hrel.env, fun y hy => hrel.scope y (hsub' y hy), hp', hrel.size, hrel.facts, hrel.vals,
            hrel.accepts, hrel.context, hrel.loans⟩
        have hlentl := req_ok.mp hlentl
        simp only [lentLive, Bool.and_eq_true, List.all_eq_true] at hlentl
        have hdead := hrel'.lends G (slots := !r.yields) hvs (pos := r.borrows.toList.map (·.toNat))
          fun j hj y hy => by
            have hj1 : j < args.size := (Array.getElem?_eq_some_iff.mp hy).1
            have hl := hlentl.1 j hj
            have := forIdx_ok hargs j hj1
            simp only [Except.bind_unit_ok, req_ok] at this
            rw [hy, Option.getD_some] at this hl
            obtain ⟨h1, h2⟩ := this
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h2
            refine ⟨?_, hl, ?_⟩
            · split at h1
              · exact lendOk_scope h1
              · exact lendOk_scope (atomOk_lendOk h1)
            · rcases h2.2 with h | h
              · exact .inr ⟨by simp [h], h2.1⟩
              · exact .inl h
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
            obtain ⟨hal, hfit⟩ := fitsList_of_hasTys hans
            obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb
              (fr := { fr with held := h', lent := fr.lent ++ p.lentTokens y.payload.toList ans, loans := [] })
              hsite this (payload := ans) (acquired := pickTokens ans (p.ownPos y.payload)) (by simpa using hal)
              (fun k h1 h2 _ => by
                have := hfit k h1 (by simpa using h2)
                rwa [Array.getElem_toList] at this) hrel.accepts hrel.context
              (G.sigma.reply_inCtx (Array.mem_of_getElem? hr) (Array.mem_of_getElem? hy) hans ec) hrel.env
              (held_arm G.entry.back hdssize
                (fr := { fr with held := h', lent := fr.lent ++ p.lentTokens y.payload.toList ans, loans := [] }) hsite (by simpa [hbl] using hal)
                (fun z hz => hrel.scope z (hsub' z hz)) hp' _)
              hrel.size (kept_ready G hb hrel.facts store')
              (fun x v hx hv => (hrel.loans x v hx hv).weaken (List.subset_append_left ..) id fun _ _ => rfl)
              (fun k h1 h2 => by
                have hm : y.payload[k] ∈ y.payload := Array.getElem_mem h2
                refine ⟨fun a ha => ?_, fun hc => ?_, fun hb => ?_⟩
                · have := (lentTokens_mem (p := p) (ts := y.payload.toList) (by simpa using h2) h1).1 a
                    (.inr (by simpa [ctxOf_p] using ha))
                  exact this.trans (List.subset_append_right ..)
                · exact absurd hc (G.sigma.replies r (Array.mem_of_getElem? hr) y (Array.mem_of_getElem? hy) _ hm)
                · rw [ctxOf_p, G.sigma.replyPlain r (Array.mem_of_getElem? hr) y (Array.mem_of_getElem? hy) _ hm] at hb
                  cases hb)
              (fun hq => by simp [Ctx.quietEdge, ctxOf_e, Array.getElem?_eq_getElem hb, hedge] at hq)
            simp only [hr, hvs, hpres, Bool.not_true, Bool.false_eq_true, ite_false, he', hdead, hy, hfind, hf]
            exact inv_of hrun hstore' hok (he ▸ hcallers)
          · simp at this
        | none => simp only [hr, hvs, hpres, Bool.not_true, Bool.false_eq_true, ite_false, he', hdead]; exact hinv
        | resume _ _ => exact absurd hin (by simp)
        | stop _ _ => exact absurd hin (by simp)
  | park a z t1 r t2 t3 =>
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
        obtain ⟨-, -, h1, h2, h3⟩ := hchk
        have hk' : p.kindOf (varTyAt (p.entry fr.entry) (siteOf (defSites (p.entry fr.entry)) q)) = .ticket ta := by
          simpa [Ctx.kind, Ctx.varTy, hcx, ctxOf_e, ctxOf_ds] using hk
        have haw : awaits p st = .park ta := by
          simp [awaits, hrun, hstack, hblk, hpc, hedge, resumeType, hk']
        simp only [answerOk, haw] at hin
        have noisy : (ctxOf p fr.entry).quietEdge fr.block = true → fr.loans = [] := fun hq => by
          simp [Ctx.quietEdge, ctxOf_e, Array.getElem?_eq_getElem hb, hedge] at hq
        have hz : siteOf (ctxOf p fr.entry).ds z = .arm fr.block 0 0 := by
          simpa [Edge.armBinds] using hsites hedge 0 (by simp [Edge.armBinds]) 0 (by simp [Edge.armBinds])
        have hr : siteOf (ctxOf p fr.entry).ds r = .arm fr.block 1 0 := by
          simpa [Edge.armBinds] using hsites hedge 1 (by simp [Edge.armBinds]) 0 (by simp [Edge.armBinds])
        cases inp with
        | resume v store' =>
          obtain ⟨hvt, hstore'⟩ := hin
          by_cases hdeep : (p.callPres.all fun pr => pr.holds p store' []) = true
          rotate_left
          · cases t3 with
            | none =>
              cases hcp : p.callPres with
              | nil => simp [hcp] at hdeep
              | cons _ _ => simp [hcp, ctxOf] at h3
            | some t =>
              have hd : checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size S
                  ((ctxOf p fr.entry).kept fr.block) #[] #[] { tag := "deep", binds := #[], target := t } = .ok () := by
                cases hcp : p.callPres with
                | nil => simp [hcp, ctxOf] at h3
                | cons _ _ => simpa [hcp, ctxOf] using h3
              obtain ⟨f, hf, hok, he⟩ := takeArm_none hc (fr := { fr with loans := [] }) hfe hb hrel hd
                (kept_ready G hb hrel.facts store') noisy
              simp only [hf, hdeep, Bool.false_eq_true, ↓reduceIte]
              exact inv_of hrun hstore' hok (he ▸ hcallers)
          have hta := G.sigma.part (t := (ctxOf p fr.entry).varTy q) (a := ta) (.inr (.inr (.inl hk)))
          obtain ⟨f, hf, hok, he⟩ := takeArm_one hc (fr := { fr with loans := [] }) hfe hb hrel (j := 0)
            (arm := { tag := "resume", binds := #[z], target := t1 })
            (fun k hk => by simp at hk; subst hk; simpa using hz) h1
            v (fun _ => hvt) (G.sigma.inCtx hvt hta ec) (kept_ready G hb hrel.facts store')
            (.plain (G.sigma.tickets _ _ hk) fun _ hc => absurd hc hta) noisy
          change takeArm p _ _ _ (pickTokens [v] (p.ownPos #[ta])) = .ok f at hf
          simp only [resumeType, hk', hf, hdeep, ↓reduceIte]
          exact inv_of hrun hstore' hok (he ▸ hcallers)
        | stop w store' =>
          obtain ⟨⟨n, rfl⟩, hstore'⟩ := hin
          obtain ⟨f, hf, hok, he⟩ := takeArm_one hc (fr := { fr with loans := [] }) hfe hb hrel (j := 1)
            (arm := { tag := "stop", binds := #[r], target := t2 })
            (fun k hk => by simp at hk; subst hk; simpa using hr) h2
            (.reason n) (reason_ty_ok G.sigma rfl) rfl (kept_ready G hb hrel.facts store')
            (.empty rfl (by simp)) noisy
          simp only [pickTokens, List.flatMap_nil] at hf
          simp only [hf]
          exact inv_of hrun hstore' hok (he ▸ hcallers)
        | none => exact hinv
        | reply _ _ _ => exact absurd hin (by simp)
      · simp at hchk
  | endOk vals hand =>
    rw [hedge] at hchk
    obtain ⟨x, vs, handed, hx, hvs, hvty, hh, hfin, he⟩ := endOk_spec G hrel hchk
    have hc0 : (p.contractOf (p.entry fr.entry).name).getD default = (ctxOf p fr.entry).c := rfl
    simp only [hc0, hx, hvs, hh, he]
    have outs := fun j (h : j < (ctxOf p fr.entry).c.outputs.size) =>
      (contractOf_facts G.sigma G.entry.contract G.entry.closed).plain _ (Array.getElem_mem h)
    exact deliver_ok (k := .ok) hc hrun hstore hcallers G.entry.contract (Array.mem_of_find?_eq_some hx)
      (by simpa using Array.find?_some hx) (by simp) (hrel.context.eval hvs)
      (fun e => by simpa [exitTys] using hvty.1)
      (fun e j h1 h2 _ => by
        simp only [exitTys] at h2 ⊢
        have := hvty.2 j h1 (by simpa using h2)
        rwa [Array.getElem_toList] at this)
      (fun _ => rfl) (fun e j h1 h2 => .inr (outs j h2)) hfin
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
      (by simp) (by simp [Value.inCtx_of_kind hvk (by decide) ec]) (fun e => rfl)
      (fun e j h1 h2 hs => by
        simp at h1; subst h1
        exact fault_ty_ok G.sigma hvk hs)
      (fun _ => pickTokens_plain hvk rfl rfl _)
      (fun e j h1 h2 => .inl (by
        simp at h1; subst h1
        cases v <;> simp_all [Value.ofKind, Value.tokens]))
      (fun hf => by rw [hand_empty hfin hf]; rfl)
  | endStop a hand =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    obtain ⟨hany, ha, hinRun, hfin, hS⟩ := hchk
    obtain ⟨v, hv, hvk⟩ := atomKindOk_eval hcx hrel.env rfl ha
    have hS : S.Perm hand.toList := List.isPerm_iff.mp (by simpa using hS)
    have hh := handOf_flat hrel (fun y hy => hS.symm.subset hy)
    obtain ⟨xi, hxi, hxk⟩ := Array.any_eq_true.mp hany
    simp only [finish, hv, hh, eraseAll_self (hrel.held.trans (flat_perm hS))]
    exact deliver_ok hc hrun hstore hcallers G.entry.contract (Array.getElem_mem hxi) (by simpa using hxk)
      (fun _ => hrel.inRun G.sigma hstore hinRun) (by simp [Value.inCtx_of_kind hvk (by decide) ec])
      (fun e => rfl)
      (fun e j h1 h2 hs => by
        simp at h1; subst h1
        exact reason_ty_ok G.sigma hvk hs)
      (fun _ => pickTokens_plain hvk rfl rfl _)
      (fun e j h1 h2 => .inl (by
        simp at h1; subst h1
        cases v <;> simp_all [Value.ofKind, Value.tokens]))
      (fun hf => by rw [hand_empty hfin hf]; rfl)

/-! ## Steps, runs and the theorem -/

theorem step_inv (hc : check p = .ok ()) {st : State} {inp : Input} (hinv : Inv p ec st)
    (hin : answerOk p st inp) : Inv p ec (step p st inp) := by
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
        obtain ⟨e1, b1, pc1, env1, held1, lent1, loans1⟩ := fr1
        simp only at he hbk hpc1
        subst he hbk hpc1
        simp only [Inv, hs, StackOk]
        refine ⟨hstore', ⟨hfe, hb, ?_, S', ?_,
          ⟨hrel1.env, hrel1.scope, hrel1.held, hrel1.size, hrel1.facts, hrel1.vals,
            hrel1.accepts, hrel1.context, hrel1.loans⟩⟩, hcallers⟩
        · simp [Frame.blk, Array.getElem?_eq_getElem hb]; omega
        · simpa [Frame.blk, Array.getElem?_eq_getElem hb] using hnext
      · rename_i hlt
        have hpc : fr.pc = (p.entry fr.entry).blocks[fr.block].stmts.size := by omega
        have hedge := checkFrom_edge hcheck hlt
        rw [hpc] at hrel
        have hinv : Inv p ec st := by
          simp only [Inv, hs, hst, StackOk]
          exact ⟨hstore, ⟨hfe, hb, by simpa [Frame.blk, Array.getElem?_eq_getElem hb] using hpcle, S,
            by simpa [Frame.blk, Array.getElem?_eq_getElem hb] using hcheck, hpc ▸ hrel⟩, hcallers⟩
        exact edge_ok hc hs hst hstore hfe hb hpc hedge hrel hcallers hinv hin

theorem run_inv (hc : check p = .ok ()) {host : Host} (hhost : host.ok p) :
    ∀ (fuel : Nat) (st : State), Inv p ec st → Inv p ec (run p host fuel st)
  | 0, _, h => h
  | n + 1, st, h => by
    simp only [run]
    split
    · exact run_inv hc hhost n _ (step_inv hc h (hhost st))
    · exact h

theorem start_inv (hc : check p = .ok ()) {eid : Nat} {vs : List Value} {store : Store}
    (hready : Ready p eid vs store) : ∃ ec, Inv p ec (start p eid vs store) := by
  obtain ⟨he, ⟨c, hcon, hvs, ec, haccept, hctx⟩, hstore⟩ := hready
  have hc' : (p.contractOf (p.entry eid).name).getD default = c := by rw [hcon]; rfl
  simp only [start, hc', Inv]
  exact ⟨ec, hstore, enter_ok hc he hcon (fitsList_of_hasTys hvs) haccept hctx, trivial⟩

/-- **Soundness of admission on the subset.** A program that passes `check`,
called on an entry within that entry's contract and run for any number of
steps against any host that answers within Σ, is never stuck: it never reads a
variable without a value, never releases, stores or hands over a holding its
frame does not have, never reaches an `end` with holdings left over, and never
lends a value on, or names a slot by it, that nobody holds any more. -/
theorem soundness {p : Program} (hc : check p = .ok ()) {eid : Nat} {vs : List Value} {store : Store}
    (hready : Ready p eid vs store) {host : Host} (hhost : host.ok p) (fuel : Nat) (why : Stuck) :
    (run p host fuel (start p eid vs store)).status ≠ .stuck why := by
  intro hstuck
  obtain ⟨ec, hstart⟩ := start_inv hc hready
  have := run_inv hc hhost fuel _ hstart
  simp [Inv, hstuck] at this

theorem exit_clean_of_inv (hc : check p = .ok ()) {st : State} {fr : Frame} {rest : List Frame}
    (hinv : Inv p ec st) (hrun : st.status = .run) (hst : st.stack = fr :: rest)
    (hpc : ¬ fr.pc < (fr.blk p).stmts.size) : ExitClean p fr := by
  simp only [Inv, hrun, hst, StackOk] at hinv
  obtain ⟨-, ⟨hfe, hb, hpcle, S, hcheck, hrel⟩, -⟩ := hinv
  have G := good hc hfe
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
    obtain ⟨x, vs, handed, hx, hvs, _, hh, hfin, he⟩ := endOk_spec G hrel hchk
    exact ⟨vs, x, handed, hvs, Array.mem_of_find?_eq_some hx, by simpa using Array.find?_some hx, hh, hfin, he⟩
  | endFault a hand =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    have hS : S.Perm hand.toList := List.isPerm_iff.mp (by simpa using hchk.2.2.2)
    exact ⟨_, handOf_flat hrel (fun y hy => hS.symm.subset hy), fun hf => by rw [hand_empty hchk.2.2.1 hf]; rfl,
      eraseAll_self (hrel.held.trans (flat_perm hS))⟩
  | endStop a hand =>
    rw [hedge] at hchk
    simp only [checkEdge, Except.bind_unit_ok, req_ok] at hchk
    obtain ⟨-, -, -, hfin, hperm⟩ := hchk
    have hS : S.Perm hand.toList := List.isPerm_iff.mp (by simpa using hperm)
    exact ⟨_, handOf_flat hrel (fun y hy => hS.symm.subset hy), fun hf => by rw [hand_empty hfin hf]; rfl,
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
    (hpc : ¬ fr.pc < (fr.blk p).stmts.size) : ExitClean p fr := by
  obtain ⟨ec, hstart⟩ := start_inv hc hready
  exact exit_clean_of_inv hc (run_inv hc hhost fuel _ hstart) hrun hst hpc

end CoreK
