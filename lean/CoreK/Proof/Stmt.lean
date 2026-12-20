/-
One statement preserves the invariant.
-/
import CoreK.Proof.Arm

namespace CoreK
open Std

variable {p : Program}

theorem storeOk_insert {s : Store} (h : p.storeOk s) {k : UInt32 × List Value} {v : Value}
    (hv : p.hasTy v ((p.storages[k.1.toNat]?.map (·.content)).getD noRef) = true) : p.storeOk (s.insert k v) := by
  intro k' v' hk'
  rw [HashMap.getElem?_insert] at hk'
  split at hk'
  · rename_i e
    have : k = k' := by simpa using e
    subst this; cases hk'; exact hv
  · exact h k' v' hk'

theorem storeOk_erase {s : Store} (h : p.storeOk s) {k : UInt32 × List Value} : p.storeOk (s.erase k) := by
  intro k' v' hk'
  rw [HashMap.getElem?_erase] at hk'
  split at hk'
  · cases hk'
  · exact h k' v' hk'

theorem Env.bind_one (env : Env) (x : VarId) (v : Value) :
    Env.bind env [x] [v] = env.setIfInBounds x.toNat (some v) := by
  simp [Env.bind]

theorem env_size_ds {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p (ctxOf p eid) b i S fr) : fr.env.size = (ctxOf p eid).ds.size :=
  hrel.size.trans G.entry.dsSize.symm

theorem inScope_le {cx : Ctx} {b j i : Nat} {y : VarId} (hji : j ≤ i) (h : cx.inScope b j y = true) :
    cx.inScope b i y = true := by
  induction hji with
  | refl => exact h
  | step _ ih => exact inScope_mono ih

theorem evalAtoms_congr {env env' : Env} :
    ∀ {as : List Atom}, (∀ y, Atom.var y ∈ as → env'.get y = env.get y) → evalAtoms env' as = evalAtoms env as
  | [], _ => rfl
  | a :: as, h => by
    have ha : evalAtom env' a = evalAtom env a := by
      cases a with
      | var y => exact h y (List.mem_cons_self ..)
      | lit _ => rfl
    simp only [evalAtoms, ha, evalAtoms_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem Prim.pre_args_lt (q : Prim) {pre : PrimPre} (h : q.pre = some pre) :
    ∀ k ∈ pre.args, k < q.sig.args.length := by
  cases q <;> simp [Prim.pre] at h <;> subst h <;> simp [Prim.sig]

/-- The statement recorded at position `j` of block `b` defines its result there. -/
theorem site_of_stmt {eid : Nat} (G : Good p eid) {b j : Nat} {s : Stmt}
    (h : ((ctxOf p eid).e.blocks[b]?).bind (·.stmts[j]?) = some s) : siteOf (ctxOf p eid).ds s.dst = .stmt b j := by
  cases hb : (ctxOf p eid).e.blocks[b]? with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    obtain ⟨hb', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp h
    exact (sites_block G.entry.sites hb').2.1 j hj

/-- A statement that is not a primitive's `bool` result records nothing. -/
theorem valAt_of_not {cx : Ctx} {b i : Nat} {env : Env} {s : Stmt}
    (hs : (cx.e.blocks[b]?).bind (·.stmts[i]?) = some s)
    (hn : ∀ x ty op args, s = .pure x ty op args → cx.kind ty ≠ .bool) : ValAt cx b i env := by
  intro x ty op args q h hk _
  rw [hs] at h; cases h
  exact absurd hk (hn x ty op args rfl)

/-- Defining the result of statement `i` of block `b`. -/
theorem rel_define {eid : Nat} (G : Good p eid) {b i : Nat} {S S' : List VarId} {fr : Frame} {x : VarId}
    {v : Value} {held' : List UInt64}
    (hrel : Rel p (ctxOf p eid) b i S fr) (hsite : siteOf (ctxOf p eid).ds x = .stmt b i)
    (hv : p.hasTy v ((ctxOf p eid).varTy x) = true)
    (hS' : ∀ y ∈ S', y ∈ S ∨ y = x)
    (hheld : held'.Perm (flat (Env.bind fr.env [x] [v]) S'))
    (hval : ValAt (ctxOf p eid) b i (Env.bind fr.env [x] [v])) :
    Rel p (ctxOf p eid) b (i + 1) S' { fr with env := Env.bind fr.env [x] [v], held := held' } := by
  have hx : x.toNat < fr.env.size := by
    rw [env_size_ds G hrel]; exact site_lt G.entry.back (by rw [hsite]; simp)
  -- What was in scope up to here keeps its value.
  have hkeep : ∀ y j, j ≤ i → (ctxOf p eid).inScope b j y = true →
      Env.get (fr.env.setIfInBounds x.toNat (some v)) y = fr.env.get y := by
    intro y j hj hy
    apply Env.get_set_ne
    intro e; subst e
    have := inScope_le hj hy
    rw [not_inScope_stmt hsite] at this; cases this
  rw [Env.bind_one] at hheld hval ⊢
  refine ⟨?_, ?_, hheld, by simp [hrel.size], ?_, ?_⟩
  · intro y hy
    rcases inScope_succ hy with hy | hy
    · have hne : y ≠ x := by
        intro e; subst e; rw [not_inScope_stmt hsite] at hy; cases hy
      obtain ⟨w, hw, hwt⟩ := hrel.env y hy
      exact ⟨w, by rw [Env.get_set_ne hne]; exact hw, hwt⟩
    · have hyx : y = x := by
        have h1 := (back_real G.entry.back (by rw [hy]; simp)).2
        have h2 := (back_real G.entry.back (by rw [hsite]; simp)).2
        rw [hy] at h1; rw [hsite] at h2
        obtain ⟨_, _, e1⟩ := h1; obtain ⟨_, _, e2⟩ := h2
        rw [← e1, ← e2]
      subst hyx
      exact ⟨v, Env.get_set_eq hx, hv⟩
  · intro y hy
    rcases hS' y hy with h | h
    · exact inScope_mono (hrel.scope y h)
    · subst h; exact inScope_stmt hsite
  · intro f hf
    obtain ⟨hb, -, -⟩ := (back_real G.entry.back (x := x) (by rw [hsite]; simp)).2 |> fun h => by
      rw [hsite] at h; exact h
    have BF := G.blocks b (by simpa [ctxOf_e] using hb)
    exact Fact.holds_congr (hrel.facts f hf) (fun y hy => hkeep y 0 (Nat.zero_le _) (BF.factScope f hf y hy))
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · intro x' ty op args q hs hk hq
      obtain ⟨hsc, vs, hvs, heq⟩ := hrel.vals j hj x' ty op args q hs hk hq
      refine ⟨hsc, vs, ?_, ?_⟩
      · rw [evalAtoms_congr (fun y hy => hkeep y j (Nat.le_of_lt hj) (hsc y hy))]; exact hvs
      · rw [heq, hkeep x' (j + 1) hj (inScope_stmt (site_of_stmt G hs))]
    · exact hval

/-- The holdings named before statement `i` do not mention its result. -/
theorem flat_define {eid : Nat} {b i : Nat} {S : List VarId} {fr : Frame} {x : VarId} {v : Value}
    (hrel : Rel p (ctxOf p eid) b i S fr) (hsite : siteOf (ctxOf p eid).ds x = .stmt b i) :
    flat (Env.bind fr.env [x] [v]) S = flat fr.env S := by
  rw [Env.bind_one]
  apply flat_congr
  intro y hy
  apply Env.get_set_ne
  intro e; subst e
  have := hrel.scope y hy
  rw [not_inScope_stmt hsite] at this; cases this

theorem refine_one (S : List VarId) (z x : VarId) :
    refine S z #[x] = S.map fun y => if y == z then x else y := rfl

/-- Moving the holdings on `z` to `x`, whose value carries the same objects,
names the same objects. -/
theorem flat_move {env env' : Env} {S : List VarId} {z x : VarId}
    (h : ∀ y ∈ S, env'.get y = env.get y)
    (hz : z ∈ S → (env'.get x).map Value.tokens = (env.get z).map Value.tokens) :
    flat env' (S.map fun y => if y == z then x else y) = flat env S := by
  induction S with
  | nil => rfl
  | cons y S ih =>
    simp only [List.map_cons, flat, List.flatMap_cons] at ih ⊢
    rw [ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) (fun hm => hz (List.mem_cons_of_mem _ hm))]
    congr 1
    by_cases e : y = z
    · subst e; simp [hz (List.mem_cons_self ..)]
    · simp [beq_iff_eq, e, h y (List.mem_cons_self ..)]

theorem Prim.sig_args_base (pr : Prim) : ∀ k ∈ pr.sig.args, k.isBase = true := by
  cases pr <;> simp [Prim.sig, Kind.isBase]

theorem Prim.sig_res (pr : Prim) : pr.sig.res = .int ∨ pr.sig.res = .bool := by
  cases pr <;> simp [Prim.sig]

theorem atomsKind_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {as : Array Atom} {ks : List Kind}
    (henv : EnvOk p cx b i env) (hlen : as.size = ks.length) (hb : ∀ k ∈ ks, k.isBase = true)
    (h : ∀ j, j < as.size → cx.atomKindOk b i (as[j]?.getD (.lit .none)) (ks.getD j .other) = true) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ Value.hasKinds vs ks = true := by
  have each : ∀ j (hj : j < as.size), ∃ v, evalAtom env as[j] = some v ∧ v.ofKind ks[j] = true := by
    intro j hj
    have := h j hj
    rw [Array.getElem?_eq_getElem hj, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hlen ▸ hj), Option.getD_some] at this
    exact atomKindOk_eval hcx henv (hb _ (List.getElem_mem _)) this
  obtain ⟨vs, hvs⟩ := evalAtoms_of_get (env := env) (as := as.toList)
    (fun j hj => by obtain ⟨v, hv, -⟩ := each j (by simpa using hj); exact ⟨v, by simpa using hv⟩)
  obtain ⟨hl, hg⟩ := evalAtoms_spec hvs
  refine ⟨vs, hvs, Value.hasKinds_of_get (by simp [hl, hlen]) (fun j h1 h2 => ?_)⟩
  have hj : j < as.size := by simp at hl; omega
  obtain ⟨v, hv, ht⟩ := each j hj
  have := hg j (by simpa using hj) h1
  simp only [Array.getElem_toList] at this
  rw [hv] at this; cases this; exact ht

/-- What a statement leaves: the frame one position on, still described. -/
theorem stmt_ok (hc : check p = .ok ()) {st : State} {fr : Frame} {rest : List Frame}
    (hstore : p.storeOk st.store) (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    {i : Nat} (hi : i < (p.entry fr.entry).blocks[fr.block].stmts.size)
    {S S' : List VarId} (hrel : Rel p (ctxOf p fr.entry) fr.block i S fr)
    (hchk : checkStmt (ctxOf p fr.entry) fr.block i S (p.entry fr.entry).blocks[fr.block].stmts[i] = .ok S') :
    ∃ fr1 store', execStmt p st fr rest (p.entry fr.entry).blocks[fr.block].stmts[i] =
        { st with stack := { fr1 with pc := fr1.pc + 1 } :: rest, store := store' } ∧
      fr1.entry = fr.entry ∧ fr1.block = fr.block ∧ fr1.pc = fr.pc ∧
      Rel p (ctxOf p fr.entry) fr.block (i + 1) S' fr1 ∧ p.storeOk store' := by
  have G := good hc hfe
  have hsite := (sites_block G.entry.sites hb).2.1 i hi
  have hty := varTy_stmt (cx := ctxOf p fr.entry) hsite hb hi
  simp only [ctxOf_e] at hsite hty
  have hsi : ((ctxOf p fr.entry).e.blocks[fr.block]?).bind (·.stmts[i]?) =
      some (p.entry fr.entry).blocks[fr.block].stmts[i] := by
    simp [ctxOf_e, Array.getElem?_eq_getElem hb, Array.getElem?_eq_getElem hi]
  generalize hs : (p.entry fr.entry).blocks[fr.block].stmts[i] = s at *
  have hcx := ctxOf_p p fr.entry
  have hxsize := env_size_ds G hrel
  cases s with
  | pure x ty op args =>
    simp only [Stmt.dst, Stmt.ty] at hsite hty
    simp only [checkStmt, Except.bind_unit_ok, req_ok, Stmt.ty] at hchk
    obtain ⟨hsub, hchk⟩ := hchk
    split at hchk
    · -- `Full(a)`: the holding on `a`, if any, moves to the result.
      rename_i a hk hn
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨h1, h2⟩, hchk⟩ := hchk
      have hk : p.kindOf ty = .opt a := by simpa [Ctx.kind, hcx] using hk
      have hka : (p.kindOf a).isBase = true := by
        have := hsub; simp only [hcx, Program.subsetTy, hk] at this; exact this
      have h0 : 0 < args.size := by omega
      rw [Array.getElem?_eq_getElem h0, Option.getD_some] at h2 hchk
      obtain ⟨v, hv, hvt⟩ := atomOk_eval hcx hrel.env ArmOk.empty (subsetTy_of_base hka) h2
      have hargs : args.toList = [args[0]] := by
        apply List.ext_getElem
        · simp [h1]
        · intro n h1' h2'; simp at h2'; subst h2'; simp
      have hx : x.toNat < fr.env.size := by
        rw [hxsize]; exact site_lt G.entry.back (by rw [hsite]; simp)
      have hS : ∀ y ∈ S, (Env.bind fr.env [x] [.full v]).get y = fr.env.get y := by
        intro y hy
        rw [Env.bind_one]; apply Env.get_set_ne
        intro e; subst e
        have := hrel.scope y hy
        rw [not_inScope_stmt hsite] at this; cases this
      refine ⟨{ fr with env := Env.bind fr.env [x] [.full v], held := fr.held }, st.store, ?_, rfl, rfl, rfl,
        rel_define G hrel hsite ?_ ?_ ?_ (valAt_of_not hsi fun _ _ _ _ h => by cases h; simp [Ctx.kind, hcx, hk]),
        hstore⟩
      · simp [execStmt, hargs, evalAtoms, hv, hk, hn]
      · rw [hty]
        simp only [Program.hasTy, hk]
        exact ofKind_of_hasTy rfl hka hvt
      · cases ha : args[0] with
        | var z =>
          rw [ha] at hchk
          simp only [Except.pure_ok_iff] at hchk
          subst hchk
          intro y hy
          rw [refine_one] at hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          by_cases e : w = z
          · right; simp [e]
          · left; simp [beq_iff_eq, e, hw]
        | lit l =>
          rw [ha] at hchk
          simp only [Except.pure_ok_iff] at hchk
          subst hchk
          exact fun y hy => Or.inl hy
      · cases ha : args[0] with
        | var z =>
          rw [ha] at hchk
          simp only [Except.pure_ok_iff] at hchk
          subst hchk
          have hz : fr.env.get z = some v := by rw [ha] at hv; simpa [evalAtom] using hv
          rw [refine_one, flat_move (z := z) (x := x) hS (fun _ => by simp [Env.bind_one, Env.get_set_eq hx, Value.tokens, hz])]
          exact hrel.held
        | lit l =>
          rw [ha] at hchk
          simp only [Except.pure_ok_iff] at hchk
          subst hchk
          rw [flat_define hrel hsite]; exact hrel.held
    · -- `Empty()`.
      rename_i a hk hn
      simp only [Except.bind_unit_ok, req_ok, Except.pure_ok_iff, Array.isEmpty_iff] at hchk
      obtain ⟨h1, rfl⟩ := hchk
      subst h1
      have hk : p.kindOf ty = .opt a := by simpa [Ctx.kind, hcx] using hk
      refine ⟨{ fr with env := Env.bind fr.env [x] [.empty], held := fr.held }, st.store, ?_, rfl, rfl, rfl,
        rel_define G hrel hsite ?_ (fun y hy => Or.inl hy) ?_
          (valAt_of_not hsi fun _ _ _ _ h => by cases h; simp [Ctx.kind, hcx, hk]), hstore⟩
      · simp [execStmt, evalAtoms, hk, hn]
      · rw [hty]; simp [Program.hasTy, hk]
      · rw [flat_define hrel hsite]; exact hrel.held
    · -- A builtin primitive.
      rename_i k nm hnot1 hnot2
      cases hpr : Prim.all[op.ref.toNat]? with
      | none => simp [hpr] at hchk
      | some pr =>
        simp only [hpr, Except.bind_unit_ok, req_ok, beq_iff_eq, Except.pure_ok_iff] at hchk
        obtain ⟨-, hlen, hargs, hres, hdom, rfl⟩ := hchk
        obtain ⟨vs, hvs, hks⟩ := atomsKind_eval hcx hrel.env (as := args) (ks := pr.sig.args)
          (by simpa using hlen) pr.sig_args_base
          (fun j hj => by simpa using forIdx_ok hargs j hj)
        obtain ⟨v, hv, hvk⟩ := Prim.eval_ok pr vs hks
        have hk : p.kindOf ty = pr.sig.res := by simpa [Ctx.kind, hcx] using hres
        have hx : x.toNat < fr.env.size := by
          rw [hxsize]; exact site_lt G.entry.back (by rw [hsite]; simp)
        -- The block's contract knows the precondition, so it holds.
        have hholds : pr.holds vs = true := by
          unfold Prim.holds
          cases hpre : pr.pre with
          | none => rfl
          | some pre =>
            simp only [preFact, hpre, Option.map_some, Option.all_some] at hdom
            have hf : (factOf pre.check (pre.args.map fun k => args[k]?.getD (.lit .none))).Holds fr.env :=
              knows_holds (extra := []) hdom fun g hg => hrel.facts _ (by simpa using hg)
            obtain ⟨ws, hws, hw⟩ := factOf_holds_iff hf
            have hpick := evalAtoms_pick (as := args.toList) hvs (ks := pre.args)
              (fun k hk => by have := Prim.pre_args_lt pr hpre k hk; simp at hlen ⊢; omega)
            simp only [Array.getElem?_toList] at hpick
            rw [hpick] at hws; cases hws
            show (pre.check.eval (pre.args.map fun k => vs.getD k default) == some (Value.bool true)) = true
            rw [hw]; rfl
        have hsc : ∀ y, Atom.var y ∈ args.toList → (ctxOf p fr.entry).inScope fr.block i y = true := by
          intro y hy
          obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hy
          have hk' : k < args.size := by simpa using hk
          have := forIdx_ok hargs k hk'
          simp only [Array.getElem_toList] at e
          rw [Array.getElem?_eq_getElem hk', Option.getD_some, e] at this
          simp only [req_ok, Ctx.atomKindOk, Bool.and_eq_true] at this
          exact this.1
        refine ⟨{ fr with env := Env.bind fr.env [x] [v], held := fr.held }, st.store, ?_, rfl, rfl, rfl,
          rel_define G hrel hsite ?_ (fun y hy => Or.inl hy) ?_ ?_, hstore⟩
        · rcases pr.sig_res with hr | hr <;>
          · rw [hr] at hk
            simp [execStmt, hvs, hk, hpr, hv, hholds]
        · rw [hty, hasTy_base (by rw [hk]; rcases pr.sig_res with hr | hr <;> simp [hr, Kind.isBase]), hk]
          exact hvk
        · rw [flat_define hrel hsite]; exact hrel.held
        · -- The result records the primitive's value on its operands.
          intro x' ty' op' args' q h _ hq
          rw [hsi] at h
          simp only [Option.some.injEq, Stmt.pure.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [hpr] at hq; cases hq
          have hne : ∀ y, Atom.var y ∈ args.toList → (Env.bind fr.env [x] [v]).get y = fr.env.get y := by
            intro y hy
            rw [Env.bind_one]; apply Env.get_set_ne
            intro e; subst e
            have := hsc _ hy
            rw [not_inScope_stmt hsite] at this; cases this
          refine ⟨hsc, vs, by rw [evalAtoms_congr hne]; exact hvs, ?_⟩
          simp [Env.bind_one, Env.get_set_eq hx, hv]
  | load x ty op args =>
    simp only [Stmt.dst, Stmt.ty] at hsite hty
    simp only [checkStmt, Except.bind_unit_ok, req_ok, Stmt.ty] at hchk
    obtain ⟨hsub, hchk⟩ := hchk
    cases hst : p.storages[op.ref.toNat]? with
    | none => simp [hcx, hst] at hchk
    | some sto =>
      simp only [hcx, hst, Except.bind_unit_ok, req_ok, beq_iff_eq, Except.pure_ok_iff] at hchk
      obtain ⟨-, hlen, hargs, hk, rfl⟩ := hchk
      have hk : p.kindOf ty = .opt sto.content := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨k, hkk, hkeq⟩ : ∃ k, ∃ hk : k < p.storages.size, p.storages[k] = sto := by
        obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hst; exact ⟨_, hlt, e⟩
      have hsto := G.sigma.storage k hkk
      rw [hkeq] at hsto
      obtain ⟨vs, hvs, -⟩ := atoms_eval hcx hrel.env ArmOk.empty (as := args) (ts := sto.locators)
        (by simpa using hlen) (fun j hj => hsto.2 j hj) (fun j hj => by simpa using forIdx_ok hargs j hj)
      generalize hold : (match st.store[(op.ref, vs)]? with
        | some w => Value.full w
        | none => Value.empty) = old
      refine ⟨{ fr with env := Env.bind fr.env [x] [old], held := fr.held }, st.store, ?_, rfl, rfl, rfl,
        rel_define G hrel hsite ?_ (fun y hy => Or.inl hy) ?_ (valAt_of_not hsi fun _ _ _ _ h => by cases h),
        hstore⟩
      · subst hold; simp only [execStmt, hvs]; rfl
      · rw [hty, ← hold]
        split
        · rename_i w hw
          have := hstore _ _ hw
          simp only [hst, Option.map_some, Option.getD_some] at this
          simp only [Program.hasTy, hk]
          exact ofKind_of_hasTy rfl hsto.1 this
        · simp [Program.hasTy, hk]
      · rw [flat_define hrel hsite]; exact hrel.held
  | swap x ty op args new =>
    simp only [Stmt.dst, Stmt.ty] at hsite hty
    simp only [checkStmt, Except.bind_unit_ok, req_ok, Stmt.ty] at hchk
    obtain ⟨hsub, hchk⟩ := hchk
    cases hst : p.storages[op.ref.toNat]? with
    | none => simp [hcx, hst] at hchk
    | some sto =>
      simp only [hcx, hst, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
      obtain ⟨-, hlen, hargs, hk, -, hchk⟩ := hchk
      have hk : p.kindOf ty = .opt sto.content := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨k, hkk, hkeq⟩ : ∃ k, ∃ hk : k < p.storages.size, p.storages[k] = sto := by
        obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hst; exact ⟨_, hlt, e⟩
      have hsto := G.sigma.storage k hkk
      rw [hkeq] at hsto
      obtain ⟨vs, hvs, -⟩ := atoms_eval hcx hrel.env ArmOk.empty (as := args) (ts := sto.locators)
        (by simpa using hlen) (fun j hj => hsto.2 j hj) (fun j hj => by simpa using forIdx_ok hargs j hj)
      generalize hold : (match st.store[(op.ref, vs)]? with
        | some w => Value.full w
        | none => Value.empty) = old
      have hold_ty : p.hasTy old ty = true := by
        rw [← hold]
        split
        · rename_i w hw
          have := hstore _ _ hw
          simp only [hst, Option.map_some, Option.getD_some] at this
          simp only [Program.hasTy, hk]
          exact ofKind_of_hasTy rfl hsto.1 this
        · simp [Program.hasTy, hk]
      have hx : x.toNat < fr.env.size := by
        rw [hxsize]; exact site_lt G.entry.back (by rw [hsite]; simp)
      have hflat_x : flat (Env.bind fr.env [x] [old]) [x] = old.tokens := by
        simp [flat, Env.bind_one, Env.get_set_eq hx]
      cases new with
      | none =>
        simp only [Except.pure_ok_iff] at hchk
        subst hchk
        let fr1 : Frame := { fr with env := Env.bind fr.env [x] [old], held := if sto.own then fr.held ++ old.tokens else fr.held }
        refine ⟨fr1, st.store.erase (op.ref, vs), ?_,
          rfl, rfl, rfl, rel_define G hrel hsite (by rw [hty]; exact hold_ty) ?_ ?_
            (valAt_of_not hsi fun _ _ _ _ h => by cases h), storeOk_erase hstore⟩
        · subst hold; simp only [execStmt, hst, hvs, fr1]; rfl
        · intro y hy; split at hy
          · simp at hy; rcases hy with h | h
            · exact Or.inl h
            · exact Or.inr h
          · exact Or.inl hy
        · split
          · rw [flat_append, flat_define hrel hsite, hflat_x]
            exact hrel.held.append_right _
          · rw [flat_define hrel hsite]; exact hrel.held
      | some a =>
        simp only [Except.bind_unit_ok, req_ok] at hchk
        obtain ⟨ha, hchk⟩ := hchk
        obtain ⟨v, hv, hvt⟩ := atomOk_eval hcx hrel.env ArmOk.empty (subsetTy_of_base hsto.1) ha
        have hstore' : p.storeOk (st.store.insert (op.ref, vs) v) :=
          storeOk_insert hstore (by simpa [hst] using hvt)
        by_cases hown : sto.own
        · simp only [hown, ite_true] at hchk
          cases htk : takeAll S [a] with
          | none => simp [htk] at hchk
          | some S1 =>
            simp only [htk, Except.pure_ok_iff] at hchk
            subst hchk
            obtain ⟨h1, he1, hp1, hsub1⟩ := takeAll_spec (env := fr.env) hrel.held htk
              (ws := [v]) (by simp [evalAtoms, hv])
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at he1
            refine ⟨{ fr with env := Env.bind fr.env [x] [old], held := h1 ++ old.tokens },
              st.store.insert (op.ref, vs) v, ?_, rfl, rfl, rfl,
              rel_define G hrel hsite (by rw [hty]; exact hold_ty) ?_ ?_
                (valAt_of_not hsi fun _ _ _ _ h => by cases h), hstore'⟩
            · subst hold; simp only [execStmt, hst, hvs, hv, hown, ite_true, he1]; rfl
            · intro y hy; simp at hy; rcases hy with h | h
              · exact Or.inl (hsub1 y h)
              · exact Or.inr h
            · rw [flat_append, hflat_x]
              have e1 : flat (Env.bind fr.env [x] [old]) S1 = flat fr.env S1 := by
                apply flat_congr; intro y hy
                rw [Env.bind_one]; apply Env.get_set_ne
                intro e; subst e
                have := hrel.scope y (hsub1 y hy)
                rw [not_inScope_stmt hsite] at this; cases this
              rw [e1]; exact hp1.append_right _
        · simp only [hown, Bool.false_eq_true, ite_false, Except.pure_ok_iff] at hchk
          subst hchk
          refine ⟨{ fr with env := Env.bind fr.env [x] [old], held := fr.held },
            st.store.insert (op.ref, vs) v, ?_, rfl, rfl, rfl,
            rel_define G hrel hsite (by rw [hty]; exact hold_ty) (fun y hy => Or.inl hy) ?_
              (valAt_of_not hsi fun _ _ _ _ h => by cases h), hstore'⟩
          · subst hold; simp [execStmt, hst, hvs, hv, hown]; rfl
          · rw [flat_define hrel hsite]; exact hrel.held
  | hold x ty =>
    simp only [Stmt.dst, Stmt.ty] at hsite hty
    simp only [checkStmt, Except.bind_unit_ok, req_ok, Stmt.ty] at hchk
    obtain ⟨-, hchk⟩ := hchk
    split at hchk
    · rename_i a hk
      simp only [Except.pure_ok_iff] at hchk
      subst hchk
      have hk : p.kindOf ty = .opt a := by simpa [Ctx.kind, hcx] using hk
      have hx : x.toNat < fr.env.size := by
        rw [hxsize]; exact site_lt G.entry.back (by rw [hsite]; simp)
      refine ⟨{ fr with env := Env.bind fr.env [x] [.empty] }, st.store, rfl, rfl, rfl, rfl,
        rel_define G hrel hsite ?_ ?_ ?_ (valAt_of_not hsi fun _ _ _ _ h => by cases h), hstore⟩
      · rw [hty]; simp [Program.hasTy, hk]
      · intro y hy
        rcases List.mem_append.mp hy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h)
      · rw [flat_append, flat_define hrel hsite]
        simpa [flat, Env.bind_one, Env.get_set_eq hx, Value.tokens] using hrel.held
    · simp at hchk

end CoreK
