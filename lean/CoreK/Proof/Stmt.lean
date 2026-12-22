/-
One statement preserves the invariant.
-/
import CoreK.Proof.Arm

namespace CoreK
open Std

variable {p : Program} {ec : ExecCtx} {store : Store}

theorem storeOk_insert {s : Store} (h : p.storeOk s) {k : UInt32 × List Value} {v : Value}
    (hv : p.Fits v ((p.storages[k.1.toNat]?.map (·.content)).getD noRef)) : p.storeOk (s.insert k v) := by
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

/-- A swap only changes the named writable family. The table bound ensures
that converting a read's family index to a store key preserves that index. -/
theorem Rel.after_write {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hb : b < (p.entry eid).blocks.size) (hrel : Rel p ec store (ctxOf p eid) b i S fr)
    {id : UInt32} {sto : Storage} (hst : p.storages[id.toNat]? = some sto) (hw : sto.access = .readWrite)
    {store' : Store} (he : ∀ k : UInt32 × List Value, id ≠ k.1 → store'[k]? = store[k]?) :
    Rel p ec store' (ctxOf p eid) b i S fr := by
  have keep : ∀ {j f}, Fact.Scoped (ctxOf p eid) b j f →
      f.test p store' fr.env = f.test p store fr.env := by
    intro j f hsc
    apply Fact.test_congr (fun _ _ => rfl)
    intro s ts ls hr
    obtain ⟨st, hn, ha⟩ := hsc.read s ts ls hr
    obtain ⟨n, hn, hget⟩ := Option.bind_eq_some_iff.mp hn
    have hlt := (Array.getElem?_eq_some_iff.mp hget).1
    have hn32 : (UInt32.ofNat n).toNat = n := by
      have hsize : p.storages.size < 2 ^ 32 :=
        Nat.lt_trans G.sigma.storageSize (UInt32.toNat_lt _)
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hlt hsize)]
    funext vs
    change p.storageId? s = some n at hn
    simp only [Program.readSlot, hn, Option.bind_some]
    apply he
    intro eq
    change id = UInt32.ofNat n at eq
    rw [eq, hn32] at hst
    have eq' : st = sto := Option.some.inj (hget.symm.trans hst)
    rw [eq', hw] at ha
    contradiction
  refine ⟨hrel.env, hrel.scope, hrel.held, hrel.size, fun f hf => ?_, fun j hj x ty f hs => ?_,
    hrel.accepts, hrel.context⟩
  · exact (keep ((G.blocks b hb).factScope f hf)).trans (hrel.facts f hf)
  · obtain ⟨hsc, hv⟩ := hrel.vals j hj x ty f hs
    exact ⟨hsc, by rw [ctxOf_p, keep hsc]; exact hv⟩

theorem checkOk_scoped {cx : Ctx} {b i : Nat} {S : List VarId} {f : Fact}
    (h : cx.checkOk b i S f = true) : f.Scoped cx b i := by
  have hall : ∀ a ∈ f.args.toList, ∃ k, cx.cargOk b i S k a = true := by
    intro a ha
    unfold Ctx.checkOk at h
    split at h
    · exact ⟨.bool, Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp h).2 _ (Array.mem_def.mpr ha)⟩
    split at h
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr ha)
      have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j (List.mem_range.mpr hj)
      rw [Array.getElem?_eq_getElem hj, Option.getD_some] at this
      exact ⟨_, this⟩
    · contradiction
  apply Fact.scoped_of
  · intro y hy
    obtain ⟨k, hk⟩ := hall _ hy
    simp only [Ctx.cargOk, Ctx.atomKindOk, Bool.and_eq_true] at hk
    exact hk.1.1.1
  · intro s ts ls hm
    obtain ⟨k, hk⟩ := hall _ hm
    simp only [Ctx.cargOk] at hk
    split at hk
    · rename_i st hst
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
      refine ⟨⟨st, hst, hk.1.1.1.2⟩, fun y hy => ?_⟩
      obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hy)
      have := (hk.2 j (List.mem_range.mpr hj)).1.1
      simp only [Array.getElem?_eq_getElem hj, Option.getD_some, he, Ctx.lendOk,
        Bool.or_eq_true, Bool.and_eq_true] at this
      exact this.elim (·.1) (·.1)
    · contradiction

theorem Env.bind_one (env : Env) (x : VarId) (v : Value) :
    Env.bind env [x] [v] = env.setIfInBounds x.toNat (some v) := by
  simp [Env.bind]

theorem env_size_ds {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) : fr.env.size = (ctxOf p eid).ds.size :=
  hrel.size.trans G.entry.dsSize.symm

theorem inScope_le {cx : Ctx} {b j i : Nat} {y : VarId} (hji : j ≤ i) (h : cx.inScope b j y = true) :
    cx.inScope b i y = true := by
  induction hji with
  | refl => exact h
  | step _ ih => exact inScope_mono ih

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

theorem same_stmt_dst {cx : Ctx} (h : validateSitesBack cx = .ok ()) {b i : Nat} {x y : VarId}
    (hx : siteOf cx.ds x = .stmt b i) (hy : siteOf cx.ds y = .stmt b i) : x = y := by
  have h1 := (back_real h (by rw [hx]; simp)).2
  have h2 := (back_real h (by rw [hy]; simp)).2
  rw [hx] at h1; rw [hy] at h2
  obtain ⟨_, _, e1⟩ := h1; obtain ⟨_, _, e2⟩ := h2
  rw [← e1, ← e2]

theorem valAt_of_not {cx : Ctx} {b i : Nat} {env : Env} {s : Stmt}
    (hs : (cx.e.blocks[b]?).bind (·.stmts[i]?) = some s)
    (hn : ∀ x ty f, s ≠ .check x ty f) : ValAt cx b i store env := by
  intro x ty f h
  rw [hs] at h
  exact absurd (Option.some.inj h) (hn x ty f)

/-- Defining the result of statement `i` of block `b`. -/
theorem rel_define {eid : Nat} (G : Good p eid) {b i : Nat} {S S' : List VarId} {fr : Frame} {x : VarId}
    {v : Value} {held' : List Value}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) (hsite : siteOf (ctxOf p eid).ds x = .stmt b i)
    (hv : p.Fits v ((ctxOf p eid).varTy x)) (hctx : v.inCtx ec = true)
    (hS' : ∀ y ∈ S', y ∈ S ∨ y = x)
    (hheld : held'.Perm (flat (Env.bind fr.env [x] [v]) S'))
    (hval : ValAt (ctxOf p eid) b i store (Env.bind fr.env [x] [v])) :
    Rel p ec store (ctxOf p eid) b (i + 1) S' { fr with env := Env.bind fr.env [x] [v], held := held' } := by
  have hx : x.toNat < fr.env.size := by
    rw [env_size_ds G hrel]; exact site_lt G.entry.back (by rw [hsite]; simp)
  have hkeep : ∀ y j, j ≤ i → (ctxOf p eid).inScope b j y = true →
      Env.get (fr.env.setIfInBounds x.toNat (some v)) y = fr.env.get y := by
    intro y j hj hy
    apply Env.get_set_ne
    intro e; subst e
    have := inScope_le hj hy
    rw [not_inScope_stmt hsite] at this; cases this
  rw [Env.bind_one] at hheld hval ⊢
  refine ⟨?_, ?_, hheld, by simp [hrel.size], ?_, ?_, hrel.accepts, hrel.context.set x hctx⟩
  · intro y hy
    rcases inScope_succ hy with hy | hy
    · obtain ⟨w, hw, hwt⟩ := hrel.env y hy
      exact ⟨w, (hkeep y i (Nat.le_refl i) hy).trans hw, hwt⟩
    · have hyx := same_stmt_dst G.entry.back hy hsite
      subst hyx
      exact ⟨v, Env.get_set_eq hx, hv⟩
  · intro y hy
    rcases hS' y hy with h | h
    · exact inScope_mono (hrel.scope y h)
    · subst h; exact inScope_stmt hsite
  · intro f hf
    have hb := (back_real G.entry.back (x := x) (by rw [hsite]; simp)).2
    rw [hsite] at hb
    obtain ⟨hb, -, -⟩ := hb
    have hsc := (G.blocks b hb).factScope f hf
    exact Fact.holds_congr (hrel.facts f hf) (fun y hy => hkeep y 0 (Nat.zero_le _) (hsc.scope y hy))
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · intro x' ty f hs
      obtain ⟨hsc, heq⟩ := hrel.vals j hj x' ty f hs
      refine ⟨hsc, ?_⟩
      rw [hkeep x' (j + 1) hj (inScope_stmt (site_of_stmt G hs)), heq,
        Fact.test_congr (fun y hy => hkeep y j (Nat.le_of_lt hj) (hsc.scope y hy)) (fun _ _ _ _ => rfl)]
    · exact hval

/-- The holdings named before statement `i` do not mention its result. -/
theorem flat_define {eid : Nat} {b i : Nat} {S : List VarId} {fr : Frame} {x : VarId} {v : Value}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) (hsite : siteOf (ctxOf p eid).ds x = .stmt b i) :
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
  simp only [flat, List.flatMap_map]
  apply flatMap_congr'
  intro y hy
  by_cases e : y = z
  · subst e; simp [hz hy]
  · simp [beq_iff_eq, e, h y hy]

/-- A statement can leave the frame's holdings alone and change which
variable names them, as in `Full` and an owning `view`. -/
theorem rel_define_preserving {eid : Nat} (G : Good p eid) {b i : Nat} {S S' : List VarId}
    {fr : Frame} {x : VarId} {v : Value}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) (hsite : siteOf (ctxOf p eid).ds x = .stmt b i)
    (hv : p.Fits v ((ctxOf p eid).varTy x)) (hctx : v.inCtx ec = true)
    (hS : S' = S ∨ (∃ z, S' = refine S z #[x] ∧ (fr.env.get z).map Value.tokens = some v.tokens) ∨
      S' = S ++ [x] ∧ v.tokens = [])
    (hval : ValAt (ctxOf p eid) b i store (Env.bind fr.env [x] [v])) :
    Rel p ec store (ctxOf p eid) b (i + 1) S' { fr with env := Env.bind fr.env [x] [v] } := by
  rcases hS with rfl | ⟨z, rfl, hz⟩ | ⟨rfl, hz⟩
  · exact rel_define G hrel hsite hv hctx (fun _ hy => .inl hy)
      (by rw [flat_define hrel hsite]; exact hrel.held) hval
  rotate_left
  · have hx : x.toNat < fr.env.size := by
      rw [env_size_ds G hrel]; exact site_lt G.entry.back (by rw [hsite]; simp)
    refine rel_define G hrel hsite hv hctx (fun y hy => by simpa using hy) ?_ hval
    rw [flat_append, flat_define hrel hsite]
    simpa [flat, Env.bind_one, Env.get_set_eq hx, hz] using hrel.held
  refine rel_define G hrel hsite hv hctx ?_ ?_ hval
  · intro y hy
    rw [refine_one] at hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    split
    · exact .inr rfl
    · exact .inl hw
  · have hx : x.toNat < fr.env.size := by
      rw [env_size_ds G hrel]; exact site_lt G.entry.back (by rw [hsite]; simp)
    refine hrel.held.trans (List.Perm.of_eq ?_)
    rw [refine_one]; symm
    apply flat_move
    · intro y hy
      rw [Env.bind_one]; apply Env.get_set_ne
      intro e; subst e
      have := hrel.scope y hy
      rw [not_inScope_stmt hsite] at this; cases this
    · intro _
      rw [Env.bind_one, Env.get_set_eq hx, hz]; rfl

theorem Prim.sig_args_base (pr : Prim) : ∀ k ∈ pr.sig.args, k.isBase = true := by
  cases pr <;> simp [Prim.sig, Kind.isBase]

theorem Prim.sig_res (pr : Prim) : pr.sig.res = .int ∨ pr.sig.res = .bool := by
  cases pr <;> simp [Prim.sig]

theorem Value.inCtx_of_kind {v : Value} {k : Kind} (hv : v.ofKind k = true)
    (hk : k ≠ .ctx) (ec : ExecCtx) : v.inCtx ec = true := by
  cases v with
  | ctx _ _ =>
    cases k with
    | cls r => cases r <;> cases hv
    | _ => simp_all [Value.ofKind]
  | _ => rfl

theorem atomsKind_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {as : Array Atom} {ks : List Kind}
    (henv : EnvOk p cx b i env) (hlen : as.size = ks.length) (hb : ∀ k ∈ ks, k.isBase = true)
    (h : ∀ j, j < as.size → cx.atomKindOk b i (as[j]?.getD (.lit .none)) (ks.getD j .other) = true) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ Value.hasKinds vs ks = true := by
  have each (j) (hj : j < as.size) : ∃ v, evalAtom env as[j] = some v ∧ v.ofKind (ks.getD j .other) = true := by
    have := h j hj
    rw [Array.getElem?_eq_getElem hj, Option.getD_some] at this
    refine atomKindOk_eval hcx henv (hb _ ?_) this
    simp [List.getD_eq_getElem?_getD, hlen ▸ hj]
  obtain ⟨vs, hvs, hl, hg⟩ := atoms_eval_each each
  refine ⟨vs, hvs, Value.hasKinds_of_get (hl.trans hlen) fun j h1 h2 => ?_⟩
  simpa [List.getD_eq_getElem?_getD, h2] using hg j h1

theorem locators_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {S : List VarId}
    {w : Where} {name : String} {args : Array Atom} {sto : Storage}
    (henv : EnvOk p cx b i env) (hlen : args.size = sto.locators.size)
    (h : locatorsOk cx b i S w name args sto = .ok ()) :
    ∃ vs, evalAtoms env args.toList = some vs ∧ p.FitsList vs sto.locators.toList := by
  apply atoms_eval_of_typed hlen
  intro j hj
  have := forIdx_ok h j hj
  simp only [Except.bind_unit_ok, req_ok] at this
  exact lendOk_eval hcx henv this.1

/-- What a statement leaves: the frame one position on, still described. -/
theorem stmt_ok (hc : check p = .ok ()) {st : State} {fr : Frame} {rest : List Frame}
    (hstore : p.storeOk st.store) (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    {i : Nat} (hi : i < (p.entry fr.entry).blocks[fr.block].stmts.size)
    {S S' : List VarId} (hrel : Rel p ec st.store (ctxOf p fr.entry) fr.block i S fr)
    (hchk : checkStmt (ctxOf p fr.entry) fr.block i S (p.entry fr.entry).blocks[fr.block].stmts[i] = .ok S') :
    ∃ fr1 store', execStmt p st fr rest (p.entry fr.entry).blocks[fr.block].stmts[i] =
        { st with stack := { fr1 with pc := fr1.pc + 1 } :: rest, store := store' } ∧
      fr1.entry = fr.entry ∧ fr1.block = fr.block ∧ fr1.pc = fr.pc ∧
      Rel p ec store' (ctxOf p fr.entry) fr.block (i + 1) S' fr1 ∧ p.storeOk store' := by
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
      obtain ⟨⟨h1, h2⟩, -, hchk⟩ := hchk
      have hk : p.kindOf ty = .opt a := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨hka, hfull⟩ := opt_payload hk hsub
      obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
      obtain ⟨v, hv, hvt⟩ := atomOk_eval hcx hrel.env ArmOk.empty hka (a := arg) h2
      refine ⟨{ fr with env := Env.bind fr.env [x] [.full v] }, st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ rfl ?_
          (valAt_of_not hsi (by simp)), hstore⟩
      · simp [execStmt, evalAtoms, hv, hk, hn]
      · rw [hty, hfull]; exact hvt
      · cases arg with
        | var z =>
          exact .inr <| .inl ⟨z, (Except.pure_ok_iff.mp hchk).symm, by
            simp [evalAtom] at hv
            simp [hv, Value.tokens]⟩
        | lit _ => exact .inl (Except.pure_ok_iff.mp hchk).symm
    · -- `Empty()`.
      rename_i a hk hn
      simp only [Except.bind_unit_ok, req_ok, Except.pure_ok_iff, Array.isEmpty_iff] at hchk
      obtain ⟨h1, rfl⟩ := hchk
      subst h1
      have hk : p.kindOf ty = .opt a := by simpa [Ctx.kind, hcx] using hk
      refine ⟨{ fr with env := Env.bind fr.env [x] [.empty] }, st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ rfl ?_ (valAt_of_not hsi (by simp)), hstore⟩
      · simp [execStmt, evalAtoms, hk, hn]
      · rw [hty]; exact fits_empty hk
      · split
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact .inl rfl
    · -- A view keeps the operand's object, and its binding where the class's
      -- values carry one. Where the class carries a holding, the operand's moves,
      -- and an operand without one has nothing to release.
      rename_i bt hk hn
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨h1, harg⟩, -, hchk⟩ := hchk
      have hk : p.kindOf ty = .cls bt := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
      cases arg with
      | lit _ => simp at harg
      | var z =>
        simp at harg
        obtain ⟨v, hv, hvt⟩ := hrel.env z harg.1.1
        obtain ⟨ra, rt, ha, ht, hr⟩ := G.sigma.sub_ref harg.1.2
        refine ⟨{ fr with env := Env.bind fr.env [x] [p.viewVal ty v] }, st.store, ?_, rfl, rfl, rfl,
          rel_define_preserving G hrel hsite ?_ (by rw [viewVal_inCtx]; exact hrel.context z v hv) ?_
            (valAt_of_not hsi (by simp)), hstore⟩
        · simp [execStmt, evalAtoms, evalAtom, hv, hk, hn]
        · rw [hty]; exact fits_view ha ht hr harg.2 hvt
        · cases ho : (ctxOf p fr.entry).p.owns ty <;> simp [ho] at hchk
          · exact .inl hchk.symm
          · split at hchk <;> rename_i hz <;> cases hchk
            · exact .inr <| .inl ⟨z, rfl, by simp [hv, viewVal_tokens]⟩
            · refine .inr <| .inr ⟨rfl, ?_⟩
              rw [viewVal_tokens]
              exact tokens_of_free G.sigma.parts hvt (lent_cls ha) (by simpa [hcx] using hz)
    · -- An `Unowned` is the reference itself, and the operand keeps its holding.
      rename_i c hk hn
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq, Except.pure_ok_iff] at hchk
      obtain ⟨⟨h1, harg⟩, -, rfl⟩ := hchk
      have hk : p.kindOf ty = .unowned c := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
      cases arg with
      | lit _ => simp at harg
      | var z =>
        simp at harg
        obtain ⟨v, hv, hvt⟩ := hrel.env z harg.1
        rw [hcx] at harg
        obtain ⟨ra, rc, ha, hc, hr⟩ := G.sigma.sub_ref harg.2
        have hva : p.Fits v (p.deref ((ctxOf p fr.entry).varTy z)) := fits_deref (by rw [ha]; rfl) hvt
        refine ⟨{ fr with env := Env.bind fr.env [x] [p.viewVal ty v] }, st.store, ?_, rfl, rfl, rfl,
          rel_define_preserving G hrel hsite ?_ (by rw [viewVal_inCtx]; exact hrel.context z v hv) (.inl rfl)
            (valAt_of_not hsi (by simp)), hstore⟩
        · simp [execStmt, evalAtoms, evalAtom, hv, hk, hn]
        · rw [hty]; exact fits_view_unowned hk ha hc hr (G.sigma.unowned _ _ hk) hva
    · -- A builtin primitive.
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
        -- The block's contract knows the precondition, so it holds.
        have hholds : pr.holds vs = true := by
          unfold Prim.holds
          cases hpre : pr.pre with
          | none => rfl
          | some pre =>
            simp only [preFact, hpre, Option.map_some, Option.all_some] at hdom
            have hf : (factOf pre.check (pre.args.map fun k => args[k]?.getD (.lit .none))).Holds p st.store fr.env :=
              knows_holds hdom hrel.facts
            obtain ⟨ws, hws, hw⟩ := factOf_holds_iff hf
            have hpick := evalAtoms_pick (as := args.toList) hvs (ks := pre.args)
              (fun k hk => by have := Prim.pre_args_lt pr hpre k hk; simp at hlen ⊢; omega)
            simp only [Array.getElem?_toList] at hpick
            rw [hpick] at hws; cases hws
            show (pre.check.eval (pre.args.map fun k => vs.getD k default) == some (Value.bool true)) = true
            rw [hw]; rfl
        refine ⟨{ fr with env := Env.bind fr.env [x] [v], held := fr.held }, st.store, ?_, rfl, rfl, rfl,
          rel_define_preserving G hrel hsite ?_ (Value.inCtx_of_kind hvk
            (by rcases pr.sig_res with hr | hr <;> simp [hr]) ec)
            (.inl rfl) (valAt_of_not hsi (by simp)), hstore⟩
        · rcases pr.sig_res with hr | hr <;>
          · rw [hr] at hk
            simp [execStmt, hvs, hk, hpr, hv, hholds]
        · rw [hty]; exact fits_plain hk hvk (by cases pr <;> rfl) (by cases pr <;> rfl)
  | check x ty f =>
    simp only [Stmt.dst, Stmt.ty] at hsite hty
    simp only [checkStmt, Except.bind_unit_ok, req_ok, beq_iff_eq, Except.pure_ok_iff] at hchk
    obtain ⟨-, hk, hf, rfl⟩ := hchk
    have hsc := checkOk_scoped hf
    have hvars : f.vars.all (fun y => (fr.env.get y).isSome) = true := by
      refine List.all_eq_true.mpr (fun y hy => ?_)
      obtain ⟨v, hv, -⟩ := hrel.env y (hsc.scope y hy)
      simp [hv]
    let v := Value.bool (f.test p st.store fr.env)
    refine ⟨{ fr with env := Env.bind fr.env [x] [v] }, st.store, ?_, rfl, rfl, rfl,
      rel_define_preserving G hrel hsite ?_ rfl (.inl rfl) ?_, hstore⟩
    · simp only [execStmt, hvars, ite_true]; rfl
    · rw [hty]; exact fits_plain hk rfl rfl rfl
    · intro y t g h
      rw [hsi] at h; cases h
      have hx : x.toNat < fr.env.size := by
        rw [hxsize]; exact site_lt G.entry.back (by rw [hsite]; simp)
      refine ⟨hsc, ?_⟩
      rw [Env.bind_one, Env.get_set_eq hx]
      have keep : ∀ y ∈ f.vars, Env.get (fr.env.setIfInBounds x.toNat (some v)) y = fr.env.get y := by
        intro y hy
        apply Env.get_set_ne
        intro e; subst e
        have := hsc.scope _ hy
        rw [not_inScope_stmt hsite] at this; cases this
      rw [Fact.test_congr keep (fun _ _ _ _ => rfl)]
      rfl
  | load x ty op args =>
    simp only [Stmt.dst, Stmt.ty] at hsite hty
    simp only [checkStmt, Except.bind_unit_ok, req_ok, Stmt.ty] at hchk
    obtain ⟨hsub, hchk⟩ := hchk
    cases hst : p.storages[op.ref.toNat]? with
    | none => simp [hcx, hst] at hchk
    | some sto =>
      simp only [hcx, hst, Except.bind_unit_ok, req_ok, beq_iff_eq, Except.pure_ok_iff] at hchk
      obtain ⟨-, hlen, hargs, hpre, hk, rfl⟩ := hchk
      have ⟨r, hr, hkind⟩ : ∃ r, p.kindOf ty = .opt r ∧ (p.kindOf r = .ref sto.content ∨ r = sto.content) := by
        simp only [Ctx.kind, hcx] at hk
        split at hk
        · rename_i r hr
          refine ⟨r, hr, ?_⟩
          split at hk
          · exact Or.inl (beq_iff_eq.mp hk)
          · exact Or.inr (beq_iff_eq.mp hk)
        · contradiction
      obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hst
      have hsto := G.sigma.storage _ hlt
      rw [heq] at hsto
      obtain ⟨vs, hvs, -⟩ := locators_eval hcx hrel.env hlen hargs
      have hpres := pres_hold hpre hrel.facts hvs
      generalize hold : (match st.store[(op.ref, vs)]? with
        | some w => Value.full w
        | none => Value.empty) = old
      refine ⟨{ fr with env := Env.bind fr.env [x] [old], held := fr.held }, st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ (by rw [← hold]; split <;> rfl)
          (.inl rfl) (valAt_of_not hsi (by simp)),
        hstore⟩
      · subst hold; simp only [execStmt, hst, hvs, hpres, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
      · rw [hty, ← hold]
        split
        · rename_i w hw
          have := hstore _ _ hw
          simp only [hst, Option.map_some, Option.getD_some] at this
          rw [(opt_payload hr hsub).2]
          rcases hkind with href | rfl
          · rwa [Program.Fits, hasTy_ref (.inl href) hsto]
          · exact this
        · exact fits_empty hr
  | swap x ty op args new =>
    simp only [Stmt.dst, Stmt.ty] at hsite hty
    simp only [checkStmt, Except.bind_unit_ok, req_ok, Stmt.ty] at hchk
    obtain ⟨hsub, hchk⟩ := hchk
    cases hst : p.storages[op.ref.toNat]? with
    | none => simp [hcx, hst] at hchk
    | some sto =>
      simp only [hcx, hst, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
      obtain ⟨-, hlen, hargs, hpre, hk, hw, hchk⟩ := hchk
      have hk : p.kindOf ty = .opt sto.content := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hst
      have hsto := G.sigma.storage _ hlt
      rw [heq] at hsto
      obtain ⟨vs, hvs, -⟩ := locators_eval hcx hrel.env hlen hargs
      have hpres := pres_hold hpre hrel.facts hvs
      generalize hold : (match st.store[(op.ref, vs)]? with
        | some w => Value.full w
        | none => Value.empty) = old
      have hold_ctx : old.inCtx ec = true := by rw [← hold]; split <;> rfl
      have hold_ty : p.Fits old ty := by
        rw [← hold]
        split
        · rename_i w hw
          have := hstore _ _ hw
          simp only [hst, Option.map_some, Option.getD_some] at this
          rw [(opt_payload hk hsub).2]; exact this
        · exact fits_empty hk
      have hx : x.toNat < fr.env.size := by
        rw [hxsize]; exact site_lt G.entry.back (by rw [hsite]; simp)
      have hflat_x : flat (Env.bind fr.env [x] [old]) [x] = old.tokens := by
        simp [flat, Env.bind_one, Env.get_set_eq hx]
      cases new with
      | none =>
        simp only [Except.pure_ok_iff] at hchk
        subst hchk
        have hrel := Rel.after_write G hb hrel hst hw (store' := st.store.erase (op.ref, vs))
          (fun k hne => by simp [HashMap.getElem?_erase, beq_iff_eq, show (op.ref, vs) ≠ k from
            fun e => hne (congrArg Prod.fst e)])
        let fr1 : Frame := { fr with env := Env.bind fr.env [x] [old], held := if p.owns sto.content then fr.held ++ old.tokens else fr.held }
        refine ⟨fr1, st.store.erase (op.ref, vs), ?_,
          rfl, rfl, rfl, rel_define G hrel hsite (by rw [hty]; exact hold_ty) hold_ctx ?_ ?_
            (valAt_of_not hsi (by simp)), storeOk_erase hstore⟩
        · subst hold; simp only [execStmt, hst, hvs, hpres, Bool.not_true, Bool.false_eq_true, ite_false, fr1]; rfl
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
        obtain ⟨v, hv, hvt⟩ := atomOk_eval hcx hrel.env ArmOk.empty (subsetTy_of_base hsto) ha
        have hstore' : p.storeOk (st.store.insert (op.ref, vs) v) :=
          storeOk_insert hstore (by simpa [hst] using hvt)
        have hrel := Rel.after_write G hb hrel hst hw (store' := st.store.insert (op.ref, vs) v)
          (fun k hne => by simp [HashMap.getElem?_insert, beq_iff_eq, show (op.ref, vs) ≠ k from
            fun e => hne (congrArg Prod.fst e)])
        by_cases hown : p.owns sto.content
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
              rel_define G hrel hsite (by rw [hty]; exact hold_ty) hold_ctx ?_ ?_
                (valAt_of_not hsi (by simp)), hstore'⟩
            · subst hold; simp only [execStmt, hst, hvs, hpres, Bool.not_true, Bool.false_eq_true, ite_false, hv, hown, ite_true, he1]; rfl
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
            rel_define_preserving G hrel hsite (by rw [hty]; exact hold_ty) hold_ctx (.inl rfl)
              (valAt_of_not hsi (by simp)), hstore'⟩
          · subst hold; simp [execStmt, hst, hvs, hpres, hv, hown]; rfl

end CoreK
