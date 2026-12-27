/-
One statement preserves the invariant.
-/
module

public import CoreK.Proof.Arm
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
    change p.storageId? s ts = some n at hn
    simp only [Program.readSlot, hn, Option.bind_some]
    apply he
    intro eq
    change id = UInt32.ofNat n at eq
    rw [eq, hn32] at hst
    have eq' : st = sto := Option.some.inj (hget.symm.trans hst)
    rw [eq', hw] at ha
    contradiction
  refine ⟨hrel.env, hrel.scope, hrel.held, hrel.size, fun f hf => ?_, fun j hj x ty f hs => ?_,
    hrel.accepts, hrel.context, hrel.loans⟩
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
      refine ⟨⟨st, hst, hk.1.1.1⟩, fun y hy => ?_⟩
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
    {v : Value} {held' lent' loans' : List Value}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) (hsite : siteOf (ctxOf p eid).ds x = .stmt b i)
    (hv : p.Fits v ((ctxOf p eid).varTy x)) (hctx : v.inCtx ec = true)
    (hS' : ∀ y ∈ S', y ∈ S ∨ y = x)
    (hheld : held'.Perm (flat (Env.bind fr.env [x] [v]) S'))
    (hval : ValAt (ctxOf p eid) b i store (Env.bind fr.env [x] [v]))
    (hlent : fr.lent ⊆ lent') (hloans : NoSwapAt (ctxOf p eid) b i → fr.loans ⊆ loans')
    (hnew : Backing (ctxOf p eid) b (i + 1) (Env.bind fr.env [x] [v]) lent' loans'
      ((ctxOf p eid).fresh b (i + 1) (.var x) = true) ((ctxOf p eid).varTy x) ((ctxOf p eid).lender x) v) :
    Rel p ec store (ctxOf p eid) b (i + 1) S'
      { fr with env := Env.bind fr.env [x] [v], held := held', lent := lent', loans := loans' } := by
  have hx : x.toNat < fr.env.size := by
    rw [env_size_ds G hrel]; exact site_lt G.entry.back (by rw [hsite]; simp)
  have hkeep : ∀ y j, j ≤ i → (ctxOf p eid).inScope b j y = true →
      Env.get (fr.env.setIfInBounds x.toNat (some v)) y = fr.env.get y := by
    intro y j hj hy
    apply Env.get_set_ne
    intro e; subst e
    have := inScope_le hj hy
    rw [not_inScope_stmt hsite] at this; cases this
  rw [Env.bind_one] at hheld hval hnew ⊢
  refine ⟨?_, ?_, hheld, by simp [hrel.size], ?_, ?_, hrel.accepts, hrel.context.set x hctx, ?_⟩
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
  · intro y w hy hw
    rcases inScope_succ hy with hy | hy
    · have old := hrel.loans y w hy ((hkeep y i (Nat.le_refl i) hy).symm.trans hw)
      refine old.step hlent (fun hl hf => ?_) fun z hz => hkeep z i (Nat.le_refl i) hz
      obtain ⟨h1, h2⟩ := fresh_succ hy hl hf
      exact ⟨h1, hloans h2⟩
    · obtain rfl := same_stmt_dst G.entry.back hy hsite
      obtain rfl : v = w := Option.some.inj ((Env.get_set_eq hx).symm.trans hw)
      exact hnew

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
    refine S z #[x] = S.map fun y => if y == z then x else y := by rfl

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
    {fr : Frame} {x : VarId} {v : Value} {lent' loans' : List Value}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) (hsite : siteOf (ctxOf p eid).ds x = .stmt b i)
    (hv : p.Fits v ((ctxOf p eid).varTy x)) (hctx : v.inCtx ec = true)
    (hS : S' = S ∨ (∃ z, S' = refine S z #[x] ∧ (fr.env.get z).map Value.tokens = some v.tokens) ∨
      S' = S ++ [x] ∧ v.tokens = [])
    (hval : ValAt (ctxOf p eid) b i store (Env.bind fr.env [x] [v]))
    (hlent : fr.lent ⊆ lent') (hloans : NoSwapAt (ctxOf p eid) b i → fr.loans ⊆ loans')
    (hnew : Backing (ctxOf p eid) b (i + 1) (Env.bind fr.env [x] [v]) lent' loans'
      ((ctxOf p eid).fresh b (i + 1) (.var x) = true) ((ctxOf p eid).varTy x) ((ctxOf p eid).lender x) v) :
    Rel p ec store (ctxOf p eid) b (i + 1) S'
      { fr with env := Env.bind fr.env [x] [v], lent := lent', loans := loans' } := by
  rcases hS with rfl | ⟨z, rfl, hz⟩ | ⟨rfl, hz⟩
  · exact rel_define G hrel hsite hv hctx (fun _ hy => .inl hy)
      (by rw [flat_define hrel hsite]; exact hrel.held) hval hlent hloans hnew
  rotate_left
  · have hx : x.toNat < fr.env.size := by
      rw [env_size_ds G hrel]; exact site_lt G.entry.back (by rw [hsite]; simp)
    refine rel_define G hrel hsite hv hctx (fun y hy => by simpa using hy) ?_ hval hlent hloans hnew
    rw [flat_append, flat_define hrel hsite]
    simpa [flat, Env.bind_one, Env.get_set_eq hx, hz] using hrel.held
  refine rel_define G hrel hsite hv hctx ?_ ?_ hval hlent hloans hnew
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

theorem operands_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {S : List VarId}
    {w : Where} {name : String} {args : Array Atom} {tys : Array TyId} {slot : Bool}
    (henv : EnvOk p cx b i env) (hlen : args.size = tys.size)
    (h : operandsOk cx b i S w name args tys slot = .ok ()) :
    ∃ vs, evalAtoms env args.toList = some vs ∧ p.FitsList vs tys.toList := by
  apply atoms_eval_of_typed hlen
  intro j hj
  have := forIdx_ok h j hj
  simp only [Except.bind_unit_ok, req_ok] at this
  exact lendOk_eval hcx henv this.1

/-! ## Values with parts -/

theorem ownArgs_cons {α : Type} (a : α) (as : List α) (t : TyId) (ts : List TyId) :
    p.ownArgs (a :: as) (t :: ts) = (if p.owns t then [a] else []) ++ p.ownArgs as ts := by
  simp only [Program.ownArgs, List.zip_cons_cons, List.filterMap_cons]
  cases p.owns t <;> rfl

theorem ownArgs_sublist {α : Type} : ∀ (as : List α) (ts : List TyId), (p.ownArgs as ts).Sublist as
  | [], _ => by simp [Program.ownArgs]
  | _ :: _, [] => by simp [Program.ownArgs]
  | b :: as, t :: ts => by
    rw [ownArgs_cons]
    split
    · exact (ownArgs_sublist as ts).cons_cons b
    · exact (ownArgs_sublist as ts).cons b

theorem ownArgs_mem {α : Type} {a : α} {as : List α} {ts : List TyId} (h : a ∈ p.ownArgs as ts) :
    a ∈ as := (ownArgs_sublist as ts).subset h

theorem ownArgs_nil {α : Type} : ∀ {as : List α} {ts : List TyId}, (∀ t ∈ ts, p.owns t = false) → p.ownArgs as ts = []
  | [], _, _ | _ :: _, [], _ => by simp [Program.ownArgs]
  | a :: as, t :: ts, h => by
    rw [ownArgs_cons, h t (by simp), ownArgs_nil fun u hu => h u (by simp [hu])]; rfl

theorem evalAtoms_ownArgs {env : Env} : ∀ {as : List Atom} {vs : List Value} (ts : List TyId),
    evalAtoms env as = some vs → evalAtoms env (p.ownArgs as ts) = some (p.ownArgs vs ts)
  | [], vs, ts, h => by cases h; rfl
  | a :: as, vs, ts, h => by
    simp only [evalAtoms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, ws, hws, rfl⟩ := h
    cases ts with
    | nil => simp [Program.ownArgs, evalAtoms]
    | cons t ts =>
      rw [ownArgs_cons, ownArgs_cons]
      have := evalAtoms_ownArgs ts hws
      cases p.owns t <;> simp [evalAtoms, hv, this]

/-- The parts whose types carry a holding are all that has something to release. -/
theorem ownArgs_tokens (hs : PartFacts p) : ∀ {vs : List Value} {ts : List TyId}, p.hasTys vs ts = true →
    (∀ t ∈ ts, p.lent t = false) → (p.ownArgs vs ts).flatMap Value.tokens = vs.flatMap Value.tokens
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | v :: vs, t :: ts, h, hl => by
    simp only [Program.hasTys, Bool.and_eq_true] at h
    rw [ownArgs_cons, List.flatMap_append, ownArgs_tokens hs h.2 fun u hu => hl u (by simp [hu]), List.flatMap_cons]
    cases ho : p.owns t with
    | true => simp
    | false => rw [tokens_of_free hs h.1 (hl t (by simp)) ho]; rfl

/-- The names of the parts whose types carry a holding hold what those parts have. -/
theorem flat_ownArgs {env : Env} : ∀ {xs : List VarId} {vs : List Value} {ts : List TyId}, vs.length = xs.length →
    (∀ k (h1 : k < xs.length) (h2 : k < vs.length), env.get xs[k] = some vs[k]) →
    flat env (p.ownArgs xs ts) = (p.ownArgs vs ts).flatMap Value.tokens
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _ => by simp [Program.ownArgs, flat]
  | x :: xs, v :: vs, t :: ts, hl, h => by
    have h0 := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at h0
    rw [ownArgs_cons, ownArgs_cons, flat_append, List.flatMap_append, flat_ownArgs (Nat.succ.inj hl) fun k h1 h2 =>
      h (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)]
    cases p.owns t <;> simp [flat, h0]
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by cases hl

/-- What `make` builds has the type it names, and its parts are parts of it. -/
theorem making_ok {t : TyId} {name : String} {vs : List Value} {tag : Option String} {ts : List TyId}
    (h : p.making t name vs.length = some (tag, ts)) (hv : p.hasTys vs ts = true) :
    p.Fits (p.made t tag vs) t ∧ (∀ u ∈ ts, u ∈ (p.kindOf t).parts) ∧ p.lent t = false ∧
      ∀ ec, (p.made t tag vs).inCtx ec = true := by
  unfold Program.making at h
  split at h
  · rename_i hk
    split at h <;> cases h
    cases vs with
    | cons => cases hv
    | nil =>
      refine ⟨fits_plain hk ?_ rfl rfl, by simp, by simp [Program.lent, Program.borrowish, hk], fun _ => ?_⟩ <;>
        simp [Program.made, hk, Value.product, Value.ofKind, Value.inCtx]
  · rename_i us hk
    split at h <;> cases h
    refine ⟨?_, by simp [hk, Kind.parts], by simp [Program.lent, Program.borrowish, hk], fun _ => ?_⟩
    · cases vs with
      | nil => cases ts with
        | nil => exact absurd rfl (kindOf_prod_cons hk)
        | cons => cases hv
      | cons v vs => cases ts with
        | nil => cases hv
        | cons u us =>
          simp only [Program.hasTys, Bool.and_eq_true] at hv
          simp [Program.Fits, Program.made, hk, Value.product, Program.hasTy, Program.deref, hasTyAll_product, hv.1, hv.2]
    · cases vs <;> simp [Program.made, hk, Value.product, Value.inCtx]
  · rename_i w hk
    split at h <;> cases h
    refine ⟨?_, by simp [hk, Kind.parts], by simp [Program.lent, Program.borrowish, hk], fun _ => ?_⟩
    · simpa [Program.Fits, Program.made, hk, Program.hasTy, Program.deref, hasTyEach_product] using hv
    · simp [Program.made, hk, Value.inCtx]
  · rename_i arms hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨tag', _⟩, -, us, hl, rfl, rfl⟩ := h
    refine ⟨?_, fun u hu => ?_, by simp [Program.lent, Program.borrowish, hk], fun _ => rfl⟩
    · simp [Program.Fits, Program.made, Program.hasTy, Program.deref, hk, hl, hasTyAll_product, hv]
    · obtain ⟨a, b, he, -⟩ := List.lookup_eq_some_iff.mp hl
      simp only [hk, Kind.parts, List.mem_flatMap]
      exact ⟨(tag', us), by simp [he], hu⟩
  · cases h

theorem tyIdOf_get (hs : SigmaFacts p) {n : TyNode} (h : p.tyIdOf n ≠ noRef) :
    p.types[(p.tyIdOf n).toNat]? = some n := by
  unfold Program.tyIdOf at *
  cases he : p.types.findIdx? (· == n) with
  | none => simp [he] at h
  | some i =>
    obtain ⟨hi, hn, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp he
    have hi' := Nat.lt_trans hi (Nat.lt_trans hs.types (UInt32.toNat_lt _))
    simp only [Option.map_some, Option.getD_some, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hi',
      Array.getElem?_eq_getElem hi, beq_iff_eq.mp hn]

/-- Reading field `name` of a value of type `t` gives a value of the field's type,
which is a part of `t`. -/
theorem fieldAt_ok {t a : TyId} {name : String} {k : Nat} {v : Value} (h : p.fieldAt t name = some (k, a))
    (hv : p.Fits v t) : a ∈ (p.kindOf t).parts ∧
      ∃ w, v.items[k]? = some w ∧ p.Fits w a := by
  unfold Program.fieldAt at h
  cases hk : p.kindOf t <;> simp only [hk] at h <;> try contradiction
  rename_i ts
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨j, hj, a', ha, rfl, rfl⟩ := h
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have hts := fits_prod hk hv
  have hl' : j < v.items.length := by rw [hasTys_length hts]; exact hl
  exact ⟨by simp [Kind.parts], v.items[j], List.getElem?_eq_getElem hl',
    hasTys_get hts j hl' hl⟩

/-- A part that is only lent: a borrow of it where its type carries a holding. -/
theorem fits_lentTy (hs : SigmaFacts p) {a : TyId} {v : Value} (hsub : p.subsetTy (p.lentTy a) = true)
    (hv : p.Fits v a) : p.Fits v (p.lentTy a) := by
  unfold Program.lentTy at hsub ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at hsub
    have hk : p.kindOf (p.tyIdOf (.borrow a)) = .ref a := by
      rw [Program.kindOf, tyIdOf_get hs (subsetTy_ne_noRef hs.types hsub)]
    have hd : p.deref a = a := deref_self fun c => by
      constructor <;> intro hc <;>
        · rw [owns_of_no_parts (by rw [hc]; rfl)] at h
          simp [Program.ownLeaf, hc] at h
    rwa [Program.Fits, hasTy_ref (.inl hk) hd]
  · exact hv

/-- A type that a `case` opens without taking its holding is a borrow. -/
theorem opened_lent {t u : TyId} {arms : List (String × List TyId)} (h : p.opened t = (u, false))
    (ha : p.armsOf u = some arms) : p.borrowish t = true := by
  unfold Program.opened at h
  split at h
  · rename_i a hk; simp [Program.borrowish, hk]
  · simp only [Prod.mk.injEq, Bool.not_eq_false'] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Program.lent, Bool.or_eq_true] at h
    refine h.resolve_right fun h => ?_
    split at h
    · rename_i c hk; simp [Program.armsOf, hk] at ha
    · cases h

/-- The value that a `case` takes apart. Its parts take over the holding only
where the value is no borrow and holds none. -/
theorem opened_ok {t u : TyId} {whole : Bool} {v : Value} (h : p.opened t = (u, whole)) (hv : p.Fits v t) :
    p.Fits v u ∧ (whole = true → u = t ∧ p.lent t = false) := by
  unfold Program.opened at h
  split at h <;> cases h
  · rename_i hk
    exact ⟨fits_of_ref (.inl hk) hv, fun h => by cases h⟩
  · exact ⟨hv, fun h => ⟨rfl, by simpa using h⟩⟩

/-- What a part has to release, the whole has. -/
theorem items_tokens {v w : Value} {k : Nat} (h : v.items[k]? = some w) : w.tokens ⊆ v.tokens := by
  induction v generalizing k with
  | pair a b _ ih =>
    cases k with
    | zero =>
      simp only [Value.items, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; exact List.subset_append_left ..
    | succ k =>
      simp only [Value.items, List.getElem?_cons_succ] at h
      exact (ih h).trans (List.subset_append_right ..)
  | _ => simp [Value.items] at h

theorem fieldAt_prod {t : TyId} {name : String} {r : Nat × TyId} (h : p.fieldAt t name = some r) :
    ∃ ts, p.kindOf t = .prod ts := by
  unfold Program.fieldAt at h
  cases hk : p.kindOf t <;> simp only [hk] at h <;> try contradiction
  exact ⟨_, rfl⟩

/-- What a part is lent as is no context and no `Unowned`. -/
theorem lentTy_kind (hs : SigmaFacts p) {t a : TyId} (ha : a ∈ (p.kindOf t).parts) :
    p.kindOf (p.lentTy a) ≠ .ctx ∧ ∀ c, p.kindOf (p.lentTy a) ≠ .unowned c := by
  unfold Program.lentTy
  split
  · by_cases hn : p.tyIdOf (.borrow a) = noRef
    · rw [hn, kindOf_noRef hs.types]; exact ⟨by simp, by simp⟩
    · rw [Program.kindOf, tyIdOf_get hs hn]; exact ⟨by simp, by simp⟩
  · have := hs.parts.ok t a ha
    constructor
    · intro h; simp [Program.partOk, h] at this
    · intro c h; simp [Program.partOk, h] at this

/-! ## Uses -/

theorem live_iff {cx : Ctx} {S : List VarId} {x : VarId} (h : cx.live S (.var x) = true) :
    (cx.p.owns (cx.varTy x) = true → x ∈ S) ∧ ∀ z, cx.lender x = some (.held z) → z ∈ S := by
  simp only [Ctx.live, Ctx.backed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun ho => ?_, fun z hz => ?_⟩
  · rcases h.1 with h | h
    · rw [ho] at h; cases h
    · simpa using h
  · simpa [hz] using h.2

/-- What the check lets a step read, somebody holds: a variable that has not moved,
whose loan counts still. `slots` says whether a loan from a slot will do. -/
theorem Rel.reaches {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) {slots : Bool} {x : VarId} {v : Value}
    (hx : (ctxOf p eid).inScope b i x = true) (hv : fr.env.get x = some v)
    (hl : (ctxOf p eid).live S (.var x) = true)
    (hs : (ctxOf p eid).stable (.var x) = true ∨ slots = true ∧ (ctxOf p eid).fresh b i (.var x) = true) :
    fr.reaches slots v = true := by
  obtain ⟨own, lender⟩ := live_iff hl
  obtain ⟨u, hu, hut⟩ := hrel.env x hx
  obtain rfl : v = u := Option.some.inj (hv.symm.trans hu)
  -- What a variable named by `S` has to release, the frame holds.
  have held : ∀ y ∈ S, ∀ w, fr.env.get y = some w → w.tokens ⊆ fr.held := fun y hy w hw t ht =>
    hrel.held.mem_iff.mpr (List.mem_flatMap.mpr ⟨y, hy, by simpa [hw] using ht⟩)
  suffices h : ∀ t ∈ v.tokens, t ∈ fr.held ∨ t ∈ fr.lent ∨ slots = true ∧ t ∈ fr.loans by
    simp only [Frame.reaches, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    intro t ht
    rcases h t ht with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  intro t ht
  cases ho : p.owns ((ctxOf p eid).varTy x) with
  | true => exact .inl (held x (own ho) v hv ht)
  | false =>
  cases hle : p.lent ((ctxOf p eid).varTy x) with
  | false => rw [tokens_of_free G.sigma.parts hut hle ho] at ht; cases ht
  | true =>
  have B := hrel.loans x v hx hv
  cases hb : p.borrowish ((ctxOf p eid).varTy x) with
  | false =>
    simp only [Program.lent, hb, Bool.false_or] at hle
    split at hle
    · rename_i c hk; exact .inr (.inl (B.unowned c hk ht))
    · cases hle
  | true =>
    rcases B.rests hb with h | h
    · rw [h] at ht; cases ht
    · match hl : (ctxOf p eid).lender x, h with
      | some .caller, h => exact .inr (.inl (h ht))
      | some (.held z), h =>
        have hz := lender z hl
        obtain ⟨w, hw, -⟩ := hrel.env z (hrel.scope z hz)
        rcases List.mem_append.mp (h.2 (hrel.scope z hz) w hw ht) with h | h
        · exact .inl (held z hz w hw h)
        · exact .inr (.inl h)
      | some .slot, h =>
        rcases hs with hs | ⟨h1, h2⟩
        · rw [not_stable hl] at hs; cases hs
        · rcases List.mem_append.mp (h h2 ht) with h | h
          · exact .inr (.inr ⟨h1, h⟩)
          · exact .inr (.inl h)

theorem Rel.lends {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) {slots : Bool} {args : Array Atom} {vs : List Value}
    (hvs : evalAtoms fr.env args.toList = some vs) {pos : List Nat}
    (h : ∀ j ∈ pos, ∀ x, args[j]? = some (.var x) → (ctxOf p eid).inScope b i x = true ∧
      (ctxOf p eid).live S (.var x) = true ∧
      ((ctxOf p eid).stable (.var x) = true ∨ slots = true ∧ (ctxOf p eid).fresh b i (.var x) = true)) :
    fr.lends slots args vs pos = true := by
  refine List.all_eq_true.mpr fun j hj => ?_
  split
  · rename_i x v ha hv
    obtain ⟨h1, h2, h3⟩ := h j hj x ha
    obtain ⟨hj1, ha⟩ := Array.getElem?_eq_some_iff.mp ha
    obtain ⟨hj2, hv⟩ := List.getElem?_eq_some_iff.mp hv
    have := (evalAtoms_spec hvs).2 j (by simpa using hj1) hj2
    rw [Array.getElem_toList, ha, hv] at this
    exact hrel.reaches G h1 this h2 h3
  · rfl

theorem lendOk_scope {cx : Ctx} {b i : Nat} {x : VarId} {t : TyId} {slot : Bool}
    (h : cx.lendOk b i (.var x) t slot = true) : cx.inScope b i x = true := by
  simp only [Ctx.lendOk, Bool.and_eq_true] at h; exact h.1

theorem inputOk_scope {cx : Ctx} {b i : Nat} {x : VarId} {t : TyId} (h : cx.inputOk b i (.var x) t = true) :
    cx.inScope b i x = true := by
  unfold Ctx.inputOk at h
  split at h
  · exact lendOk_scope h
  · simp only [Ctx.atomOk, Array.find?_empty, Bool.and_eq_true] at h; exact h.1

theorem operands_lent {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) {w : Where} {name : String} {args : Array Atom}
    {tys : Array TyId} {slot : Bool} (h : operandsOk (ctxOf p eid) b i S w name args tys slot = .ok ()) {vs : List Value}
    (hvs : evalAtoms fr.env args.toList = some vs) : fr.lends true args vs (List.range args.size) = true := by
  refine hrel.lends G hvs fun j hj x hx => ?_
  have := forIdx_ok h j (List.mem_range.mp hj)
  simp only [hx, Option.getD_some, Except.bind_unit_ok, req_ok, Bool.and_eq_true] at this
  exact ⟨lendOk_scope this.1, this.2.1, .inr ⟨rfl, this.2.2⟩⟩

theorem checkOk_reaches {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) {f : Fact} (h : (ctxOf p eid).checkOk b i S f = true) :
    f.reaches fr = true := by
  have arg : ∀ a ∈ f.args.toList, ∃ k, (ctxOf p eid).cargOk b i S k a = true := by
    intro a ha
    unfold Ctx.checkOk at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact ⟨_, Array.all_eq_true_iff_forall_mem.mp h.2 a (Array.mem_def.mpr ha)⟩
    · split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        have hj' : j < f.args.size := by simpa using hj
        have := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj')
        rw [Array.getElem?_eq_getElem hj', Option.getD_some] at this
        exact ⟨_, by simpa using this⟩
      · cases h
  refine List.all_eq_true.mpr fun a ha => ?_
  obtain ⟨k, hk⟩ := arg a ha
  cases a with
  | read s ts ls =>
    simp only [Ctx.cargOk] at hk
    split at hk
    · simp only [Bool.and_eq_true] at hk
      refine List.all_eq_true.mpr fun l hl => ?_
      cases l with
      | lit _ => rfl
      | var x =>
        obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hl
        have hj' : j < ls.size := by simpa using hj
        have := List.all_eq_true.mp hk.2 j (List.mem_range.mpr hj')
        rw [Array.getElem?_eq_getElem hj', Option.getD_some, show ls[j] = .var x by simpa using he] at this
        simp only [Bool.and_eq_true, Bool.or_eq_true] at this
        have scope : (ctxOf p eid).inScope b i x = true := this.1.1.elim lendOk_scope (·.1)
        obtain ⟨v, hv, -⟩ := hrel.env x scope
        simp only [hv, Option.all_some]
        exact hrel.reaches G scope hv this.1.2 (.inr ⟨rfl, this.2⟩)
    · cases hk
  | _ => rfl

/-- What a pure statement makes of `z` and lends, a part or the whole of it, rests on
what `z` does: on its holding, or on what lends it. -/
theorem Rel.derived {eid : Nat} (G : Good p eid) {b i : Nat} {S : List VarId} {fr : Frame}
    (hrel : Rel p ec store (ctxOf p eid) b i S fr) {x z : VarId} {s : Stmt} {v w : Value} {ok : Prop} {env' : Env}
    (hsite : siteOf (ctxOf p eid).ds x = .stmt b i)
    (hsi : ((ctxOf p eid).e.blocks[b]?).bind (·.stmts[i]?) = some s) (hsrc : s.source = some z)
    (hz : (ctxOf p eid).inScope b i z = true) (hv : fr.env.get z = some v) (hw : w.tokens ⊆ v.tokens)
    (hf : (ctxOf p eid).fresh b i (.var z) = true)
    (hstat : p.lent ((ctxOf p eid).varTy x) = true →
      p.owns ((ctxOf p eid).varTy z) = true ∨ (ctxOf p eid).lender x = (ctxOf p eid).lender z)
    (hk : ∀ c, p.kindOf ((ctxOf p eid).varTy x) ≠ .unowned c) (hc : p.kindOf ((ctxOf p eid).varTy x) ≠ .ctx)
    (hzu : p.borrowish ((ctxOf p eid).varTy x) = true → ∀ c, p.kindOf ((ctxOf p eid).varTy z) ≠ .unowned c)
    (henv : env' = Env.bind fr.env [x] [w]) :
    Backing (ctxOf p eid) b (i + 1) env' fr.lent fr.loans ok ((ctxOf p eid).varTy x) ((ctxOf p eid).lender x) w := by
  refine ⟨fun c h => absurd h (hk c), fun h => absurd h hc, fun hb => ?_⟩
  have keep : ∀ y, (ctxOf p eid).inScope b i y = true → env'.get y = fr.env.get y := by
    intro y hy
    rw [henv, Env.bind_one]
    apply Env.get_set_ne
    rintro rfl
    rw [not_inScope_stmt hsite] at hy; cases hy
  have hl := borrowish_lent (show p.borrowish _ = true from hb)
  cases ho : p.owns ((ctxOf p eid).varTy z) with
  | true =>
    rw [lender_held (z := z) hsite hl ho (by rw [hsi]; exact hsrc)]
    refine .inr ⟨.of_scope (inScope_mono hz), fun _ u hu => ?_⟩
    · obtain rfl : u = v := Option.some.inj (hu.symm.trans ((keep z hz).trans hv))
      exact hw.trans (List.subset_append_left ..)
  | false =>
    rw [(hstat hl).resolve_left (by rw [ho]; simp)]
    cases hle : p.lent ((ctxOf p eid).varTy z) with
    | false =>
      obtain ⟨u, hu, hut⟩ := hrel.env z hz
      obtain rfl : v = u := Option.some.inj (hv.symm.trans hu)
      exact .inl (subset_nil (tokens_of_free G.sigma.parts hut hle ho ▸ hw))
    | true =>
      have hbz : p.borrowish ((ctxOf p eid).varTy z) = true := by
        simp only [Program.lent, Bool.or_eq_true] at hle
        refine hle.resolve_right fun h => ?_
        split at h
        · rename_i c hc; exact hzu hb c hc
        · cases h
      exact (((hrel.loans z v hz hv).rests hbz).sub hw).step (List.Subset.refl _)
        (fun _ _ => ⟨hf, List.Subset.refl _⟩) keep

theorem Kind.scalar_facts {k : Kind} (h : k.isScalar = true) :
    k.isLeaf = true ∧ k.isCls = false ∧ k ≠ .ctx ∧ (∀ a, k ≠ .ref a) ∧ (∀ a, k ≠ .opt a) ∧ ∀ a, k ≠ .unowned a := by
  cases k <;> simp_all [Kind.isScalar, Kind.isLeaf, Kind.isCls]

/-- A listed primitive gives a value of its result's kind: its meaning does on operands of
its kinds, and the host does on any. -/
theorem rowVal_ok {q : PrimDecl} {vs : List Value} (hs : (p.kindOf q.result).isScalar = true)
    (h : p.FitsList vs q.params.toList) :
    ∃ v, p.rowVal q vs = some v ∧ v.ofKind (p.kindOf q.result) = true := by
  have host : (hostVal (p.kindOf q.result) q vs).ofKind (p.kindOf q.result) = true := (hostFn _ q vs).2 hs
  simp only [Program.rowVal]
  split
  · rename_i hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    split
    · refine ⟨_, rfl, ?_⟩
      cases p.enumNumber _ _ with
      | none => exact host
      | some n => rw [hn.2]; rfl
    · exact ⟨_, rfl, host⟩
  split
  · rename_i f hf
    have hk := (Option.filter_eq_some_iff.mp hf).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    have leaves := f.leaves
    rw [hk.1, List.all_map, List.all_eq_true] at leaves
    rw [← hk.2]
    apply f.ok
    rw [hk.1]
    refine Value.hasKinds_of_get (by simp [h.1]) fun j h1 h2 => ?_
    have h2 : j < q.params.toList.length := by simpa using h2
    rw [List.getElem_map]
    exact ofKind_of_fits rfl (leaves _ (List.getElem_mem h2)) (h.2 j h1 h2)
  · exact ⟨_, rfl, host⟩

theorem rowAt_mem {r : UInt32} {q : PrimDecl} (h : p.rowAt r = some q) : q ∈ p.prims := by
  unfold Program.rowAt at h
  split at h
  · cases h
  · exact Array.mem_of_getElem? h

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
    obtain ⟨hsub, hstat₀, hchk⟩ := hchk
    have hstat : ∀ z, args = #[.var z] → p.lent ((ctxOf p fr.entry).varTy x) = true →
        p.owns ((ctxOf p fr.entry).varTy z) = true ∨ (ctxOf p fr.entry).lender x = (ctxOf p fr.entry).lender z := by
      rintro z rfl hl
      rw [hty] at hl
      simpa [hcx, hl] using hstat₀
    clear hstat₀
    split at hchk
    · -- A primitive that the program lists reads its operands.
      rename_i q hrow
      rw [hcx] at hrow
      simp only [Except.bind_unit_ok, req_ok, beq_iff_eq, Except.pure_ok_iff] at hchk
      obtain ⟨-, hlen, hargs, hpre, rfl, rfl⟩ := hchk
      obtain ⟨vs, hvs, hfits⟩ := operands_eval hcx hrel.env hlen hargs
      have hs := G.sigma.prims q (rowAt_mem hrow)
      obtain ⟨v, hv, hvk⟩ := rowVal_ok hs hfits
      obtain ⟨leaf, noCls, noCtx, noRef, noOpt, noUnowned⟩ := Kind.scalar_facts hs
      have hpres := pres_hold hpre hrel.facts hvs
      have hdead := operands_lent G hrel hargs hvs
      refine ⟨{ fr with env := Env.bind fr.env [x] [v] }, st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ (Value.inCtx_of_kind hvk noCtx ec) (.inl rfl)
          (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _)
          (.plain ?_ fun _ h => absurd (by rw [← hty]; exact h) noCtx), hstore⟩
      · simp only [execStmt, hvs, hrow, hpres, hdead, hv, Bool.not_true, Bool.false_eq_true, ite_false]
      · rw [hty]; exact fits_plain rfl hvk leaf noCls
      · rw [ctxOf_p, hty]
        unfold Program.lent Program.borrowish
        split <;> split <;> simp_all
    rename_i hnr
    replace hnr : p.rowAt op.ref = none := by
      rw [hcx] at hnr
      cases h : p.rowAt op.ref with
      | none => rfl
      | some q => exact absurd h (hnr q)
    split at hchk
    · -- A field: a part of the value, which stays held where it is.
      rename_i t htarg
      rw [hcx] at hchk
      cases hf : p.fieldAt t op.name with
      | none => simp [hf] at hchk
      | some ka =>
        obtain ⟨k, a⟩ := ka
        simp only [hf, Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq, Except.pure_ok_iff] at hchk
        obtain ⟨⟨⟨⟨-, h1⟩, harg⟩, rfl⟩, ⟨-, hfr⟩, rfl⟩ := hchk
        obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
        cases arg with
        | lit _ => simp at harg
        | var z =>
          simp only [Array.getElem?_singleton, Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            ite_true, Ctx.kind, hcx] at harg
          obtain ⟨v, hv, hvt⟩ := hrel.env z harg.1
          have hvt : p.Fits v t := harg.2.elim (fun e => e ▸ hvt) fun e => fits_of_ref (.inl e) hvt
          obtain ⟨hpart, w, hw, hwt⟩ := fieldAt_ok hf hvt
          have hctx : p.kindOf a ≠ .ctx := fun hc => by
            have := G.sigma.parts.ok t a hpart; simp [Program.partOk, hc] at this
          refine ⟨{ fr with env := Env.bind fr.env [x] [w] }, st.store, ?_, rfl, rfl, rfl,
            rel_define_preserving G hrel hsite ?_ (G.sigma.inCtx hwt hctx ec) (.inl rfl)
              (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _)
              (hrel.derived G hsite hsi rfl harg.1 hv (items_tokens hw) hfr (hstat z rfl)
                (by rw [hty]; exact (lentTy_kind G.sigma hpart).2) (by rw [hty]; exact (lentTy_kind G.sigma hpart).1)
                (fun _ c hc => by
                  obtain ⟨ts, hp⟩ := fieldAt_prod hf
                  rcases harg.2 with e | e
                  · rw [e, hp] at hc; cases hc
                  · rw [e] at hc; cases hc) rfl), hstore⟩
          · simp [execStmt, hnr, evalAtoms, evalAtom, hv, htarg, hf, hw]
          · rw [hty]; exact fits_lentTy G.sigma (by rw [← hcx]; exact hsub) hwt
    rename_i hnt
    replace hnt : op.args[0]? = none := by cases h : op.args[0]? with | none => rfl | some t => exact absurd h (hnt t)
    split at hchk
    · -- `make`: what the parts have to release goes over to the value.
      rename_i tag ts hm
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨-, hlen⟩, hargs, hchk⟩ := hchk
      rw [hcx] at hm hchk
      obtain ⟨vs, hvs, hfl⟩ := atoms_eval_of_typed (p := p) (ts := ts.toArray) (by simpa using hlen) fun j hj => by
        have := forIdx_ok hargs j hj
        simp only [req_ok] at this
        simpa [List.getD_eq_getElem?_getD] using atomOk_eval_here hcx hrel.env this
      have hv : p.hasTys vs ts = true := hasTys_of_fitsList (by simpa using hfl)
      rw [← Array.length_toList, ← (evalAtoms_spec hvs).1] at hm
      obtain ⟨hfit, hparts, hl, hctx⟩ := making_ok hm hv
      have hplain : ∀ u ∈ ts, p.lent u = false := fun u hu => G.sigma.parts.plain (hparts u hu) hl
      split at hchk
      · rename_i S1 htk
        obtain ⟨h1, he1, hp1, hsub1⟩ := takeAll_spec (env := fr.env) hrel.held htk (evalAtoms_ownArgs ts hvs)
        rw [ownArgs_tokens G.sigma.parts hv hplain] at he1
        have hx : x.toNat < fr.env.size := by
          rw [hxsize]; exact site_lt G.entry.back (by rw [hsite]; simp)
        have hflat : flat (Env.bind fr.env [x] [p.made ty tag vs]) S1 = flat fr.env S1 := by
          apply flat_congr; intro y hy
          rw [Env.bind_one]; apply Env.get_set_ne
          intro e; subst e
          have := hrel.scope y (hsub1 y hy)
          rw [not_inScope_stmt hsite] at this; cases this
        refine ⟨{ fr with env := Env.bind fr.env [x] [p.made ty tag vs], held := h1 ++ (p.made ty tag vs).tokens },
          st.store, ?_, rfl, rfl, rfl, rel_define G hrel hsite (by rw [hty]; exact hfit) (hctx ec) ?_ ?_
            (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _)
            (.plain (by rw [hty]; exact hl) fun j _ e => by have := hctx .sync; rw [e] at this; cases this), hstore⟩
        · simp only [execStmt, hnr, hnt, hvs, hm]; simp [hasTys_length hv, he1]
        · intro y hy
          cases hchk
          split at hy
          · rcases List.mem_append.mp hy with h | h
            · exact .inl (hsub1 y h)
            · exact .inr (List.mem_singleton.mp h)
          · exact .inl (hsub1 y hy)
        · cases hchk
          cases ho : p.owns ty with
          | true =>
            rw [ite_eq_left rfl, flat_append, hflat]
            simpa [flat, Env.bind_one, Env.get_set_eq hx] using hp1.append_right _
          | false =>
            rw [ite_eq_right (by simp), hflat, tokens_of_free G.sigma.parts hfit hl ho, List.append_nil]
            exact hp1
      · cases hchk
    rename_i hnm
    replace hnm : p.making ty op.name args.size = none := by
      rw [← hcx]
      cases h : (ctxOf p fr.entry).p.making ty op.name args.size with
      | none => rfl
      | some m => exact absurd h (hnm m.1 m.2)
    split at hchk
    · -- `Full(a)`: the holding on `a`, if any, moves to the result.
      rename_i a hk hn
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨h1, h2⟩, hlf, hchk⟩ := hchk
      have hk : p.kindOf ty = .opt a := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨hka, hfull⟩ := opt_payload hk hsub
      obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
      obtain ⟨v, hv, hvt⟩ := atomOk_eval hcx hrel.env ArmOk.empty hka (a := arg) h2
      refine ⟨{ fr with env := Env.bind fr.env [x] [.full v] }, st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ rfl ?_
          (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _) ?_, hstore⟩
      rotate_right
      · -- `Full` of a borrow is as lent as the borrow.
        have ref : p.borrowish ((ctxOf p fr.entry).varTy x) = true → ∃ c, p.kindOf a = .ref c := by
          intro hb
          rcases borrowish_kind hb with ⟨c, hc⟩ | ⟨a', c, ha, hc⟩
          · rw [hty, hk] at hc; cases hc
          · rw [hty, hk] at ha; cases ha; exact ⟨c, hc⟩
        cases arg with
        | lit l =>
          refine ⟨fun c hc => ?_, fun hc => ?_, fun hb => ?_⟩
          · rw [ctxOf_p, hty, hk] at hc; cases hc
          · rw [ctxOf_p, hty, hk] at hc; cases hc
          · obtain ⟨c, hc⟩ := ref hb
            have : l.fits (p.kindOf a) = true := by simpa [Ctx.atomOk, Ctx.kind, hcx] using h2
            rw [hc] at this; cases l <;> cases this
        | var z =>
          have h2 : (ctxOf p fr.entry).inScope fr.block i z = true ∧ (ctxOf p fr.entry).varTy z = a := by
            simpa [Ctx.atomOk] using h2
          exact hrel.derived G hsite hsi rfl h2.1 hv (List.Subset.refl _) (by simpa using hlf.2) (hstat z rfl)
            (by rw [hty, hk]; simp) (by rw [hty, hk]; simp)
            (fun hb c hc => by obtain ⟨c', h⟩ := ref hb; rw [h2.2, h] at hc; cases hc) rfl
      · rw [hn] at hnm
        simp [execStmt, hnr, evalAtoms, hv, hk, hn, hnt, show p.making ty _ 1 = none from hnm]
      · rw [hty, hfull]; exact hvt
      · cases arg with
        | var z =>
          exact .inr <| .inl ⟨z, (Except.pure_ok_iff.mp hchk).symm, by
            simp [evalAtom] at hv
            simp [hv, Value.tokens]⟩
        | lit _ => exact .inl (Except.pure_ok_iff.mp hchk).symm
    · -- `type()`.
      rename_i hk hn
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, Except.pure_ok_iff, Array.isEmpty_iff] at hchk
      obtain ⟨⟨⟨-, rfl⟩, hd⟩, rfl⟩ := hchk
      have hk : p.kindOf ty = .type := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hcx ▸ hd)
      refine ⟨{ fr with env := Env.bind fr.env [x] [.type (showTy p.types t)] }, st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ rfl (.inl rfl) (valAt_of_not hsi (by simp))
          (List.Subset.refl _) (fun _ => List.Subset.refl _) (.empty rfl (by simp)), hstore⟩
      · rw [hn] at hnm
        simp [execStmt, hnr, evalAtoms, hk, hn, hnt, ht, show p.making ty _ 0 = none from hnm]
      · rw [hty]; exact fits_plain hk rfl rfl rfl
    · -- `Empty()`.
      rename_i a hk hn
      simp only [Except.bind_unit_ok, req_ok, Except.pure_ok_iff, Array.isEmpty_iff] at hchk
      obtain ⟨h1, rfl⟩ := hchk
      subst h1
      have hk : p.kindOf ty = .opt a := by simpa [Ctx.kind, hcx] using hk
      refine ⟨{ fr with env := Env.bind fr.env [x] [.empty] }, st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ rfl ?_ (valAt_of_not hsi (by simp))
          (List.Subset.refl _) (fun _ => List.Subset.refl _) (.empty rfl (by simp)), hstore⟩
      · rw [hn] at hnm
        simp [execStmt, hnr, evalAtoms, hk, hn, hnt, show p.making ty _ 0 = none from hnm]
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
            (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _)
            (.plain (by rw [hty]; exact lent_cls hk) (fun _ h => by rw [ctxOf_p, hty, hk] at h; cases h)), hstore⟩
        · rw [hn] at hnm
          simp [execStmt, hnr, evalAtoms, evalAtom, hv, hk, hn, hnt, show p.making ty _ 1 = none from hnm]
        · rw [hty]; exact fits_view ha ht hr harg.2 (G.sigma.up harg.1.2) hvt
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
        have hva : p.Fits v (p.deref ((ctxOf p fr.entry).varTy z)) := fits_deref (deref_leaf (by rw [ha]; rfl)) hvt
        refine ⟨{ fr with env := Env.bind fr.env [x] [p.viewVal ty v], lent := fr.lent ++ (p.viewVal ty v).tokens },
          st.store, ?_, rfl, rfl, rfl,
          rel_define_preserving G hrel hsite ?_ (by rw [viewVal_inCtx]; exact hrel.context z v hv) (.inl rfl)
            (valAt_of_not hsi (by simp)) (List.subset_append_left ..) (fun _ => List.Subset.refl _)
            ⟨fun _ _ => List.subset_append_right .., fun h => ?_, fun hb => ?_⟩,
          hstore⟩
        rotate_right 2
        · rw [ctxOf_p, hty, hk] at h; cases h
        · rcases borrowish_kind hb with ⟨c, hc⟩ | ⟨a, _, hc, -⟩ <;> · rw [ctxOf_p, hty, hk] at hc; cases hc
        · rw [hn] at hnm
          simp [execStmt, hnr, evalAtoms, evalAtom, hv, hk, hn, hnt, show p.making ty _ 1 = none from hnm]
        · rw [hty]; exact fits_view_unowned hk ha hc hr (G.sigma.unowned _ _ hk) (G.sigma.up harg.2) hva
    · -- A view of what is lent, as the same type under another name.
      rename_i u hk hn
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq, Except.pure_ok_iff] at hchk
      obtain ⟨⟨⟨h1, hbor⟩, harg⟩, ⟨-, hfr⟩, rfl⟩ := hchk
      have hk : p.kindOf ty = .ref u := by simpa [Ctx.kind, hcx] using hk
      obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
      cases arg with
      | lit _ => simp at harg
      | var z =>
        simp only [Array.getElem?_singleton, Option.getD_some, ite_true, Bool.and_eq_true, Ctx.kind, hcx] at harg
        obtain ⟨v, hv, hvt⟩ := hrel.env z harg.1
        obtain ⟨_, e, hd⟩ := isBorrow_ref (p := p) (t := ty) (by simpa [hcx] using hbor)
        obtain rfl := Kind.ref.inj (hk.symm.trans e)
        obtain ⟨a, hsame, hva, hzu⟩ : ∃ a, p.sameLent a u = true ∧ p.Fits v a ∧
            ∀ c, p.kindOf ((ctxOf p fr.entry).varTy z) ≠ .unowned c := by
          have hs := harg.2
          split at hs
          · rename_i w hw
            exact ⟨w, hs, fits_of_ref (.inl hw) hvt, fun c hc => by rw [hw] at hc; cases hc⟩
          · refine ⟨_, hs, hvt, fun c hc => ?_⟩
            rcases (Bool.or_eq_true _ _).mp hs with hs | hs
            · have := (same_simple hs).1
              simp [Program.simple, hc] at this
            · have := (sub_cls (Bool.and_eq_true_iff.mp hs).1).1
              rw [hc] at this; cases this
        refine ⟨{ fr with env := Env.bind fr.env [x] [p.viewVal ty v] }, st.store, ?_, rfl, rfl, rfl,
          rel_define_preserving G hrel hsite ?_ (by rw [viewVal_inCtx]; exact hrel.context z v hv) (.inl rfl)
            (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _)
            (hrel.derived G hsite hsi rfl harg.1 hv (by rw [viewVal_tokens]; exact List.Subset.refl _) (by simpa using hfr)
              (hstat z rfl) (by rw [hty, hk]; simp) (by rw [hty, hk]; simp) (fun _ => hzu) rfl), hstore⟩
        · rw [hn] at hnm
          simp [execStmt, hnr, evalAtoms, evalAtom, hv, hk, hn, hnt, show p.making ty _ 1 = none from hnm]
        · rw [hty]; exact fits_lent G.sigma hk hd hsame hva
    · -- A view as the same type under another name: the holding moves.
      rename_i hn _ _ _
      simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨h1, harg⟩, -, hchk⟩ := hchk
      obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
      cases arg with
      | lit _ => simp at harg
      | var z =>
        simp only [Array.getElem?_singleton, Option.getD_some, ite_true, Bool.and_eq_true, hcx] at harg hchk
        obtain ⟨v, hv, hvt⟩ := hrel.env z harg.1
        have hs := (same_simple harg.2).2
        have hvw : p.viewVal ty v = v := viewVal_same (by rw [simple_deref hs]; exact harg.2)
        refine ⟨{ fr with env := Env.bind fr.env [x] [p.viewVal ty v] }, st.store, ?_, rfl, rfl, rfl,
          rel_define_preserving G hrel hsite ?_ (by rw [hvw]; exact hrel.context z v hv)
            (.inr <| .inl ⟨z, (Except.pure_ok_iff.mp hchk).symm, by simp [hv, hvw]⟩)
            (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _)
            (.plain (by rw [hty]; exact simple_lent hs) (fun _ h => by
              rw [ctxOf_p, hty] at h; simp [Program.simple, h] at hs)), hstore⟩
        · rw [hn] at hnm
          cases kt : p.kindOf ty <;>
            first
            | (simp [Program.simple, kt] at hs; done)
            | simp [execStmt, hnr, evalAtoms, evalAtom, hv, kt, hn, hnt, show p.making ty _ 1 = none from hnm]
        · rw [hvw, hty]; exact fits_same G.sigma.up harg.2 hvt
    · -- `borrow` or a primitive.
      rename_i hnf hne hnv hnu
      split at hchk
      · -- `borrow`: the value itself, lent.
        rename_i hn
        have hn := beq_iff_eq.mp hn
        simp only [Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq, Except.pure_ok_iff] at hchk
        obtain ⟨⟨⟨-, h1⟩, harg⟩, ⟨-, hfr⟩, rfl⟩ := hchk
        obtain ⟨arg, rfl⟩ := Array.size_eq_one_iff.mp h1
        cases arg with
        | lit _ => simp at harg
        | var z =>
          simp only [Array.getElem?_singleton, Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ite_true,
            Ctx.kind, hcx] at harg
          obtain ⟨v, hv, hvt⟩ := hrel.env z harg.1
          -- A borrow of a borrow is the borrow.
          obtain ⟨u, hk, hfit, hzu⟩ : ∃ u, p.kindOf ty = .ref u ∧ p.Fits v ty ∧
              ∀ c, p.kindOf ((ctxOf p fr.entry).varTy z) ≠ .unowned c := by
            rcases harg.2 with hk | ⟨hb, rfl⟩
            · have hb : p.isBorrow ty = true := by simpa [Program.subsetTy, hcx, hk] using hsub
              obtain ⟨_, e, hd⟩ := isBorrow_ref hb
              obtain rfl := Kind.ref.inj (hk.symm.trans e)
              exact ⟨_, hk, by rwa [Program.Fits, hasTy_ref (.inl hk) hd], fun c hc => by
                simp [Program.isBorrow, hk, hc] at hb⟩
            · obtain ⟨u, e, -⟩ := isBorrow_ref hb
              exact ⟨u, e, hvt, fun c hc => by rw [e] at hc; cases hc⟩
          refine ⟨{ fr with env := Env.bind fr.env [x] [v] }, st.store, ?_, rfl, rfl, rfl,
            rel_define_preserving G hrel hsite ?_ (hrel.context z v hv) (.inl rfl) (valAt_of_not hsi (by simp))
              (List.Subset.refl _) (fun _ => List.Subset.refl _)
              (hrel.derived G hsite hsi rfl harg.1 hv (List.Subset.refl _) (by simpa using hfr) (hstat z rfl)
                (by rw [hty, hk]; simp) (by rw [hty, hk]; simp) (fun _ => hzu) rfl), hstore⟩
          · rw [hn] at hnm
            simp [execStmt, hnr, evalAtoms, evalAtom, hv, hk, hn, hnt, show p.making ty _ 1 = none from hnm]
          · rw [hty]; exact hfit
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
            (.inl rfl) (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.Subset.refl _)
            (.plain (by rcases pr.sig_res with hr | hr <;> simp [hty, Program.lent, Program.borrowish, ctxOf_p, hk, hr])
              (fun _ h => by rcases pr.sig_res with hr | hr <;> rw [ctxOf_p, hty, hk, hr] at h <;> cases h)), hstore⟩
        · have hnb : op.name ≠ "borrow" := fun e =>
            ‹¬(op.name == "borrow") = true› (beq_iff_eq.mpr e)
          have hnw : op.name ≠ "view" := ‹op.name = "view" → False›
          have hnm' : p.making ty op.name vs.length = none := by
            rw [(evalAtoms_spec hvs).1, Array.length_toList]; exact hnm
          rcases pr.sig_res with hr | hr <;>
          · rw [hr] at hk
            simp [execStmt, hnr, hnt, hnm', hvs, hk, hpr, hv, hholds, hnb, hnw]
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
      rel_define_preserving G hrel hsite ?_ rfl (.inl rfl) ?_ (List.Subset.refl _) (fun _ => List.Subset.refl _)
        (.empty rfl (by simp [v])), hstore⟩
    · simp only [execStmt, hvars, checkOk_reaches G hrel hf, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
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
      obtain ⟨vs, hvs, -⟩ := operands_eval hcx hrel.env hlen hargs
      have hpres := pres_hold hpre hrel.facts hvs
      generalize hold : (match st.store[(op.ref, vs)]? with
        | some w => Value.full w
        | none => Value.empty) = old
      have hdead := operands_lent G hrel hargs hvs
      refine ⟨{ fr with env := Env.bind fr.env [x] [old], held := fr.held, loans := fr.loans ++ old.tokens },
        st.store, ?_, rfl, rfl, rfl,
        rel_define_preserving G hrel hsite ?_ (by rw [← hold]; split <;> rfl)
          (.inl rfl) (valAt_of_not hsi (by simp)) (List.Subset.refl _) (fun _ => List.subset_append_left ..)
          ⟨fun c hc => ?_, fun hc => ?_, fun hb => ?_⟩,
        hstore⟩
      rotate_right 3
      · rw [ctxOf_p, hty, hr] at hc; cases hc
      · rw [ctxOf_p, hty, hr] at hc; cases hc
      · rw [lender_slot hsite (borrowish_lent hb) (by rw [hsi]; rfl)]
        exact .inr fun _ => (List.subset_append_right ..).trans (List.subset_append_left ..)
      · subst hold; simp only [execStmt, hst, hvs, hpres, hdead, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
      · rw [hty, ← hold]
        split
        · rename_i w hw
          have := hstore _ _ hw
          simp only [hst, Option.map_some, Option.getD_some] at this
          rw [(opt_payload hr hsub).2]
          rcases hkind with href | rfl
          · rwa [Program.Fits, hasTy_ref (.inl href) (deref_plain hsto)]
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
      obtain ⟨vs, hvs, -⟩ := operands_eval hcx hrel.env hlen hargs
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
      have hdead := operands_lent G hrel hargs hvs
      -- What comes out of the slot is the frame's own.
      have hnew : ∀ {b' i' env' lent' loans' ok l}, Backing (ctxOf p fr.entry) b' i' env' lent' loans' ok
          ((ctxOf p fr.entry).varTy x) l old := by
        intro b' i' env' lent' loans' ok l
        refine ⟨fun c hc => ?_, fun hc => ?_, fun hb => ?_⟩
        · rw [ctxOf_p, hty, hk] at hc; cases hc
        · rw [ctxOf_p, hty, hk] at hc; cases hc
        · rcases borrowish_kind hb with ⟨c, hc⟩ | ⟨a, c, ha, hc⟩
          · rw [ctxOf_p, hty, hk] at hc; cases hc
          · rw [ctxOf_p, hty, hk] at ha; cases ha
            rw [ctxOf_p] at hc; simp [Program.plainTy, hc] at hsto
      have hno : ∀ {l : List Value}, NoSwapAt (ctxOf p fr.entry) fr.block i → l ⊆ [] :=
        fun h => absurd hsi (h _ _ _ _ _)
      have hflat_x : flat (Env.bind fr.env [x] [old]) [x] = old.tokens := by
        simp [flat, Env.bind_one, Env.get_set_eq hx]
      cases new with
      | none =>
        simp only [Except.pure_ok_iff] at hchk
        subst hchk
        have hrel := Rel.after_write G hb hrel hst hw (store' := st.store.erase (op.ref, vs))
          (fun k hne => by simp [HashMap.getElem?_erase, beq_iff_eq, show (op.ref, vs) ≠ k from
            fun e => hne (congrArg Prod.fst e)])
        let fr1 : Frame := { fr with env := Env.bind fr.env [x] [old], held := if p.owns sto.content then fr.held ++ old.tokens else fr.held, loans := [] }
        refine ⟨fr1, st.store.erase (op.ref, vs), ?_,
          rfl, rfl, rfl, rel_define G hrel hsite (by rw [hty]; exact hold_ty) hold_ctx ?_ ?_
            (valAt_of_not hsi (by simp)) (List.Subset.refl _) hno hnew, storeOk_erase hstore⟩
        · subst hold; simp only [execStmt, hst, hvs, hpres, hdead, Bool.not_true, Bool.false_eq_true, ite_false, fr1]; rfl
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
        obtain ⟨v, hv, hvt⟩ := atomOk_eval hcx hrel.env ArmOk.empty (subsetTy_of_plain hsto) ha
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
            refine ⟨{ fr with env := Env.bind fr.env [x] [old], held := h1 ++ old.tokens, loans := [] },
              st.store.insert (op.ref, vs) v, ?_, rfl, rfl, rfl,
              rel_define G hrel hsite (by rw [hty]; exact hold_ty) hold_ctx ?_ ?_
                (valAt_of_not hsi (by simp)) (List.Subset.refl _) hno hnew, hstore'⟩
            · subst hold; simp only [execStmt, hst, hvs, hpres, hdead, Bool.not_true, Bool.false_eq_true, ite_false, hv, hown, ite_true, he1]; rfl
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
          refine ⟨{ fr with env := Env.bind fr.env [x] [old], held := fr.held, loans := [] },
            st.store.insert (op.ref, vs) v, ?_, rfl, rfl, rfl,
            rel_define_preserving G hrel hsite (by rw [hty]; exact hold_ty) hold_ctx (.inl rfl)
              (valAt_of_not hsi (by simp)) (List.Subset.refl _) hno hnew, hstore'⟩
          · subst hold; simp [execStmt, hst, hvs, hpres, hdead, hv, hown]; rfl

end CoreK
