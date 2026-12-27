/-
Step 5 of theorem 2: the lowering has a witness (`Lowered`).

The witness takes the generated blocks (`GS.entry`), variable types (`sf.T`)
and recorded configurations (`sf.W`) and supplies the start configuration
from the entry inputs (B1). What remains is that every
recorded block implements its configuration (`Impl`), which is proved of each
`gen` call: from a configuration well formed in its state (`WF`, `CtlOk`), the
code the call returns implements it in every final state that keeps what the
call made (`Keep`) and gives its merge frame's block as the merge's owner makes
it (`Pend`). That is `GenOk`.

A `gen` call only adds to its state (`Reaches`): new variables are numbered by
the count so far (`fresh`), so a new one is none that a well-formed
configuration can still read; it sets only blocks it reserved itself; and a
merge's record, once a path fixed it, stays.
-/
module

public import CoreE.Proof.Output
import all CoreK.Syntax
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-! ## The witness of a final state -/

/-- The Core-K entry `lowerEntry` builds from the final state `s`. -/
@[expose] def GS.entry (cx : LCx) (s : GS) : Entry :=
  { name := cx.e.name, typeParams := #[], inputs := cx.c.inputs, outputs := cx.c.outputs, blocks := s.blocks,
    vars := s.names }

/-- The type of each variable, as `varTyG` reads it. -/
@[expose] def GS.T (s : GS) (x : VarId) : TyId := (s.tys[x.toNat]?).getD noRef

/-- The configuration recorded for each block. -/
@[expose] def GS.W (s : GS) (b : Nat) : Option Cfg := (s.cfgs[b]?).join

/-! ## How the state grows -/

/-- The tables `gen` keeps in step: a type per variable, a merge record and a
configuration slot per block. -/
structure GS.Sized (s : GS) : Prop where
  tys : s.tys.size = s.names.size
  outs : s.outs.size = s.blocks.size
  cfgs : s.cfgs.size = s.blocks.size

/-- A merge record as the first path into the merge fixes it: its carried
variables are distinct and exist in a state with `n` variables, and its
holdings lie at distinct positions among the carried variables, the results
and the hidden held values. -/
structure OutRec.Ok (r : OutRec) (n : Nat) : Prop where
  uses : ∀ v ∈ r.uses, v.toNat < n
  nodup : r.uses.Nodup
  holds : (r.holds.map (·.2)).Nodup
  pos : ∀ li ∈ r.holds, li.2 < r.uses.length + r.tys.length + r.hide.length

/-- The state invariant of `gen`. -/
structure GS.Ok (s : GS) : Prop extends GS.Sized s where
  recs : ∀ (b : Nat) (r : OutRec), s.outs[b]? = some (some r) → r.Ok s.names.size

/-- `s'` has what `s` has of variables and types, and of the merge records
`s` has fixed. -/
structure Grows (s s' : GS) : Prop where
  names : s.names.toList <+: s'.names.toList
  tys : s.tys.toList <+: s'.tys.toList
  blocks : s.blocks.size ≤ s'.blocks.size
  outs : ∀ (b : Nat) (r : OutRec), s.outs[b]? = some (some r) → s'.outs[b]? = some (some r)

/-- `s'` extends `s` as a `gen` call from `s` leaves it: it grows, and the
blocks `s` has, and their configurations, are as they were. -/
structure Reaches (s s' : GS) : Prop extends Grows s s' where
  blocksPre : s.blocks.toList <+: s'.blocks.toList
  cfgsPre : s.cfgs.toList <+: s'.cfgs.toList

/-- Blocks `lo` to `hi` of `s'`, their configurations and merge records, are
those of `s`. -/
@[expose] def Same (lo hi : Nat) (s s' : GS) : Prop :=
  ∀ b, lo ≤ b → b < hi → s'.blocks[b]? = s.blocks[b]? ∧ s'.cfgs[b]? = s.cfgs[b]? ∧ s'.outs[b]? = s.outs[b]?

/-- The final state `sf` keeps what a `gen` call from `s` to `s'` made: it
grows from `s'`, and the blocks the call added are as the call left them. -/
structure Keep (s s' sf : GS) : Prop extends Grows s' sf where
  same : Same s.blocks.size s'.blocks.size s' sf

/-! ## Well-formed configurations -/

/-- The merge blocks a configuration's frames lead to and the blocks of its
joins: the blocks not reserved by a `gen` call from it that its code may
jump to. -/
@[expose] def Cfg.refs (c : Cfg) : List BlockId :=
  c.joins.map (·.block) ++ c.sk.filterMap fun
    | .out b _ => some b
    | _ => none

/-- A configuration `gen` may start from in state `s`: every variable it can
still read, and every one the code after an enclosing `join` reads, exists in
`s` (so a fresh variable is new to it), and so do those its joins were
entered with and carry; its holdings are on distinct variables; and each merge
frame lists distinct variables, for a block already reserved, as does each
join. -/
structure WF (c : Cfg) (s : GS) : Prop where
  kept : ∀ v ∈ c.kept, v.toNat < s.names.size
  joins : ∀ j ∈ c.joins, (∀ v ∈ j.entry, v.2.toNat < s.names.size) ∧ (∀ v ∈ j.uses, v.toNat < s.names.size) ∧
    (∀ v ∈ j.after, v.toNat < s.names.size) ∧ j.block.toNat < s.blocks.size
  held : (c.held.map (·.2)).Nodup
  outs : ∀ b live0, SFrame.out b live0 ∈ c.sk → b.toNat < s.blocks.size ∧
    ∃ vs : List VarId, live0 = vs.map .var ∧ vs.Nodup

/-- What `gen` checked before it reached `c` and does not check again: a
jump's cleanup goes to a join that takes its arguments and leaves exactly the
holdings the join was entered with; an exit's cleanup ends by an exit the
contract declares, with as many values as it gives; the stop self-check reads
the run's context. -/
@[expose] def CtlOk (cx : LCx) (c : Cfg) (s : GS) : Prop :=
  match c.ctl with
  | .clean todo (.jump h as) => ∃ j, c.joins.find? (·.label == h) = some j ∧ VarsTyped s.T as j.params ∧
      (∀ ma ∈ j.modes.zip as, heldVar (c.held.filter (fun p => !todo.contains p.2)) ma.2 = (ma.1 != .none)) ∧
      c.held.filter (fun p => !todo.contains p.2) = arrival j as
  | .clean _ (.exit .ok as _) => (exitOf cx .ok).isSome ∧ as.length = cx.c.outputs.size
  | .clean _ (.exit k as _) => (exitOf cx k).isSome ∧ as.length = 1
  | .plan cv sid _ => planVar cx c = some (cv, sid)
  | _ => True

/-! ## What a `gen` call gives -/

/-- What the block `b` of a merge whose frame lists `live0` is in the final
state `sf` once a path has fixed its record: it takes the results and the
hidden held values as parameters, of the recorded types and new to the
frame's variables, and goes on from configuration `co`, which returns the
results with each holding where the record puts it. -/
@[expose] def MergeOk (cx : LCx) (sf : GS) (b : BlockId) (live0 : List Atom) : Prop :=
  ∀ r, sf.outs[b.toNat]? = some (some r) → ∃ co ps, sf.W b.toNat = some co ∧
    Params (sf.entry cx) sf.T b.toNat ps ∧ ps.map sf.T = r.tys ++ r.hide ∧ ps.Nodup ∧
    (∀ y ∈ ps, y ∉ atomVars live0) ∧ co.ctl = .ret ((ps.take r.tys.length).map .var) ∧
    co.held = mergeHeld r (r.uses ++ ps)

/-- `sf` has the merge blocks `c`'s frames lead to as their owners make them. -/
@[expose] def Pend (cx : LCx) (c : Cfg) (sf : GS) : Prop :=
  ∀ b live0, SFrame.out b live0 ∈ c.sk → MergeOk cx sf b live0

/-- B3: what a `gen` call from `c` gives. Started in a state `s` in order
where `c` is well formed, it leaves a state in order; and in every final
state that keeps what it made and has `c`'s merge block as its owner makes
it, the code it returns implements `c`, and each block it recorded
implements its configuration. -/
@[expose] def GenOk (cx : LCx) (c : Cfg) : Prop :=
  ∀ (s : GS) (ss : List Stmt) (ed : Edge) (s' : GS),
    s.Ok → WF c s → CtlOk cx c s → gen cx c s = .ok ((ss, ed), s') →
    s'.Ok ∧ ∀ sf, Keep s s' sf → Pend cx c sf →
      Impl cx (sf.entry cx) sf.T sf.W c ss ed ∧
      ∀ b co, s.blocks.size ≤ b → s'.cfgs[b]? = some (some co) →
        ∃ blk, s'.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge

/-- The order in which `gen` recurses (its `termination_by`). -/
@[expose] def GenLt (cx : LCx) (c' c : Cfg) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
    (c'.msr, c'.ctl.todo, c'.ctl.rank cx.quiet, c'.ctl.flag) (c.msr, c.ctl.todo, c.ctl.rank cx.quiet, c.ctl.flag)

/-! ## Bookkeeping of a `gen` call (B2) -/

/-- The variables code binds: its statements' results and its arms' payloads. -/
@[expose] def codeBinds (ss : List Stmt) (ed : Edge) : List VarId :=
  ss.map Stmt.dst ++ ed.armBinds.toList.flatMap (·.toList)

/-- Code made by a `gen` call from `c` in state `s`, ending in state `s'`:
the variables `vs` it binds are new since `s`, and its edge goes only to
blocks reserved since `s` or to those `c` refers to. -/
@[expose] def CodeIn (c : Cfg) (s s' : GS) (vs : List VarId) (ed : Edge) : Prop :=
  (∀ v ∈ vs, s.names.size ≤ v.toNat ∧ v.toNat < s'.names.size) ∧
  ∀ t ∈ ed.targets.toList, (s.blocks.size ≤ t.block.toNat ∧ t.block.toNat < s'.blocks.size) ∨ t.block ∈ c.refs

/-! ## Lemmas -/

theorem fresh_ok {hint : String} {ty : TyId} {s s' : GS} {x : VarId} (h : fresh hint ty s = .ok (x, s')) :
    s.names.size < noRef.toNat ∧ x.toNat = s.names.size ∧
    s' = { s with names := s.names.push s!"{hint}_{x}", tys := s.tys.push ty } := by
  by_cases hlt : noRef.toNat ≤ s.names.size + 1
  · simp [fresh, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  · simp [fresh, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
      StateT.pure, Except.bind, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : s.names.size < 4294967296 := by simp [noRef] at hlt; omega
    exact ⟨by omega, by simp [Nat.mod_eq_of_lt hl], rfl⟩

/-- A variable numbered by the count so far is none a well-formed configuration can still read. -/
theorem WF.not_kept {c : Cfg} {s : GS} {x : VarId} (hw : WF c s) (hx : x.toNat = s.names.size) :
    x ∉ c.kept := fun hm => by have := hw.kept x hm; omega

theorem WF.not_live {c : Cfg} {s : GS} {x : VarId} (hw : WF c s) (hx : x.toNat = s.names.size) :
    x ∉ c.live := fun hm => hw.not_kept hx (List.mem_append_left _ hm)

theorem Same.trans {lo hi : Nat} {s1 s2 s3 : GS} (h1 : Same lo hi s1 s2) (h2 : Same lo hi s2 s3) :
    Same lo hi s1 s3 := fun b hl hh => by
  obtain ⟨a1, b1, c1⟩ := h1 b hl hh
  obtain ⟨a2, b2, c2⟩ := h2 b hl hh
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem Same.mono {lo hi lo' hi' : Nat} {s s' : GS} (h : Same lo hi s s') (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    Same lo' hi' s s' := fun b h1 h2 => h b (by omega) (by omega)

theorem Grows.trans {s1 s2 s3 : GS} (h1 : Grows s1 s2) (h2 : Grows s2 s3) : Grows s1 s3 :=
  ⟨h1.names.trans h2.names, h1.tys.trans h2.tys, by have := h1.blocks; have := h2.blocks; omega,
   fun b r h => h2.outs b r (h1.outs b r h)⟩

/-- A call's final state keeps what a call inside it made, when the steps of
the outer call after the inner one leave the inner call's blocks alone. -/
theorem Keep.inner {s s' si si' sf : GS} (hk : Keep s s' sf) (hg : Grows si' s')
    (hsm : Same si.blocks.size si'.blocks.size si' s') (hlo : s.blocks.size ≤ si.blocks.size)
    (hhi : si'.blocks.size ≤ s'.blocks.size) : Keep si si' sf :=
  ⟨hg.trans hk.toGrows, hsm.trans (hk.same.mono hlo hhi)⟩

/-- The type of a variable of `s` in a state that grows from `s`. -/
theorem Grows.T_eq {s s' : GS} (h : Grows s s') (hs : s.Sized) {x : VarId} (hx : x.toNat < s.names.size) :
    s'.T x = s.T x := by
  obtain ⟨l, hl⟩ := h.tys
  have hx' : x.toNat < s.tys.size := by rw [hs.tys]; exact hx
  simp only [GS.T]
  rw [← Array.getElem?_toList, ← Array.getElem?_toList (xs := s.tys), ← hl, List.getElem?_append_left (by simpa using hx')]


theorem WF.mono {c : Cfg} {s s' : GS} (hw : WF c s) (hn : s.names.size ≤ s'.names.size)
    (hb : s.blocks.size ≤ s'.blocks.size) : WF c s' :=
  ⟨fun v hv => by have := hw.kept v hv; omega,
   fun j hj => by
     obtain ⟨h1, h2, h3, h4⟩ := hw.joins j hj
     exact ⟨fun v hv => by have := h1 v hv; omega, fun v hv => by have := h2 v hv; omega,
       fun v hv => by have := h3 v hv; omega, by omega⟩,
   hw.held, fun b l hm => by obtain ⟨h1, h2⟩ := hw.outs b l hm; exact ⟨by omega, h2⟩⟩

/-- A call's arm continues from its configuration with only `runCtx` changed. -/
theorem callArm_eq (cx : LCx) (c : Cfg) (as : List Atom) (ce : Contract) (k : ExitKind) :
    ∃ r, callArm cx c as ce k = { c with runCtx := r } := by
  unfold callArm; split
  · exact ⟨_, rfl⟩
  · exact ⟨c.runCtx, rfl⟩

theorem Grows.names_le {s s' : GS} (h : Grows s s') : s.names.size ≤ s'.names.size := by
  have := h.names.length_le; simpa using this

/-! ## Holdings -/

theorem eq_of_nodup_map {α β : Type} {f : α → β} {p q : α} :
    ∀ {H : List α}, (H.map f).Nodup → p ∈ H → q ∈ H → f p = f q → p = q
  | a :: t, hn, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd (List.mem_map.2 ⟨q, hq', he.symm⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨p, hp', he⟩) hn.1
    · exact eq_of_nodup_map hn.2 hp' hq' he

/-- What is left of `H` once the holdings above level `d` are released is
those at `d` or below, when no variable holds twice. -/
theorem filter_due {H : List (Nat × VarId)} {d : Nat} (hn : (H.map (·.2)).Nodup) :
    H.filter (fun p => !(((H.filter (d < ·.1)).map (·.2)).reverse.contains p.2)) = H.filter (·.1 ≤ d) := by
  apply List.filter_congr
  intro p hp
  by_cases hd : d < p.1
  · have : p.2 ∈ (H.filter (d < ·.1)).map (·.2) := List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using hd⟩, rfl⟩
    simp [this, hd]
  · have : p.2 ∉ (H.filter (d < ·.1)).map (·.2) := by
      intro hm
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
      obtain ⟨hqH, hqd⟩ := List.mem_filter.1 hq
      have hpq : p = q := by
        exact eq_of_nodup_map hn hp hqH hqe.symm
      subst hpq; simp at hqd; omega
    simp [this]; omega

theorem idx_in {x : VarId} {args : List Atom} {ps : List VarId} :
    ∀ {vs : List VarId} {i : Nat}, Atom.var x ∈ vs.map Atom.var → (vs.map Atom.var ++ args).idxOf? (.var x) = some i →
      (vs ++ ps).getD i 0 = x
  | v :: vs, i, hm, hi => by
    simp only [List.map_cons, List.cons_append, List.idxOf?, List.findIdx?_cons] at hi
    by_cases hv : v = x
    · subst hv; simp at hi; subst hi; simp
    · have hne : (Atom.var v == Atom.var x) = false := by simp [hv]
      rw [hne] at hi
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      have hm' : Atom.var x ∈ vs.map Atom.var := by
        simp only [List.map_cons, List.mem_cons, Atom.var.injEq] at hm
        rcases hm with h | h
        · exact absurd h.symm hv
        · exact h
      simpa using idx_in hm' hj

theorem idx_out {x : VarId} {args : List Atom} :
    ∀ {vs : List VarId}, Atom.var x ∉ vs.map Atom.var →
      (vs.map Atom.var ++ args).idxOf? (.var x) = (args.idxOf? (.var x)).map (· + vs.length)
  | [], _ => by simp
  | v :: vs, hm => by
    have hv : v ≠ x := fun h => hm (by simp [h])
    have hm' : Atom.var x ∉ vs.map Atom.var := fun h => hm (List.mem_cons_of_mem _ h)
    have hne : (Atom.var v == Atom.var x) = false := by simp [hv]
    have ih := idx_out (args := args) hm'
    simp only [List.idxOf?] at ih ⊢
    rw [List.map_cons, List.cons_append, List.findIdx?_cons, hne, ih]
    cases List.findIdx? (· == Atom.var x) args <;> simp <;> omega

theorem lookup_idx {a : Atom} : ∀ {args : List Atom} {ps : List VarId} {j : Nat}, ps.length = args.length →
    args.idxOf? a = some j → (args.zip ps).lookup a = ps[j]?
  | b :: args, p :: ps, j, hl, hj => by
    simp only [List.idxOf?, List.findIdx?_cons] at hj
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hb : b = a
    · subst hb; simp at hj; subst hj; simp
    · have hne : (b == a) = false := by simp [hb]
      have hne' : (a == b) = false := by simp [Ne.symm hb]
      rw [hne] at hj
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      simp only [hne']
      simpa using lookup_idx (by simpa using hl) hk

theorem idx_lt {a : Atom} : ∀ {args : List Atom} {j : Nat}, args.idxOf? a = some j → j < args.length
  | b :: args, j, hj => by
    simp only [List.idxOf?, List.findIdx?_cons] at hj
    split at hj
    · simp at hj; subst hj; simp
    · simp only [Option.map_eq_some_iff] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      have := idx_lt (args := args) hk
      simp; omega

theorem lookup_none {a : Atom} : ∀ {args : List Atom} {ps : List VarId}, a ∉ args → (args.zip ps).lookup a = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | b :: args, p :: ps, hm => by
    have hb : (a == b) = false := by simp; exact fun h => hm (h ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.lookup_cons, hb]
    exact lookup_none fun h => hm (List.mem_cons_of_mem _ h)

/-- The holding of `x` at its position: a merge record's holdings, read off
the merge block's parameters, are where the path's holdings move. -/
theorem mergeHeld_eq_outHeld {vs ps : List VarId} {args : List Atom} (tys hide : List TyId)
    (hlen : ps.length = args.length) :
    ∀ {held : List (Nat × VarId)} {holds : List (Nat × Nat)}, holdPositions held (vs.map .var) args = some holds →
      mergeHeld { uses := vs, tys, hide, holds } (vs ++ ps) = outHeld held args ps
  | [], holds, hp => by simp [holdPositions] at hp; subst hp; rfl
  | (l, x) :: held, holds, hp => by
    simp only [holdPositions, List.mapM_cons] at hp
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
    obtain ⟨li, hli, rest, hrest, rfl⟩ := hp
    have ih := mergeHeld_eq_outHeld (vs := vs) tys hide hlen hrest
    simp only [mergeHeld, outHeld, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    split at hli
    · rename_i hc
      simp only [Option.map_eq_some_iff] at hli
      obtain ⟨i, hi, rfl⟩ := hli
      simp only [Prod.mk.injEq, true_and]
      by_cases hin : Atom.var x ∈ vs.map Atom.var
      · have hres : Atom.var x ∉ args := by
          intro hm
          simp [hin] at hc
          exact hc _ hm rfl
        rw [idx_in hin hi, lookup_none hres]; rfl
      · rw [idx_out hin] at hi
        simp only [Option.map_eq_some_iff] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        have hjl : j < ps.length := by rw [hlen]; exact idx_lt hj
        rw [lookup_idx hlen hj]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hjl]
    · simp at hli

end CoreE
