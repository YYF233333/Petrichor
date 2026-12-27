/-
Theorem 2, step 5: what each step of the generator's own does to its state:
numbering new variables (`fresh`), reserving a block (`reserve`, `openBlock`)
and filling it (`setBlock`, `fill`). A proof about `gen` takes these facts from
here instead of unfolding the step.
-/
module

public import CoreE.Proof.GenFresh
import all CoreK.Syntax
import all CoreE.Lower

public section

namespace CoreE
open CoreK

variable {cx : LCx} {c : Cfg} {s t u sf : GS} {hint : String}

theorem same_refl (lo hi : Nat) (s : GS) : Same lo hi s s := fun _ _ _ => ⟨rfl, rfl, rfl⟩

theorem prefix_at {α : Type} {a b : Array α} (hp : a.toList <+: b.toList) {i : Nat} (hi : i < a.size) :
    b[i]? = a[i]? := by
  obtain ⟨r, hr⟩ := hp
  rw [← Array.getElem?_toList, ← hr, List.getElem?_append_left (by simpa using hi), Array.getElem?_toList]

theorem Reaches.same {lo : Nat} (a : Reaches s t) (hs : s.Sized)
    (outs : ∀ i, lo ≤ i → i < s.blocks.size → t.outs[i]? = s.outs[i]?) : Same lo s.blocks.size s t :=
  fun i hl hi => ⟨prefix_at a.blocksPre hi, prefix_at a.cfgsPre (by rwa [hs.cfgs]), outs i hl hi⟩

/-- Above all merge frames a call preserves even the merge records. -/
theorem GenFreshGoal.above (hf : GenFreshGoal) {body : Code} (hs : s.Sized)
    (h : gen cx c s = .ok (body, t)) :
    Reaches s t ∧ ∀ {lo}, (∀ b live, SFrame.out b live ∈ c.sk → b.toNat < lo) → Same lo s.blocks.size s t := by
  obtain ⟨r, _, changed, _⟩ := hf cx c s body.1 body.2 t hs h
  refine ⟨r, fun low => r.same hs ?_⟩
  intro i hl hi
  apply Classical.byContradiction
  intro ne
  obtain ⟨b, live, hm, rfl⟩ := changed i hi ne
  exact Nat.not_lt_of_ge hl (low b live hm)

theorem GS.Ok.cfg_lt (hs : s.Ok) {i : Nat} {co : Option Cfg} (h : s.cfgs[i]? = some co) :
    i < s.blocks.size := by
  rw [← hs.cfgs]
  exact (Array.getElem?_eq_some_iff.mp h).choose

theorem GS.Ok.recorded_of_empty {lo : Nat} (hs : s.Ok)
    (empty : ∀ i, lo ≤ i → i < s.blocks.size → s.cfgs[i]? = some none) : Recorded cx lo s sf := by
  intro i co hi h
  rw [empty i hi (hs.cfg_lt h)] at h
  cases h

theorem GS.Ok.no_records (hs : s.Ok) : Recorded cx s.blocks.size s sf :=
  hs.recorded_of_empty fun _ lo hi => by omega

theorem Recorded.append {lo : Nat} (a : Recorded cx lo s sf) (same : Same lo s.blocks.size s t)
    (b : Recorded cx s.blocks.size t sf) : Recorded cx lo t sf := by
  intro i co hl h
  rcases Nat.lt_or_ge i s.blocks.size with hi | hi
  · exact recorded_at a same hl hi h
  · exact b i co hi h

theorem Grows.wf (g : Grows s t) (hw : WF c s) : WF c t := hw.mono g.names_le g.blocks

theorem Grows.params_eq {xs : List VarId} (g : Grows s t) (hs : s.Sized)
    (bound : ∀ x ∈ xs, x.toNat < s.names.size) :
    xs.map (fun x => (x, s.T x)) = xs.map (fun x => (x, t.T x)) :=
  List.map_congr_left fun x hx => by rw [g.T_eq hs (bound x hx)]

/-! ## New variables -/

/-- `vs` are new variables of types `ts`; nothing else changed from `s` to `t`. -/
structure NewVars (s t : GS) (vs : List VarId) (ts : List TyId) : Prop where
  ok : t.Ok
  grows : Grows s t
  blocks : t.blocks = s.blocks
  cfgs : t.cfgs = s.cfgs
  outs : t.outs = s.outs
  bounds : ∀ v ∈ vs, s.names.size ≤ v.toNat ∧ v.toNat < t.names.size
  nodup : vs.Nodup
  types : vs.map t.T = ts

namespace NewVars

variable {vs ws : List VarId} {ts us : List TyId}

theorem nil (hs : s.Ok) : NewVars s s [] [] :=
  ⟨hs, grows_refl s, rfl, rfl, rfl, by simp, .nil, rfl⟩

theorem append (a : NewVars s t vs ts) (b : NewVars t u ws us) : NewVars s u (vs ++ ws) (ts ++ us) := by
  refine ⟨b.ok, a.grows.trans b.grows, b.blocks.trans a.blocks, b.cfgs.trans a.cfgs,
    b.outs.trans a.outs, ?_, List.nodup_append.mpr ⟨a.nodup, b.nodup, ?_⟩, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact ⟨(a.bounds v h).1, Nat.lt_of_lt_of_le (a.bounds v h).2 b.grows.names_le⟩
    · exact ⟨Nat.le_trans a.grows.names_le (b.bounds v h).1, (b.bounds v h).2⟩
  · rintro v hv _ hw rfl
    exact Nat.not_le_of_lt (a.bounds v hv).2 (b.bounds v hw).1
  · rw [List.map_append, b.types, ← a.types]
    exact congrArg (· ++ us) (List.map_congr_left fun v h => b.grows.T_eq a.ok.toSized (a.bounds v h).2)

theorem length (a : NewVars s t vs ts) : vs.length = ts.length := by rw [← a.types, List.length_map]

theorem size (a : NewVars s t vs ts) : t.blocks.size = s.blocks.size := congrArg Array.size a.blocks

theorem same (a : NewVars s t vs ts) (lo hi : Nat) : Same lo hi s t := fun _ _ _ => by
  simp only [a.blocks, a.cfgs, a.outs, and_self]

theorem not_kept (a : NewVars s t vs ts) (hw : WF c s) : ∀ v ∈ vs, v ∉ c.kept :=
  fun v h hm => Nat.not_lt_of_le (a.bounds v h).1 (hw.kept v hm)

theorem not_live (a : NewVars s t vs ts) (hw : WF c s) : ∀ v ∈ vs, v ∉ c.live :=
  fun v h hm => a.not_kept hw v h (List.mem_append_left _ hm)

/-- The types hold in every later state. -/
theorem types_in (a : NewVars s t vs ts) (g : Grows t sf) : vs.map sf.T = ts := by
  rw [← a.types]
  exact List.map_congr_left fun v h => g.T_eq a.ok.toSized (a.bounds v h).2

theorem type_in {x : VarId} {ty : TyId} (a : NewVars s t [x] [ty]) (g : Grows t sf) : sf.T x = ty :=
  (List.cons.inj (a.types_in g)).1

theorem typed (a : NewVars s t vs ts) (g : Grows t sf) : ∀ vt ∈ vs.zip ts, sf.T vt.1 = vt.2 := by
  rw [← a.types_in g, show vs.zip (vs.map sf.T) = vs.map fun v => (v, sf.T v) by
    simpa using List.zip_map' (l := vs) (f := id) (g := sf.T)]
  intro vt hm
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
  rfl

/-- The merge positions select distinct variables from the old uses and the new parameters. -/
theorem merge_held {r : OutRec} (a : NewVars s t vs (r.tys ++ r.hide)) (hr : r.Ok s.names.size) :
    let held := (mergeHeld r (r.uses ++ vs)).map Prod.snd
    (∀ v ∈ held, v.toNat < t.names.size) ∧ held.Nodup := by
  let xs := r.uses ++ vs
  have nd : xs.Nodup := by
    refine List.nodup_append.mpr ⟨hr.nodup, a.nodup, ?_⟩
    rintro v hv _ hm rfl
    exact Nat.not_le_of_lt (hr.uses v hv) (a.bounds v hm).1
  have pos (p) (hp : p ∈ r.holds) : p.2 < xs.length := by
    simpa [xs, a.length, Nat.add_assoc] using hr.pos p hp
  have get (i) (hi : i < xs.length) : xs.getD i 0 = xs[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  simp only [mergeHeld, List.map_map, Function.comp_def]
  constructor
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    rw [get _ (pos p hp)]
    rcases List.mem_append.mp (List.getElem_mem (pos p hp)) with h | h
    · exact Nat.lt_of_lt_of_le (hr.uses _ h) a.grows.names_le
    · exact (a.bounds _ h).2
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp hr.holds)
    intro p q hp hq ne he
    rw [get _ (pos p hp), get _ (pos q hq)] at he
    exact ne (nd.eq_of_getElem_eq _ _ he)

end NewVars

theorem fresh_new {ty : TyId} {x : VarId} (hs : s.Ok) (h : fresh hint ty s = .ok (x, t)) :
    NewVars s t [x] [ty] := by
  obtain ⟨_, hx, rfl⟩ := fresh_ok h
  refine ⟨⟨⟨by simp [hs.tys], hs.outs, hs.cfgs⟩, fun i r hr => ?_⟩, ⟨by simp, by simp, by simp, fun _ _ h => h⟩,
    rfl, rfl, rfl, by simp [hx], by simp, by simp [GS.T, hx, ← hs.tys]⟩
  have hr' := hs.recs i r hr
  exact { hr' with uses := fun v hv => by simpa using Nat.lt_succ_of_lt (hr'.uses v hv) }

theorem fresh_all {α : Type} {name : α → String} {ty : α → TyId} {xs : List α} {vs : List VarId} (hs : s.Ok)
    (h : xs.mapM (fun x => fresh (name x) (ty x)) s = .ok (vs, t)) : NewVars s t vs (xs.map ty) := by
  induction xs generalizing s vs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact .nil hs
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, u, hv, h⟩ := bind_ok h
    obtain ⟨ws, w, hw, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have a := fresh_new hs hv
    exact a.append (ih a.ok hw)

theorem fresh_types {ts : List TyId} {vs : List VarId} (hs : s.Ok)
    (h : ts.mapM (fresh hint) s = .ok (vs, t)) : NewVars s t vs ts := by
  simpa using fresh_all (name := fun _ => hint) (ty := id) hs h

/-! ## A new block -/

/-- `b` is a new block without code; nothing else changed from `s` to `t`. -/
structure NewBlock (s t : GS) (b : BlockId) : Prop where
  ok : t.Ok
  id : b.toNat = s.blocks.size
  shape : ∃ blk, t = { s with blocks := s.blocks.push blk, outs := s.outs.push none, cfgs := s.cfgs.push none }

namespace NewBlock

variable {b : BlockId}

theorem size (a : NewBlock s t b) : t.blocks.size = s.blocks.size + 1 := by
  obtain ⟨_, rfl⟩ := a.shape; simp

theorem old (a : NewBlock s t b) {i : Nat} (h : i < t.blocks.size) (ne : b.toNat ≠ i) : i < s.blocks.size := by
  rw [a.id] at ne
  rw [a.size] at h
  omega

theorem names (a : NewBlock s t b) : t.names = s.names := by obtain ⟨_, rfl⟩ := a.shape; rfl

theorem tys (a : NewBlock s t b) : t.tys = s.tys := by obtain ⟨_, rfl⟩ := a.shape; rfl

theorem sized (a : NewBlock s t b) : s.Sized := by
  obtain ⟨_, rfl⟩ := a.shape
  exact ⟨a.ok.tys, by simpa using a.ok.outs, by simpa using a.ok.cfgs⟩

theorem same (a : NewBlock s t b) (lo : Nat) : Same lo s.blocks.size s t := by
  have hs := a.sized
  obtain ⟨_, rfl⟩ := a.shape
  intro i _ hi
  simp [Array.getElem?_push, hs.outs, hs.cfgs, Nat.ne_of_lt hi]

theorem grows (a : NewBlock s t b) : Grows s t := by
  have hs := a.sized
  refine ⟨by rw [a.names]; exact List.prefix_rfl, by rw [a.tys]; exact List.prefix_rfl, by simp [a.size], ?_⟩
  intro i r h
  have hi := (Array.getElem?_eq_some_iff.mp h).choose
  rw [hs.outs] at hi
  exact (a.same 0 i (Nat.zero_le _) hi).2.2.trans h

/-- No configuration is recorded for it. -/
theorem empty (a : NewBlock s t b) : t.cfgs[b.toNat]? = some none := by
  have hs := a.sized
  have id := a.id
  obtain ⟨_, rfl⟩ := a.shape
  simp [id, ← hs.cfgs]

theorem lt (a : NewBlock s t b) : b.toNat < t.blocks.size := a.ok.cfg_lt a.empty

theorem empty_in (a : NewBlock s t b) (r : Reaches t u) : u.cfgs[b.toNat]? = some none :=
  (prefix_at r.cfgsPre (by rw [a.ok.cfgs]; exact a.lt)).trans a.empty

end NewBlock

theorem reserve_new {b : BlockId} (hs : s.Ok) (h : reserve hint s = .ok (b, t)) : NewBlock s t b := by
  unfold reserve at h
  obtain ⟨_, _, hget, h⟩ := bind_ok h
  cases hget
  split at h
  · cases h
  next hlt =>
    cases h
    have hl : s.blocks.size < 4294967296 := by simp [noRef] at hlt; omega
    refine ⟨⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, fun i r hr => ?_⟩,
      by simp [Nat.mod_eq_of_lt hl], _, rfl⟩
    rw [Array.getElem?_push] at hr
    split at hr
    · cases hr
    · exact hs.recs i r hr

/-- `openBlock` reserves a block and numbers its payload's variables. -/
theorem WF.passed {c : Cfg} {s : GS} (hw : WF c s) : WF c.passed s :=
  ⟨fun v hv => hw.kept v ((List.mem_append.mp hv).elim (fun h => List.mem_append_left _ (passed_live h)) (List.mem_append_right _)),
    hw.joins, hw.held, hw.outs⟩

structure Opens (s t : GS) (ob : Opened) (ts : List TyId) : Prop where
  mid : ∃ r, NewBlock s r ob.block ∧ NewVars r t ob.payload ts
  params : ob.params = ob.payload.map fun x => (x, t.T x)

namespace Opens

variable {ob : Opened} {ts : List TyId}

/-- The loans of a block's parameters are stated after it is opened. -/
theorem lends (a : Opens s t ob ts) (ls : List Loan) : Opens s t { ob with borrows := ls } ts := ⟨a.mid, a.params⟩

theorem ok (a : Opens s t ob ts) : t.Ok := by obtain ⟨_, _, v⟩ := a.mid; exact v.ok

theorem id (a : Opens s t ob ts) : ob.block.toNat = s.blocks.size := by obtain ⟨_, b, _⟩ := a.mid; exact b.id

theorem size (a : Opens s t ob ts) : t.blocks.size = s.blocks.size + 1 := by
  obtain ⟨_, b, v⟩ := a.mid; exact v.size.trans b.size

theorem grows (a : Opens s t ob ts) : Grows s t := by obtain ⟨_, b, v⟩ := a.mid; exact b.grows.trans v.grows

theorem same (a : Opens s t ob ts) (lo : Nat) : Same lo s.blocks.size s t := by
  obtain ⟨_, b, v⟩ := a.mid; exact (b.same lo).trans (v.same _ _)

theorem empty (a : Opens s t ob ts) : t.cfgs[ob.block.toNat]? = some none := by
  obtain ⟨_, b, v⟩ := a.mid; rw [v.cfgs]; exact b.empty

theorem lt (a : Opens s t ob ts) : ob.block.toNat < t.blocks.size := a.ok.cfg_lt a.empty

theorem bounds (a : Opens s t ob ts) : ∀ v ∈ ob.payload, s.names.size ≤ v.toNat ∧ v.toNat < t.names.size := by
  obtain ⟨_, b, v⟩ := a.mid; rw [← b.names]; exact v.bounds

theorem nodup (a : Opens s t ob ts) : ob.payload.Nodup := by obtain ⟨_, _, v⟩ := a.mid; exact v.nodup

theorem length (a : Opens s t ob ts) : ob.payload.length = ts.length := by obtain ⟨_, _, v⟩ := a.mid; exact v.length

theorem typed (a : Opens s t ob ts) (g : Grows t sf) : ∀ vt ∈ ob.payload.zip ts, sf.T vt.1 = vt.2 := by
  obtain ⟨_, _, v⟩ := a.mid; exact v.typed g

theorem types_in (a : Opens s t ob ts) (g : Grows t sf) : ob.payload.map sf.T = ts := by
  obtain ⟨_, _, v⟩ := a.mid; exact v.types_in g

theorem params_in (a : Opens s t ob ts) (g : Grows t sf) :
    ob.params = ob.payload.map fun x => (x, sf.T x) :=
  a.params.trans (g.params_eq a.ok.toSized fun x hx => (a.bounds x hx).2)

theorem not_live (a : Opens s t ob ts) (hw : WF c s) : ∀ v ∈ ob.payload, v ∉ c.live := by
  obtain ⟨_, b, v⟩ := a.mid; exact v.not_live (b.grows.wf hw)

end Opens

theorem open_new {ob : Opened} {ts : List TyId} (hs : s.Ok) (h : openBlock cx hint c ts s = .ok (ob, t)) :
    Opens s t ob ts := by
  unfold openBlock at h
  obtain ⟨b, r, hb, h⟩ := bind_ok h
  obtain ⟨zs, v, hz, h⟩ := bind_ok h
  have nb := reserve_new hs hb
  have nv := fresh_types nb.ok hz
  cases hr : c.runCtx <;>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.bind, Except.pure, hr, typed_ok, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact ⟨⟨r, nb, nv⟩, rfl⟩

/-- A block without a payload. -/
theorem open_empty {ob : Opened} (hs : s.Ok) (h : openBlock cx hint c [] s = .ok (ob, t)) :
    NewBlock s t ob.block ∧ ob.payload = [] ∧ ob.params = [] := by
  obtain ⟨⟨r, nb, nv⟩, hp⟩ := open_new hs h
  have none : ob.payload = [] := List.length_eq_zero_iff.mp nv.length
  unfold openBlock at h
  obtain ⟨b, r', hb, h⟩ := bind_ok h
  rw [List.mapM_nil] at h
  cases hr : c.runCtx <;> rw [hr] at h <;> cases h <;> exact ⟨reserve_new hs hb, none, by rw [hp, none]; rfl⟩

/-! ## A block's code -/

/-- Block `b` got the code `body` on parameters `ps`; nothing else changed. -/
structure Sets (s t : GS) (b : BlockId) (ps : List (VarId × TyId)) (body : List Stmt × Edge) : Prop where
  ok : t.Ok
  names : t.names = s.names
  tys : t.tys = s.tys
  outs : t.outs = s.outs
  size : t.blocks.size = s.blocks.size
  others : ∀ i, i ≠ b.toNat → t.blocks[i]? = s.blocks[i]?
  code : ∃ blk, t.blocks[b.toNat]? = some blk ∧ blk.params = ps.toArray ∧ blk.stmts.toList = body.1 ∧ blk.edge = body.2

theorem Sets.grows {b : BlockId} {ps : List (VarId × TyId)} {body : List Stmt × Edge} (a : Sets s t b ps body) :
    Grows s t :=
  ⟨by rw [a.names]; exact List.prefix_rfl, by rw [a.tys]; exact List.prefix_rfl, Nat.le_of_eq a.size.symm,
    fun _ _ h => by rwa [a.outs]⟩

theorem Sets.same {b : BlockId} {ps : List (VarId × TyId)} {body : Code} {lo hi : Nat}
    (a : Sets s t b ps body) (cfgs : t.cfgs = s.cfgs) (outside : b.toNat < lo ∨ hi ≤ b.toNat) :
    Same lo hi s t :=
  fun i _ _ => ⟨a.others i (by omega), by rw [cfgs], by rw [a.outs]⟩

theorem set_sets {b : BlockId} {ps : List (VarId × TyId)} {uses : List VarId} {body : List Stmt × Edge}
    {facts : List Fact} {borrows : List Loan} (hs : s.Ok) (hb : b.toNat < s.blocks.size)
    (h : setBlock b ps uses body facts borrows s = .ok ((), t)) : Sets s t b ps body ∧ t.cfgs = s.cfgs := by
  cases h
  exact ⟨⟨⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, hs.recs⟩, rfl, rfl, rfl, by simp,
    fun i hi => by simp [Ne.symm hi], ⟨_, by rw [Array.getElem?_setIfInBounds_self_of_lt hb], rfl, List.toList_toArray, rfl⟩⟩, rfl⟩

/-- `fill` also records the configuration that the code comes from. -/
structure Fills (s t : GS) (ob : Opened) (c : Cfg) (body : List Stmt × Edge) : Prop
    extends Sets s t ob.block ob.params body where
  cfg : t.cfgs[ob.block.toNat]? = some (some c)
  otherCfgs : ∀ i, i ≠ ob.block.toNat → t.cfgs[i]? = s.cfgs[i]?

theorem Fills.other {ob : Opened} {body : List Stmt × Edge} (a : Fills s t ob c body) {i : Nat}
    (h : i ≠ ob.block.toNat) :
    t.blocks[i]? = s.blocks[i]? ∧ t.cfgs[i]? = s.cfgs[i]? ∧ t.outs[i]? = s.outs[i]? :=
  ⟨a.others i h, a.otherCfgs i h, by rw [a.outs]⟩

namespace Fills

variable {ob : Opened} {body : Code} {lo hi : Nat}

theorem before (a : Fills s t ob c body) (id : ob.block.toNat = hi) : Same lo hi s t :=
  fun _ _ h => a.other (Nat.ne_of_lt (id.symm ▸ h))

theorem after (a : Fills s t ob c body) (h : ob.block.toNat < lo) : Same lo s.blocks.size s t :=
  fun _ hl _ => a.other (Nat.ne_of_gt (Nat.lt_of_lt_of_le h hl))

theorem target (a : Fills s t ob c body) {ps : List VarId}
    (kept : sf.blocks[ob.block.toNat]? = t.blocks[ob.block.toNat]? ∧
      sf.cfgs[ob.block.toNat]? = t.cfgs[ob.block.toNat]? ∧ sf.outs[ob.block.toNat]? = t.outs[ob.block.toNat]?)
    (params : ob.params = ps.map fun x => (x, sf.T x)) :
    Params (sf.entry cx) sf.T ob.block.toNat ps ∧ sf.W ob.block.toNat = some c := by
  obtain ⟨blk, hb, hp, _⟩ := a.code
  exact ⟨⟨blk, kept.1.trans hb, by rw [hp, List.toList_toArray, params]⟩,
    by rw [GS.W, kept.2.1, a.cfg]; rfl⟩

/-- Filling the reservation adds its implementation to those of the blocks made by its body. -/
theorem recorded (a : Fills s t ob c body) (id : ob.block.toNat = lo) (size : hi = lo + 1)
    (impl : Implements cx c body sf) (rest : Recorded cx hi s sf) : Recorded cx lo t sf := by
  intro i co hl hc
  by_cases eq : i = ob.block.toNat
  · subst i
    rw [a.cfg] at hc
    cases hc
    obtain ⟨blk, hb, _, stmts, edge⟩ := a.code
    exact ⟨blk, hb, by rw [stmts, edge]; exact impl⟩
  · rw [a.others i eq]
    exact rest i co (by omega) ((a.otherCfgs i eq).symm.trans hc)

end Fills

theorem fill_fills {ob : Opened} {body : List Stmt × Edge} (hs : s.Ok) (hb : ob.block.toNat < s.blocks.size)
    (h : fill ob c body s = .ok ((), t)) : Fills s t ob c body := by
  unfold fill at h
  obtain ⟨_, u, hset, h⟩ := bind_ok h
  obtain ⟨a, hc⟩ := set_sets hs hb hset
  cases h
  exact { ok := ⟨⟨a.ok.tys, a.ok.outs, by simp [a.ok.cfgs]⟩, a.ok.recs⟩
          names := a.names, tys := a.tys, outs := a.outs, size := a.size, others := a.others, code := a.code
          cfg := by simp [hc, hs.cfgs, hb]
          otherCfgs := fun i hi => by simp [hc, Ne.symm hi] }

/-- Joins and merges read the parameter types before generating the body. -/
theorem typed_fill {α : Type} {x y : α} {b : BlockId} {ys uses : List VarId}
    (h : (do
      setBlock b (← typed ys) uses (← gen cx c)
      record b c
      pure x) s = .ok (y, t)) :
    x = y ∧ ∃ body u, gen cx c s = .ok (body, u) ∧
      fill ⟨b, uses, ys.map (fun v => (v, s.T v)), ys, [], []⟩ c body u = .ok ((), t) := by
  obtain ⟨_, _, hp, h⟩ := bind_ok h
  rw [typed_ok] at hp
  cases hp
  obtain ⟨body, u, hg, h⟩ := bind_ok h
  change (fill ⟨b, uses, ys.map (fun v => (v, s.T v)), ys, [], []⟩ c body >>= fun _ => pure x) u = .ok (y, t) at h
  obtain ⟨⟨⟩, _, hf, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨rfl, body, u, hg, hf⟩

end CoreE
