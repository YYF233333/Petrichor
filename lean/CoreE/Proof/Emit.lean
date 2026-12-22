/-
Theorem 2, step 5: what each step of the generator's own does to its state:
numbering new variables (`fresh`), reserving a block (`reserve`, `openBlock`)
and filling it (`setBlock`, `fill`). A proof about `gen` takes these facts from
here instead of unfolding the step.
-/
import CoreE.Proof.GenFresh

namespace CoreE
open CoreK

variable {cx : LCx} {c : Cfg} {s t u sf : GS} {hint : String}

theorem same_refl (lo hi : Nat) (s : GS) : Same lo hi s s := fun _ _ _ => ⟨rfl, rfl, rfl⟩

theorem prefix_at {α : Type} {a b : Array α} (hp : a.toList <+: b.toList) {i : Nat} (hi : i < a.size) :
    b[i]? = a[i]? := by
  obtain ⟨r, hr⟩ := hp
  rw [← Array.getElem?_toList, ← hr, List.getElem?_append_left (by simpa using hi), Array.getElem?_toList]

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

theorem typed (a : NewVars s t vs ts) (g : Grows t sf) : ∀ vt ∈ vs.zip ts, sf.T vt.1 = vt.2 := by
  rw [← a.types_in g, show vs.zip (vs.map sf.T) = vs.map fun v => (v, sf.T v) by
    simpa using List.zip_map' (l := vs) (f := id) (g := sf.T)]
  intro vt hm
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
  rfl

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
structure Opens (s t : GS) (ob : Opened) (ts : List TyId) : Prop where
  mid : ∃ r, NewBlock s r ob.block ∧ NewVars r t ob.payload ts
  params : ob.params = ob.payload.map fun x => (x, t.T x)

namespace Opens

variable {ob : Opened} {ts : List TyId}

theorem ok (a : Opens s t ob ts) : t.Ok := by obtain ⟨_, _, v⟩ := a.mid; exact v.ok

theorem id (a : Opens s t ob ts) : ob.block.toNat = s.blocks.size := by obtain ⟨_, b, _⟩ := a.mid; exact b.id

theorem size (a : Opens s t ob ts) : t.blocks.size = s.blocks.size + 1 := by
  obtain ⟨_, b, v⟩ := a.mid; exact v.size.trans b.size

theorem grows (a : Opens s t ob ts) : Grows s t := by obtain ⟨_, b, v⟩ := a.mid; exact b.grows.trans v.grows

theorem same (a : Opens s t ob ts) (lo : Nat) : Same lo s.blocks.size s t := by
  obtain ⟨_, b, v⟩ := a.mid; exact (b.same lo).trans (v.same _ _)

theorem empty (a : Opens s t ob ts) : t.cfgs[ob.block.toNat]? = some none := by
  obtain ⟨_, b, v⟩ := a.mid; rw [v.cfgs]; exact b.empty

theorem bounds (a : Opens s t ob ts) : ∀ v ∈ ob.payload, s.names.size ≤ v.toNat ∧ v.toNat < t.names.size := by
  obtain ⟨_, b, v⟩ := a.mid; rw [← b.names]; exact v.bounds

theorem nodup (a : Opens s t ob ts) : ob.payload.Nodup := by obtain ⟨_, _, v⟩ := a.mid; exact v.nodup

theorem length (a : Opens s t ob ts) : ob.payload.length = ts.length := by obtain ⟨_, _, v⟩ := a.mid; exact v.length

theorem typed (a : Opens s t ob ts) (g : Grows t sf) : ∀ vt ∈ ob.payload.zip ts, sf.T vt.1 = vt.2 := by
  obtain ⟨_, _, v⟩ := a.mid; exact v.typed g

theorem types_in (a : Opens s t ob ts) (g : Grows t sf) : ob.payload.map sf.T = ts := by
  obtain ⟨_, _, v⟩ := a.mid; exact v.types_in g

theorem not_live (a : Opens s t ob ts) (hw : WF c s) : ∀ v ∈ ob.payload, v ∉ c.live := by
  obtain ⟨_, b, v⟩ := a.mid; exact v.not_live (hw.mono b.grows.names_le b.grows.blocks)

end Opens

theorem open_new {ob : Opened} {ts : List TyId} (hs : s.Ok) (h : openBlock cx hint c ts s = .ok (ob, t)) :
    Opens s t ob ts := by
  unfold openBlock at h
  obtain ⟨b, r, hb, h⟩ := bind_ok h
  obtain ⟨zs, v, hz, h⟩ := bind_ok h
  have nb := reserve_new hs hb
  have nv := fresh_all (name := fun _ => "z") (ty := fun t => t) nb.ok hz
  rw [List.map_id'] at nv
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

theorem set_sets {b : BlockId} {ps : List (VarId × TyId)} {uses : List VarId} {body : List Stmt × Edge}
    {facts : List Fact} (hs : s.Ok) (hb : b.toNat < s.blocks.size)
    (h : setBlock b ps uses body facts s = .ok ((), t)) : Sets s t b ps body ∧ t.cfgs = s.cfgs := by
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

end CoreE
