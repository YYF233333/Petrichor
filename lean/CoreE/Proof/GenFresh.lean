/-
Theorem 2, step 5: a `gen` call only adds to its state (`GenFreshGoal`), and
the form of the induction on `gen` (`GenStep`) with the configurations each
of its cases covers.
-/
module

public import CoreE.Proof.Gen
public import CoreE.Proof.StepStmt
import all CoreK.Syntax
import all CoreK.Check
import all CoreE.Syntax
import all CoreE.Semantics
import all CoreE.Lower

namespace CoreE
open CoreK

public section

/-- Both paths emit the same statement and check chain: an empty chain
leaves the continuation's code and state unchanged. -/
theorem emitStmt_eq (cx : LCx) (c : Cfg) (loc : Loc) (cs : List (Fact × String)) (stmt : Stmt)
    (next : GenM (List Stmt × Edge)) (onError : ∀ r, cx.quiet r = true → GenM (List Stmt × Edge)) :
    emitStmt cx c loc cs stmt next onError = (do
      let (ss, ed) ← next
      let bads ← (← raisers cx cs).mapM fun ⟨(f, r), hq⟩ => do
        let bad ← openBlock cx "bad" c []
        fill bad { c with ctl := .exec (.ask r) loc [.lit (.loc loc)] } (← onError r hq)
        pure (f, bad.block)
      wrapChecks cx c bads [] (stmt :: ss, ed)) := by
  cases cs <;> rfl

/-- A `gen` call only adds to its state. It keeps the variables,
types, blocks and configurations it found and the tables in step; it changes
the merge record only of a block a frame of `c` leads to; every
configuration it records has `c`'s context variable; and the code it
returns and every block it adds bind only new variables and go only to new
blocks or to those `c` refers to. -/
@[expose] def GenFreshGoal : Prop :=
  ∀ (cx : LCx) (c : Cfg) (s : GS) (ss : List Stmt) (ed : Edge) (s' : GS),
    s.Sized → gen cx c s = .ok ((ss, ed), s') →
    Reaches s s' ∧ s'.Sized ∧
    (∀ b, b < s.blocks.size → s'.outs[b]? ≠ s.outs[b]? → ∃ ob live0, SFrame.out ob live0 ∈ c.sk ∧ ob.toNat = b) ∧
    (∀ b co, s.blocks.size ≤ b → s'.cfgs[b]? = some (some co) → co.ctxVar = c.ctxVar) ∧
    CodeIn c s s' (codeBinds ss ed) ed ∧
    ∀ b blk, s.blocks.size ≤ b → s'.blocks[b]? = some blk →
      CodeIn c s s' (blk.params.toList.map (·.1) ++ codeBinds blk.stmts.toList blk.edge) blk.edge

/-- A step of the induction on `gen` (B3): `GenOk` of the configurations `P`
picks, given `GenOk` of every configuration `gen` recurses to from them
(`GenLt`). -/
@[expose] def GenStep (P : Cfg → Prop) : Prop :=
  ∀ (cx : LCx) (c : Cfg), checkSigma cx.sig = .ok () → P c →
    (∀ c', GenLt cx c' c → GenOk cx c') → GenOk cx c

/-- The branches of `gen` that emit nothing and go on from one
configuration (`SStep`): every push, and the pops of a `values`, `let`,
`seq`, `scope`, `op`, `await` or `replace` frame, and of a `jump` or
`return` frame with operands still to evaluate. -/
@[expose] def SilentCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .eval (.atom _), _ | .eval (.values _), _ | .eval (.let_ ..), _ | .eval (.seq ..), _
  | .eval (.scope ..), _ | .eval (.op ..), _ | .eval (.await ..), _ | .eval (.replace ..), _
  | .eval (.jump _ (_ :: _)), _ | .eval (.ret (_ :: _)), _ | .eval (.fail ..), _ => True
  | .ret _, .values .. :: _ | .ret _, .let_ .. :: _ | .ret _, .seq _ :: _ | .ret _, .scope :: _
  | .ret _, .op .. :: _ | .ret _, .await _ :: _ | .ret _, .replace .. :: _
  | .ret _, .jump _ _ (_ :: _) :: _ | .ret _, .ret _ (_ :: _) :: _ => True
  | _, _ => False

/-- The branches that leave for a cleanup or the stop self-check: a
`jump` or `return` whose operands are evaluated, the body's value, and a
`fail` frame. -/
@[expose] def LeaveCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .eval (.jump _ []), _ | .eval (.ret []), _ | .ret _, [] | .ret _, .jump _ _ [] :: _
  | .ret _, .ret _ [] :: _ | .ret _, .fail :: _ => True
  | _, _ => False

/-- A cleanup: a release, or what follows the last one. -/
@[expose] def CleanCfg (c : Cfg) : Prop :=
  match c.ctl with
  | .clean .. => True
  | _ => False

/-- A `case` expression, which reserves its merge block and makes it
from the record its paths fix, and a value falling through to a merge. -/
@[expose] def MergeCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .eval (.case ..), _ | .ret _, .out .. :: _ => True
  | _, _ => False

/-- A value returning to a `case` frame: one block per arm. -/
@[expose] def CasePopCfg (c : Cfg) : Prop :=
  match c.ctl, c.sk with
  | .ret _, .case _ :: _ => True
  | _, _ => False

/-- A `join` expression: a block per definition, then the body, then
the merge block. -/
@[expose] def JoinCfg (c : Cfg) : Prop :=
  match c.ctl with
  | .eval (.join ..) => True
  | _ => False

/-- An op that goes on in the same block: a primitive, listed or not, `Full`,
`Empty`, `view`, `swapIn`, `swapOut`. -/
@[expose] def Op1Cfg (c : Cfg) : Prop :=
  match c.ctl with
  | .exec (.prim _) .. | .exec (.row _) .. | .exec (.rep _) .. | .exec (.full _) .. | .exec (.empty _) .. | .exec (.view _) ..
  | .exec (.make ..) .. | .exec (.field ..) .. | .exec .borrow .. | .exec (.swapIn _) .. | .exec (.swapOut _) .. => True
  | _ => False

/-- An op that ends its block with arms: a slot read, a request, a call. -/
@[expose] def Op2Cfg (c : Cfg) : Prop :=
  match c.ctl with
  | .exec (.load _) .. | .exec (.ask _) .. | .exec (.direct _) .. | .exec (.via _) .. => True
  | _ => False

/-- A wait, and the stop self-check. -/
@[expose] def WaitCfg (c : Cfg) : Prop :=
  match c.ctl with
  | .park .. | .plan .. => True
  | _ => False

section

theorem bind_ok {α β : Type} {m : GenM α} {k : α → GenM β} {s t : GS} {b : β}
    (h : (m >>= k) s = .ok (b, t)) : ∃ a u, m s = .ok (a, u) ∧ k a u = .ok (b, t) := by
  change (m s >>= fun p => k p.1 p.2) = _ at h
  cases he : m s with
  | error e => rw [he] at h; contradiction
  | ok p => rw [he] at h; exact ⟨p.1, p.2, rfl, h⟩

end

section

theorem pure_ok {α : Type} {x y : α} {s s' : GS}
    (h : (pure x : GenM α) s = .ok (y, s')) : x = y ∧ s = s' := by
  exact Prod.mk.inj (Except.ok.inj h)

end

section

variable {cx : LCx} {c : Cfg} {s t : GS} {as : List Atom} {h : Label} {j : JInfo}
  {rest : List (Nat × VarId)}

theorem need_ok {b : Bool} {msg : String} (he : need b msg s = .ok ((), t)) :
    b = true ∧ s = t := by
  unfold need at he
  split at he
  · cases he
    exact ⟨by assumption, rfl⟩
  · cases he

end

section

theorem need_bind_ok {α : Type} {b : Bool} {msg : String} {k : Unit → GenM α} {s t : GS} {x : α}
    (h : (need b msg >>= k) s = .ok (x, t)) : b = true ∧ k () s = .ok (x, t) := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

theorem var_bind_ok {α : Type} {x : VarId} {k : TyId → GenM α} {s : GS} {res : α × GS}
    (h : (varTyG x >>= k) s = .ok res) : k ((s.tys[x.toNat]?).getD noRef) s = .ok res := h

theorem leave_vars (held : List (Nat × VarId)) (d : Nat) (keep : List VarId) :
    (leaveToS held d keep).1.map Prod.snd = held.map Prod.snd := by
  simp only [leaveToS, List.map_map]
  apply List.map_congr_left
  rintro ⟨l, x⟩ _
  simp only [Function.comp]
  split <;> rfl

theorem mem_bindG {gam : Array (Option Atom)} {xs : List EVar} {as : List Atom} {a : Atom}
    (h : some a ∈ bindG gam xs as) : some a ∈ gam ∨ a ∈ as := by
  induction xs generalizing gam as with
  | nil => exact .inl h
  | cons x xs ih =>
    cases as with
    | nil => exact .inl h
    | cons b as =>
      rw [bindG] at h
      rcases ih h with hm | hm
      · obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hm
        rw [Array.getElem?_setIfInBounds] at hi
        split at hi
        · split at hi
          · cases hi; exact .inr (List.mem_cons_self ..)
          · contradiction
        · exact .inl (Array.mem_of_getElem? hi)
      · exact .inr (List.mem_cons_of_mem _ hm)

variable {cx : LCx} {c d : Cfg} {s t u : GS} {P Q : GS → Prop} {slot : Option Nat} {ob : Opened} {hint : String} {ty : TyId} {x : VarId}

variable {q cv : VarId} {l : Loc} {sid : UInt32} {next : SPlanNext}

theorem raiser_ok {k : String} {r : { x : UInt32 // cx.quiet x = true }}
    (h : raiser cx k t = .ok (r, u)) : cx.p.failOf k = some r.val ∧ t = u := by
  unfold raiser at h
  cases e : cx.p.failOf k with
  | none => rw [e] at h; cases h
  | some x =>
    by_cases q : cx.quiet x = true
    · simp only [e, q, ↓reduceDIte] at h
      cases h
      exact ⟨rfl, rfl⟩
    · simp only [e, q] at h
      cases h

end

section

variable {α β : Type} {cx : LCx} {c : Cfg} {s t u : GS}

theorem typed_ok (xs : List VarId) :
    typed xs s = .ok (xs.map (fun x => (x, s.T x)), s) := by
  unfold typed
  induction xs with
  | nil => rw [List.mapM_nil]; rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    change ((do
      let ys ← xs.mapM (fun y => do return (y, ← varTyG y))
      pure ((x, s.T x) :: ys)) : GenM _) s = _
    simp only [bind, StateT.bind] at ih ⊢
    rw [ih]; rfl

end

section

variable {cx : LCx} {c : Cfg} {s t sf : GS} {x : VarId}
  {k : List SFrame} {ps : List VarId} {tys : List TyId}

theorem grows_refl (s : GS) : Grows s s :=
  ⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, fun _ _ h => h⟩

end

end

/- Fix both ends of the outer call. Every intermediate result can then be
   checked against the same range, including code that is stored later. -/

private structure Range where
  root : Cfg
  lo : GS
  hi : GS
  sized : lo.Sized

namespace Range

variable {r : Range} {α β : Type} {P : Prop}

private def below (r : Range) (s : GS) : Prop :=
  s.names.size ≤ r.hi.names.size ∧ s.blocks.size ≤ r.hi.blocks.size

private def newVar (r : Range) (x : VarId) : Prop :=
  r.lo.names.size ≤ x.toNat ∧ x.toNat < r.hi.names.size

private def reserved (r : Range) (b : BlockId) : Prop :=
  r.lo.blocks.size ≤ b.toNat ∧ b.toNat < r.hi.blocks.size

private def target (r : Range) (b : BlockId) : Prop :=
  r.reserved b ∨ b ∈ r.root.refs

/- An old join block may be a jump target. Only a block named by an
   outer out frame may also have its merge record changed. -/

private def out (r : Range) (b : BlockId) : Prop :=
  r.reserved b ∨ ∃ live, SFrame.out b live ∈ r.root.sk

private def scope (r : Range) (c : Cfg) : Prop :=
  c.ctxVar = r.root.ctxVar ∧ (∀ j ∈ c.joins, r.target j.block) ∧
  ∀ b live, SFrame.out b live ∈ c.sk → r.out b

private def body (r : Range) (p : List Stmt × Edge) : Prop :=
  CodeIn r.root r.lo r.hi (codeBinds p.1 p.2) p.2

private def params (r : Range) (ps : List (VarId × TyId)) : Prop :=
  ∀ x ∈ ps, r.newVar x.1

private def opened (r : Range) (ob : Opened) : Prop :=
  r.reserved ob.block ∧ r.params ob.params

private def arm (r : Range) (a : Arm) : Prop :=
  (∀ x ∈ a.binds.toList, r.newVar x) ∧ r.reserved a.target.block

private structure Inv (r : Range) (s : GS) : Prop where
  reach : Reaches r.lo s
  sized : s.Sized
  outs : ∀ b, b < r.lo.blocks.size → s.outs[b]? ≠ r.lo.outs[b]? →
    ∃ ob live, SFrame.out ob live ∈ r.root.sk ∧ ob.toNat = b
  cfgs : ∀ b co, r.lo.blocks.size ≤ b → s.cfgs[b]? = some (some co) → co.ctxVar = r.root.ctxVar
  blocks : ∀ b blk, r.lo.blocks.size ≤ b → s.blocks[b]? = some blk →
    CodeIn r.root r.lo r.hi (blk.params.toList.map (·.1) ++ codeBinds blk.stmts.toList blk.edge) blk.edge

/- The upper bound propagates backwards even when P is false. This lets
   bind recover the bound at the intermediate state before using the
   first action's postcondition to justify the second. -/

private def Spec (r : Range) (P : Prop) (m : GenM α) (Q : α → Prop) : Prop :=
  ∀ ⦃s t a⦄, m s = .ok (a, t) → r.below t → r.below s ∧ (P → r.Inv s → r.Inv t ∧ Q a)

variable {Q : α → Prop} {R : β → Prop} {m : GenM α} {k : α → GenM β}

private theorem bindS (hm : r.Spec P m Q) (hk : ∀ a, r.Spec (P ∧ Q a) (k a) R) :
    r.Spec P (m >>= k) R := by
  intro s t a h ht
  change (m s >>= fun p => k p.1 p.2) = _ at h
  cases he : m s with
  | error e => rw [he] at h; contradiction
  | ok p =>
    obtain ⟨x, u⟩ := p
    rw [he] at h
    obtain ⟨hu, h2⟩ := hk x h ht
    obtain ⟨hs, h1⟩ := hm he hu
    exact ⟨hs, fun hp hi => let ⟨hu', hq⟩ := h1 hp hi; h2 ⟨hp, hq⟩ hu'⟩

private theorem weaken {P' : Prop} (hm : r.Spec P m Q) (hp : P' → P) : r.Spec P' m Q := by
  intro s t a h ht
  obtain ⟨hs, h1⟩ := hm h ht
  exact ⟨hs, fun h' => h1 (hp h')⟩

private theorem pureS {a : α} (ha : P → Q a) : r.Spec P (pure a) Q := by
  intro s t x h ht
  change Except.ok (a, s) = (Except.ok (ε := String) (x, t)) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨ht, fun hp hi => ⟨hi, ha hp⟩⟩

private theorem throwS {msg : String} : r.Spec P (throw msg) Q := by
  intro s t x h
  change Except.error msg = Except.ok (x, t) at h
  contradiction

private def runs (r : Range) (m : GenM α) : Prop := r.Spec True m (fun _ => True)

private theorem seqS (hm : r.Spec P m (fun _ => True)) (hk : ∀ a, r.Spec P (k a) R) :
    r.Spec P (m >>= k) R :=
  bindS hm (fun a => weaken (hk a) And.left)

private theorem nextS (hm : r.runs m) (hk : ∀ a, r.Spec P (k a) R) :
    r.Spec P (m >>= k) R :=
  seqS (weaken hm (fun _ => trivial)) hk

private theorem getS : r.runs get := by
  intro s t x h ht
  change Except.ok (s, s) = (Except.ok (ε := String) (x, t)) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨ht, fun _ hi => ⟨hi, trivial⟩⟩

private theorem forS {xs : List α} {init : β} {f : α → β → GenM (ForInStep β)}
    (hf : ∀ x y, r.Spec P (f x y) (fun _ => True)) :
    r.Spec P (forIn xs init f) (fun _ => True) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact pureS fun _ => trivial
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine seqS (hf x init) ?_
    rintro (y|y)
    · exact pureS fun _ => trivial
    · exact ih

private theorem mapS {xs : List α} {f : α → GenM β} (hf : ∀ x ∈ xs, r.Spec P (f x) R) :
    r.Spec P (xs.mapM f) (fun ys => ∀ y ∈ ys, R y) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact pureS (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    have ht := ih fun z hz => hf z (List.mem_cons_of_mem _ hz)
    refine bindS (hf x List.mem_cons_self) fun y => bindS (weaken ht And.left) fun ys => pureS ?_
    exact fun ⟨⟨_, hy⟩, hys⟩ z hz => (List.mem_cons.mp hz).elim (fun h => h.symm ▸ hy) (hys z)

private theorem mapRuns {xs : List α} {f : α → GenM β} (hf : ∀ x, r.runs (f x)) :
    r.runs (xs.mapM f) := by
  unfold runs
  simpa using (mapS (r := r) (P := True) (R := fun _ => True) (xs := xs) (f := f) (fun x _ => hf x))

private theorem freshS {hint : String} {ty : TyId} : r.Spec P (fresh hint ty) r.newVar := by
  intro s t x h ht
  obtain ⟨_, hx, rfl⟩ := fresh_ok h
  simp only [below, Array.size_push] at ht
  refine ⟨⟨Nat.le_of_succ_le ht.1, ht.2⟩, fun _ hi => ?_⟩
  have hr := hi.reach
  exact ⟨⟨⟨⟨by simpa using hr.names.trans (List.prefix_append _ [_]),
            by simpa using hr.tys.trans (List.prefix_append _ [ty]), hr.blocks, hr.outs⟩,
            hr.blocksPre, hr.cfgsPre⟩,
          ⟨by simp [hi.sized.tys], hi.sized.outs, hi.sized.cfgs⟩, hi.outs, hi.cfgs, hi.blocks⟩,
         by rw [newVar, hx]; exact ⟨hr.names_le, ht.1⟩⟩

private theorem reserveS {hint : String} : r.Spec P (reserve hint) r.reserved := by
  intro s t b h ht
  by_cases hlt : noRef.toNat ≤ s.blocks.size + 1
  · simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
    StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl : s.blocks.size < 4294967296 := by simp [noRef] at hlt; omega
  have hb : (UInt32.ofNat s.blocks.size).toNat = s.blocks.size := by simp [Nat.mod_eq_of_lt hl]
  simp only [below, Array.size_push] at ht
  refine ⟨⟨ht.1, Nat.le_of_succ_le ht.2⟩, fun _ hi => ?_⟩
  have hr := hi.reach
  have hnew : r.reserved (UInt32.ofNat s.blocks.size) := by
    rw [reserved, hb]; exact ⟨hr.blocks, ht.2⟩
  refine ⟨⟨⟨⟨hr.names, hr.tys, by simpa using Nat.le_succ_of_le hr.blocks, ?_⟩,
    hr.blocksPre.trans (by rw [Array.toList_push]; exact List.prefix_append _ _),
    hr.cfgsPre.trans (by rw [Array.toList_push]; exact List.prefix_append _ _)⟩,
    ⟨hi.sized.tys, by simp [hi.sized.outs], by simp [hi.sized.cfgs]⟩, ?_, ?_, ?_⟩, hnew⟩
  · intro i rec hi'
    have hm := hr.outs i rec hi'
    have := (Array.getElem?_eq_some_iff.mp hm).choose
    simpa [Array.getElem?_push, Nat.ne_of_lt this] using hm
  · intro i hi' hne
    have hlt' : i < s.outs.size := hi.sized.outs.symm ▸ Nat.lt_of_lt_of_le hi' hr.blocks
    apply hi.outs i hi'
    simpa [Array.getElem?_push, Nat.ne_of_lt hlt'] using hne
  · intro i co hge hc
    simp only [Array.getElem?_push] at hc
    split at hc
    · cases hc
    · exact hi.cfgs i co hge hc
  · intro i blk hge hblk
    simp only [Array.getElem?_push] at hblk
    split at hblk
    · cases hblk
      simp [CodeIn, codeBinds, Edge.armBinds, Edge.targets]
      exact Or.inl hnew
    · exact hi.blocks i blk hge hblk

private theorem prefix_set {xs ys : Array α} {i : Nat} {x : α}
    (hp : xs.toList <+: ys.toList) (h : xs.size ≤ i) :
    xs.toList <+: (ys.setIfInBounds i x).toList := by
  rw [List.prefix_iff_getElem?] at hp ⊢
  intro j hj
  have hne : i ≠ j := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by simpa using hj) h)
  rw [Array.getElem?_toList, Array.getElem?_setIfInBounds, ite_eq_right hne,
    ← Array.getElem?_toList]
  exact hp _ hj

private theorem setBlockS {b : BlockId} {ps : List (VarId × TyId)} {vs : List VarId}
    {code : List Stmt × Edge} {fs : List Fact} {ls : List Loan}
    (ok : P → r.reserved b ∧ r.params ps ∧ r.body code) :
    r.Spec P (setBlock b ps vs code fs ls) (fun _ => True) := by
  intro s t a h ht
  simp only [setBlock, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  simp only [below, Array.size_setIfInBounds] at ht
  refine ⟨ht, fun hp hi => ?_⟩
  obtain ⟨hb, hps, hcode⟩ := ok hp
  have hr := hi.reach
  refine ⟨⟨⟨⟨hr.names, hr.tys, by simpa using hr.blocks, hr.outs⟩, prefix_set hr.blocksPre hb.1, hr.cfgsPre⟩,
    ⟨hi.sized.tys, by simpa using hi.sized.outs, by simpa using hi.sized.cfgs⟩, hi.outs, hi.cfgs, ?_⟩, trivial⟩
  intro i blk hge hblk
  simp only [Array.getElem?_setIfInBounds] at hblk
  split at hblk
  · split at hblk
    · cases hblk
      refine ⟨?_, hcode.2⟩
      intro x hx
      rcases List.mem_append.mp hx with hm|hm
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hm
        exact hps p hp'
      · exact hcode.1 x hm
    · contradiction
  · exact hi.blocks i blk hge hblk

private theorem recordS {b : BlockId} {c : Cfg} (ok : P → r.reserved b ∧ c.ctxVar = r.root.ctxVar) :
    r.Spec P (record b c) (fun _ => True) := by
  intro s t a h ht
  simp only [record, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  refine ⟨ht, fun hp hi => ?_⟩
  obtain ⟨hb, hc⟩ := ok hp
  have hr := hi.reach
  have hle : r.lo.cfgs.size ≤ b.toNat := by rw [r.sized.cfgs]; exact hb.1
  refine ⟨⟨⟨⟨hr.names, hr.tys, hr.blocks, hr.outs⟩, hr.blocksPre, prefix_set hr.cfgsPre hle⟩,
    ⟨hi.sized.tys, hi.sized.outs, by simpa using hi.sized.cfgs⟩, hi.outs, ?_, hi.blocks⟩, trivial⟩
  intro i co hge he
  simp only [Array.getElem?_setIfInBounds] at he
  split at he
  · split at he
    · cases he; exact hc
    · contradiction
  · exact hi.cfgs i co hge he

variable {cx : LCx} {c : Cfg}

private theorem bindRuns (hm : r.runs m) (hk : ∀ a, r.runs (k a)) : r.runs (m >>= k) :=
  nextS hm hk

private theorem pureRuns {x : α} : r.runs (pure x) := pureS fun _ => trivial

private theorem throwRuns {msg : String} : r.runs (α := α) (throw msg) := throwS

private theorem needS {b : Bool} {msg : String} : r.runs (need b msg) := by
  unfold need; split
  · exact pureRuns
  · exact throwRuns

private theorem varS {x : VarId} : r.runs (varTyG x) := bindRuns getS fun _ => pureRuns

private theorem atomS {a : Atom} : r.runs (atomTy cx a) := by
  unfold atomTy; split
  · exact varS
  · dsimp only; split
    · exact throwRuns
    · exact pureRuns

private theorem resolveS {a : Atom} : r.runs (resolve cx c a) := by
  unfold resolve; split <;> split <;> first | exact pureRuns | exact throwRuns

private theorem kindS {a : Atom} : r.runs (kindOfAtom cx a) := by
  unfold kindOfAtom; split
  · exact bindRuns varS fun _ => pureRuns
  all_goals exact pureRuns

private theorem fitsS {a : Atom} {t : TyId} : r.runs (fits cx a t) := by
  cases a
  · exact bindRuns varS fun _ => pureRuns
  · exact pureRuns

private theorem lendsS {a : Atom} {t : TyId} {slot : Bool} : r.runs (lends cx a t slot) := by
  unfold lends
  refine bindRuns fitsS fun _ => ?_
  split
  · exact pureRuns
  split
  · exact bindRuns varS fun _ => pureRuns
  · exact pureRuns

private theorem needFitsS {as : List Atom} {ts : List TyId} {w : String} :
    r.runs (needFits cx as ts w) := by
  unfold needFits
  refine bindRuns needS fun _ => bindRuns (forS ?_) fun _ => pureRuns
  rintro ⟨a, t⟩ _
  exact bindRuns fitsS fun _ => bindRuns needS fun _ => pureRuns

private theorem argsS {as : List Atom} {ts : List TyId} {ns : List Nat} {w : String} {slot : Bool} :
    r.runs (needArgs cx as ts ns w slot) := by
  unfold needArgs
  refine bindRuns needS fun _ => bindRuns (forS ?_) fun _ => pureRuns
  rintro ⟨⟨a, t⟩, i⟩ _
  dsimp only
  split
  · exact bindRuns lendsS fun _ => bindRuns needS fun _ => pureRuns
  · exact bindRuns fitsS fun _ => bindRuns needS fun _ => pureRuns

private theorem unmovedS {as : List Atom} : r.runs (unmoved cx c as) := by
  unfold unmoved
  refine bindRuns (forS ?_) fun _ => ?_
  · rintro (v|l) _
    · refine bindRuns varS fun _ => ?_
      split <;> exact pureRuns
    · exact pureRuns
  · dsimp only; split <;> exact pureRuns

private theorem restS {as : List Atom} : r.runs (returnRest cx c as) := by
  unfold returnRest
  split
  · refine bindRuns needFitsS fun _ => ?_
    split
    · exact pureRuns
    · exact throwRuns
  · exact throwRuns

private theorem checkExitS {k : ExitKind} {a : Atom} : r.runs (checkExit cx k a) :=
  bindRuns needS fun _ => bindRuns kindS fun _ => needS

private theorem checkJumpS {h : Label} {as : List Atom} : r.runs (checkJump cx c h as) := by
  unfold checkJump
  split
  · refine bindRuns needFitsS fun _ => bindRuns needS fun _ => bindRuns (forS ?_) fun _ =>
      bindRuns needS fun _ => pureRuns
    rintro ⟨m, a⟩ _
    dsimp only
    split <;> exact bindRuns needS fun _ => pureRuns
  · exact throwRuns

private theorem raiserS {k : String} : r.runs (raiser cx k) := by
  unfold raiser; split
  · split
    · exact pureRuns
    · exact throwRuns
  · exact throwRuns

private theorem raisersS {cs : List (Fact × String)} : r.runs (raisers cx cs) := by
  unfold raisers
  apply mapRuns
  rintro ⟨f, k⟩
  refine bindRuns getS fun _ => bindRuns needS fun _ => bindRuns raiserS ?_
  rintro ⟨_, _⟩
  exact pureRuns

private theorem typedS {xs : List VarId} (h : P → ∀ x ∈ xs, r.newVar x) :
    r.Spec P (typed xs) r.params := by
  unfold typed params
  refine mapS fun x hx => nextS varS fun _ => pureS ?_
  exact fun hp => h hp x hx

private theorem freshListS {hint : String} {ts : List TyId} :
    r.Spec P (ts.mapM (fresh hint)) (fun vs => ∀ v ∈ vs, r.newVar v) :=
  mapS fun _ _ => freshS

private theorem openS {hint : String} {ts : List TyId} :
    r.Spec P (openBlock cx hint c ts) r.opened := by
  unfold openBlock
  refine bindS reserveS fun b => bindS freshListS fun zs => nextS getS fun _ => ?_
  split <;>
    exact bindS (typedS And.right) fun _ => pureS fun h => ⟨h.1.1.2, h.2⟩

private theorem fillS {ob : Opened} {code : List Stmt × Edge}
    (ok : P → r.opened ob ∧ c.ctxVar = r.root.ctxVar ∧ r.body code) :
    r.Spec P (fill ob c code) (fun _ => True) := by
  unfold fill
  refine bindS (setBlockS ?_) fun _ => recordS ?_
  · exact fun h => ⟨(ok h).1.1, (ok h).1.2, (ok h).2.2⟩
  · exact fun h => ⟨(ok h.1).1.1, (ok h.1).2.1⟩

private theorem bodyI {ss : List Stmt} {e : Edge}
    (hs : ∀ x ∈ codeBinds ss e, r.newVar x) (he : ∀ t ∈ e.targets.toList, r.target t.block) :
    r.body (ss, e) := ⟨hs, he⟩

private theorem prepend {st : Stmt} {ss : List Stmt} {e : Edge} (hs : r.newVar st.dst)
    (h : r.body (ss, e)) : r.body (st :: ss, e) := by
  apply bodyI _ h.2
  intro v hv
  rw [codeBinds, List.map_cons, List.cons_append, List.mem_cons] at hv
  exact hv.elim (fun he => he.symm ▸ hs) (h.1 v)

private theorem armsBody {as : List Arm} {e : Edge}
    (hb : e.armBinds = as.toArray.map (·.binds)) (ht : e.targets = as.toArray.map (·.target))
    (h : ∀ a ∈ as, r.arm a) : r.body ([], e) := by
  apply bodyI
  · intro x hx
    simp only [codeBinds, hb, List.map_nil, List.nil_append, Array.toList_map,
      List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := hx
    exact (h a ha).1 _ hx
  · intro t hm
    simp [ht] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    exact Or.inl (h a ha).2

private theorem wrapS {cs : List (Fact × BlockId)} {known : List Fact} {code : List Stmt × Edge}
    (ok : P → (∀ p ∈ cs, r.reserved p.2) ∧ r.body code) :
    r.Spec P (wrapChecks cx c cs known code) r.body := by
  induction cs generalizing known with
  | nil => rw [wrapChecks]; exact pureS fun h => (ok h).2
  | cons p cs ih =>
    obtain ⟨f, b⟩ := p
    rw [wrapChecks]
    refine nextS needS fun _ => bindS openS fun good =>
      bindS (weaken (ih ?_) And.left) fun rest =>
      seqS (setBlockS ?_) fun _ => bindS freshS fun v => pureS ?_
    · exact fun h => ⟨fun p hp => (ok h).1 p (List.mem_cons_of_mem _ hp), (ok h).2⟩
    · exact fun h => ⟨h.1.2.1, by simp [params], h.2⟩
    · intro h
      apply bodyI <;> simp [codeBinds, Stmt.dst, Edge.armBinds, Edge.targets]
      · exact h.2
      · exact ⟨Or.inl ((ok h.1.1.1).1 _ List.mem_cons_self), Or.inl h.1.1.2.1⟩

private theorem plannedS {cv : VarId} {sid : UInt32} {goCfg : Cfg} {code : List Stmt × Edge} {halt : Opened}
    (ok : P → goCfg.ctxVar = r.root.ctxVar ∧ r.body code ∧ r.opened halt) :
    r.Spec P (planned cx c cv sid goCfg code halt) r.body := by
  unfold planned
  split
  · refine nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => nextS needS fun _ =>
      nextS needS fun _ => bindS openS fun go => seqS (fillS ?_) fun _ => bindS openS fun ck =>
      bindS freshS fun pl => bindS freshS fun y => seqS (setBlockS ?_) fun _ =>
      bindS freshS fun i => bindS freshS fun t => pureS ?_
    · exact fun h => ⟨h.2, (ok h.1).1, (ok h.1).2.1⟩
    · intro h
      refine ⟨h.1.1.2.1, h.1.1.2.2, ?_⟩
      apply bodyI <;> simp [codeBinds, Stmt.dst, Edge.armBinds, Edge.targets]
      · exact ⟨h.1.2, h.2⟩
      · exact ⟨Or.inl h.1.1.1.2.1, Or.inl (ok h.1.1.1.1).2.2.1⟩
    · intro h
      apply bodyI <;> simp [codeBinds, Edge.armBinds, Edge.targets]
      · exact ⟨h.1.2, h.2⟩
      · exact ⟨Or.inl h.1.1.1.1.1.2.1, Or.inl h.1.1.1.1.2.1⟩
  · exact throwS

private theorem outTarget {b : BlockId} (h : r.out b) : r.target b := by
  rcases h with hb | ⟨live, hb⟩
  · exact Or.inl hb
  · exact Or.inr (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hb, rfl⟩))

private theorem writeOut {b : BlockId} {s : GS} {v : OutRec}
    (hi : r.Inv s) (hb : r.out b) (he : (s.outs[b.toNat]?).join = none) :
    r.Inv {s with outs := s.outs.setIfInBounds b.toNat (some v)} := by
  have hr := hi.reach
  refine ⟨⟨⟨hr.names, hr.tys, hr.blocks, ?_⟩, hr.blocksPre, hr.cfgsPre⟩,
    ⟨hi.sized.tys, by simpa using hi.sized.outs, hi.sized.cfgs⟩, ?_, hi.cfgs, hi.blocks⟩
  · intro i u hu
    have hm := hr.outs i u hu
    have hne : b.toNat ≠ i := by
      rintro rfl
      rw [hm] at he
      contradiction
    simpa [Array.getElem?_setIfInBounds, hne] using hm
  · intro i hlt hne
    by_cases heq : b.toNat = i
    · rcases hb with h|⟨live, h⟩
      · exact absurd (heq ▸ h.1 : r.lo.blocks.size ≤ i) (Nat.not_le.mpr hlt)
      · exact ⟨b, live, h, heq⟩
    · apply hi.outs i hlt
      simpa [Array.getElem?_setIfInBounds, heq] using hne

private theorem outS {b : BlockId} {args : Array Atom} {v : OutRec} (hb : P → r.out b) :
    r.Spec P (do
      let s ← get
      match (s.outs[b.toNat]?).join with
      | none => set {s with outs := s.outs.setIfInBounds b.toNat (some v)}
      | some v0 => need (v0 == v) "paths merge with other results or holdings"
      return ([], .jump {block := b, args})) r.body := by
  have hbody : P → r.body ([], .jump {block := b, args}) := by
    intro hp
    apply bodyI <;> simp [codeBinds, Edge.armBinds, Edge.targets]
    exact outTarget (hb hp)
  intro s t x h ht
  simp only [get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind,
    pure, Except.pure] at h
  cases he : (s.outs[b.toNat]?).join <;> simp only [he] at h
  · simp [set] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ht, fun hp hi => ⟨writeOut hi (hb hp) he, hbody hp⟩⟩
  · exact (nextS needS (fun _ => pureS hbody)) h ht

/- Recursive calls use the same outer range. Their joins and out frames
   may refer to blocks the caller has allocated since the outer call began. -/

private def Gen (r : Range) (cx : LCx) (c : Cfg) :=
  r.Spec (r.scope c) (gen cx c) r.body

private def Recur (r : Range) (cx : LCx) (c : Cfg) :=
  ∀ d, GenLt cx d c → ∀ {H : Prop}, (H → r.scope d) → r.Spec H (gen cx d) r.body

private theorem exitScope {k : ExitKind} {as : List Atom} {hs : List (Nat × VarId)}
    (h : c.ctxVar = r.root.ctxVar) : r.scope (exitBy cx c k as hs) := by
  unfold exitBy
  split <;> simp [scope, exitCfg, h]

private theorem exitCtx {k : ExitKind} {as : List Atom} {hs : List (Nat × VarId)} :
    (exitBy cx c k as hs).ctxVar = c.ctxVar := by
  unfold exitBy; split <;> rfl

private theorem smaller {d : Cfg} (h : d.msr < c.msr) : GenLt cx d c :=
  Prod.Lex.left _ _ h

private theorem fillGenS {ob : Opened} {d : Cfg} {next : Unit → GenM α}
    (ih : r.Recur cx c) (hlt : GenLt cx d c) (ok : P → r.opened ob ∧ r.scope d)
    (hk : ∀ u, r.Spec P (next u) Q) :
    r.Spec P (do next (← fill ob d (← gen cx d))) Q :=
  bindS (ih _ hlt fun h => (ok h).2) fun _ =>
    seqS (fillS fun h => ⟨(ok h.1).1, (ok h.1).2.1, h.2⟩) fun u =>
    weaken (hk u) And.left

private theorem genOut {as : List Atom} {b : BlockId} {live : List Atom} {k : List SFrame}
    (hc : c.ctl = .ret as) (hk : c.sk = .out b live :: k) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc hk; subst hc; subst hk
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  refine nextS needS fun _ => nextS getS fun _ => ?_
  split
  · refine nextS (mapRuns (fun _ => atomS)) fun _ => nextS (mapRuns (fun _ => varS)) fun _ =>
      outS ?_
    exact fun h => h.2.2 b live List.mem_cons_self
  · exact throwS

private theorem genCasePop {as : List Atom} {arms : List (String × List EVar × Expr)} {k : List SFrame}
    (hc : c.ctl = .ret as) (hk : c.sk = .case arms :: k) (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc hk; subst hc; subst hk
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  split
  · refine nextS varS fun ty => ?_
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => bindS (mapS (R := r.arm) ?_) fun _ =>
      pureS (fun h => armsBody rfl rfl h.2)
    rintro ⟨⟨tag, xs, e⟩, hm⟩ _
    refine nextS needS fun _ => nextS needS fun _ => bindS openS fun ob => fillGenS ih ?_ ?_ fun _ =>
      bindS freshListS fun zs => pureS ?_
    · apply smaller
      have hs : e.sz ≤ Expr.armsSz arms := Expr.sz_le_arms hm
      simp only [Cfg.msr, armCfg, SCtl.sz, skSz, SFrame.sz]; omega
    · exact fun h => ⟨h.2, h.1.1, h.1.2.1, fun b l m => h.1.2.2 b l (List.mem_cons_of_mem _ m)⟩
    · exact fun h => ⟨h.2, h.1.2.1⟩
  · exact throwS
  · exact throwS

private theorem genRet {as : List Atom} (hc : c.ctl = .ret as) (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  cases sk
  case' cons f k =>
    cases f
    case case => exact genCasePop rfl rfl ih
    case out => exact genOut rfl rfl
  all_goals
    unfold Gen
    rw [gen.eq_def]
    dsimp only
    try refine nextS restS fun _ => ?_
    try split
  all_goals
    try exact throwS
    try refine nextS unmovedS fun _ => ?_
    repeat refine nextS varS fun _ => ?_
    repeat refine nextS needS fun _ => ?_
    try refine nextS checkExitS fun _ => ?_
    try refine nextS checkJumpS fun _ => ?_
    try (refine nextS restS fun _ => ?_; split)
    try split
  all_goals
    refine ih _ ?_ ?_
    · first
      | (apply smaller
         simp only [Cfg.msr, exitBy_sz, exitBy_sk, jumpCfg]
         simp only [SCtl.sz, skSz, SFrame.sz, Expr.szs, SNext.w, SPlanNext.w]
         omega)
      | (simp only [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, SCtl.rank, SCtl.todo, SCtl.flag,
           SPlanNext.w, skSz, SFrame.sz, true_and]; omega)
    · intro h
      first
      | exact h
      | exact exitScope h.1
      | exact ⟨h.1, h.2.1, by simpa using h.2.2⟩
      | exact ⟨h.1, h.2.1, by simp [jumpCfg]⟩

private theorem blockS {b : BlockId} {ys uses : List VarId} {d : Cfg} {next : Unit → GenM α}
    (ih : r.Recur cx c) (hlt : GenLt cx d c)
    (ok : P → r.reserved b ∧ (∀ y ∈ ys, r.newVar y) ∧ r.scope d)
    (hk : ∀ u, r.Spec P (next u) Q) :
    r.Spec P (do
      setBlock b (← typed ys) uses (← gen cx d)
      next (← record b d)) Q :=
  bindS (typedS fun h => (ok h).2.1) fun _ =>
    bindS (ih _ hlt fun h => (ok h.1).2.2) fun _ =>
    seqS (setBlockS fun h => ⟨(ok h.1.1).1, h.1.2, h.2⟩) fun _ =>
    seqS (recordS fun h => ⟨(ok h.1.1).1, (ok h.1.1).2.2.1⟩) fun u =>
    weaken (hk u) (fun h => h.1.1)

/- Both case and join generate their continuation only if some path
   reached the merge. In either case they return the original body. -/

private theorem mergeS {b : BlockId} {code : List Stmt × Edge} {base : Cfg} {loans : Loans}
    (ih : r.Recur cx c) (hlt : 1 + skSz base.sk < c.msr)
    (ok : P → r.reserved b ∧ r.body code ∧ r.scope base) :
    r.Spec P (do
      match ((← get).outs[b.toNat]?).join with
      | none => pure ()
      | some v =>
        let rs ← v.tys.mapM (fresh "r")
        let hs ← v.hide.mapM (fresh "h")
        let co : Cfg := {base with ctl := .ret (rs.map Atom.var), held := mergeHeld v (v.uses ++ rs ++ hs),
                                   gam := forget base.gam (base.live.filter (!v.uses.contains ·)), runCtx := none, loans}
        setBlock b (← typed (rs ++ hs)) v.uses (← gen cx co)
        record b co
      return code) r.body := by
  refine nextS getS fun _ => ?_
  dsimp only
  split
  · exact pureS fun h => (ok h).2.1
  · refine bindS freshListS fun rs => bindS freshListS fun hs =>
      blockS ih (smaller hlt) ?_ fun _ => pureS fun h => (ok h.1.1).2.1
    intro h
    exact ⟨(ok h.1.1).1, fun v hv => (List.mem_append.mp hv).elim (h.1.2 v) (h.2 v),
           (ok h.1.1).2.2⟩

private theorem genCase {x : Expr} {arms : List (String × List EVar × Expr)}
    (hc : c.ctl = .eval (.case x arms)) (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  refine bindS reserveS fun b => bindS (ih _ ?_ ?_) fun code => mergeS ih ?_ ?_
  · apply smaller
    simp only [Cfg.msr, SCtl.sz, Expr.sz, skSz, SFrame.sz]; omega
  · intro h
    refine ⟨h.1.1, h.1.2.1, ?_⟩
    simp
    exact Or.inl h.2
  · simp only [caseBase, Cfg.msr, SCtl.sz, Expr.sz]; omega
  · exact fun h => ⟨h.1.2, h.2, h.1.1⟩

private def plan (r : Range) (p : Label × List VarId × List (Nat × VarId) × JInfo) :=
  r.reserved p.2.2.2.block ∧ ∀ y ∈ p.2.1, r.newVar y

private theorem joinScope {plans : List (Label × List VarId × List (Nat × VarId) × JInfo)}
    {b : BlockId} {live : List Atom} {ctl : SCtl} {gam : Array (Option Atom)} {held : List (Nat × VarId)}
    {runCtx : Option VarId} {loans : Loans}
    (hc : r.scope c) (hb : r.reserved b) (hp : ∀ p ∈ plans, r.plan p) :
    r.scope {c with ctl, gam, held, joins := c.joins ++ plans.map (·.2.2.2), sk := [.out b live], runCtx, loans} := by
  refine ⟨hc.1, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hc.2.1 j h
    · obtain ⟨p, hm, rfl⟩ := List.mem_map.mp h
      exact Or.inl (hp p hm).1
  · simp
    exact Or.inl hb

private theorem genJoin {x : Expr} {defs : List (Label × List JParam × Expr)}
    (hc : c.ctl = .eval (.join defs x)) (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  refine nextS needS fun _ => nextS needS fun _ => nextS (mapRuns ?_) fun atK => nextS needS fun _ =>
    bindS reserveS fun b => bindS (mapS (R := r.plan) ?_) fun plans =>
    seqS (forS ?_) fun _ => bindS (ih _ ?_ ?_) fun code => mergeS ih ?_ ?_
  · exact fun _ => bindRuns resolveS fun _ => bindRuns needS fun _ => pureRuns
  · rintro ⟨h, ps, e⟩ _
    refine bindS (mapS (R := r.newVar) ?_) fun ys => bindS reserveS fun _ => nextS getS fun _ =>
      pureS fun hp => ⟨hp.2, hp.1.2⟩
    rintro ⟨y, t, m⟩ _
    exact freshS
  · rintro ⟨⟨⟨_, ps, e⟩, p, ys, hs, j⟩, hm⟩ _
    refine blockS ih ?_ ?_ fun _ => pureS fun _ => trivial
    · have hs' : e.sz ≤ Expr.defsSz defs := Expr.sz_le_defs (List.of_mem_zip hm).1
      apply smaller
      simp only [Cfg.msr, SCtl.sz, Expr.sz, skSz, SFrame.sz]; omega
    · intro h
      have hp := h.2 _ (List.of_mem_zip hm).2
      exact ⟨hp.1, hp.2, joinScope h.1.1 h.1.2 h.2⟩
  · apply smaller
    simp only [Cfg.msr, SCtl.sz, Expr.sz, skSz, SFrame.sz]; omega
  · exact fun h => joinScope h.1.1 h.1.2 h.2
  · simp only [Cfg.msr, SCtl.sz, Expr.sz]; omega
  · exact fun h => ⟨h.1.1.2, h.2, h.1.1.1⟩

private theorem genEval {e : Expr} (hc : c.ctl = .eval e)
    (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  cases e
  case case => exact genCase rfl ih
  case join => exact genJoin rfl ih
  case' values xs | op _ xs _ | jump _ xs | ret xs => cases xs
  all_goals
    unfold Gen
    rw [gen.eq_def]
    dsimp only
    try refine nextS resolveS fun _ => ?_
    try refine nextS needS fun _ => ?_
    try refine nextS checkJumpS fun _ => ?_
    try (refine nextS restS fun _ => ?_; split)
  all_goals
    refine ih _ ?_ ?_
    · apply smaller
      simp only [Cfg.msr, exitBy_sz, exitBy_sk, jumpCfg]
      simp only [SCtl.sz, skSz, SFrame.sz, Expr.sz, Expr.szs, SNext.w, SPlanNext.w]
      omega
    · intro h
      first
      | exact h
      | exact exitScope h.1
      | exact ⟨h.1, h.2.1, by simpa using h.2.2⟩
      | exact ⟨h.1, h.2.1, by simp [jumpCfg]⟩

private theorem genCleanEnd {n : SNext} (hc : c.ctl = .clean [] n) (ih : r.Recur cx c) :
    r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  cases n
  case' exit k _ _ => cases k
  all_goals unfold Gen; rw [gen.eq_def]; dsimp only
  case ret =>
    refine ih _ (smaller ?_) (fun h => h)
    simp only [Cfg.msr, SCtl.sz, SNext.w]; omega
  case jump =>
    split
    · rename_i he
      refine pureS fun h => ?_
      apply bodyI <;> simp [codeBinds, Edge.armBinds, Edge.targets]
      exact h.2.1 _ (List.mem_of_find?_eq_some he)
    · exact throwS
  all_goals
    try refine nextS needS fun _ => ?_
    refine pureS fun _ => ?_
    apply bodyI <;> simp [codeBinds, Edge.armBinds, Edge.targets]

private theorem releaseS {a : VarId} {ty pt : TyId} {name tag : String} {rel : UInt32} {ts : Array TyId}
    {b : BlockId}
    (hb : P → r.reserved b) :
    r.Spec P (do
      let edge (y : Atom) : Edge :=
        .ask (opRef name rel ts) #[y] .none #[{ tag, binds := #[], target := {block := b, args := #[]} }]
      if ty == pt then return ([], edge (.var a)) else
      let v ← fresh "o" pt
      return ([.pure v pt (opRef "view" noRef) #[.var a]], edge (.var v))) r.body := by
  dsimp only
  split
  · refine pureS fun h => ?_
    apply bodyI <;> simp [codeBinds, Edge.armBinds, Edge.targets]
    exact Or.inl (hb h)
  · refine bindS freshS fun _ => pureS fun h => ?_
    apply bodyI <;> simp [codeBinds, Stmt.dst, Edge.armBinds, Edge.targets]
    · exact h.2
    · exact Or.inl (hb h.1)

private theorem genCleanCons {n : SNext} {x : VarId} {xs : List VarId}
    (hc : c.ctl = .clean (x :: xs) n) (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  refine nextS varS fun xt => ?_
  split
  case h_2 => exact throwS
  split
  case h_2 => exact throwS
  split
  case h_2 => exact throwS
  refine bindS openS fun nb => fillGenS ih ?_ (fun h => ⟨h.2, h.1⟩) fun _ => ?_
  · simp [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, SCtl.todo]
  · split
    · refine bindS reserveS fun br => bindS freshS fun o =>
        bindS (releaseS ?_) fun code => seqS (setBlockS ?_) fun _ => bindS freshS fun z => pureS ?_
      · exact fun h => h.1.1.2.1
      · exact fun h => ⟨h.1.1.2, by simpa [params] using h.1.2, h.2⟩
      · intro h
        apply bodyI <;> simp [codeBinds, Edge.armBinds, Edge.targets]
        · exact h.2
        · exact ⟨Or.inl h.1.1.1.1.2.1, Or.inl h.1.1.1.2⟩
    · exact releaseS fun h => h.2.1

private theorem exitLt {d : Cfg} {k : ExitKind} {as : List Atom} {hs : List (Nat × VarId)}
    (h : 0 < c.msr) : GenLt cx (exitBy cx d k as hs) c := by
  apply smaller
  simpa only [Cfg.msr, exitBy_sz, exitBy_sk, skSz, Nat.zero_add] using h

private theorem genPlan {cv : VarId} {sid : UInt32} {n : SPlanNext}
    (hc : c.ctl = .plan cv sid n) (ih : r.Recur cx c) : r.Gen cx c := by
  have hpos : 0 < c.msr := by simp only [Cfg.msr, hc, SCtl.sz]; omega
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  cases n
  all_goals
    unfold Gen
    rw [gen.eq_def]
    dsimp only
    refine nextS needS fun _ => nextS needS fun _ => ?_
  case' ret =>
    refine bindS (Q := r.opened) ?_ fun hb => bindS (ih _ (smaller ?decr) And.left) fun code =>
      plannedS fun h => ⟨h.1.1.1, h.2, h.1.2⟩
    case decr => simp only [Cfg.msr, SCtl.sz, SPlanNext.w]; omega
  case' park =>
    refine bindS (ih _ (smaller ?_) ?_) fun code => bindS (Q := r.opened) ?_ fun hb =>
      plannedS fun h => ⟨h.1.1.1, h.1.2, h.2⟩
    · simp only [Cfg.msr, SCtl.sz, SPlanNext.w]; omega
    · exact fun h => h
  case' done =>
    refine bindS (Q := r.opened) ?_ fun hb => nextS restS fun _ =>
      bindS (ih _ (exitLt hpos) (fun h => exitScope h.1.1)) fun code =>
      plannedS fun h => ⟨exitCtx.trans h.1.1.1, h.2, h.1.2⟩
  all_goals
    refine bindS openS fun _ => fillGenS ih (exitLt hpos) ?_ fun _ => pureS And.right
    intro h
    refine ⟨h.2, exitScope (exitCtx.trans ?_)⟩
    first | exact h.1.1 | exact h.1.1.1

private theorem parkEdge {ok st : BlockId} {t : Atom} {deep : Option Target} {rt why : TyId}
    (hb : P → r.reserved ok ∧ r.reserved st ∧ ∀ d ∈ deep.toList, r.reserved d.block) :
    r.Spec P (do
      let z ← fresh "v" rt
      let w ← fresh "why" why
      return ([], .park t z { block := ok, args := #[.var z] } w { block := st, args := #[.var w] } deep))
        r.body := by
  refine bindS freshS fun z => bindS freshS fun w => pureS fun h => ?_
  obtain ⟨ho, hs, hd⟩ := hb h.1.1
  apply bodyI <;> simp [codeBinds, Edge.armBinds, Edge.targets]
  · exact ⟨h.1.2, h.2⟩
  · exact ⟨Or.inl ho, Or.inl hs, fun d hm => Or.inl (hd d (by simpa using hm))⟩

private theorem genPark {t : Atom} {loc : WaitSite} (hc : c.ctl = .park t loc)
    (ih : r.Recur cx c) : r.Gen cx c := by
  have hpos : 0 < c.msr := by simp only [Cfg.msr, hc, SCtl.sz]; omega
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  refine nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => ?_
  split
  case h_2 => exact throwS
  refine nextS varS fun _ => ?_
  split
  case h_2 => exact throwS
  refine nextS needS fun _ => bindS openS fun ok => ?_
  split
  all_goals
    refine fillGenS ih ?_ (fun h => ⟨h.2, h.1⟩) fun _ =>
      bindS openS fun st => fillGenS ih (exitLt hpos)
        (fun h => ⟨h.2, exitScope (exitCtx.trans h.1.1.1)⟩) fun _ => ?_
    · simp only [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, SCtl.rank, SCtl.todo, SCtl.flag, SPlanNext.w, true_and]
      omega
    · split
      case h_3 => exact throwS
      case h_1 =>
        rw [pure_bind]
        exact parkEdge fun h => ⟨h.1.2.1, h.2.1, by simp⟩
      case h_2 =>
        refine nextS raiserS ?_
        rintro ⟨rr, hq⟩
        refine bindS openS fun db => fillGenS ih ?_ (fun h => ⟨h.2, h.1.1.1⟩) fun _ => ?_
        · simp [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, SCtl.rank, SCtl.todo, hq]
        · rw [pure_bind]
          exact parkEdge fun h => ⟨h.1.1.2.1, h.1.2.1, by simpa using h.2.1⟩

private theorem checksS {loc : Loc} {cs : List (Fact × String)} {code : List Stmt × Edge}
    (ih : r.Recur cx c) (hsz : c.ctl.sz = 2) (hrank : c.ctl.rank cx.quiet = 1)
    (ok : P → r.scope c ∧ r.body code) :
    r.Spec P (do
      let bads ← (← raisers cx cs).mapM fun ⟨(f, req), _⟩ => do
        let bad ← openBlock cx "bad" c []
        let d := {c with ctl := .exec (.ask req) loc [.lit (.loc loc)]}
        fill bad d (← gen cx d)
        pure (f, bad.block)
      wrapChecks cx c bads [] code) r.body := by
  refine nextS raisersS fun _ =>
    bindS (mapS (R := fun p : Fact × BlockId => r.reserved p.2) ?_) fun _ =>
    wrapS fun h => ⟨h.2, (ok h.1).2⟩
  rintro ⟨⟨f, req⟩, hq⟩ _
  refine bindS openS fun bad => fillGenS ih ?_ (fun h => ⟨h.2, (ok h.1).1⟩) fun _ =>
    pureS fun h => h.2.1
  change cx.quiet req = true at hq
  simp only [GenLt, Prod.lex_def, Cfg.msr, hsz, hrank]
  simp only [SCtl.sz, SCtl.todo, SCtl.rank, hq, ↓reduceIte, true_and]
  omega

private theorem genLoad {s : UInt32} {loc : Loc} {as : List Atom}
    (hc : c.ctl = .exec (.load s) loc as) (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  split
  case h_2 => exact throwS
  refine nextS argsS fun _ => ?_
  refine nextS needS fun _ => bindS freshS fun x => bindS openS fun got =>
    fillGenS ih (smaller ?_) (fun h => ⟨h.2, h.1.1⟩) fun _ =>
    bindS (Q := fun t : Target => r.reserved t.block) ?_ fun t => bindS freshS fun z => checksS (loc := loc) ih rfl rfl ?_
  · simp [loadCfg, Cfg.msr, SCtl.sz]
  · split
    · refine nextS raiserS ?_
      rintro ⟨rr, hq⟩
      refine bindS openS fun bad => fillGenS ih ?_ (fun h => ⟨h.2, h.1.1.1⟩) fun _ => pureS fun h => h.2.1
      simp [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, SCtl.rank, SCtl.todo, hq]
    · split
      · exact pureS fun h => h.2.1
      · exact throwS
  · intro h
    refine ⟨h.1.1.1.1, ?_⟩
    apply bodyI <;> simp [codeBinds, Stmt.dst, Edge.armBinds, Edge.targets]
    · exact ⟨h.1.1.1.2, h.2⟩
    · exact ⟨Or.inl h.1.2, Or.inl h.1.1.2.1⟩

private theorem callCtx {as : List Atom} {ce : Contract} {k : ExitKind} :
    (callArm cx c as ce k).ctxVar = c.ctxVar := by
  obtain ⟨_, he⟩ := callArm_eq cx c as ce k
  rw [he]

private theorem armS {zs : List VarId} {tag : String} {ob : Opened} {d : Cfg}
    (ih : r.Recur cx c) (hlt : GenLt cx d c) (ok : r.scope c → r.scope d) :
    r.Spec ((r.scope c ∧ ∀ v ∈ zs, r.newVar v) ∧ r.opened ob) (do
      fill ob d (← gen cx d)
      let b ← pure ob.block
      return {tag, binds := zs.toArray, target := {block := b, args := (zs.map Atom.var).toArray}}) r.arm := by
  refine fillGenS ih hlt (fun h => ⟨h.2, ok h.1.1⟩) fun _ => ?_
  rw [pure_bind]
  exact pureS fun h => ⟨h.1.2, h.2.1⟩

private theorem genAsk {req : UInt32} {loc : Loc} {as : List Atom}
    (hc : c.ctl = .exec (.ask req) loc as) (ih : r.Recur cx c) : r.Gen cx c := by
  have hpos : 0 < c.msr := by simp only [Cfg.msr, hc, SCtl.sz]; omega
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  unfold Gen
  rw [gen.eq_def]
  dsimp only
  split
  case h_2 => exact throwS
  refine nextS argsS fun _ => ?_
  split
  case h_2 => exact throwS
  refine nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => bindS (mapS (R := r.arm) ?_) fun arms => ?_
  · intro y _
    refine bindS freshListS fun zs => ?_
    split
    · refine bindS openS fun ob => ?_
      split <;> refine armS ih ?_ (fun h => h)
      all_goals
        simp only [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, SCtl.rank, SCtl.todo, SCtl.flag,
          SPlanNext.w, true_and]
        omega
    · refine nextS needS fun _ => bindS openS fun ob => armS ih (exitLt hpos) ?_
      exact fun h => exitScope (exitCtx.trans h.1)
  · split
    · exact pureS fun h => armsBody rfl rfl h.2
    · rename_i hn
      refine checksS (loc := loc) ih rfl ?_ fun h => ⟨h.1, armsBody rfl rfl h.2⟩
      simp [SCtl.rank, hn]

private theorem genCall {o : Op} {loc : Loc} {as : List Atom}
    (hc : c.ctl = .exec o loc as) (call : o.calls = true) (ih : r.Recur cx c) : r.Gen cx c := by
  have hpos : 0 < c.msr := by simp only [Cfg.msr, hc, SCtl.sz]; omega
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  unfold Gen
  rw [gen.eq_def]
  cases o <;> cases call
  all_goals
    dsimp only
    split
    · exact throwS
    refine nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => nextS needS fun _ =>
      nextS (forS ?_) fun _ => ?_
    · rintro ⟨a, t⟩ _
      dsimp only
      split
      · exact bindRuns lendsS fun _ => bindRuns needS fun _ => pureRuns
      · exact bindRuns fitsS fun _ => bindRuns needS fun _ => pureRuns
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => nextS (forS ?_) fun _ => bindS (mapS (R := r.arm) ?_) fun arms =>
      checksS (loc := loc) ih rfl rfl fun h => ⟨h.1, armsBody rfl rfl h.2⟩
    · rintro ⟨a, t⟩ _
      dsimp only
      split
      · exact bindRuns needS fun _ => pureRuns
      · exact pureRuns
    · intro y _
      refine nextS needS fun _ => bindS freshListS fun zs => ?_
      split
      · refine bindS openS fun ob => ?_
        split <;> refine armS ih ?_ (fun h => h)
        all_goals
          simp only [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, SCtl.rank, SCtl.todo, SCtl.flag,
            SPlanNext.w, true_and]
          omega
      · refine nextS needS fun _ => bindS openS fun ob => armS ih (exitLt hpos) ?_
        exact fun h => exitScope (exitCtx.trans (callCtx.trans h.1))

private theorem genExec {o : Op} {loc : Loc} {as : List Atom}
    (hc : c.ctl = .exec o loc as) (ih : r.Recur cx c) : r.Gen cx c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc; subst hc
  cases o
  case ask => exact genAsk rfl ih
  case direct | via => all_goals exact genCall rfl rfl ih
  case load => exact genLoad rfl ih
  all_goals
    unfold Gen
    rw [gen.eq_def]
    dsimp only
  case inst | value => all_goals exact throwS
  case' prim =>
    refine nextS needS fun _ => nextS (forS ?_) fun _ => nextS needS fun _ => ?_
    · rintro ⟨a, t⟩ _
      exact bindRuns kindS fun _ => bindRuns needS fun _ => pureRuns
  case' row =>
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => nextS argsS fun _ => ?_
  case' rep => refine nextS needS fun _ => nextS needS fun _ => ?_
  case' full =>
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => ?_
    split
    case h_2 => exact throwS
    refine nextS fitsS fun _ => nextS needS fun _ => ?_
  case' empty =>
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => nextS needS fun _ => ?_
  case' view =>
    split
    case h_2 => exact throwS
    refine nextS atomS fun _ => nextS needS fun _ => nextS needS fun _ => nextS needS fun _ => ?_
  case' make =>
    split
    case h_2 => exact throwS
    refine nextS needFitsS fun _ => nextS needS fun _ => ?_
  case' field =>
    split
    case h_2 => exact throwS
    refine nextS atomS fun _ => ?_
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => nextS needS fun _ => ?_
  case' borrow =>
    split
    case h_2 => exact throwS
    refine nextS atomS fun _ => nextS needS fun _ => ?_
  case' swapIn =>
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => ?_
    split
    case h_2 => exact throwS
    refine nextS argsS fun _ => nextS needS fun _ => nextS needS fun _ => ?_
  case' swapOut =>
    split
    case h_2 => exact throwS
    refine nextS needS fun _ => nextS argsS fun _ => nextS needS fun _ => ?_
  all_goals
    refine bindS freshS fun x => ?_
    try rw [emitStmt_eq]
    refine bindS (ih _ (smaller ?_) ?_) ?_
    · simp [Cfg.msr, SCtl.sz, retVar, viewCfg, makeCfg, lentCfg]
    · exact fun h => h.1
    · rintro ⟨ss, ed⟩
      first
      | exact pureS fun h => prepend h.1.2 h.2
      | exact checksS (loc := loc) ih rfl rfl fun h => ⟨h.1.1, prepend h.1.2 h.2⟩

private theorem genAll (r : Range) (cx : LCx) (c : Cfg) : r.Gen cx c := by
  have ih : r.Recur cx c := by
    intro d h H ok
    exact weaken (genAll r cx d) ok
  cases hc : c.ctl with
  | eval e => exact genEval hc ih
  | ret as => exact genRet hc ih
  | exec o loc as => exact genExec hc ih
  | park t loc => exact genPark hc ih
  | plan cv sid n => exact genPlan hc ih
  | clean xs n =>
    cases xs with
    | nil => exact genCleanEnd hc ih
    | cons x xs => exact genCleanCons hc ih
termination_by (c.msr, c.ctl.todo, c.ctl.rank cx.quiet, c.ctl.flag)
decreasing_by
  simp_wf
  exact h

private theorem initial (r : Range) : r.Inv r.lo := by
  refine ⟨⟨⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, fun _ _ h => h⟩,
    List.prefix_rfl, List.prefix_rfl⟩, r.sized, fun _ _ h => False.elim (h rfl), ?_, ?_⟩
  · intro i co hi hc
    rw [Array.getElem?_eq_none (by rw [r.sized.cfgs]; exact hi)] at hc
    contradiction
  · intro i blk hi hb
    rw [Array.getElem?_eq_none hi] at hb
    contradiction

private theorem rootScope (r : Range) : r.scope r.root :=
  ⟨rfl, fun j hj => Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩)),
    fun _ l h => Or.inr ⟨l, h⟩⟩

end Range

public theorem gen_fresh : GenFreshGoal := by
  intro cx c s ss ed t hs hg
  let r : Range := ⟨c, s, t, hs⟩
  obtain ⟨ht, hcode⟩ := ((r.genAll cx c) hg ⟨Nat.le_refl _, Nat.le_refl _⟩).2 r.rootScope r.initial
  exact ⟨ht.reach, ht.sized, ht.outs, ht.cfgs, hcode, ht.blocks⟩

/-- The blocks from `lo` on that `s` records a configuration for implement it
in the final state `sf`. -/
@[expose] public def Recorded (cx : LCx) (lo : Nat) (s sf : GS) : Prop :=
  ∀ b co, lo ≤ b → s.cfgs[b]? = some (some co) →
    ∃ blk, s.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge

public theorem recorded_at {cx : LCx} {s t sf : GS} {lo b : Nat} {co : Cfg} (h : Recorded cx lo s sf)
    (same : Same lo s.blocks.size s t) (hl : lo ≤ b) (hh : b < s.blocks.size)
    (hc : t.cfgs[b]? = some (some co)) :
    ∃ blk, t.blocks[b]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge := by
  obtain ⟨hb, hc', _⟩ := same b hl hh
  rw [hb]
  exact h b co hl (hc'.symm.trans hc)

/-- A block's statements and edge. -/
public abbrev Code := List Stmt × Edge

/-- `code` implements `c` in the final state `sf`. -/
@[expose] public def Implements (cx : LCx) (c : Cfg) (code : Code) (sf : GS) : Prop :=
  Impl cx (sf.entry cx) sf.T sf.W c code.1 code.2

end CoreE
