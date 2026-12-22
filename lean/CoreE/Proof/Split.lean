/-
Theorem 2, `case`: one holding becomes several.

`splitHolding` gives a holding's place to the parts of its value whose types
carry one, under the tags from `st.tags` on. The lowering puts the block
parameters that take those parts (`ownArgs ps tys`) at the same place, so the
renaming that sends the new tags to them in order relates both sides again
(`split_agrees`).
-/
import CoreE.Proof.Join

namespace CoreE
open CoreK

section

variable {p : EProgram} {h : HoldE} {env : Env} {T : VarId → TyId} {σ : Nat → VarId}

theorem ownArgs_sublist {α : Type} {q : Program} : ∀ (as : List α) (ts : List TyId), (q.ownArgs as ts).Sublist as
  | [], _ => by simp [Program.ownArgs]
  | _ :: _, [] => by simp [Program.ownArgs]
  | b :: as, t :: ts => by
    rw [ownArgs_cons]
    split
    · exact (ownArgs_sublist as ts).cons_cons b
    · exact (ownArgs_sublist as ts).cons b

theorem ownArgs_mem {α : Type} {q : Program} {a : α} {as : List α} {ts : List TyId} (h : a ∈ q.ownArgs as ts) :
    a ∈ as := (ownArgs_sublist as ts).subset h

/-- What the parts of a holding's value become, where `σ` sends the tags from
`n` on to the parameters that take them. -/
structure Parts (p : EProgram) (h : HoldE) (env : Env) (T : VarId → TyId) (σ : Nat → VarId) (n : Nat)
    (ws : List Value) (tys : List TyId) (ps : List VarId) : Prop where
  held : LRel (HoldRel σ) (partsOf p h n ws tys).2 ((p.sigma.ownArgs ps tys).map (h.level, ·))
  tags : (partsOf p h n ws tys).2.map HoldE.tag = List.range' n (p.sigma.ownArgs ps tys).length
  vals : ∀ a ∈ (partsOf p h n ws tys).2, evalAtom env (.var (σ a.tag)) = some a.val ∧ T (σ a.tag) = a.ty
  /-- A part brings the holding of its parameter, or neither has one. -/
  parts : LRel (fun ev y => evalAtom env (.var y) = some ev.v ∧
      ((∃ a ∈ (partsOf p h n ws tys).2, ev.tag = some a.tag ∧ σ a.tag = y) ∨
        (ev.tag = none ∧ y ∉ p.sigma.ownArgs ps tys)))
    (partsOf p h n ws tys).1 ps

theorem parts_of : ∀ {ws : List Value} {tys : List TyId} {ps : List VarId} {n : Nat},
    evalAtoms env (ps.map .var) = some ws → ps.length = tys.length → ps.Nodup →
    (∀ yt ∈ ps.zip tys, T yt.1 = yt.2) →
    (∀ i (hi : i < (p.sigma.ownArgs ps tys).length), σ (n + i) = (p.sigma.ownArgs ps tys)[i]) →
    Parts p h env T σ n ws tys ps
  | ws, [], [], n, he, _, _, _, _ => by
    obtain rfl : ws = [] := by simpa [evalAtoms, eq_comm] using he
    exact ⟨.nil, rfl, fun _ h => by simp [partsOf] at h, .nil⟩
  | _, [], _ :: _, _, _, hl, _, _, _ | _, _ :: _, [], _, _, hl, _, _, _ => by cases hl
  | ws, t :: tys, y :: ps, n, he, hl, hn, ht, hs => by
    simp only [List.map_cons, evalAtoms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨w, hw, ws, hws, rfl⟩ := he
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
    have hty : T y = t := ht (y, t) (List.mem_cons_self ..)
    have ht' : ∀ yt ∈ ps.zip tys, T yt.1 = yt.2 := fun yt hm => ht yt (List.mem_cons_of_mem _ hm)
    cases ho : p.sigma.owns t with
    | true =>
      have own : p.sigma.ownArgs (y :: ps) (t :: tys) = y :: p.sigma.ownArgs ps tys := by simp [ownArgs_cons, ho]
      have h0 : σ n = y := by simpa [own] using hs 0 (by simp [own])
      have ih := parts_of (n := n + 1) hws (Nat.succ.inj hl) hn ht' fun i hi => by
        have := hs (i + 1) (by simpa [own] using hi)
        simpa [own, Nat.add_assoc, Nat.add_comm 1 i] using this
      have eq : partsOf p h n (w :: ws) (t :: tys) = ({ v := w, tag := some n } :: (partsOf p h (n + 1) ws tys).1,
          { h with tag := n, val := w, ty := t } :: (partsOf p h (n + 1) ws tys).2) := by simp [partsOf, ho]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eq, own]; exact .cons ⟨rfl, h0⟩ ih.held
      · rw [eq, own, List.map_cons, ih.tags]; rfl
      · rw [eq]
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨by rw [h0]; exact hw, by rw [h0]; exact hty⟩
        · exact ih.vals a ha
      · rw [eq, own]
        refine .cons ⟨hw, .inl ⟨_, List.mem_cons_self .., rfl, h0⟩⟩ (ih.parts.imp fun ev _ z hz h => ⟨h.1, ?_⟩)
        refine h.2.imp (fun ⟨a, ha, h⟩ => ⟨a, List.mem_cons_of_mem _ ha, h⟩) fun ⟨h, hm⟩ => ⟨h, ?_⟩
        exact fun hm' => (List.mem_cons.mp hm').elim (fun e => hy (e ▸ hz)) hm
    | false =>
      have own : p.sigma.ownArgs (y :: ps) (t :: tys) = p.sigma.ownArgs ps tys := by simp [ownArgs_cons, ho]
      have ih := parts_of (n := n) hws (Nat.succ.inj hl) hn ht' fun i hi => by
        have := hs i (by rw [own]; exact hi)
        simpa [own] using this
      have eq : partsOf p h n (w :: ws) (t :: tys) = ({ v := w } :: (partsOf p h n ws tys).1, (partsOf p h n ws tys).2) := by
        simp [partsOf, ho]
      refine ⟨by rw [eq, own]; exact ih.held, by rw [eq, own]; exact ih.tags, by rw [eq]; exact ih.vals, ?_⟩
      rw [eq, own]
      exact .cons ⟨hw, .inr ⟨rfl, fun h => hy (ownArgs_mem h)⟩⟩ ih.parts

/-- The parts release what the value did: one whose type carries no holding has
nothing. -/
theorem parts_tokens {q : Program} (hp : PartFacts q) (howns : q.owns = p.sigma.owns) :
    ∀ {ws : List Value} {tys : List TyId} {n : Nat}, q.hasTys ws tys = true → (∀ t ∈ tys, q.lent t = false) →
    (partsOf p h n ws tys).2.flatMap (·.val.tokens) = ws.flatMap Value.tokens
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h
  | w :: ws, t :: tys, n, typed, plain => by
    simp only [Program.hasTys, Bool.and_eq_true] at typed
    have ih (m : Nat) := parts_tokens hp howns (n := m) typed.2 fun u hu => plain u (List.mem_cons_of_mem _ hu)
    cases ho : p.sigma.owns t with
    | true => simp [partsOf, ho, ih]
    | false => simp [partsOf, ho, ih, tokens_of_free hp typed.1 (plain t (List.mem_cons_self ..)) (by rw [howns]; exact ho)]

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar} {as : List Atom} {x : VarId}
  {v : EV} {ws : List Value} {tys : List TyId} {ps : List VarId}

theorem change_held (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret as)
    {σ' : Nat → VarId} {he : List HoldE} {hs : List (Nat × VarId)} {n : Nat}
    (hr : LRel (HoldRel σ') he hs) (hd : Distinct σ' he) (hu : (he.map HoldE.tag).Nodup)
    (hv : ∀ a ∈ he, evalAtom fr.env (.var (σ' a.tag)) = some a.val ∧ T (σ' a.tag) = a.ty)
    (hp : fr.held.Perm (he.flatMap (·.val.tokens))) (ht : ∀ a ∈ he, a.tag < n) (hn : st.tags ≤ n)
    (keep : Keeps (Match.ctx σ st c fr) ⟨σ', he, hs, st.env, fr.env⟩ c.live st.tags vs) :
    Agrees cx ke T W eid σ' { st with held := he, tags := n } { c with held := hs } fr vs := by
  refine { A with
    agree := Agree.keep keep A.agree (fun _ h => h) (fun _ _ _ hg => mem_live_gam hg)
    held := hr
    distinct := hd
    unique := hu
    vals := hv
    ledger := hp
    tags := ht
    envTags := fun i ev t e et => Nat.lt_of_lt_of_le (A.envTags i ev t e et) hn
    kontTags := fun f hf ev he t et => Nat.lt_of_lt_of_le (A.kontTags f hf ev he t et) hn
    kont := ?_ }
  have k := A.kont
  simp only [KontOk, hc] at k ⊢
  obtain ⟨vf, sub, tail⟩ := k
  exact ⟨vf, sub, KontRel.keep keep tail (fun _ h => mem_live_sk h) sub A.kontTags⟩

theorem LRel.mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : LRel R l l') {a : α}
    (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem LRel.flatMapMem {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    {l : List α} {l' : List β} (hr : LRel R l l') (hf : ∀ a ∈ l, ∀ b ∈ l', R a b → LRel R' (f a) (g b)) :
    LRel R' (l.flatMap f) (l'.flatMap g) := by
  induction hr with
  | nil => exact .nil
  | @cons a b _ _ h _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    have tail := ih fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have head := hf a (List.mem_cons_self ..) b (List.mem_cons_self ..) h
    generalize f a = xs, g b = ys at head
    induction head with
    | nil => exact tail
    | cons h _ ih => exact .cons h ih

/-- The holding of `v` goes over to the parts of its value. Both sides agree again
under a renaming that sends the new tags to the parameters that take them. -/
theorem split_agrees (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret [.var x])
    (hv : VAgree (Match.ctx σ st c fr) v (.var x)) {a : HoldE} (ha : a ∈ st.held) (htag : v.tag = some a.tag)
    (he : evalAtoms fr.env (ps.map .var) = some ws) (hl : ps.length = tys.length) (hn : ps.Nodup)
    (fresh : ∀ y ∈ ps, y ∉ c.live) (hty : ∀ yt ∈ ps.zip tys, T yt.1 = yt.2) {q : Program} (hp : PartFacts q)
    (howns : q.owns = cx.sig.owns) (typed : q.hasTys ws tys = true) (plain : ∀ t ∈ tys, q.lent t = false)
    (tokens : v.v.tokens = ws.flatMap Value.tokens) :
    let r := splitHolding cx.p st a ws tys
    let c' := { c with held := refineS c.held x (cx.sig.ownArgs ps tys) }
    ∃ σ', Agrees cx ke T W eid σ' r.1 c' fr vs ∧ LRel (VAgree (Match.ctx σ' r.1 c' fr)) r.2 (ps.map .var) ∧
      ∀ ev ∈ r.2, ev.Below r.1.tags := by
  let own := cx.sig.ownArgs ps tys
  let n := st.tags
  let σ' (t : Nat) : VarId := if t < n then σ t else own.getD (t - n) 0
  let hs := (partsOf cx.p a n ws tys).2
  have P : Parts cx.p a fr.env T σ' n ws tys ps := parts_of he hl hn hty fun i hi => by
    simp [σ', Nat.not_lt.mpr (Nat.le_add_right n i), List.getD_eq_getElem?_getD, own, LCx.sig, hi]
  have hx : σ a.tag = x := (Atom.var.inj (hv.2.1 _ htag (List.any_eq_true.mpr ⟨a, ha, by simp⟩))).symm
  have val : a.val = v.v := Option.some.inj ((A.vals a ha).1.symm.trans (by rw [hx]; exact hv.1))
  have old (b : HoldE) (hb : b ∈ st.held) : σ' b.tag = σ b.tag := ite_eq_left (A.tags b hb)
  have lens : hs.length = own.length := by
    have := congrArg List.length P.tags
    rwa [List.length_map, List.length_range'] at this
  have new (b : HoldE) (hb : b ∈ hs) : n ≤ b.tag ∧ b.tag < n + own.length ∧ σ' b.tag ∈ own := by
    have hm : b.tag ∈ List.range' n own.length := P.tags ▸ List.mem_map_of_mem hb
    obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hm
    refine ⟨h1, h2, ?_⟩
    simp only [σ', Nat.not_lt.mpr h1, ite_false, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show b.tag - n < own.length by omega), Option.getD_some]
    exact List.getElem_mem _
  have newFresh (b : HoldE) (hb : b ∈ hs) : σ' b.tag ∉ c.live := fresh _ (ownArgs_mem (new b hb).2.2)
  let held' := st.held.flatMap fun h' => if h'.tag == a.tag then hs else [h']
  have same (b : HoldE) (hb : b ∈ st.held) (e : b.tag = a.tag) : b = a := by
    rcases List.mem_cons.mp ((split_tag ha A.unique).mem_iff.mp hb) with h | h
    · exact h
    · exact absurd e (bne_iff_ne.mp (List.mem_filter.mp h).2)
  have rel : LRel (HoldRel σ') held' (refineS c.held x own) := by
    refine A.held.flatMapMem fun b hb s _ h => ?_
    by_cases e : b.tag = a.tag
    · obtain rfl := same b hb e
      have es : s.2 = x := h.2.symm.trans hx
      simp only [beq_self_eq_true, ite_true, es]
      rw [← h.1]
      exact P.held
    · have es : s.2 ≠ x := fun es => e (A.distinct b hb a ha (h.2.trans (es.trans hx.symm)))
      simp only [beq_false_of_ne e, beq_false_of_ne es, Bool.false_eq_true, ite_false]
      exact .cons ⟨h.1, (old b hb).trans h.2⟩ .nil
  have perm : held'.Perm (hs ++ st.held.filter (·.tag != a.tag)) := by
    refine ((split_tag ha A.unique).flatMap_right _).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_cons, ite_eq_left (by simp)]
    congr 1
    have only : ∀ l : List HoldE, (∀ b ∈ l, b.tag ≠ a.tag) →
        l.flatMap (fun h' => if h'.tag == a.tag then hs else [h']) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons b l ih =>
        rw [List.flatMap_cons, beq_false_of_ne (hl b (List.mem_cons_self ..)),
          ih fun d hd => hl d (List.mem_cons_of_mem _ hd)]
        rfl
    exact only _ fun b hb => bne_iff_ne.mp (List.mem_filter.mp hb).2
  have src (b : HoldE) (hb : b ∈ held') : b ∈ hs ∨ b ∈ st.held :=
    (List.mem_append.mp (perm.mem_iff.mp hb)).imp_right fun h => (List.mem_filter.mp h).1
  have keep : Keeps (Match.ctx σ st c fr) ⟨σ', held', refineS c.held x own, st.env, fr.env⟩ c.live n vs := by
    refine ⟨?_, fun _ _ => rfl, fun u _ ev e t => A.envTags u.toNat ev t e⟩
    intro ev d hV below h
    refine ⟨h.1, ?_, ?_⟩
    · intro t ht hm
      obtain ⟨b, hb, rfl⟩ : ∃ b ∈ held', b.tag = t := by simpa using hm
      rcases src b hb with hb' | hb'
      · exact absurd (below _ ht) (Nat.not_lt.mpr (new b hb').1)
      · change d = .var (σ' b.tag)
        rw [old b hb']
        exact h.2.1 _ ht (List.any_eq_true.mpr ⟨b, hb', by simp⟩)
    · intro z hz hm
      obtain ⟨b, hb, e⟩ := rel.any_var hm
      rcases src b hb with hb' | hb'
      · exact absurd (e ▸ hV z hz) (newFresh b hb')
      · rw [old b hb'] at e
        have hm' := A.held.any_tag (t := b.tag) (List.any_eq_true.mpr ⟨b, hb', by simp⟩)
        obtain ⟨u, hu, eq, hl⟩ := h.2.2 z hz (e ▸ hm')
        obtain ⟨d', hd, rfl⟩ : ∃ d' ∈ st.held, d'.tag = u := by simpa [Match.ctx] using hl
        have eqt := A.distinct d' hd b hb' (eq.trans e.symm)
        exact ⟨b.tag, eqt ▸ hu, (old b hb').trans e, List.any_eq_true.mpr ⟨b, hb, by simp⟩⟩
  refine ⟨σ', change_held A hc rel ?_ ?_ ?_ ?_ ?_ (Nat.le_add_right _ _) keep, ?_, ?_⟩
  · intro b hb d hd e
    rcases src b hb with hb | hb <;> rcases src d hd with hd | hd
    · have nd : own.Nodup := hn.sublist (ownArgs_sublist ps tys)
      obtain ⟨b1, b2, -⟩ := new b hb
      obtain ⟨d1, d2, -⟩ := new d hd
      have hb' : b.tag - n < own.length := by omega
      have hd' : d.tag - n < own.length := by omega
      simp only [σ', Nat.not_lt.mpr b1, Nat.not_lt.mpr d1, ite_false, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hd', Option.getD_some] at e
      have := nd.getElem_inj.mp e
      omega
    · rw [old d hd] at e; exact absurd (e ▸ live_tag A hd) (newFresh b hb)
    · rw [old b hb] at e; exact absurd (e.symm ▸ live_tag A hb) (newFresh d hd)
    · rw [old b hb, old d hd] at e; exact A.distinct b hb d hd e
  · refine (perm.map HoldE.tag).symm.nodup ?_
    rw [List.map_append, P.tags]
    refine List.nodup_append.mpr ⟨List.nodup_range' 1, A.unique.sublist (List.filter_sublist.map _), ?_⟩
    intro i hi j hj e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
    exact Nat.not_lt.mpr (List.mem_range'_1.mp hi).1 (e ▸ A.tags b (List.mem_filter.mp hb).1)
  · intro b hb
    rcases src b hb with hb | hb
    · exact P.vals b hb
    · rw [old b hb]; exact A.vals b hb
  · refine (A.ledger.trans ((split_tag ha A.unique).flatMap_right _)).trans (.trans ?_ (perm.flatMap_right _).symm)
    rw [List.flatMap_cons, List.flatMap_append, val, tokens]
    exact List.Perm.of_eq (congrArg (· ++ _) (parts_tokens (p := cx.p) (h := a) (n := n) hp howns typed plain).symm)
  · intro b hb
    change b.tag < n + hs.length
    rw [lens]
    rcases src b hb with hb | hb
    · exact (new b hb).2.1
    · exact Nat.lt_of_lt_of_le (A.tags b hb) (Nat.le_add_right _ _)
  · have agree : LRel (VAgree ⟨σ', held', refineS c.held x own, st.env, fr.env⟩ · <| .var ·)
        (partsOf cx.p a n ws tys).1 ps := by
      refine P.parts.imp fun ev _ y hy h => ⟨h.1, ?_, ?_⟩
      · intro t ht _
        rcases h.2 with ⟨b, -, e, hb⟩ | ⟨e, -⟩
        · cases e.symm.trans ht; exact congrArg Atom.var hb.symm
        · cases e.symm.trans ht
      · intro z hz hm
        cases hz
        rcases h.2 with ⟨b, hb, e, hσ⟩ | ⟨-, ho⟩
        · exact ⟨b.tag, e, hσ, List.any_eq_true.mpr ⟨b, perm.mem_iff.mpr (List.mem_append_left _ hb), by simp⟩⟩
        · obtain ⟨b, hb, e⟩ := rel.any_var hm
          rcases src b hb with hb | hb
          · exact absurd (e ▸ (new b hb).2.2) ho
          · rw [old b hb] at e
            exact absurd (e ▸ live_tag A hb) (fresh y hy)
    have := agree.map (R' := VAgree ⟨σ', held', refineS c.held x own, st.env, fr.env⟩) (f := id) (g := Atom.var)
      fun _ _ h => h
    rw [List.map_id] at this
    exact this
  · intro ev hev t ht
    change t < n + hs.length
    rw [lens]
    obtain ⟨y, -, -, h⟩ := P.parts.mem_left hev
    rcases h with ⟨b, hb, e, -⟩ | ⟨e, -⟩
    · cases e.symm.trans ht
      exact (new b hb).2.1
    · cases e.symm.trans ht

end

end CoreE
