import Problems.Goals
import CoreK.Proof.Soundness

/-!
P19: a cleanup done before a jump enters the `join` definition, and one done
before an exit ends the run. The jump case renames the holdings: each
parameter takes its argument's holding under a new tag (`takeOver`), so an old
copy of an argument keeps a tag nothing holds. From Codex's conditional proof
of the third posing (`p19_under`), with its three extra premises discharged:
`ledger` by `Match.todo`, `once` by `JoinOk.once`, `retire` by the new tags.
-/

namespace CoreE.Problems
open CoreK

section
variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {st : State} {ks : CoreK.State} {fr : CoreK.Frame} {tr : List Event}
  {c : Cfg} {σ : Nat → VarId} {vs : List EVar} {as : List Atom} {evs : List EV}

private theorem one_step (hs : ks.stack = [fr])
    (r : SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) (tK (kprog cx es) h (ks, tr))) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) := by
  refine .inr ⟨0, r, fun i hi => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact ⟨.inl rfl, fun _ => by simp [iter, hs]⟩

/-! Exits -/

private theorem ownPos_entries (p : Program) (es : Array Entry) :
    { p with entries := es }.ownPos = p.ownPos := by
  have go (n : Nat) : Program.chain.go { p with entries := es } n = Program.chain.go p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext name
      simp only [Program.chain.go, ih]
      rfl
  funext tys
  simp only [Program.ownPos, Program.owns, Program.chain, go]
  rfl

private theorem impl_exit {ss : List Stmt} {ed : Edge} {k : ExitKind} {hand : List VarId}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .clean [] (.exit k as hand)) :
    ss = [] ∧ match k with
      | .ok => ed = .endOk as.toArray hand.toArray ∧ (exitOf cx .ok).isSome
      | .fault => ∃ a, as = [a] ∧ ed = .endFault a hand.toArray
      | .stop => ∃ a, as = [a] ∧ ed = .endStop a hand.toArray := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | endOk he hx => rw [hc] at he; cases he; exact ⟨rfl, rfl, hx⟩
  | endFault he len _ | endStop he len _ =>
    rw [hc] at he
    cases he
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp len
    subst as
    exact ⟨rfl, a, rfl, rfl⟩
  | _ => simp_all

private theorem exit_step (S : Setting cx ke T W eid es h) (M : MatchExit cx ke T W eid st c fr)
    (hrun : st.status = .run) (hr : ks.status = .run) (hs : ks.stack = [fr]) (store : st.store = ks.store) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) := by
  obtain ⟨k, vals, given, handed, args, hand, he, hc, hv, hg, hh, hp⟩ := M.next
  obtain ⟨blk, hb, hi⟩ := M.code
  obtain ⟨hend, edge⟩ := impl_exit hi hc
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  have hent : (kprog cx es).entry fr.entry = ke := by simp [Program.entry, M.entry, S.entry]
  have hblk : fr.blk (kprog cx es) = blk := by simp [CoreK.Frame.blk, hent, hb]
  have handeq : handOf fr hand.toArray = some handed := by simpa [handOf] using hh
  have done : tK (kprog cx es) h (ks, tr) =
      ({ ks with stack := [], status := .done k vals given handed }, tr) := by
    cases k with
    | ok =>
      obtain ⟨hed, hex⟩ := edge
      obtain ⟨ex, found⟩ := Option.isSome_iff_exists.mp hex
      simp only [found, ↓reduceIte, Option.map_some, Option.getD_some] at hg
      subst given
      have ct : (kprog cx es).contractOf ke.name = some cx.c := by rw [S.lowered.name]; exact S.contract
      have own : (kprog cx es).ownPos = cx.sig.ownPos := ownPos_entries _ _
      unfold exitOf at found
      rw [tK_quiet hr (by simp [eventK, hr, hs, hblk, hn, hed]) (by simp [waitsK, hr, hs, hblk, hn, hed])]
      simp only [step, hr, hs, hblk, hn, ↓reduceDIte, execEdge, hed, hent, ct, Option.getD_some, found,
        hv, handeq, own, eraseAll_self hp, deliver]
    | fault | stop =>
      obtain ⟨a, rfl, hed⟩ := edge
      simp only [evalAtoms, Option.bind_eq_bind] at hv
      cases ha : evalAtom fr.env a with
      | none => simp [ha] at hv
      | some v =>
        simp [ha] at hv
        subst vals
        simp at hg
        subst given
        rw [List.nil_append] at hp
        rw [tK_quiet hr (by simp [eventK, hr, hs, hblk, hn, hed]) (by simp [waitsK, hr, hs, hblk, hn, hed])]
        simp [step, hr, hs, hblk, hn, execEdge, hed, finish, ha, handeq, eraseAll_self hp, deliver]
  apply one_step hs
  rw [tE_quiet hrun (by simp [eventE, he]) (by simp [waitsE, he]), done]
  simp [stepE, hrun, he, cleanE, SimRel, store]

/-! Holdings at a jump -/

variable {base : Cfg} {defs : List (Label × List JParam × Expr)} {b : BlockId}
  {live V ys : List VarId} {atK : List (EVar × VarId)} {plans : List Plan}
  {ps : List JParam} {body : Expr} {pl : Plan} {label : Label} {j : JInfo}

/-- A retained atom is read in place. A parameter reads its argument.
Fresh, distinct parameters give each destination a unique source. -/
private inductive JumpAtom (V : List VarId) (as : List Atom) (ys : List VarId) : Atom → Atom → Prop
  | keep {a : Atom} : (∀ z, a = .var z → z ∈ V) → JumpAtom V as ys a a
  | param {a : Atom} {y : VarId} : (a, y) ∈ as.zip ys → JumpAtom V as ys a (.var y)

private theorem jump_source (fresh : ∀ y ∈ ys, y ∉ V) (nd : ys.Nodup) {a a' d : Atom}
    (h : JumpAtom V as ys a d) (h' : JumpAtom V as ys a' d) : a = a' := by
  cases h with
  | keep hk =>
    cases h' with
    | keep => rfl
    | param hp => exact absurd (hk _ rfl) (fresh _ (List.of_mem_zip hp).2)
  | param hp =>
    cases h' with
    | keep hk => exact absurd (hk _ rfl) (fresh _ (List.of_mem_zip hp).2)
    | param hp' =>
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hp'
      rw [List.getElem_zip, Prod.mk.injEq] at ei ej
      have e := nd.eq_of_getElem_eq _ _ (ei.2.trans ej.2.symm)
      subst j
      exact ei.1.symm.trans ej.1

private theorem jump_eval {env : Env} {ws : List Value} (he : evalAtoms env as = some ws)
    (bound : ∀ y ∈ ys, y.toNat < env.size) (fresh : ∀ y ∈ ys, y ∉ V) (nd : ys.Nodup)
    {a d : Atom} (h : JumpAtom V as ys a d) :
    evalAtom (env.bind ys ws) d = evalAtom env a := by
  cases h with
  | keep hk => exact evalAtom_bind_not_mem fun z hz hm => fresh z hm (hk z hz)
  | param hp =>
    obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, Prod.mk.injEq] at ei
    obtain ⟨hlen, hval⟩ := evalAtoms_spec he
    simp only [List.length_zip, Nat.lt_min] at hi
    have hw : i < ws.length := hlen.symm ▸ hi.1
    rw [← ei.1, ← ei.2, evalAtom, hval i hi.1 hw]
    exact Env.get_bind_at hi.2 hw bound fun _ hj => nd.eq_of_getElem_eq hj hi.2

private theorem jump_type (ht : VarsTyped T as (ys.map T)) {x y : VarId}
    (h : JumpAtom V as ys (.var x) (.var y)) : T x = T y := by
  cases h with
  | keep => rfl
  | param hp =>
    refine ht.2 (.var x, T y) ?_ x rfl
    rw [List.zip_map_right]
    exact List.mem_map_of_mem hp

/-- Every resolved `at` mode refers to a holding at join entry. -/
private theorem at_entry (J : JoinOk cx ke T W base defs b live atK plans)
    (hd : ((label, ps, body), pl) ∈ defs.zip plans) {x : VarId}
    (hx : KHold.at x ∈ pl.info.modes) : x ∈ base.held.map Prod.snd := by
  rw [(J.plan _ hd).2.2.2.1] at hx
  obtain ⟨⟨v, ty, m⟩, hm, he⟩ := List.mem_map.mp hx
  cases m with
  | none | append => cases he
  | «at» u =>
    have hu : u ∈ atK.map Prod.fst := by
      rw [J.at_all]
      exact List.mem_flatMap.mpr ⟨_, (List.of_mem_zip hd).1, List.mem_filterMap.mpr ⟨_, hm, rfl⟩⟩
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp hu
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
      (List.lookup_isSome_iff.mpr ⟨p, hp, beq_iff_eq.mpr eq.symm⟩)
    simp only [modeOf, hz, Option.getD_some, KHold.at.injEq] at he
    subst x
    obtain ⟨l, r, e, _⟩ := List.lookup_eq_some_iff.mp hz
    have HH := (J.at_held (u, z) (by rw [e]; simp)).2
    simpa [heldVar] using HH

private theorem find_at {ms : List (KHold × VarId)} {x y : VarId}
    (hx : (KHold.at x, y) ∈ ms) (once : (ms.map Prod.fst).count (.at x) ≤ 1) :
    ms.find? (fun p => p.1 == .at x) = some (.at x, y) := by
  induction ms with
  | nil => cases hx
  | cons p ms ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · simp
    · have pos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) ht)
      by_cases e : p.1 = .at x
      · simp only [List.map_cons, e, List.count_cons_self] at once
        exact (Nat.not_lt_of_ge once (Nat.succ_lt_succ pos)).elim
      · simp [e, ih ht (by simpa [List.count_cons, e] using once)]

/-- The `find?` in `defHeld` uses just the first parameter for a slot.
Uniqueness ensures that every held parameter receives its holding. -/
private theorem param_held (J : JoinOk cx ke T W base defs b live atK plans)
    (hd : ((label, ps, body), pl) ∈ defs.zip plans)
    (once : ∀ x, pl.info.modes.count (.at x) ≤ 1)
    (hm : pl.info.modes.length = as.length) (hy : pl.ys.length = as.length)
    (modes : ∀ ma ∈ pl.info.modes.zip as, heldVar c.held ma.2 = (ma.1 != .none))
    {x y : VarId} (hp : (.var x, y) ∈ as.zip pl.ys) (hx : heldVar c.held (.var x) = true) :
    y ∈ (defHeld base (pl.info.modes.zip pl.ys)).map Prod.snd := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zip, Prod.mk.injEq] at eq
  simp only [List.length_zip, Nat.lt_min] at hi
  have hi' : i < pl.info.modes.length := hm.symm ▸ hi.1
  let m := pl.info.modes[i]
  have ha : (m, Atom.var x) ∈ pl.info.modes.zip as := by
    rw [← eq.1]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp [m]⟩
  have hmy : (m, y) ∈ pl.info.modes.zip pl.ys := by
    rw [← eq.2]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp [m]⟩
  have ne : m ≠ .none := bne_iff_ne.mp ((modes _ ha).symm.trans hx)
  unfold defHeld
  rw [List.map_append]
  generalize m = mode at hmy ne
  cases mode with
  | none => contradiction
  | append => exact List.mem_append_right _ (List.mem_map.mpr
      ⟨(base.lvl, y), List.mem_filterMap.mpr ⟨_, hmy, rfl⟩, rfl⟩)
  | «at» u =>
    have hf := find_at hmy (by rw [List.map_fst_zip (by omega)]; exact once _)
    obtain ⟨⟨l, w⟩, hw, rfl⟩ := List.mem_map.mp (at_entry J hd (List.of_mem_zip hmy).1)
    apply List.mem_append_left
    rw [List.map_map]
    exact List.mem_map.mpr ⟨_, hw, by simp [hf]⟩

private def atVar (ms : List (KHold × VarId)) (v : VarId) : VarId :=
  match ms.find? (fun p => p.1 == .at v) with
  | some (_, x) => x
  | none => v

private def appended (lvl : Nat) (ms : List (KHold × VarId)) : List (Nat × VarId) :=
  ms.filterMap fun (m, x) => if m == .append then some (lvl, x) else none

private def JumpHold (V : List VarId) (as : List Atom) (ys : List VarId) (s d : Nat × VarId) : Prop :=
  s.1 = d.1 ∧ JumpAtom V as ys (.var s.2) (.var d.2)

/-- Substituting arguments or parameters into the same mode list selects
the same positions in both the inherited and the appended holdings. -/
private theorem substitute (lvl : Nat) {ms : List KHold} {args : List Atom} {zs : List VarId}
    (len : zs.length = args.length)
    (modes : ∀ ma ∈ ms.zip args, heldVar c.held ma.2 = (ma.1 != .none))
    (paired : ∀ a z, (a, z) ∈ args.zip zs → JumpAtom V as ys a (.var z)) :
    let src := ms.zip (args.map argVar)
    let dst := ms.zip zs
    (∀ v ∈ V, JumpAtom V as ys (.var (atVar src v)) (.var (atVar dst v))) ∧
      LRel (JumpHold V as ys) (appended lvl src) (appended lvl dst) := by
  induction ms generalizing args zs with
  | nil => exact ⟨fun v hv => .keep (by simpa [atVar] using hv), .nil⟩
  | cons m ms ih =>
    cases args with
    | nil =>
      obtain rfl := List.eq_nil_of_length_eq_zero len
      exact ⟨fun v hv => .keep (by simpa [atVar] using hv), .nil⟩
    | cons a args =>
      cases zs with
      | nil => simp at len
      | cons z zs =>
        obtain ⟨ha, ht⟩ := ih (args := args) (zs := zs) (by simpa using len)
          (fun ma hm => modes ma (List.mem_cons_of_mem _ hm))
          (fun b y hy => paired b y (List.mem_cons_of_mem _ hy))
        have moved (hne : m ≠ .none) : JumpAtom V as ys (.var (argVar a)) (.var z) := by
          have h : heldVar c.held a = true := (modes (m, a) (List.mem_cons_self ..)).trans (bne_iff_ne.mpr hne)
          cases a with
          | var => exact paired _ _ (List.mem_cons_self ..)
          | lit => contradiction
        constructor
        · intro v hv
          by_cases e : m = .at v
          · simpa [atVar, e] using moved (by simp [e])
          · simpa [atVar, e] using ha v hv
        · by_cases e : m = .append
          · have h := LRel.cons (a := (lvl, argVar a)) (b := (lvl, z))
              (R := JumpHold V as ys) ⟨rfl, moved (by simp [e])⟩ ht
            simpa [appended, e] using h
          · simpa [appended, e] using ht

private theorem arrival_rel (entry : j.entry = base.held) (lvl : j.lvl = base.lvl)
    (len : ys.length = as.length) (modes : ∀ ma ∈ j.modes.zip as, heldVar c.held ma.2 = (ma.1 != .none)) :
    LRel (JumpHold base.live as ys) (arrival j as) (defHeld base (j.modes.zip ys)) := by
  obtain ⟨keep, extra⟩ := substitute (V := base.live) (as := as) (ys := ys) base.lvl len modes
    (fun _ _ hp => .param hp)
  unfold arrival defHeld
  rw [entry, lvl]
  generalize he : base.held = l
  have sub : ∀ s ∈ l, s.2 ∈ base.live := by
    intro s hs
    exact mem_live_held (List.mem_map_of_mem (he.symm ▸ hs))
  clear he
  induction l with
  | nil => exact extra
  | cons s l ih =>
    obtain ⟨hl, v⟩ := s
    have h := keep v (sub _ (List.mem_cons_self ..))
    refine .cons ?_ (ih fun a ha => sub a (List.mem_cons_of_mem _ ha))
    unfold JumpHold
    unfold atVar at h
    simp only
    split at h <;> split at h <;> simp_all only [and_self]

private theorem rename_holds {hs ht : List (Nat × VarId)} {he : List HoldE}
    (hm : LRel (HoldRel σ) he hs) (hn : (he.map (·.tag)).Nodup) (hp : LRel (JumpHold V as ys) hs ht) :
    ∃ τ, LRel (HoldRel τ) he ht ∧
      ∀ a ∈ he, JumpAtom V as ys (.var (σ a.tag)) (.var (τ a.tag)) := by
  induction hm generalizing ht with
  | nil => cases hp; exact ⟨σ, .nil, by simp⟩
  | @cons a s hE hS ha _ ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    cases hp with
    | @cons _ t _ _ hs ht =>
      obtain ⟨τ, hr, hi⟩ := ih hn.2 ht
      let τ' := fun i => if i = a.tag then t.2 else τ i
      have old (w : HoldE) (hw : w ∈ hE) : τ' w.tag = τ w.tag :=
        by simp [τ', show w.tag ≠ a.tag from fun e => hn.1 (List.mem_map.mpr ⟨w, hw, e⟩)]
      refine ⟨τ', .cons ⟨ha.1.trans hs.1, by simp [τ']⟩
        (hr.imp (fun w hw _ _ h => ⟨h.1, (old w hw).trans h.2⟩)), ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simpa [τ', ha.2] using hs.2
      · rw [old w hw]
        exact hi w hw

private theorem live_sub (J : JoinOk cx ke T W base defs b live atK plans) :
    ∀ z ∈ live, z ∈ base.live := by
  rw [J.live_eq]
  intro z hz
  simp only [Cfg.live, List.mem_eraseDups, joinBase, List.mem_append, SCtl.vars,
    show atomVars [] = [] from rfl, List.not_mem_nil, or_false] at hz ⊢
  left
  rcases hz with ((gam | held) | joins) | sk
  · left; left; left
    rw [mem_atomVars, List.mem_filterMap] at gam
    obtain ⟨a, ha, eq⟩ := gam
    rw [forget, Array.toList_map, List.mem_map] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    rw [mem_atomVars, List.mem_filterMap]
    refine ⟨v, hv, ?_⟩
    cases v with
    | none => exact eq
    | some a =>
      cases a with
      | lit => exact eq
      | var x =>
        simp only [id_eq] at eq
        split at eq <;> first | contradiction | exact eq
  · obtain ⟨s, hs, eq⟩ := List.mem_map.mp held
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨s, (List.mem_filter.mp hs).1, eq⟩)))
  · exact .inl (.inr joins)
  · exact .inr sk

private theorem LRel.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → l1.length = l2.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [LRel.length_eq t]

private theorem LRel.get {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → ∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ t, i + 1, h1, h2 => LRel.get t i (by simpa using h1) (by simpa using h2)

private theorem LRel.ofGet {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]) → LRel R l1 l2
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hl, h => .cons (h 0 (by simp) (by simp))
      (LRel.ofGet (by simpa using hl) fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Where `takeOver` puts the holding with tag `t`: the first argument that
carries it gives its new tag. -/
private def movedTag (n : Nat) (evs : List EV) (t : Nat) : Nat :=
  match evs.findIdx? (·.tag == some t) with
  | some i => n + i
  | none => t

private theorem takeOver_held (st : State) (evs : List EV) :
    (takeOver st evs).1.held = st.held.map fun h => { h with tag := movedTag st.tags evs h.tag } := by
  simp only [takeOver]
  apply List.map_congr_left
  intro h _
  unfold movedTag
  cases evs.findIdx? (·.tag == some h.tag) <;> rfl

private theorem takeOver_arg (st : State) (evs : List EV) (i : Nat) (hi : i < evs.length) :
    ∃ hw : i < (takeOver st evs).2.length, (takeOver st evs).2[i] =
      if (heldTag st.held evs[i]).isSome then { evs[i] with tag := some (st.tags + i) } else evs[i] :=
  ⟨by simpa [takeOver] using hi, by simp [takeOver, List.getElem_zipIdx]⟩

private theorem movedTag_lt {n : Nat} {evs : List EV} {t : Nat} (h : movedTag n evs t < n) :
    movedTag n evs t = t ∧ ∀ v ∈ evs, v.tag ≠ some t := by
  unfold movedTag at h ⊢
  cases e : evs.findIdx? (·.tag == some t) with
  | none =>
    refine ⟨rfl, fun v hv ht => ?_⟩
    have := List.findIdx?_eq_none_iff.mp e v hv
    simp [ht] at this
  | some i => simp only [e] at h; omega

private theorem movedTag_at {n : Nat} {evs : List EV} {t i : Nat} (hi : i < evs.length)
    (ht : evs[i].tag = some t) : ∃ k, ∃ hk : k < evs.length, k ≤ i ∧ evs[k].tag = some t ∧ movedTag n evs t = n + k := by
  unfold movedTag
  cases e : evs.findIdx? (·.tag == some t) with
  | none =>
    have := List.findIdx?_eq_none_iff.mp e _ (List.getElem_mem hi)
    simp [ht] at this
  | some k =>
    obtain ⟨hk, hp, hmin⟩ := List.findIdx?_eq_some_iff_getElem.mp e
    refine ⟨k, hk, ?_, by simpa using hp, rfl⟩
    exact Nat.le_of_not_lt fun lt => hmin i lt (by simp [ht])

private theorem movedTag_lt_len {n : Nat} {evs : List EV} {t : Nat} (ht : t < n) :
    movedTag n evs t < n + evs.length := by
  unfold movedTag
  cases e : evs.findIdx? (·.tag == some t) with
  | none => dsimp only; omega
  | some i =>
    obtain ⟨hi, _⟩ := List.findIdx?_eq_some_iff_getElem.mp e
    dsimp only; omega

/-- The renaming after the jump: a new tag `n + i` stands for the holding of
argument `i`, an old tag for itself. -/
private def backTag (n : Nat) (evs : List EV) (τ0 : Nat → VarId) (u : Nat) : VarId :=
  if n ≤ u then
    match (evs[u - n]?).bind (·.tag) with
    | some t => τ0 t
    | none => τ0 u
  else τ0 u

private theorem backTag_moved {n : Nat} {evs : List EV} {τ0 : Nat → VarId} {t : Nat} (ht : t < n) :
    backTag n evs τ0 (movedTag n evs t) = τ0 t := by
  unfold movedTag
  cases e : evs.findIdx? (·.tag == some t) with
  | none => simp [backTag, Nat.not_le.mpr ht]
  | some i =>
    obtain ⟨hi, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp e
    have hp' : evs[i].tag = some t := by simpa using hp
    simp [backTag, hi, hp']

private theorem movedTag_inj {n : Nat} {evs : List EV} {t t' : Nat} (ht : t < n) (ht' : t' < n)
    (e : movedTag n evs t = movedTag n evs t') : t = t' := by
  unfold movedTag at e
  cases e1 : evs.findIdx? (·.tag == some t) <;> cases e2 : evs.findIdx? (·.tag == some t') <;>
    simp only [e1, e2] at e
  · exact e
  · omega
  · omega
  · rename_i i k
    have := Nat.add_left_cancel e
    subst this
    obtain ⟨hi, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp e1
    obtain ⟨_, hp', _⟩ := List.findIdx?_eq_some_iff_getElem.mp e2
    simp only [beq_iff_eq] at hp hp'
    exact Option.some.inj (hp.symm.trans hp')

/-- What `takeOver` leaves: the holdings each under the tag `movedTag` gives,
related by a renaming `τ` to the target's; an older value keeps agreeing where
it reads a variable the target keeps; each new value agrees with its
parameter. An argument's old copy keeps the old tag, which nothing holds. -/
private theorem take_values {co : Cfg} {fr' : CoreK.Frame} {E : Array (Option EV)}
    (M : Agrees cx ke T W eid σ st c fr vs)
    (rel : LRel (JumpHold V as ys) c.held co.held)
    (param : ∀ x y, (.var x, y) ∈ as.zip ys → heldVar c.held (.var x) = true → y ∈ co.held.map Prod.snd)
    (sub : ∀ z ∈ live, z ∈ V)
    (fresh : ∀ y ∈ ys, y ∉ V) (nd : ys.Nodup) (typed : VarsTyped T as (ys.map T))
    (ha : LRel (VAgree (Match.ctx σ st c fr)) evs as) (below : ∀ ev ∈ evs, ev.Below st.tags)
    (bound : ∀ y ∈ ys, y.toNat < fr.env.size)
    (henv : fr'.env = fr.env.bind ys (evs.map EV.v)) :
    ∃ τ, LRel (HoldRel τ) (takeOver st evs).1.held co.held ∧ Distinct τ (takeOver st evs).1.held ∧
      ((takeOver st evs).1.held.map (·.tag)).Nodup ∧
      (∀ a ∈ (takeOver st evs).1.held, evalAtom fr'.env (.var (τ a.tag)) = some a.val ∧ T (τ a.tag) = a.ty) ∧
      (∀ ev a, (∀ z, a = .var z → z ∈ live) → ev.Below st.tags →
        VAgree (Match.ctx σ st c fr) ev a → VAgree ⟨τ, (takeOver st evs).1.held, co.held, E, fr'.env⟩ ev a) ∧
      LRel (VAgree ⟨τ, (takeOver st evs).1.held, co.held, E, fr'.env⟩) (takeOver st evs).2 (ys.map .var) := by
  have he : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel ha
  obtain ⟨τ0, hr, image⟩ := rename_holds M.held M.unique rel
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = backTag st.tags evs τ0 := ⟨_, rfl⟩
  refine ⟨τ, ?_⟩
  have hhe := takeOver_held st evs
  generalize (takeOver st evs).1.held = he' at hhe ⊢
  have back (a : HoldE) (ha : a ∈ st.held) : τ (movedTag st.tags evs a.tag) = τ0 a.tag :=
    hτ ▸ backTag_moved (M.tags a ha)
  have read {a d : Atom} (had : JumpAtom V as ys a d) : evalAtom fr'.env d = evalAtom fr.env a := by
    rw [henv, jump_eval he bound fresh nd had]
  have dest {a : Atom} {y : VarId} (had : JumpAtom V as ys a (.var y))
      (hy : co.held.any (·.2 == y) = true) : ∃ h ∈ st.held, a = .var (σ h.tag) ∧ τ0 h.tag = y := by
    obtain ⟨h, hh, e⟩ := LRel.any_var hr hy
    have hi := image h hh
    rw [e] at hi
    exact ⟨h, hh, jump_source fresh nd had hi, e⟩
  have tag {t : Nat} (hm : st.held.any (·.tag == t) = true) : ∃ h ∈ st.held, h.tag = t := by
    simpa using hm
  have src {u : Nat} (hm : he'.any (·.tag == u) = true) :
      ∃ a ∈ st.held, movedTag st.tags evs a.tag = u := by
    rw [hhe] at hm
    simpa using hm
  have lenA : as.length = evs.length := (LRel.length_eq ha).symm
  have lenY : ys.length = as.length := by simpa using typed.1.symm
  have argAt (i : Nat) (hi : i < evs.length) :
      evalAtom fr.env (as[i]'(lenA ▸ hi)) = some evs[i].v ∧ ValRel σ st.held c.held evs[i] (as[i]'(lenA ▸ hi)) :=
    LRel.get ha i hi _
  have zipAt (i : Nat) (hi : i < evs.length) : (as[i]'(lenA ▸ hi), ys[i]'(by omega)) ∈ as.zip ys :=
    List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  -- A held argument is the variable of its holding, which goes to its parameter.
  have heldArg (i : Nat) (hi : i < evs.length) {t : Nat} (ht : evs[i].tag = some t)
      (hm : st.held.any (·.tag == t) = true) : as[i]'(lenA ▸ hi) = .var (σ t) ∧ τ0 t = ys[i]'(by omega) := by
    have hva := (argAt i hi).2.1 t ht hm
    refine ⟨hva, ?_⟩
    have held := LRel.any_tag M.held hm
    have hy := param _ _ (hva ▸ zipAt i hi) (by simpa [heldVar] using held)
    obtain ⟨h, hh, e, hτ⟩ := dest (.param (hva ▸ zipAt i hi)) (by simpa using hy)
    obtain ⟨h', hh', rfl⟩ := tag hm
    rw [M.distinct h' hh' h hh (Atom.var.inj e)]
    exact hτ
  have hr' : LRel (HoldRel τ) he' co.held := by
    rw [hhe]
    have h1 : LRel (fun a b => HoldRel τ0 a b ∧ a ∈ st.held) st.held co.held :=
      LRel.imp hr fun a ha _ _ h => ⟨h, ha⟩
    have h2 := LRel.map (f := fun h : HoldE => { h with tag := movedTag st.tags evs h.tag }) (g := id)
      (R' := HoldRel τ) (fun a b h => ⟨h.1.1, (back a h.2).trans h.1.2⟩) h1
    simpa using h2
  have inHeld {b : HoldE} (hb : b ∈ st.held) : st.held.any (·.tag == b.tag) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp⟩
  have inHeld' {b : HoldE} (hb : b ∈ st.held) : he'.any (·.tag == movedTag st.tags evs b.tag) = true := by
    rw [hhe]; exact List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hb, by simp⟩
  -- A holding an argument carries is not one the target keeps under the old name.
  have unmoved {b : HoldE} (hb : b ∈ st.held) (hz : σ b.tag ∈ V) (hk : τ0 b.tag = σ b.tag) :
      movedTag st.tags evs b.tag = b.tag := by
    unfold movedTag
    cases e : evs.findIdx? (·.tag == some b.tag) with
    | none => rfl
    | some i =>
      obtain ⟨hi, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp e
      obtain ⟨_, hτ⟩ := heldArg i hi (by simpa using hp) (inHeld hb)
      exact absurd (by rw [← hτ, hk]; exact hz) (fresh _ (List.getElem_mem _))
  refine ⟨hr', ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha a' ha' e
    rw [hhe] at ha ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp ha'
    simp only at e ⊢
    rw [back b hb, back b' hb'] at e
    have hi := image b hb
    rw [e] at hi
    rw [M.distinct b hb b' hb' (Atom.var.inj (jump_source fresh nd hi (image b' hb')))]
  · rw [hhe, List.map_map]
    simp only [List.Nodup, List.pairwise_map, Function.comp_def]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp M.unique)
    exact fun hb hb' ne e => ne (movedTag_inj (M.tags _ hb) (M.tags _ hb') e)
  · intro a ha
    rw [hhe] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simp only
    rw [back b hb, read (image b hb), ← jump_type typed (image b hb)]
    exact M.vals b hb
  · intro ev a hl below' hv
    have hv : evalAtom fr.env a = some ev.v ∧ ValRel σ st.held c.held ev a := hv
    have had : JumpAtom V as ys a a := .keep fun z hz => sub z (hl z hz)
    refine ⟨(read had).trans hv.1, ?_, ?_⟩
    · intro u hu hm
      obtain ⟨b, hb, e⟩ := src hm
      have lt := below' u hu
      rw [← e] at lt
      obtain ⟨same, none⟩ := movedTag_lt lt
      rw [same] at e
      subst u
      have heq := hv.2.1 _ hu (inHeld hb)
      change a = .var (τ b.tag)
      have hi := image b hb
      have tb : τ b.tag = τ0 b.tag := by have := back b hb; rwa [same] at this
      rw [heq, tb]
      generalize τ0 b.tag = y at hi ⊢
      cases hi with
      | keep => rfl
      | param hp =>
        obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_zip, Prod.mk.injEq] at ei
        simp only [List.length_zip, Nat.lt_min] at hi
        have hi' : i < evs.length := lenA ▸ hi.1
        obtain ⟨t, et, hσ, hl'⟩ := (argAt i hi').2.2 _ ei.1 (LRel.any_tag M.held (inHeld hb))
        obtain ⟨b'', hb'', rfl⟩ := tag hl'
        exact absurd (M.distinct b'' hb'' b hb hσ ▸ et) (none _ (List.getElem_mem hi'))
    · intro z hz hm
      subst hz
      obtain ⟨h', hh', e⟩ := LRel.any_var hr' hm
      rw [hhe] at hh'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh'
      change τ (movedTag st.tags evs b.tag) = z at e
      rw [back b hb] at e
      have hi := image b hb
      rw [e] at hi
      have hσ : σ b.tag = z := Atom.var.inj (jump_source fresh nd hi had)
      have hzV : z ∈ V := sub z (hl z rfl)
      obtain ⟨t, et, ht, hl'⟩ := hv.2.2 z rfl (hσ ▸ LRel.any_tag M.held (inHeld hb))
      obtain ⟨b'', hb'', rfl⟩ := tag hl'
      have eb := M.distinct b'' hb'' b hb (ht.trans hσ.symm)
      have keep := unmoved hb (hσ ▸ hzV) (e.trans hσ.symm)
      refine ⟨b.tag, eb ▸ et, ?_, ?_⟩
      · have := back b hb
        rw [keep] at this
        exact this.trans e
      · have := inHeld' hb
        rwa [keep] at this
  · refine LRel.ofGet (by simp [takeOver]; omega) fun i hw hy => ?_
    have hi : i < evs.length := by simpa [takeOver] using hw
    obtain ⟨_, hwi⟩ := takeOver_arg st evs i hi
    have had : JumpAtom V as ys (as[i]'(lenA ▸ hi)) (.var (ys[i]'(by omega))) := .param (zipAt i hi)
    have hv := argAt i hi
    simp only [List.getElem_map]
    rw [hwi]
    split
    · rename_i hs
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨et, hm⟩ := Option.filter_eq_some_iff.mp ht
      obtain ⟨hva, hτ⟩ := heldArg i hi et hm
      obtain ⟨k, hk, ki, ek, mk⟩ := movedTag_at (n := st.tags) hi et
      have hki : k = i := by
        obtain ⟨_, hτk⟩ := heldArg k hk ek hm
        exact nd.eq_of_getElem_eq _ _ (hτk.symm.trans hτ)
      subst hki
      obtain ⟨b, hb, rfl⟩ := tag hm
      have hb' : τ (st.tags + k) = ys[k]'(by omega) := by rw [← mk, back b hb]; exact hτ
      refine ⟨(read had).trans hv.1, ?_, ?_⟩
      · intro u hu _
        cases hu
        exact congrArg Atom.var hb'.symm
      · intro z hz _
        cases hz
        refine ⟨_, rfl, hb', ?_⟩
        have := inHeld' hb
        rwa [mk] at this
    · rename_i hs
      have none : ∀ t, evs[i].tag = some t → st.held.any (·.tag == t) = false := by
        intro t et
        cases hm : st.held.any (·.tag == t)
        · rfl
        · exact absurd (by simp [heldTag, et, hm]) hs
      refine ⟨(read had).trans hv.1, ?_, ?_⟩
      · intro u hu hm
        obtain ⟨b, hb, e⟩ := src hm
        have lt := below _ (List.getElem_mem hi) u hu
        rw [← e] at lt
        rw [(movedTag_lt lt).1] at e
        subst u
        exact absurd (inHeld hb) (by rw [none _ hu]; simp)
      · intro z hz hm
        cases hz
        obtain ⟨b, hb, eq, _⟩ := dest had hm
        obtain ⟨t, et, _, hl'⟩ := hv.2.2 _ eq (LRel.any_tag M.held (inHeld hb))
        exact absurd hl' (by rw [none _ et]; simp)

/-! Entering the definition -/

variable {k : List CoreE.Frame} {x : CoreE.Ctx} {js : List JInfo} {vj xs : List EVar}

private theorem join_labels {defs : List (Label × List JParam × Expr)} {b : BlockId}
    {live : List VarId} {atK : List (EVar × VarId)} {plans : List Plan}
    (hj : JoinOk cx ke T W c defs b live atK plans) :
    (c.joins ++ plans.map (·.info)).map (·.label) = c.joins.map (·.label) ++ defs.map (·.1) := by
  rw [List.map_append]
  congr 1
  have h : ((defs.zip plans).map Prod.snd).map (fun p => p.info.label) =
      ((defs.zip plans).map Prod.fst).map Prod.fst := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun d hd => (hj.plan d hd).1
  rw [List.map_snd_zip (Nat.le_of_eq hj.len), List.map_fst_zip (Nat.le_of_eq hj.len.symm)] at h
  rw [List.map_map]
  exact h

/-- Peel off any intervening case merges to recover the join with its
original scope, agreements and plans together. -/
private theorem join_frame {kE : List CoreE.Frame} {sk : List SFrame}
    (kr : KontRel cx ke T W x kE sk js vj) (hk : kE = .join defs :: k) :
    ∃ base b live atK plans, JoinOk cx ke T W base defs b live atK plans ∧
      js = base.joins ++ plans.map Plan.info ∧
      KontRel cx ke T W x kE [.out b (live.map .var)] js vj ∧
      Agree x (forget base.gam (atK.map Prod.snd)) vj ∧ depth k = base.lvl ∧
      scopeDefs cx.e vj (js.map JInfo.label) defs = .ok () := by
  induction kr with
  | nil => contradiction
  | @frame f sf _ _ _ _ _ hf =>
    cases hk
    cases sf <;> contradiction
  | outCase _ _ _ _ _ ih => exact ih hk
  | outJoin ok kr sub ag dep sc nd fresh =>
    cases hk
    exact ⟨_, _, _, _, _, ok, rfl, .outJoin ok kr sub ag dep sc nd fresh, ag, dep, by
      rw [join_labels ok]; exact sc⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, hn, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
    · rw [ea, eb]
    · subst ea; exact (hn.1 (by rw [e]; exact List.mem_map_of_mem hb')).elim
    · subst eb; exact (hn.1 (by rw [← e]; exact List.mem_map_of_mem ha')).elim
    · exact nodup_map_inj hn.2 ha' hb' e

private theorem jump_target {rest : List JInfo}
    (J : JoinOk cx ke T W base defs b live atK plans)
    (hh : label ∈ defs.map Prod.fst)
    (hj : c.joins = (base.joins ++ plans.map Plan.info) ++ rest)
    (hl : (c.joins.map JInfo.label).Nodup) (hf : c.joins.find? (·.label == label) = some j) :
    ∃ ps body pl, defs.find? (·.1 == label) = some (label, ps, body) ∧
      ((label, ps, body), pl) ∈ defs.zip plans ∧ j = pl.info := by
  obtain ⟨⟨l, ps, body⟩, hd⟩ := Option.isSome_iff_exists.mp
    (show (defs.find? (·.1 == label)).isSome from by
      obtain ⟨d, hm, he⟩ := List.mem_map.mp hh
      exact List.find?_isSome.mpr ⟨d, hm, beq_iff_eq.mpr he⟩)
  have el : l = label := by simpa using List.find?_some hd
  subst l
  have mem : (label, ps, body) ∈ (defs.zip plans).map Prod.fst := by
    rw [List.map_fst_zip (Nat.le_of_eq J.len.symm)]
    exact List.mem_of_find?_eq_some hd
  obtain ⟨⟨d, pl⟩, hp, eq⟩ := List.mem_map.mp mem
  change d = _ at eq
  subst d
  have hin : pl.info ∈ c.joins := by
    rw [hj]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.of_mem_zip hp).2))
  have e : j.label = label := by simpa using List.find?_some hf
  exact ⟨ps, body, pl, hd, hp,
    nodup_map_inj hl (List.mem_of_find?_eq_some hf) hin (e.trans (J.plan _ hp).1.symm)⟩

private theorem def_scope {ls : List Label} (hs : scopeDefs cx.e vj ls defs = .ok ())
    (hm : (label, ps, body) ∈ defs) :
    ∃ vs', bindNames cx.e vj (ps.map Prod.fst) = .ok vs' ∧ scopeOk cx.e vs' ls body = .ok () := by
  induction defs with
  | nil => contradiction
  | cons d ds ih =>
    simp only [scopeDefs, CoreK.Except.bind_ok_iff] at hs
    obtain ⟨ns, hn, _, hb, ht⟩ := hs
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨ns, hn, hb⟩
    · exact ih ht hm

private theorem bind_names {e : EEntry} {vs xs vs' : List EVar} (h : bindNames e vs xs = .ok vs') :
    vs' = vs ++ xs ∧ ∀ v ∈ xs, v.toNat < e.vars.size ∧ v ∉ vs := by
  unfold bindNames at h
  rw [except_bind_ok] at h
  obtain ⟨check, res⟩ := h
  constructor
  · split at res
    · exact (Except.ok.inj res).symm
    · cases res
  · clear res
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.forIn_cons] at check
      split at check
      · rename_i hx
        split at check
        · cases check
        · rename_i hn
          exact List.forall_mem_cons.mpr ⟨⟨hx, by simpa using hn⟩, ih check⟩
      · cases check

private theorem bind_tags {env : Array (Option EV)} {n : Nat}
    (htags : ∀ (i : Nat) (ev : EV) t, (env[i]?).join = some ev → ev.tag = some t → t < n)
    (hb : ∀ ev ∈ evs, ev.Below n) :
    ∀ (i : Nat) (ev : EV) t, ((EEnv.bind env xs evs)[i]?).join = some ev → ev.tag = some t → t < n := by
  induction xs generalizing env evs with
  | nil => exact htags
  | cons v xs ih =>
    cases evs with
    | nil => exact htags
    | cons ev evs =>
      rw [EEnv.bind]
      refine ih ?_ (fun w hw => hb w (List.mem_cons_of_mem ev hw))
      intro i w t he ht
      simp only [Array.getElem?_setIfInBounds] at he
      split at he
      · split at he
        · cases he
          exact hb ev (List.mem_cons_self ..) t ht
        · contradiction
      · exact htags i w t he ht

private theorem agree_bind {x : CoreE.Ctx} {env : Array (Option EV)} {gam : Array (Option Atom)}
    (ha : Agree { x with envE := env } gam vs) (hr : LRel (VAgree x) evs as)
    (len : xs.length = as.length) (hs : ∀ v ∈ xs, v.toNat < env.size) :
    Agree { x with envE := EEnv.bind env xs evs } (bindG gam xs as) (vs ++ xs) := by
  induction hr generalizing xs env gam vs with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at len
    subst xs
    simpa [EEnv.bind, bindG] using ha
  | @cons ev a _ _ hva _ ih =>
    cases xs with
    | nil => simp at len
    | cons v xs =>
      have hv := hs v (List.mem_cons_self ..)
      rw [show vs ++ v :: xs = (vs ++ [v]) ++ xs by simp, EEnv.bind, bindG]
      refine ih ?_ (by simpa using len) (fun z hz => by simpa using hs z (List.mem_cons_of_mem v hz))
      intro z hz b hb
      by_cases he : z = v
      · subst z
        simp only [Array.getElem?_setIfInBounds, ↓reduceIte] at hb
        split at hb
        · cases hb
          exact ⟨ev, by simp [hv], hva⟩
        · contradiction
      · have ne : v.toNat ≠ z.toNat := fun e => he (UInt32.toNat_inj.mp e).symm
        simp only [Array.getElem?_setIfInBounds, ne, ↓reduceIte] at hb ⊢
        exact ha z (by simpa [he] using hz) b hb

private theorem plan_types (len : ys.length = ps.length)
    (ht : ∀ yt ∈ ys.zip ps, T yt.1 = yt.2.2.1) :
    ys.map T = ps.map (·.2.1) := by
  have h : ((ys.zip ps).map Prod.fst).map T =
      ((ys.zip ps).map Prod.snd).map (·.2.1) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left ht
  rw [List.map_fst_zip (Nat.le_of_eq len), List.map_snd_zip (Nat.le_of_eq len.symm)] at h
  exact h

private theorem enter_def (S : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ st c fr vs)
    (J : JoinOk cx ke T W base defs b live atK plans)
    (hd : ((label, ps, body), pl) ∈ defs.zip plans)
    (kr : KontRel cx ke T W (Match.ctx σ st c fr) st.kont [.out b (live.map .var)]
      (base.joins ++ plans.map Plan.info) vj)
    (ag : Agree (Match.ctx σ st c fr) (forget base.gam (atK.map Prod.snd)) vj)
    (dep : depth st.kont = base.lvl)
    (sc : scopeDefs cx.e vj ((base.joins ++ plans.map Plan.info).map JInfo.label) defs = .ok ())
    (labels : ((base.joins ++ plans.map Plan.info).map JInfo.label).Nodup)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) evs as) (tags : ∀ ev ∈ evs, ev.Below st.tags)
    (typed : VarsTyped T as pl.info.params)
    (modes : ∀ ma ∈ pl.info.modes.zip as, heldVar c.held ma.2 = (ma.1 != .none))
    (arrived : c.held = arrival pl.info as) :
    let co := defCfg base atK ps body pl plans b live
    let fr' := { fr with block := pl.info.block.toNat, pc := 0, env := fr.env.bind pl.ys (evs.map EV.v) }
    ps.length = evs.length ∧ ∃ τ, Match cx ke T W eid τ
      { st with ctl := .eval body, env := EEnv.bind st.env (ps.map Prod.fst) (takeOver st evs).2,
                held := (takeOver st evs).1.held, tags := st.tags + evs.length }
      co fr' (vj ++ ps.map Prod.fst) := by
  intro co fr'
  obtain ⟨_, lvl, entry, hm, hp, ⟨dest, hb, hps⟩, len, ht, fresh, nd, hw⟩ := J.plan _ hd
  have param (y : VarId) (hy : y ∈ pl.ys) : (y, T y) ∈ dest.params.toList := by
    rw [hps]; exact List.mem_map_of_mem (f := fun z => (z, T z)) hy
  have bound : ∀ y ∈ pl.ys, y.toNat < fr.env.size := by
    rw [M.envSize]
    exact fun y hy => (S.lowered.binds _ _ hb).1 _ (param y hy)
  have tys : pl.info.params = pl.ys.map T := hp.trans (plan_types len ht).symm
  rw [tys] at typed
  have hy : pl.ys.length = as.length := by simpa using typed.1.symm
  have hml : pl.info.modes.length = as.length := by rw [hm, List.length_map]; exact len.symm.trans hy
  have he : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel ha
  have hl : evs.length = as.length := by simpa using (evalAtoms_spec he).1
  have paired : LRel (JumpHold base.live as pl.ys) c.held co.held := by
    rw [arrived]
    exact arrival_rel entry lvl hy modes
  obtain ⟨τ, holds, distinct, unique, vals, transfer, args⟩ :=
    take_values (fr' := fr') (E := st.env) M.toAgrees paired
      (fun _ _ => param_held J hd (J.once _ hd) hml hy modes) (live_sub J) fresh nd typed ha tags bound rfl
  refine ⟨len.symm.trans (hy.trans hl.symm), τ, ?_⟩
  obtain ⟨_, hnames, bodyOk⟩ := def_scope sc (List.of_mem_zip hd).1
  obtain ⟨rfl, names⟩ := bind_names hnames
  let x1 : CoreE.Ctx := ⟨τ, (takeOver st evs).1.held, co.held, st.env, fr'.env⟩
  have keep : Keeps (Match.ctx σ st c fr) x1 live st.tags vj :=
    { agree := fun ev a hV hb hv => transfer ev a hV hb hv
      envE := fun _ _ => rfl
      envTags := fun v _ ev hv t => M.envTags v.toNat ev t hv }
  have keepE := keeps_bindE (x := x1) (xs := ps.map Prod.fst) (evs := (takeOver st evs).2)
    (V := live) (n := st.tags) (vsE := vj) (fun v hv => (names v hv).2)
    (fun v _ ev hv t => M.envTags v.toNat ev t hv)
  have grow : st.tags ≤ st.tags + evs.length := Nat.le_add_right _ _
  have newTags : ∀ w ∈ (takeOver st evs).2, w.Below (st.tags + evs.length) := by
    intro w hw t hwt
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hi' : i < evs.length := by simpa [takeOver] using hi
    obtain ⟨_, hwi⟩ := takeOver_arg st evs i hi'
    rw [hwi] at hwt
    split at hwt
    · cases hwt; omega
    · exact Nat.lt_of_lt_of_le (tags _ (List.getElem_mem hi') t hwt) grow
  obtain ⟨_, _, _, _, _, hstart⟩ := S.lowered.start
  have ctx : co.ctxVar = c.ctxVar := (S.lowered.ctxVar _ _ _ hw hstart).trans (M.ctxStart _ hstart).symm
  refine { entry := M.entry
           agree := ?_
           held := holds
           distinct := distinct
           unique := unique
           vals := vals
           ledger := M.ledger.trans (List.Perm.of_eq (by simp [takeOver_held, List.flatMap_map]))
           tags := ?_
           envTags := bind_tags (fun i ev t e et => Nat.lt_of_lt_of_le (M.envTags i ev t e et) grow) newTags
           kontTags := fun f hf ev he t et => Nat.lt_of_lt_of_le (M.kontTags f hf ev he t et) grow
           envSize := (Env.size_bind ..).trans M.envSize
           envESize := (EEnv.size_bind ..).trans M.envESize
           depth := dep
           kont := ?_
           labels := labels
           runCtx := ?_
           noCtx := fun hn => M.noCtx (ctx.symm.trans hn)
           ctxStart := fun _ h0 => S.lowered.ctxVar _ _ _ hw h0
           code := ?_
           ctl := rfl
           todo := fun _ _ h => by cases h
           wellScoped := by intro _ e; cases e; exact bodyOk
           ctlTags := by simp [Ctl.evs] }
  · have old := Agree.keep keep ag (fun _ hv => hv) (fun v _ z hz => by
      rw [J.live_eq]
      exact mem_live_gam (v := v.toNat) hz)
    exact agree_bind (x := x1) (env := st.env) (xs := ps.map Prod.fst) old args (by simp [len])
      (fun v hv => by rw [M.envESize]; exact (names v hv).1)
  · intro a ha
    rw [takeOver_held] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact movedTag_lt_len (M.tags b hb)
  · exact ⟨vj, fun _ hv => List.mem_append_left _ hv,
      KontRel.keep (sk := [.out b (live.map .var)]) (keep.trans keepE) kr
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SFrame.vars, atomVars_map_var]
          exact fun _ hv => hv) (fun _ hv => hv) M.kontTags⟩
  · intro cv hcv
    obtain ⟨⟨blk₀, hb₀, hin⟩, k, n, hE, hK, hkind⟩ := M.runCtx cv (ctx.symm.trans hcv)
    have ne : pl.info.block.toNat ≠ 0 := by
      intro e
      rw [e, hstart] at hw
      have bad := congrArg Cfg.sk (Option.some.inj hw)
      cases bad
    have free : cv ∉ pl.ys := fun hm => (S.lowered.inputs _ _ _ hb hb₀).2.1 ne _ (param cv hm) hin
    exact ⟨⟨blk₀, hb₀, hin⟩, k, n, hE, (Env.get_bind_not_mem free).trans hK, hkind⟩
  · obtain ⟨blk, heq, hi⟩ := S.lowered.blocks _ _ hw
    exact .inl ⟨blk, heq, hi⟩

private theorem impl_jump {ss : List Stmt} {ed : Edge} (hi : Impl cx ke T W c ss ed)
    (hc : c.ctl = .clean [] (.jump label as)) :
    ss = [] ∧ ∃ j, c.joins.find? (·.label == label) = some j ∧
      ed = .jump { block := j.block, args := as.toArray } ∧ VarsTyped T as j.params ∧
      (∀ ma ∈ j.modes.zip as, heldVar c.held ma.2 = (ma.1 != .none)) ∧ c.held = arrival j as := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | cleanJump he hf ht hm ha =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, hf, rfl, ht, hm, ha⟩
  | _ => simp_all

private theorem quiet_jump {p : Program} {st : CoreK.State} {tr : List Event} {h : THost}
    {blk dest : Block} {args : List Atom} {ys : List VarId} {ws : List Value}
    (hr : st.status = .run) (hs : st.stack = [fr])
    (hb : fr.blk p = blk) (hend : blk.stmts.toList.drop fr.pc = [])
    (hed : blk.edge = .jump { block := b, args := args.toArray })
    (hd : (p.entry fr.entry).blocks[b.toNat]? = some dest)
    (hps : dest.params.toList = ys.map fun y => (y, T y)) (he : evalAtoms fr.env args = some ws) :
    tK p h (st, tr) =
      ({ st with stack := [{ fr with block := b.toNat, pc := 0, env := fr.env.bind ys ws }] }, tr) := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  rw [tK_quiet hr (by simp [eventK, hr, hs, hb, hn, hed]) (by simp [waitsK, hr, hs, hb, hn, hed])]
  simp [step, hr, hs, hb, hn, execEdge, hed, goto, hd, he, hps, Function.comp_def]

private theorem jump_step (S : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ st c fr vs)
    (hrun : st.status = .run) (hr : ks.status = .run) (hs : ks.stack = [fr]) (store : st.store = ks.store)
    (he : st.ctl = .clean [] (.jump label evs)) (hc : c.ctl = .clean [] (.jump label as))
    (ha : LRel (VAgree (Match.ctx σ st c fr)) evs as) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) := by
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc])
  obtain ⟨hend, j, hf, hed, ht, hm, har⟩ := impl_jump hi hc
  have kont := M.kont
  rw [KontOk, hc] at kont
  obtain ⟨defs, k, _, _, js, rest, vj, hk, hh, hj, _, kr, _⟩ := kont
  obtain ⟨base, b, live, atK, plans, J, rfl, target, ag, dep, sc⟩ := join_frame kr hk
  obtain ⟨ps, body, pl, found, hd, rfl⟩ := jump_target J hh hj M.labels hf
  obtain ⟨_, _, _, _, _, ⟨dest, hdest, hp⟩, _, _, _, _, hw⟩ := J.plan _ hd
  have labels := M.labels
  rw [hj, List.map_append] at labels
  have tags := M.ctlTags
  rw [he, Ctl.evs] at tags
  obtain ⟨len, τ, after⟩ := enter_def S M J hd target ag (by rw [hk]; exact dep)
    sc (List.nodup_append.mp labels).1 ha tags ht hm har
  have hent : (kprog cx es).entry fr.entry = ke := by simp [Program.entry, M.entry, S.entry]
  have stepK := quiet_jump (h := h) (tr := tr) (p := kprog cx es) (T := T) (ys := pl.ys)
    hr hs (by simp [CoreK.Frame.blk, hent, hb]) hend hed (by rw [hent]; exact hdest) hp
    (evalAtoms_of_lrel ha)
  have stepE' : tE cx.p cx.e h (st, tr) =
      ({ st with ctl := .eval body, env := EEnv.bind st.env (ps.map Prod.fst) (takeOver st evs).2,
                 held := (takeOver st evs).1.held, tags := st.tags + evs.length }, tr) := by
    rw [tE_quiet hrun (by simp [eventE, he]) (by simp [waitsE, he])]
    simp [stepE, hrun, he, cleanE, hk, found, len, takeOver]
  apply one_step hs
  rw [stepK, stepE']
  exact ⟨rfl, hrun.trans hr.symm, store, fun _ => ⟨_, _, rfl, .inl ⟨τ, _, after⟩⟩⟩

theorem p19 : CleanDoneGoal := by
  intro cx ke T W eid es h x y S R run pick
  obtain ⟨st, tr⟩ := x
  obtain ⟨ks, tr'⟩ := y
  obtain ⟨hte, hst, store, hm⟩ := R
  simp only at hte hst store hm run pick
  subst tr'
  obtain ⟨c, fr, hs, hm⟩ := hm run
  have hr := hst.symm.trans run
  rcases hm with ⟨σ, vs, M⟩ | M
  · have ctl := M.ctl
    rcases pick with ⟨l, args, he⟩ | ⟨k, vals, given, handed, he⟩
    · obtain ⟨as, hc, ha⟩ : ∃ as, c.ctl = .clean [] (.jump l as) ∧
          LRel (VAgree (Match.ctx σ st c fr)) args as := by
        rw [he] at ctl
        cases eq : c.ctl with
        | clean todo n =>
          rw [eq] at ctl
          cases n <;> simp [CtlRel, NextRel] at ctl
          obtain ⟨rfl, rfl, ha⟩ := ctl
          exact ⟨_, rfl, ha⟩
        | _ => rw [eq] at ctl; contradiction
      exact jump_step S M run hr hs store he hc ha
    · rw [he] at ctl
      cases eq : c.ctl with
      | clean todo n =>
        rw [eq] at ctl
        cases n <;> simp only [CtlRel, List.map_nil, NextRel, and_false] at ctl
        obtain ⟨rfl, rfl, hv, hg, hh⟩ := ctl
        have none : st.held.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
        exact exit_step S ⟨M.entry, codeAt_first M.code (by simp [eq]), k, vals, given, handed,
          _, _, he, eq, hv, hg, hh, by simpa [none] using (M.todo _ _ he).2.2 _ _ _ _ rfl⟩ run hr hs store
      | _ => rw [eq] at ctl; contradiction
  · exact exit_step S M run hr hs store

end
