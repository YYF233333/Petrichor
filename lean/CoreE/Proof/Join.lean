/-
Theorem 2, `make`: several holdings become one.

`gone st evs` are the tags of the holdings that the operands `evs` bring along.
The lowering checked that no holding is brought twice and that each operand
whose type carries a holding has one (`partsHeld`), and theorem 1 gives the
operands their types. So what the operands have to release is what those
holdings have, and the rest of the frame's ledger is untouched (`joined`).
-/
module

public import CoreE.Proof.Case
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower

public section

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar} {evs : List EV} {as : List Atom}

/-- The tags of the holdings that `evs` bring along, in their order. -/
@[expose] def gone (st : State) (evs : List EV) : List Nat := evs.filterMap (heldTag st.held)

theorem heldTag_some {ev : EV} {t : Nat} (h : heldTag st.held ev = some t) :
    ev.tag = some t ∧ ∃ a ∈ st.held, a.tag = t := by
  obtain ⟨ht, hh⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨ht, by simpa using hh⟩

/-- An operand brings a holding exactly where the lowering has its atom among
its holdings, and then it is that one. -/
theorem heldTag_atom {ev : EV} {a : Atom} (hr : LRel (HoldRel σ) st.held c.held)
    (ha : VAgree (Match.ctx σ st c fr) ev a) :
    (∀ t, heldTag st.held ev = some t → a = .var (σ t) ∧ heldVar c.held a = true) ∧
    (heldTag st.held ev = none → heldVar c.held a = false) := by
  refine ⟨fun t h => ?_, fun h => ?_⟩
  · obtain ⟨ht, hh⟩ := Option.filter_eq_some_iff.mp h
    have e := ha.2.1 t ht hh
    exact ⟨e, by rw [e]; exact hr.any_tag hh⟩
  · cases a with
    | lit => rfl
    | var y =>
      refine Bool.eq_false_iff.mpr fun hm => ?_
      obtain ⟨t, ht, -, hh⟩ := ha.2.2 y rfl hm
      have : heldTag st.held ev = some t := Option.filter_eq_some_iff.mpr ⟨ht, hh⟩
      rw [h] at this; cases this

/-- The lowering retires the names of the same holdings. -/
theorem movedVars_gone (hr : LRel (HoldRel σ) st.held c.held) (ha : LRel (VAgree (Match.ctx σ st c fr)) evs as) :
    movedVars c.held as = (gone st evs).map σ := by
  induction ha with
  | nil => rfl
  | @cons ev a _ _ h _ ih =>
    obtain ⟨h1, h2⟩ := heldTag_atom hr h
    simp only [movedVars, gone, List.filterMap_cons] at ih ⊢
    rw [ih]
    cases ht : heldTag st.held ev with
    | some t =>
      obtain ⟨rfl, hh⟩ := h1 t ht
      simp only [heldVar] at hh
      simp [hh]
    | none =>
      have := h2 ht
      cases a with
      | lit => rfl
      | var y =>
        simp only [heldVar] at this
        simp [this]

/-- What holding `t` of `held` has to release. -/
def tokensOf (held : List HoldE) (t : Nat) : List Value := ((held.find? (·.tag == t)).map (·.val.tokens)).getD []

theorem find_tag {held : List HoldE} (hu : (held.map HoldE.tag).Nodup) {a : HoldE} (ha : a ∈ held) :
    held.find? (·.tag == a.tag) = some a := by
  cases hf : held.find? (·.tag == a.tag) with
  | none => exact absurd (List.find?_eq_none.mp hf a ha) (by simp)
  | some b =>
    have hb := List.mem_of_find?_eq_some hf
    have ht : b.tag = a.tag := beq_iff_eq.mp (List.find?_some (p := fun b : HoldE => b.tag == a.tag) hf)
    rcases List.mem_cons.mp ((split_tag ha hu).mem_iff.mp hb) with rfl | hb'
    · rfl
    · exact absurd ht (bne_iff_ne.mp (List.mem_filter.mp hb').2)

theorem tokensOf_mem {held : List HoldE} (hu : (held.map HoldE.tag).Nodup) {a : HoldE} (ha : a ∈ held) :
    tokensOf held a.tag = a.val.tokens := by
  rw [tokensOf, find_tag hu ha]; rfl

/-- The holdings `ts` and the rest account for all. -/
theorem split_tags : ∀ {ts : List Nat} {held : List HoldE}, ts.Nodup → (held.map HoldE.tag).Nodup →
    (∀ t ∈ ts, ∃ a ∈ held, a.tag = t) →
    (held.flatMap (·.val.tokens)).Perm
      (ts.flatMap (tokensOf held) ++ (held.filter fun a => !ts.contains a.tag).flatMap (·.val.tokens))
  | [], held, _, _, _ => by rw [List.filter_eq_self.mpr (by simp)]; exact .refl _
  | t :: ts, held, hn, hu, hm => by
    obtain ⟨hout, hts⟩ := List.nodup_cons.mp hn
    obtain ⟨a, ha, rfl⟩ := hm t (List.mem_cons_self ..)
    let rest := held.filter (·.tag != a.tag)
    have hru : (rest.map HoldE.tag).Nodup := hu.sublist (List.filter_sublist.map _)
    have hrm : ∀ t ∈ ts, ∃ b ∈ rest, b.tag = t := fun t ht => by
      obtain ⟨b, hb, rfl⟩ := hm t (List.mem_cons_of_mem _ ht)
      exact ⟨b, List.mem_filter.mpr ⟨hb, bne_iff_ne.mpr fun e => hout (e ▸ ht)⟩, rfl⟩
    have ih := split_tags hts hru hrm
    have same : ts.flatMap (tokensOf rest) = ts.flatMap (tokensOf held) := by
      apply flatMap_congr'
      intro t ht
      obtain ⟨b, hb, rfl⟩ := hrm t ht
      rw [tokensOf_mem hru hb, tokensOf_mem hu (List.mem_filter.mp hb).1]
    have filt : rest.filter (fun b => !ts.contains b.tag) = held.filter fun b => !(a.tag :: ts).contains b.tag := by
      rw [List.filter_filter]
      refine List.filter_congr fun b _ => ?_
      by_cases e : b.tag = a.tag <;> simp [e]
    rw [same, filt] at ih
    refine ((split_tag ha hu).flatMap_right _).trans ?_
    rw [List.flatMap_cons, List.flatMap_cons, tokensOf_mem hu ha, List.append_assoc]
    exact ih.append_left _

/-- Operands release what the holdings have that they bring. -/
private theorem brought {k : Program} (A : Agrees cx ke T W eid σ st c fr vs) (hp : PartFacts k)
    (howns : k.owns = cx.sig.owns) : ∀ {evs : List EV} {as : List Atom} {tys : List TyId},
    LRel (VAgree (Match.ctx σ st c fr)) evs as → (cx.sig.ownArgs as tys).all (heldVar c.held) = true →
    k.hasTys (evs.map EV.v) tys = true → (∀ t ∈ tys, k.lent t = false) →
    (evs.map EV.v).flatMap Value.tokens = (gone st evs).flatMap (tokensOf st.held)
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, [], .cons _ _, _, h, _ => by cases h
  | ev :: evs, a :: as, t :: tys, .cons h rest, held, typed, plain => by
    simp only [List.map_cons, Program.hasTys, Bool.and_eq_true] at typed
    rw [ownArgs_cons, List.all_append, Bool.and_eq_true] at held
    have ih := brought A hp howns rest held.2 typed.2 fun u hu => plain u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, List.flatMap_cons, ih]
    change _ = (List.filterMap (heldTag st.held) (ev :: evs)).flatMap _
    rw [List.filterMap_cons]
    obtain ⟨h1, h2⟩ := heldTag_atom A.held h
    cases ht : heldTag st.held ev with
    | some u =>
      obtain ⟨rfl, -⟩ := h1 u ht
      obtain ⟨-, b, hb, rfl⟩ := heldTag_some ht
      have : ev.v = b.val := Option.some.inj (h.1.symm.trans (A.vals b hb).1)
      rw [List.flatMap_cons, tokensOf_mem A.unique hb, this]; rfl
    | none =>
      have ho : k.owns t = false := by
        refine Bool.eq_false_iff.mpr fun ho => ?_
        have := held.1
        rw [howns] at ho
        simp [ho, h2 ht] at this
      rw [tokens_of_free hp typed.1 (plain t (List.mem_cons_self ..)) ho]; rfl

/-- What a frame holds is what the operands of a `make` have to release, and what
the holdings that they do not bring have. -/
theorem joined {tys : List TyId} {k : Program} (A : Agrees cx ke T W eid σ st c fr vs)
    (ha : LRel (VAgree (Match.ctx σ st c fr)) evs as) (parts : partsHeld cx c as tys = true)
    (hp : PartFacts k) (typed : k.hasTys (evs.map EV.v) tys = true)
    (plain : ∀ t ∈ tys, k.lent t = false) (howns : k.owns = cx.sig.owns) :
    (gone st evs).Nodup ∧ fr.held.Perm ((evs.map EV.v).flatMap Value.tokens ++
      (st.held.filter fun a => !(gone st evs).contains a.tag).flatMap (·.val.tokens)) := by
  simp only [partsHeld, Bool.and_eq_true, beq_iff_eq] at parts
  have nd : (gone st evs).Nodup := by
    obtain ⟨sub, nd⟩ := eraseDups_sublist_nodup (movedVars c.held as)
    rw [sub.eq_of_length parts.2, movedVars_gone A.held ha] at nd
    exact List.Pairwise.imp (fun h e => h (congrArg σ e)) (List.pairwise_map.mp nd)
  refine ⟨nd, A.ledger.trans ?_⟩
  rw [brought A hp howns ha parts.1 typed plain]
  refine split_tags nd A.unique fun t ht => ?_
  obtain ⟨ev, -, h⟩ := List.mem_filterMap.mp ht
  exact (heldTag_some h).2

end CoreE
