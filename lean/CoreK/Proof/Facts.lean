/-
What a successful `check` establishes, unpacked into the facts the proof uses.
-/
import CoreK.Proof.Typing

namespace CoreK

variable {p : Program}

theorem check_sigma (h : check p = .ok ()) : checkSigma p = .ok () := by
  simp only [check, Except.bind_unit_ok] at h
  exact h.1

theorem check_entry (h : check p = .ok ()) {eid : Nat} (he : eid < p.entries.size) :
    checkEntry p eid = .ok () := by
  simp only [check, Except.bind_unit_ok] at h
  exact forIdx_ok h.2 eid he

/-! ## Σ -/

structure SigmaFacts (p : Program) : Prop where
  types : p.types.size < noRef.toNat
  storage : ∀ k (hk : k < p.storages.size), (p.kindOf p.storages[k].content).isBase = true ∧
    ∀ j (hj : j < p.storages[k].locators.size), p.subsetTy p.storages[k].locators[j] = true
  reqParams : ∀ k (hk : k < p.requests.size) j (hj : j < p.requests[k].params.size),
    p.subsetTy p.requests[k].params[j] = true
  reqTake : ∀ k (hk : k < p.requests.size) j (hj : j < p.requests[k].take.size),
    p.requests[k].take[j].toNat < p.requests[k].params.size
  replyPayload : ∀ k (hk : k < p.requests.size) j (hj : j < p.requests[k].replies.size)
    i (hi : i < p.requests[k].replies[j].payload.size), p.subsetTy p.requests[k].replies[j].payload[i] = true
  contracts : ∀ k (hk : k < p.contracts.size), checkContract p p.contracts[k] = .ok ()

theorem validatePos_ok {w : Where} {code : String} {pos : Array UInt32} {size : Nat}
    (h : validatePos w code pos size = .ok ()) : ∀ j (hj : j < pos.size), pos[j].toNat < size := by
  intro j hj
  have := forIdx_ok h j hj
  simp only [req_ok, Array.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    decide_eq_true_eq] at this
  exact this

theorem Array.all_get {α : Type} {f : α → Bool} {xs : Array α} (h : xs.all f = true) :
    ∀ j (hj : j < xs.size), f xs[j] = true :=
  Array.all_eq_true.mp h

theorem sigma_facts (h : checkSigma p = .ok ()) : SigmaFacts p := by
  simp only [checkSigma, Except.bind_unit_ok, req_ok] at h
  obtain ⟨ht, hs, hr, hc, -⟩ := h
  refine ⟨by simpa using ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have := forIdx_ok hs k hk
    simp only [req_ok, Array.getElem?_eq_getElem hk, Option.getD_some, Bool.and_eq_true] at this
    exact ⟨this.2, Array.all_get this.1⟩
  · intro k hk j hj
    have := forIdx_ok hr k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok,
      Bool.and_eq_true] at this
    exact Array.all_get this.1.1 j hj
  · intro k hk j hj
    have := forIdx_ok hr k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok] at this
    exact validatePos_ok this.2.1 j hj
  · intro k hk j hj i hi
    have := forIdx_ok hr k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok] at this
    have := forIdx_ok this.2.2 j hj
    simp only [Array.getElem?_eq_getElem hj, Option.getD_some, Except.bind_unit_ok, req_ok] at this
    exact Array.all_get this.2.1 i hi
  · intro k hk
    have := forIdx_ok hc k hk
    simpa [Array.getElem?_eq_getElem hk] using this

structure ContractFacts (p : Program) (c : Contract) : Prop where
  inputs : ∀ j (hj : j < c.inputs.size), p.subsetTy c.inputs[j] = true
  outputs : ∀ j (hj : j < c.outputs.size), p.subsetTy c.outputs[j] = true
  take : ∀ j (hj : j < c.take.size), c.take[j].toNat < c.inputs.size
  give : ∀ k (hk : k < c.exits.size), (c.exits[k].kind = .ok ∨ c.exits[k].give = #[]) ∧
    ∀ j (hj : j < c.exits[k].give.size), c.exits[k].give[j].toNat < c.outputs.size

theorem contract_facts {c : Contract} (h : checkContract p c = .ok ()) : ContractFacts p c := by
  simp only [checkContract, Except.bind_unit_ok, req_ok, Bool.and_eq_true] at h
  obtain ⟨-, hio, ht, hx⟩ := h
  have hall := Array.all_get hio
  refine ⟨fun j hj => ?_, fun j hj => ?_, validatePos_ok ht, fun k hk => ?_⟩
  · have := hall j (by simp; omega)
    rwa [Array.getElem_append_left hj] at this
  · have := hall (c.inputs.size + j) (by simp; omega)
    simpa [Array.getElem_append_right] using this
  · have := forIdx_ok hx k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok,
      Bool.or_eq_true, beq_iff_eq] at this
    obtain ⟨-, h2, h3⟩ := this
    exact ⟨by simpa [Array.isEmpty_iff] using h2, validatePos_ok h3⟩

theorem contractOf_mem {name : String} {c : Contract} (h : p.contractOf name = some c) :
    ∃ k, ∃ hk : k < p.contracts.size, p.contracts[k] = c := by
  have := Array.mem_of_find?_eq_some h
  exact Array.mem_iff_getElem.mp this

theorem contractOf_facts (hs : SigmaFacts p) {name : String} {c : Contract} (h : p.contractOf name = some c) :
    ContractFacts p c := by
  obtain ⟨k, hk, rfl⟩ := contractOf_mem h
  exact contract_facts (hs.contracts k hk)


/-! ## Entries -/

structure EntryFacts (p : Program) (eid : Nat) : Prop where
  contract : p.contractOf (p.entry eid).name = some (ctxOf p eid).c
  inputs : (p.entry eid).inputs = (ctxOf p eid).c.inputs
  outputs : (p.entry eid).outputs = (ctxOf p eid).c.outputs
  dsSize : (ctxOf p eid).ds.size = (p.entry eid).vars.size
  sites : validateSites (ctxOf p eid) = .ok ()
  back : validateSitesBack (ctxOf p eid) = .ok ()
  nonempty : 0 < (p.entry eid).blocks.size
  firstParams : (((p.entry eid).blocks[0]?.getD default).params.map (fun (x : VarId × TyId) => x.2)) =
    (ctxOf p eid).c.inputs
  firstHolds : ((p.entry eid).blocks[0]?.getD default).contract.holds.toList.Perm
    (pickVars (((p.entry eid).blocks[0]?.getD default).params.map (fun (x : VarId × TyId) => x.1))
      (ctxOf p eid).c.take)
  blocks : ∀ b, b < (p.entry eid).blocks.size → checkBlock (ctxOf p eid) b = .ok ()

theorem ctxOf_e (p : Program) (eid : Nat) : (ctxOf p eid).e = p.entry eid := rfl
theorem ctxOf_p (p : Program) (eid : Nat) : (ctxOf p eid).p = p := rfl

theorem entry_facts {eid : Nat} (h : checkEntry p eid = .ok ()) : EntryFacts p eid := by
  simp only [checkEntry, Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, ⟨⟨-, hi⟩, ho⟩, hds, hne, hs, hb, hfp, hfh, hbl⟩ := h
  refine ⟨?_, hi, ho, hds, hs, hb, by simpa [ctxOf_e, decide_eq_true_eq] using of_decide_eq_true hne, hfp, List.isPerm_iff.mp hfh, forIdx_ok hbl⟩
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
  simp only [ctxOf, Program.entry] at hc' ⊢
  rw [hc']; rfl

end CoreK
