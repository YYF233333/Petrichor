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
  storageSize : p.storages.size < noRef.toNat
  storage : ∀ k (hk : k < p.storages.size), (p.kindOf p.storages[k].content).isBase = true
  reqTake : ∀ k (hk : k < p.requests.size) j (hj : j < p.requests[k].take.size),
    p.requests[k].take[j].toNat < p.requests[k].params.size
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
  obtain ⟨ht, -, -, hs, hr, -, hc, -⟩ := h
  have bound : ∀ t ∈ p.tableSizes, t.2 < noRef.toNat := by
    simpa [Program.oversized] using ht
  refine ⟨bound ("the type table", p.types.size) (by simp [Program.tableSizes]),
    bound ("Σ③", p.storages.size) (by simp [Program.tableSizes]), ?_, ?_, ?_⟩
  · intro k hk
    have := forIdx_ok hs k hk
    simp only [Except.bind_unit_ok, req_ok, Array.getElem?_eq_getElem hk, Option.getD_some, Bool.and_eq_true] at this
    exact this.1.2
  · intro k hk j hj
    have := forIdx_ok hr k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok] at this
    exact validatePos_ok this.2.2.1 j hj
  · intro k hk
    have := forIdx_ok hc k hk
    simpa [Array.getElem?_eq_getElem hk] using this

structure ContractFacts (p : Program) (c : Contract) : Prop where
  inputs : ∀ j (hj : j < c.inputs.size), p.subsetTy c.inputs[j] = true
  outputs : ∀ j (hj : j < c.outputs.size), p.subsetTy c.outputs[j] = true

theorem contract_facts {c : Contract} (h : checkContract p c = .ok ()) : ContractFacts p c := by
  simp only [checkContract, Except.bind_unit_ok, req_ok] at h
  have hall := Array.all_get h.2.1
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := hall j (by simp; omega)
    rwa [Array.getElem_append_left hj] at this
  · have := hall (c.inputs.size + j) (by simp; omega)
    simpa [Array.getElem_append_right] using this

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
  blocks : ∀ b, b < (p.entry eid).blocks.size → checkBlock (ctxOf p eid) b = .ok ()

theorem ctxOf_e (p : Program) (eid : Nat) : (ctxOf p eid).e = p.entry eid := rfl
theorem ctxOf_p (p : Program) (eid : Nat) : (ctxOf p eid).p = p := rfl

theorem entry_facts {eid : Nat} (h : checkEntry p eid = .ok ()) : EntryFacts p eid := by
  simp only [checkEntry, Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, ⟨⟨-, hi⟩, ho⟩, hds, hne, hs, hb, hfp, hbl⟩ := h
  refine ⟨?_, hi, ho, hds, hs, hb, of_decide_eq_true hne, hfp, forIdx_ok hbl⟩
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
  simp only [ctxOf, Program.entry] at hc' ⊢
  rw [hc']; rfl

end CoreK
