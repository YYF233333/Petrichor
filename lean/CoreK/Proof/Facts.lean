/-
What a successful `check` establishes, unpacked into the facts the proof uses.
-/
module

public import CoreK.Proof.Typing
public import CoreK.Statement
import all CoreK.Value
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics
import all CoreK.Statement

public section

namespace CoreK

variable {p : Program}

theorem check_sigma (h : check p = .ok ()) : checkSigma p = .ok () := by
  simp only [check, Except.bind_unit_ok] at h
  exact h.1

theorem check_entry (h : check p = .ok ()) {eid : Nat} (he : eid < p.entries.size) :
    checkEntry p eid = .ok () := by
  simp only [check, Except.bind_unit_ok] at h
  exact forIdx_ok h.2.2 eid he

theorem check_whole (h : check p = .ok ()) : checkWhole p = .ok () := by
  simp only [check, Except.bind_unit_ok] at h
  exact h.2.1

/-! ## Σ -/

/-- The checks `checkSigma` is made of. -/
structure SigmaRows (p : Program) : Prop where
  pending : p.pending = none
  sizes : ∀ t ∈ p.tableSizes, t.2 < noRef.toNat
  keys : checkKeys p = .ok ()
  context : checkContext p = .ok ()
  types : checkTypes p = .ok ()
  classes : checkClasses p = .ok ()
  storages : checkStorages p = .ok ()
  prims : checkPrims p = .ok ()
  requests : checkRequests p = .ok ()
  callPres : p.callPres.length ≤ 1
  contracts : checkContracts p = .ok ()
  marks : checkMarks p = .ok ()
  above : checkAbove p = .ok ()
  dispatch : checkDispatch p = .ok ()

theorem sigma_rows (h : checkSigma p = .ok ()) : SigmaRows p := by
  simp only [checkSigma, Except.bind_unit_ok, req_ok] at h
  obtain ⟨pending, sizes, keys, context, types, classes, storages, prims, requests, calls, contracts, marks, -, above, dispatch⟩ := h
  exact ⟨by simpa using pending, by simpa [Program.oversized] using sizes, keys, context, types, classes, storages, prims, requests,
    of_decide_eq_true (Bool.and_eq_true_iff.mp calls).1, contracts, marks, above, dispatch⟩

structure SigmaFacts (p : Program) : Prop where
  types : p.types.size < noRef.toNat
  storageSize : p.storages.size < noRef.toNat
  resumes : ∀ n ∈ p.types, ∀ t ∈ n.parts, p.kindOf t ≠ .ctx
  parts : PartFacts p
  unowned : ∀ t c, p.kindOf t = .unowned c → p.owns c = true
  contents : ∀ s ∈ p.storages, p.kindOf s.content ≠ .ctx
  replies : ∀ r ∈ p.requests, ∀ y ∈ r.replies, ∀ t ∈ y.payload, p.kindOf t ≠ .ctx
  /-- Neither a ticket nor a reply brings a borrow. -/
  tickets : ∀ t a, p.kindOf t = .ticket a → p.lent a = false
  replyPlain : ∀ r ∈ p.requests, ∀ y ∈ r.replies, ∀ t ∈ y.payload, p.borrowish t = false
  storage : ∀ k (hk : k < p.storages.size), p.plainTy p.storages[k].content = true
  reqTake : ∀ k (hk : k < p.requests.size) j (hj : j < p.requests[k].take.size),
    p.requests[k].take[j].toNat < p.requests[k].params.size
  contracts : ∀ k (hk : k < p.contracts.size), p.contracts[k].typeParams.isEmpty = true → checkContract p p.contracts[k] = .ok ()
  insts : ∀ k (hk : k < p.insts.size), ∃ c, p.instContract p.insts[k] = some c ∧ checkContract p c = .ok ()
  taskCls : p.tyIdOf (.named "Task" #[]) ≠ noRef → (p.kindOf (p.tyIdOf (.named "Task" #[]))).isCls = true
  prims : ∀ q ∈ p.prims, (p.kindOf q.result).isScalar = true
  above : AboveFacts p
  /-- The contracts go by their names. -/
  contract_at : ∀ {i : Nat} {c : Contract}, p.contracts[i]? = some c → p.contractOf c.name = some c
  receivers : ∀ g ∈ p.contracts, g.isSlot = true → ∃ r, p.receiver g = some r
  rows : ∀ i ∈ p.impls, ∀ g, p.contractOf i.key = some g → g.isSlot = true →
    ∃ f, p.contractOf i.entry = some f ∧ p.stands g f = true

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

/-- A type past the end of the table has no parts. -/
theorem parts_facts (h : ∀ k, k < p.types.size → (let t := UInt32.ofNat k
      (p.owns t || !(p.kindOf t).parts.any p.owns) = true ∧ (p.kindOf t).parts.all (p.partOk (p.kindOf t)) = true)) :
    PartFacts p := by
  have at_ (t : TyId) (u : TyId) (hu : u ∈ (p.kindOf t).parts) : (p.owns t || !(p.kindOf t).parts.any p.owns) = true ∧
      (p.kindOf t).parts.all (p.partOk (p.kindOf t)) = true := by
    have ht : t.toNat < p.types.size := by
      apply Classical.byContradiction
      intro hn
      have : p.types[t.toNat]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hn)
      simp [Program.kindOf, this, Kind.parts] at hu
    simpa using h t.toNat ht
  refine ⟨fun t ho u hu => ?_, fun t u hu => List.all_eq_true.mp (at_ t u hu).2 u hu⟩
  have := (at_ t u hu).1
  simp only [ho, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at this
  simpa using this u hu

/-- `Unowned[C]` is of a class whose values carry a holding. -/
theorem unowned_facts (h : ∀ k, k < p.types.size → (match p.kindOf (UInt32.ofNat k) with
      | .unowned c => (p.kindOf c).isCls && p.owns c
      | _ => true) = true) (t c : TyId) (hk : p.kindOf t = .unowned c) : p.owns c = true := by
  have ht : t.toNat < p.types.size := by
    apply Classical.byContradiction
    intro hn
    have : p.types[t.toNat]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hn)
    simp [Program.kindOf, this] at hk
  have := h t.toNat ht
  simp only [UInt32.ofNat_toNat, hk, Bool.and_eq_true] at this
  exact this.2

theorem ticket_facts (h : ∀ k, k < p.types.size → (match p.kindOf (UInt32.ofNat k) with
      | .ticket a => !p.lent a
      | _ => true) = true) (t a : TyId) (hk : p.kindOf t = .ticket a) : p.lent a = false := by
  have ht : t.toNat < p.types.size := by
    apply Classical.byContradiction
    intro hn
    have : p.types[t.toNat]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hn)
    simp [Program.kindOf, this] at hk
  have := h t.toNat ht
  simpa only [UInt32.ofNat_toNat, hk, Bool.not_eq_true'] using this

theorem isClass_mem {n : String} (h : p.isClass n = true) :
    ∃ k, ∃ hk : k < p.typeDecls.size, ∃ b ps bd bas ifs, p.typeDecls[k] = .cls n b ps bd bas ifs := by
  unfold Program.isClass at h
  rw [Array.any_eq_true'] at h
  obtain ⟨d, hm, hd⟩ := h
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hm
  refine ⟨k, hk, ?_⟩
  split at hd
  · rename_i heq
    obtain rfl := beq_iff_eq.mp hd
    exact ⟨_, _, _, _, _, heq⟩
  · cases hd

theorem isIface_mem {n : String} (h : p.isIface n = true) :
    ∃ k, ∃ hk : k < p.typeDecls.size, ∃ ps ifs, p.typeDecls[k] = .iface n ps ifs := by
  unfold Program.isIface at h
  rw [Array.any_eq_true'] at h
  obtain ⟨d, hm, hd⟩ := h
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hm
  refine ⟨k, hk, ?_⟩
  split at hd
  · rename_i heq
    obtain rfl := beq_iff_eq.mp hd
    exact ⟨_, _, heq⟩
  · cases hd

theorem above_facts (h : checkAbove p = .ok ()) : AboveFacts p := by
  have one (n : String) (hn : (p.isClass n || p.isIface n) = true) : ((p.above n).all fun m =>
      (p.supers m).all (p.above n).contains && (p.classRef n).viewOk (p.classRef m)) = true := by
    rcases (Bool.or_eq_true _ _).mp hn with hn | hn
    · obtain ⟨k, hk, _, _, _, _, _, e⟩ := isClass_mem hn
      have := forIdx_ok h k hk
      simp only [Array.getElem?_eq_getElem hk, Option.getD_some, e, Except.bind_unit_ok, req_ok] at this
      exact this.2.1
    · obtain ⟨k, hk, _, _, e⟩ := isIface_mem hn
      have := forIdx_ok h k hk
      simp only [Array.getElem?_eq_getElem hk, Option.getD_some, e, Except.bind_unit_ok, req_ok] at this
      exact this.2.1
  refine ⟨fun n hn m hm k hk => ?_, fun n hn m hm => ?_⟩
  · have := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (one n hn) m hm)).1
    exact List.contains_iff_mem.mp (List.all_eq_true.mp this k hk)
  · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (one n hn) m hm)).2

theorem contract_named (hk : checkKeys p = .ok ()) {i : Nat} {c : Contract} (h : p.contracts[i]? = some c) :
    p.contractOf c.name = some c := by
  simp only [checkKeys, Except.bind_unit_ok] at hk
  have nd := reqKeys_ok hk.2.2.1
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  unfold Program.contractOf
  rw [Array.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
  have := List.pairwise_iff_getElem.mp nd j i (by simp; omega) (by simpa using hi) hj
  simpa using this

theorem sigma_facts (h : checkSigma p = .ok ()) : SigmaFacts p := by
  obtain ⟨-, sizes, hkeys, hcontext, hparts, hclasses, hs, hq, hr, -, hc, -, habove, hdisp⟩ := sigma_rows h
  simp only [checkContext, Except.bind_unit_ok, req_ok] at hcontext
  obtain ⟨hctx, -⟩ := hcontext
  simp only [checkContracts, Except.bind_unit_ok] at hc
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true,
    bne_iff_ne] at hctx
  simp only [checkClasses, Except.bind_unit_ok, req_ok, Bool.and_eq_true] at hclasses
  obtain ⟨htask, -⟩ := hclasses
  simp only [checkDispatch, Except.bind_unit_ok] at hdisp
  obtain ⟨-, hslots, himpls⟩ := hdisp
  refine ⟨sizes ("the type table", p.types.size) (by simp [Program.tableSizes]),
    sizes ("Σ③", p.storages.size) (by simp [Program.tableSizes]),
    hctx.1.1, parts_facts fun k hk => ?_, unowned_facts fun k hk => ?_, hctx.1.2, hctx.2, ticket_facts fun k hk => ?_, ?_, ?_, ?_, ?_, ?_,
    fun hn => by simpa [hn] using htask.2, ?_, above_facts habove, contract_named hkeys, ?_, ?_⟩
  · have := forIdx_ok hparts k hk
    simp only [Except.bind_unit_ok, req_ok] at this
    exact ⟨this.2.2.1, this.2.2.2.2.1⟩
  · have := forIdx_ok hparts k hk
    simp only [Except.bind_unit_ok, req_ok] at this
    exact this.2.2.2.2.2.1
  · have := forIdx_ok hparts k hk
    simp only [Except.bind_unit_ok, req_ok] at this
    exact this.2.2.2.2.2.2
  · intro r hr' y hy t ht
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hr'
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
    have := forIdx_ok hr k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok] at this
    have := forIdx_ok this.2.2.2.2.2 j hj
    simp only [Array.getElem?_eq_getElem hj, Option.getD_some, req_ok] at this
    have := Array.all_eq_true_iff_forall_mem.mp this t ht
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  · intro k hk
    have := forIdx_ok hs k hk
    simp only [Except.bind_unit_ok, req_ok, Array.getElem?_eq_getElem hk, Option.getD_some, Bool.and_eq_true] at this
    exact this.1.2
  · intro k hk j hj
    have := forIdx_ok hr k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok] at this
    exact validatePos_ok this.2.2.1 j hj
  · intro k hk closed
    have := forIdx_ok hc.1 k hk
    simpa [Array.getElem?_eq_getElem hk, closed] using this
  · intro k hk
    have := forIdx_ok hc.2 k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some] at this
    split at this
    · rename_i c hi
      split at this
      · cases this
      · exact ⟨c, hi, this⟩
    · cases this
  · intro q hq'
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hq'
    have := forIdx_ok hq k hk
    simp only [Except.bind_unit_ok, req_ok, Array.getElem?_eq_getElem hk, Option.getD_some, Bool.and_eq_true] at this
    exact this.1.2
  · intro g hg iss
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hg
    have := forIdx_ok hslots k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, iss, Bool.not_true, Bool.false_eq_true, ite_false,
      Except.bind_unit_ok] at this
    cases hr : p.receiver p.contracts[k] with
    | none => simp [hr] at this
    | some r => exact ⟨r, rfl⟩
  · intro i hi g hg iss
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hi
    have := forIdx_ok himpls k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, hg, Option.filter_some, iss, ite_true,
      Except.bind_unit_ok] at this
    cases hf : p.contractOf p.impls[k].entry with
    | none => simp [hf] at this
    | some f =>
      simp only [hf, Except.bind_unit_ok, req_ok] at this
      exact ⟨f, rfl, this.2.2⟩

theorem builtinKind_not_cls (n : String) (r : Ref) : builtinKind n ≠ some (.cls r) := by
  unfold builtinKind; split <;> (try split) <;> simp

/-- A declared type is no borrow, no ticket and no `Unowned`. -/
theorem declKind_plain (p : Program) (n : String) (args : List TyId) {a : TyId} :
    p.declKind n args ≠ .ref a ∧ p.declKind n args ≠ .ticket a ∧ p.declKind n args ≠ .unowned a := by
  unfold Program.declKind
  cases hf : p.typeDecls.findSome? _ with
  | none => simp
  | some k =>
    obtain ⟨d, -, hd⟩ := Array.exists_of_findSome?_eq_some hf
    simp only [Option.getD_some]
    cases d <;> simp only at hd <;> repeat' split at hd
    all_goals first
      | (cases hd; done)
      | (obtain rfl := Option.some.inj hd; unfold Kind.ofProd; split <;> simp)
      | (obtain rfl := Option.some.inj hd; simp)

/-- A product without parts is `()`. -/
theorem kindOf_prod_cons {t : TyId} {ts : List TyId} (h : p.kindOf t = .prod ts) : ts ≠ [] := by
  rintro rfl
  have none (us : List TyId) : Kind.ofProd us ≠ .prod [] := by
    unfold Kind.ofProd; cases us <;> simp
  unfold Program.kindOf at h
  split at h <;> first | (cases h; done) | exact none _ h | skip
  unfold Program.namedKind at h
  split at h <;> first | (cases h; done) | skip
  split at h
  · rename_i k hb
    split at h
    · subst h; unfold builtinKind at hb; split at hb <;> (try split at hb) <;> simp at hb
    · cases h
  · unfold Program.declKind at h
    cases hf : p.typeDecls.findSome? _ with
    | none => rw [hf] at h; cases h
    | some k =>
      obtain ⟨d, -, hd⟩ := Array.exists_of_findSome?_eq_some hf
      rw [hf, Option.getD_some] at h
      subst h
      cases d <;> simp only at hd <;> repeat' split at hd
      all_goals first
        | (cases hd; done)
        | exact none _ (Option.some.inj hd)
        | (simp at hd; done)

theorem ofProd_not_cls (ts : List TyId) (r : Ref) : Kind.ofProd ts ≠ .cls r := by
  unfold Kind.ofProd; split <;> simp

/-- The references of a class or an interface, which the program declares, look as its name says. -/
theorem cls_decl {t : TyId} {n : String} {r : Ref} (hk : p.kindOf t = .cls r) (hn : p.nameOf t = some n) :
    r = p.classRef n ∧ (p.isClass n || p.isIface n) = true := by
  unfold Program.nameOf at hn
  unfold Program.kindOf at hk
  split at hn
  · rename_i m args ht
    cases hn
    rw [ht] at hk
    simp only [Program.namedKind] at hk
    split at hk
    · cases hk
    · cases hk
    · cases hk
    · split at hk
      · rename_i k hb
        split at hk
        · subst hk; exact absurd hb (builtinKind_not_cls _ _)
        · cases hk
      · unfold Program.declKind at hk
        cases hf : p.typeDecls.findSome? _ with
        | none => rw [hf] at hk; cases hk
        | some k =>
          rw [hf, Option.getD_some] at hk
          subst hk
          obtain ⟨d, hm, hd⟩ := Array.exists_of_findSome?_eq_some hf
          cases d with
          | cls =>
            simp only at hd
            split at hd
            · rename_i hc
              have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
              refine ⟨(Kind.cls.inj (Option.some.inj hd)).symm, ?_⟩
              rw [Bool.or_eq_true, Program.isClass, Array.any_eq_true']
              exact .inl ⟨_, hm, beq_iff_eq.mpr e⟩
            · cases hd
          | iface =>
            simp only at hd
            split at hd
            · rename_i hc
              have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
              refine ⟨(Kind.cls.inj (Option.some.inj hd)).symm, ?_⟩
              rw [Bool.or_eq_true, Program.isIface, Array.any_eq_true']
              exact .inr ⟨_, hm, beq_iff_eq.mpr e⟩
            · cases hd
          | enum =>
            simp only at hd
            split at hd
            · split at hd <;> simp at hd
            · cases hd
          | data _ _ body =>
            simp only at hd
            split at hd
            · split at hd
              · exact absurd (Option.some.inj hd) (ofProd_not_cls _ _)
              · exact absurd (Option.some.inj hd) (ofProd_not_cls _ _)
              · cases hd
              · cases hd
            · cases hd
  · cases hn

theorem kindOf_cls {t : TyId} {n : String} {r : Ref} (hk : p.kindOf t = .cls r) (hn : p.nameOf t = some n) :
    r = p.classRef n := (cls_decl hk hn).1

/-- What `p.sub` found of two types. -/
theorem sub_names {a t : TyId} (h : p.sub a t = true) :
    ∃ ra rt m n, p.kindOf a = .cls ra ∧ p.kindOf t = .cls rt ∧ p.nameOf a = some m ∧ p.nameOf t = some n ∧ n ∈ p.above m := by
  obtain ⟨ha, ht⟩ := sub_cls h
  obtain ⟨ra, hka⟩ : ∃ r, p.kindOf a = .cls r := by cases h : p.kindOf a <;> simp_all [Kind.isCls]
  obtain ⟨rt, hkt⟩ : ∃ r, p.kindOf t = .cls r := by cases h : p.kindOf t <;> simp_all [Kind.isCls]
  replace h := (Bool.and_eq_true_iff.mp h).1
  unfold Program.classBelow at h
  split at h
  · rename_i m n hm hn
    exact ⟨ra, rt, m, n, hka, hkt, className_name hm, className_name hn, List.contains_iff_mem.mp h⟩
  · cases h

/-- What a view to a base class or an interface makes of a reference. -/
theorem SigmaFacts.sub_ref (hs : SigmaFacts p) {a t : TyId} (hsub : p.sub a t = true) :
    ∃ ra rt, p.kindOf a = .cls ra ∧ p.kindOf t = .cls rt ∧ ra.viewOk rt = true := by
  obtain ⟨ra, rt, m, n, hka, hkt, hm, hn, hmem⟩ := sub_names hsub
  obtain ⟨ea, hd⟩ := cls_decl hka hm
  exact ⟨ra, rt, hka, hkt, by rw [ea, kindOf_cls hkt hn]; exact hs.above.look m hd n hmem⟩

/-- An object of a type is one of each type above. -/
theorem SigmaFacts.up (hs : SigmaFacts p) {a t : TyId} (hsub : p.sub a t = true) : p.Up a t := by
  obtain ⟨ra, _, m, n, hka, -, hm, hn, hmem⟩ := sub_names hsub
  intro o c h
  unfold Program.isOf at h ⊢
  split at h
  · rename_i he
    rw [ite_eq_left he]
    simp only [hm, hn, Option.all_some, List.all_eq_true] at h ⊢
    rintro ⟨g, r⟩ hg
    have none := h _ hg
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at none ⊢
    exact fun hr => none (hs.above.trans (cls_decl hka hm).2 hmem hr)
  · rename_i he
    rw [ite_eq_right he]
    simp only [hm, hn, Option.any_some, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
    exact ⟨⟨⟨h.1.1.1, hs.above.trans (by simp [h.1.1.1]) h.1.1.2 hmem⟩, h.1.2⟩, h.2⟩

theorem fits_valueView {v : Value} {a t : TyId} (hs : SigmaFacts p) (h : p.valueView a t = true)
    (hv : p.Fits v a) : p.Fits (p.viewVal t v) t := by
  refine fits_part ?_ (Bool.and_eq_true_iff.mp h).2 hv
  intro b u w sub ho hw
  obtain ⟨_, _, kb, ku, hr⟩ := hs.sub_ref sub
  exact fits_view kb ku hr ho (hs.up sub) hw

theorem fits_lent {v : Value} {a t u : TyId} (hs : SigmaFacts p) (hk : p.kindOf t = .ref u) (hd : p.deref u = u)
    (h : p.valueView a u = true) (hv : p.Fits v a) : p.Fits (p.viewVal t v) t := by
  have same : p.viewVal t v = p.viewVal u v := by
    rw [Program.viewVal, Program.viewVal, deref_ref (.inl hk), hd]
  rw [Program.Fits, same, hasTy_ref (.inl hk) hd]
  exact fits_valueView hs h hv

mutual
theorem viewVal_tokens (t : TyId) (v : Value) : (p.viewVal t v).tokens = v.tokens := by
  rw [Program.viewVal]; split
  · cases v <;> rfl
  · cases v <;> first | rfl | exact viewAll_tokens _ _
  · rfl

private theorem viewAll_tokens (ts : List TyId) (v : Value) : (p.viewAll ts v).tokens = v.tokens := by
  cases ts <;> cases v <;> first | rfl | simp only [Program.viewAll, Value.tokens, viewVal_tokens, viewAll_tokens]
end

theorem viewVal_inCtx (t : TyId) (v : Value) (ec : ExecCtx) : (p.viewVal t v).inCtx ec = v.inCtx ec := by
  rw [Program.viewVal]; split <;> cases v <;> rfl

/-- Unwrapping an option, borrowing, or resuming a ticket cannot produce a context. -/
theorem SigmaFacts.part (hs : SigmaFacts p) {t a : TyId}
    (h : p.kindOf t = .opt a ∨ p.kindOf t = .ref a ∨ p.kindOf t = .ticket a ∨ p.kindOf t = .unowned a) :
    p.kindOf a ≠ .ctx := by
  rcases h with h | h | h | h
  · intro hc
    have := hs.parts.ok t a (by simp [h, Kind.parts])
    simp [Program.partOk, hc] at this
  all_goals
    unfold Program.kindOf at h
    split at h
    · rename_i n args ht
      have arg {x : TyId} (e : args.toList = [x]) : p.kindOf x ≠ .ctx :=
        hs.resumes _ (Array.mem_of_getElem? ht) _ (by simp [TyNode.parts, e])
      simp only [Program.namedKind] at h
      split at h
      · rename_i e
        first
        | (cases h; done)
        | exact arg (Kind.ticket.inj h ▸ e)
      · rename_i e
        first
        | (cases h; done)
        | exact arg (Kind.unowned.inj h ▸ e)
      · cases h
      · split at h
        · rename_i k hb
          split at h
          · subst h; unfold builtinKind at hb; split at hb <;> (try split at hb) <;> simp at hb
          · cases h
        · first
          | exact absurd h (declKind_plain _ _ _).1
          | exact absurd h (declKind_plain _ _ _).2.1
          | exact absurd h (declKind_plain _ _ _).2.2
    all_goals first
      | (cases h; done)
      | (unfold Kind.ofProd at h; split at h <;> cases h; done)
      | (rename_i ht; obtain rfl := Kind.ref.inj h; exact hs.resumes _ (Array.mem_of_getElem? ht) _ (by simp [TyNode.parts]))

theorem SigmaFacts.inCtx (hs : SigmaFacts p) {t : TyId} {v : Value}
    (h : p.Fits v t) (hn : p.kindOf t ≠ .ctx) (ec : ExecCtx) : v.inCtx ec = true := by
  cases v with
  | ctx k i =>
    simp only [Program.Fits, Program.hasTy, Bool.and_eq_true] at h
    have hc : p.kindOf (p.deref t) = .ctx := by
      cases hk : p.kindOf (p.deref t) with
      | ctx => rfl
      | cls r => rw [hk] at h; cases r <;> cases h.1
      | _ => rw [hk] at h; cases h.1
    unfold Program.deref at hc
    split at hc
    · rename_i a ha; exact absurd hc (hs.part (.inr (.inl ha)))
    · rename_i a ha; exact absurd hc (hs.part (.inr (.inr (.inr ha))))
    · exact absurd hc hn
  | _ => rfl

structure ContractFacts (p : Program) (c : Contract) : Prop where
  inputs : ∀ j (hj : j < c.inputs.size), p.subsetTy c.inputs[j] = true
  outputs : ∀ j (hj : j < c.outputs.size), p.subsetTy c.outputs[j] = true
  /-- An input is lent as `&A` only, a result not at all, and no result is a context. -/
  borrows : ∀ t ∈ c.inputs, p.borrowish t = true → ∃ a, p.kindOf t = .ref a
  plain : ∀ t ∈ c.outputs, p.lent t = false ∧ p.kindOf t ≠ .ctx

theorem contract_facts {c : Contract} (h : checkContract p c = .ok ()) : ContractFacts p c := by
  simp only [checkContract, Except.bind_unit_ok, req_ok] at h
  replace h := h.2
  have hall := Array.all_get h.2.1
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun t ht hb => ?_, fun t ht => ?_⟩
  · have := hall j (by simp; omega)
    rwa [Array.getElem_append_left hj] at this
  · have := hall (c.inputs.size + j) (by simp; omega)
    simpa [Array.getElem_append_right] using this
  · have := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp h.2.2.1).1 t ht
    simp only [hb, Bool.not_true, Bool.or_false] at this
    unfold Program.isBorrow at this
    split at this
    · exact ⟨_, ‹_›⟩
    · cases this
  · have h1 := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp h.2.2.1).2 t ht
    have h2 := Array.all_eq_true_iff_forall_mem.mp h.2.2.2.1 t ht
    exact ⟨by simpa using h1, bne_iff_ne.mp h2⟩

theorem contractOf_mem {name : String} {c : Contract} (h : p.contractOf name = some c) :
    ∃ k, ∃ hk : k < p.contracts.size, p.contracts[k] = c := by
  have := Array.mem_of_find?_eq_some h
  exact Array.mem_iff_getElem.mp this

theorem contractOf_facts (hs : SigmaFacts p) {name : String} {c : Contract} (h : p.contractOf name = some c)
    (closed : c.typeParams.isEmpty = true) : ContractFacts p c := by
  obtain ⟨k, hk, rfl⟩ := contractOf_mem h
  exact contract_facts (hs.contracts k hk closed)

/-! ## Dispatch -/

/-- What a caller that goes by contract `g` relies on where the entry's own is `f`. -/
structure Serves (p : Program) (g f : Contract) : Prop where
  closed : f.typeParams.isEmpty = true
  final : f.final = false
  own : p.ownPos f.inputs = p.ownPos g.inputs
  outputs : f.outputs = g.outputs
  ctxs : ∀ x ∈ g.ctxs, x ∈ f.ctxs
  exits : ∀ x ∈ f.exits, ∃ y ∈ g.exits, y.kind = x.kind

/-- What `Program.stands` compares: a call by `g` is one by `f`, but for the receiver. -/
structure Stands (p : Program) (g f : Contract) : Prop extends Serves p g f where
  size : f.inputs.size = g.inputs.size
  inputs : ∀ j : Nat, j ≠ 1 → f.inputs[j]? = g.inputs[j]?
  receiver : p.kindOf (f.inputs[1]?.getD noRef) ≠ .ctx
  borrow : ∀ j : Nat, p.isBorrow (f.inputs[j]?.getD noRef) = p.isBorrow (g.inputs[j]?.getD noRef)

theorem receiver_spec {c : Contract} {r : String} (h : p.receiver c = some r) :
    ∃ t, c.inputs[1]? = some t ∧ p.kindOf (p.deref t) = .cls .bound ∧ p.owns t = false ∧ p.borrowish t = false ∧
      p.nameOf (p.deref t) = some r := by
  unfold Program.receiver at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      exact ⟨t, ht, hc.1.1, hc.1.2, hc.2, h⟩
    · cases h
  · cases h

theorem not_borrow {t : TyId} (h : p.borrowish t = false) : p.isBorrow t = false := by
  cases hb : p.isBorrow t with
  | false => rfl
  | true =>
    obtain ⟨a, ha, -⟩ := isBorrow_ref hb
    simp [Program.borrowish, ha] at h

theorem stands_of {g f : Contract} {r : String} (hg : p.receiver g = some r) (h : p.stands g f = true) : Stands p g f := by
  simp only [Program.stands, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Array.all_eq_true_iff_forall_mem, Array.any_eq_true', List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨closed, final⟩, -⟩, hf⟩, size⟩, inputs⟩, outputs⟩, ctxs⟩, exits⟩, -⟩ := h
  obtain ⟨r', hf⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨tg, eg, -, og, bg, -⟩ := receiver_spec hg
  obtain ⟨tf, ef, kf, of, bf, -⟩ := receiver_spec hf
  have inputs (j : Nat) (hj : j ≠ 1) : f.inputs[j]? = g.inputs[j]? := by
    by_cases hl : j < g.inputs.size
    · exact (inputs j hl).resolve_left hj
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  have at_ {β : Type} (F : TyId → β) (h1 : F tf = F tg) (j : Nat) :
      F (f.inputs[j]?.getD noRef) = F (g.inputs[j]?.getD noRef) := by
    by_cases hj : j = 1
    · subst hj; rw [ef, eg]; exact h1
    · rw [inputs j hj]
  refine ⟨⟨closed, final, ?_, outputs, ctxs, exits⟩, size, inputs, ?_, at_ p.isBorrow (by rw [not_borrow bf, not_borrow bg])⟩
  · have owns := at_ p.owns (by rw [of, og])
    simp only [Program.ownPos, size, owns]
  · rw [ef, Option.getD_some]
    intro hc
    rw [deref_self fun c => by simp [hc], hc] at kf
    cases kf

/-- A row of the table that a lookup found. -/
theorem dispatchTo_row {n key e : String} (h : p.dispatchTo n key = some e) :
    ∃ i ∈ p.impls, i.key = key ∧ i.entry = e := by
  unfold Program.dispatchTo rowFor at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk : (i.key == key) = true := List.find?_some (p := fun x : Impl => x.key == key) hi
  obtain ⟨c, -, hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hi)
  exact ⟨i, Array.mem_toList_iff.mp (List.mem_filter.mp hm).1, beq_iff_eq.mp hk, rfl⟩

/-- Whatever class a value says, the entry that its row names may stand in the slot. -/
theorem SigmaFacts.dispatched (hs : SigmaFacts p) {i : Nat} {g : Contract} (hg : p.contracts[i]? = some g)
    (iss : g.isSlot = true) {n e : String} (h : p.dispatchTo n g.name = some e) :
    ∃ f, p.contractOf e = some f ∧ Stands p g f := by
  obtain ⟨row, hm, hk, rfl⟩ := dispatchTo_row h
  obtain ⟨f, hf, st⟩ := hs.rows row hm g (by rw [hk]; exact hs.contract_at hg) iss
  obtain ⟨r, hr⟩ := hs.receivers g (Array.mem_of_getElem? hg) iss
  exact ⟨f, hf, stands_of hr st⟩

theorem SigmaFacts.selected (hs : SigmaFacts p) {i : Nat} {g : Contract} (hg : p.contracts[i]? = some g)
    (slot : g.slot = true) (closed : g.typeParams.isEmpty = true) {vs : List Value} {e : String}
    (h : p.selects g vs = some e) : ∃ f, p.contractOf e = some f ∧ Stands p g f := by
  unfold Program.selects at h
  split at h
  · exact hs.dispatched hg (by simp [Contract.isSlot, slot, closed]) h
  · cases h

/-- What `checkWhole` establishes. -/
structure WholeFacts (p : Program) : Prop where
  bodies : ∀ i ∈ p.impls, ∀ g, p.contractOf i.key = some g → g.isSlot = true → ∃ eid, p.entryId i.entry = some eid
  takes : ∀ n, p.isClass n = true → ∀ g r, (g, r) ∈ p.slots → r ∈ p.above n → ∀ e, p.dispatchTo n g.name = some e →
    ∃ f, p.contractOf e = some f ∧ p.takes n f = true
  filled : ∀ n, p.isClass n = true → p.hasObjects n = true → p.filled n = true

theorem whole_facts (h : checkWhole p = .ok ()) : WholeFacts p := by
  simp only [checkWhole, Except.bind_unit_ok] at h
  obtain ⟨-, -, hi, -, hc⟩ := h
  have each (n : String) (hn : p.isClass n = true) (g : Contract) (r : String) (hg : (g, r) ∈ p.slots)
      (hr : r ∈ p.above n) :
      (∀ e, rowFor (p.rowsOf n) g.name = some e → (p.contractOf e).any (p.takes n) = true) ∧
        (rowFor (p.rowsOf n) g.name = none → p.hasObjects n = false) := by
    obtain ⟨k, hk, _, _, _, _, _, e⟩ := isClass_mem hn
    have := forIdx_ok hc k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, e, req_ok, Option.isNone_iff_eq_none,
      List.find?_eq_none] at this
    have := this _ hg
    simp only [List.contains_iff_mem.mpr hr, Bool.true_and, Bool.not_eq_true] at this
    constructor
    · intro e he
      simpa only [he, Bool.not_eq_false'] using this
    · intro he
      simpa only [he] using this
  refine ⟨fun i hm g hg iss => ?_, fun n hn g r hg hr e he => ?_, fun n hn ho => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hm
    have := forIdx_ok hi k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, Except.bind_unit_ok, req_ok, hg, Option.any_some, iss,
      Bool.or_true, Bool.not_true, Bool.false_or] at this
    exact Option.isSome_iff_exists.mp this.2
  · have := (each n hn g r hg hr).1 e he
    cases hf : p.contractOf e with
    | none => simp [hf] at this
    | some f => exact ⟨f, rfl, by simpa [hf] using this⟩
  · simp only [Program.filled, List.all_eq_true]
    rintro ⟨g, r⟩ hg
    cases hr : (p.above n).contains r with
    | false => rfl
    | true =>
      have := (each n hn g r hg (List.contains_iff_mem.mp hr)).2
      cases hf : rowFor (p.rowsOf n) g.name with
      | none => simp [ho] at this; exact absurd hf this
      | some e => rfl

/-- A class that has objects leaves no slot open, so what `Program.isOf` asks of the class
of a binding holds of every class that the program gives objects to. -/
theorem filled_of_objects (h : check p = .ok ()) {n : String} (hn : p.isClass n = true) (ho : p.hasObjects n = true) :
    p.filled n = true := (whole_facts (check_whole h)).filled n hn ho

theorem entryId_spec {n : String} {eid : Nat} (h : p.entryId n = some eid) :
    eid < p.entries.size ∧ (p.entry eid).name = n := by
  unfold Program.entryId at h
  rw [Array.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hlt, hn, -⟩ := h
  exact ⟨hlt, by simpa [Program.entry, Array.getElem?_eq_getElem hlt] using hn⟩

/-- A call through a slot finds an entry, whose frame takes what the caller gives. The
class of the receiver's binding is all that the lookup and the narrower type of the
entry's receiver rest on. -/
theorem slot_enters (hc : check p = .ok ()) {i : Nat} {g : Contract} (hg : p.contracts[i]? = some g)
    (iss : g.isSlot = true) {vs : List Value} (hvs : p.FitsList vs g.inputs.toList) :
    ∃ eid f, (p.selects g vs).bind p.entryId = some eid ∧ eid < p.entries.size ∧
      p.contractOf (p.entry eid).name = some f ∧ Stands p g f ∧ p.FitsList vs f.inputs.toList := by
  have hs := sigma_facts (check_sigma hc)
  have hw := whole_facts (check_whole hc)
  have mem := Array.mem_of_getElem? hg
  obtain ⟨r, hr⟩ := hs.receivers g mem iss
  have hslot : (g, r) ∈ p.slots :=
    List.mem_filterMap.mpr ⟨g, Array.mem_toList_iff.mpr mem, by simp [iss, hr]⟩
  obtain ⟨t, ht, hk, -, -, hname⟩ := receiver_spec hr
  obtain ⟨h1, ht⟩ := Array.getElem?_eq_some_iff.mp ht
  have hv1 : 1 < vs.length := by have := hvs.1; simp at this; omega
  have hv := hvs.2 1 hv1 (by simpa using h1)
  rw [show g.inputs.toList[1]'(by simpa using h1) = t by simpa using ht] at hv
  have hleaf : (p.kindOf (p.deref t)).isLeaf = true := by rw [hk]; rfl
  have hv := fits_deref (deref_leaf hleaf) hv
  rw [Program.Fits, hasTy_leaf hleaf, hk, Bool.and_eq_true] at hv
  obtain ⟨o, b, n, hval⟩ : ∃ o b n, vs[1] = .bound o b n := by
    have := hv.1
    cases h : vs[1] <;> rw [h] at this <;> first | exact ⟨_, _, _, rfl⟩ | cases this
  have hobj := (Bool.and_eq_true_iff.mp (hval ▸ hv.2 : p.objectOk (.bound o b n) _ = true)).2
  unfold Program.isOf at hobj
  split at hobj
  · rw [hname, Option.all_some, List.all_eq_true] at hobj
    have := hobj _ hslot
    simp [above_self] at this
  rename_i hne
  simp only [hname, Option.any_some, Bool.and_eq_true, List.contains_iff_mem] at hobj
  obtain ⟨⟨⟨hcls, habove⟩, hcount⟩, hfilled⟩ := hobj
  obtain ⟨e, he⟩ : ∃ e, p.dispatchTo n g.name = some e := by
    simp only [Program.filled, List.all_eq_true] at hfilled
    have := hfilled _ hslot
    simp only [List.contains_iff_mem.mpr habove, Bool.not_true, Bool.false_or] at this
    exact Option.isSome_iff_exists.mp this
  obtain ⟨f, hf, st⟩ := hs.dispatched hg iss he
  obtain ⟨f', hf', takes⟩ := hw.takes n hcls g r hslot habove e he
  obtain rfl := Option.some.inj (hf.symm.trans hf')
  obtain ⟨row, hm, hkey, rfl⟩ := dispatchTo_row he
  obtain ⟨eid, heid⟩ := hw.bodies row hm g (by rw [hkey]; exact hs.contract_at hg) iss
  obtain ⟨hlt, hent⟩ := entryId_spec heid
  have hsel : p.selects g vs = some row.entry := by
    unfold Program.selects
    rw [List.getElem?_eq_getElem hv1, hval]
    exact he
  refine ⟨eid, f, by rw [hsel]; exact heid, hlt, by rw [hent]; exact hf, st, by simpa [st.size] using hvs.1, fun j hj hj' => ?_⟩
  by_cases h : j = 1
  · subst h
    simp only [Program.takes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at takes
    obtain ⟨c, hc, hin⟩ : ∃ c, p.receiver f = some c ∧ c ∈ p.above n := by
      cases hc : p.receiver f with
      | none => simp [hc] at takes
      | some c => exact ⟨c, rfl, by simpa [hc] using takes.1⟩
    obtain ⟨u, hu, ku, -, -, nu⟩ := receiver_spec hc
    obtain ⟨hu1, hu⟩ := Array.getElem?_eq_some_iff.mp hu
    have leaf : (p.kindOf (p.deref u)).isLeaf = true := by rw [ku]; rfl
    rw [show f.inputs.toList[1]'(by simpa using hu1) = u by simpa using hu, Program.Fits,
      hasTy_congr (u := p.deref u) (deref_leaf leaf).symm, hval]
    refine hasTy_ofKind leaf (by rw [ku]; rfl) ?_
    simp only [Array.getElem?_eq_getElem hu1, hu, Option.getD_some] at takes
    simp only [Program.objectOk, Program.isOf, hne, ite_false, nu, Option.any_some, hcls, List.contains_iff_mem.mpr hin,
      hcount, hfilled, Bool.and_true, Bool.false_eq_true]
    rcases takes.2 with ho | ho
    · simp [ho]
    · have : isCounted o = false := by simpa [ho] using hcount
      simp [this]
  · have hv := hvs.2 j hj (by simpa [st.size] using hj')
    have e : f.inputs.toList[j] = g.inputs.toList[j]'(by simpa [st.size] using hj') := by
      have := st.inputs j h
      rwa [Array.getElem?_eq_getElem (by simpa using hj'), Array.getElem?_eq_getElem (by simpa [st.size] using hj'),
        Option.some.injEq] at this
    rw [e]; exact hv

/-! ## Entries -/

structure EntryFacts (p : Program) (eid : Nat) : Prop where
  contract : p.contractOf (p.entry eid).name = some (ctxOf p eid).c
  closed : (ctxOf p eid).c.typeParams.isEmpty = true
  inputs : (p.entry eid).inputs = (ctxOf p eid).c.inputs
  outputs : (p.entry eid).outputs = (ctxOf p eid).c.outputs
  dsSize : (ctxOf p eid).ds.size = (p.entry eid).vars.size
  sites : validateSites (ctxOf p eid) = .ok ()
  back : validateSitesBack (ctxOf p eid) = .ok ()
  nonempty : 0 < (p.entry eid).blocks.size
  firstParams : (((p.entry eid).blocks[0]?.getD default).params.map (fun (x : VarId × TyId) => x.2)) =
    (ctxOf p eid).c.inputs
  blocks : ∀ b, b < (p.entry eid).blocks.size → checkBlock (ctxOf p eid) b = .ok ()

theorem ctxOf_e (p : Program) (eid : Nat) : (ctxOf p eid).e = p.entry eid := by rfl
theorem ctxOf_p (p : Program) (eid : Nat) : (ctxOf p eid).p = p := by rfl

theorem entry_facts {eid : Nat} (h : checkEntry p eid = .ok ()) : EntryFacts p eid := by
  simp only [checkEntry, Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, ⟨⟨⟨closed, -⟩, hi⟩, ho⟩, hds, hne, hs, hb, hfp, hbl⟩ := h
  refine ⟨?_, closed, hi, ho, hds, hs, hb, of_decide_eq_true hne, hfp, forIdx_ok hbl⟩
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
  simp only [ctxOf, Program.entry] at hc' ⊢
  rw [hc']; rfl

end CoreK
