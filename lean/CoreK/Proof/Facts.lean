/-
What a successful `check` establishes, unpacked into the facts the proof uses.
-/
import CoreK.Proof.Typing
import CoreK.Statement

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

/-- The checks `checkSigma` is made of. -/
structure SigmaRows (p : Program) : Prop where
  pending : p.pending = none
  sizes : ∀ t ∈ p.tableSizes, t.2 < noRef.toNat
  keys : checkKeys p = .ok ()
  types : checkTypes p = .ok ()
  classes : checkClasses p = .ok ()
  storages : checkStorages p = .ok ()
  prims : checkPrims p = .ok ()
  requests : checkRequests p = .ok ()
  callPres : p.callPres.length ≤ 1
  contracts : checkContracts p = .ok ()
  marks : checkMarks p = .ok ()

theorem sigma_rows (h : checkSigma p = .ok ()) : SigmaRows p := by
  simp only [checkSigma, Except.bind_unit_ok, req_ok] at h
  obtain ⟨pending, sizes, keys, -, types, classes, storages, prims, requests, calls, contracts, marks, -⟩ := h
  exact ⟨by simpa using pending, by simpa [Program.oversized] using sizes, keys, types, classes, storages, prims, requests,
    of_decide_eq_true (Bool.and_eq_true_iff.mp calls).1, contracts, marks⟩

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
  task : p.classBound "Task" = false
  taskBase : p.baseOf "Task" = none
  taskCls : p.tyIdOf (.named "Task" #[]) ≠ noRef → (p.kindOf (p.tyIdOf (.named "Task" #[]))).isCls = true
  noTask : ∀ k (hk : k < p.typeDecls.size) n b ps bd bas ifs,
    p.typeDecls[k] = .cls n (some b) ps bd bas ifs → b ≠ "Task"
  noIface : ∀ n, p.isIface n = false
  bases : ∀ k (hk : k < p.typeDecls.size) n b ps bas ifs,
    p.typeDecls[k] = .cls n (some b) ps false bas ifs → p.classBound b = false
  prims : ∀ q ∈ p.prims, (p.kindOf q.result).isScalar = true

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

theorem pending_noIface (h : p.pending = none) (n : String) : p.isIface n = false := by
  simp only [Program.pending, List.head?_eq_none_iff, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  have hd := h.1
  unfold Program.isIface
  rw [Array.any_eq_false']
  intro d hm
  have := hd d (Array.mem_toList_iff.mpr hm)
  cases d <;> simp at this ⊢

theorem sigma_facts (h : checkSigma p = .ok ()) : SigmaFacts p := by
  obtain ⟨hpend, sizes, -, hparts, hclasses, hs, hq, hr, -, hc, -⟩ := sigma_rows h
  simp only [checkSigma, Except.bind_unit_ok, req_ok] at h
  obtain ⟨-, -, -, hctx, -⟩ := h
  simp only [checkContracts, Except.bind_unit_ok] at hc
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true,
    bne_iff_ne] at hctx
  simp only [checkClasses, Except.bind_unit_ok, req_ok, Bool.and_eq_true] at hclasses
  obtain ⟨htask, hd⟩ := hclasses
  refine ⟨sizes ("the type table", p.types.size) (by simp [Program.tableSizes]),
    sizes ("Σ③", p.storages.size) (by simp [Program.tableSizes]),
    hctx.1.1, parts_facts fun k hk => ?_, unowned_facts fun k hk => ?_, hctx.1.2, hctx.2, ticket_facts fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, by simpa using htask.1.1,
    by simpa using htask.1.2, fun hn => by simpa [hn] using htask.2, ?_, pending_noIface hpend, ?_, ?_⟩
  · have := forIdx_ok hparts k hk
    simp only [Except.bind_unit_ok, req_ok] at this
    exact ⟨this.1, this.2.2.1⟩
  · have := forIdx_ok hparts k hk
    simp only [Except.bind_unit_ok, req_ok] at this
    exact this.2.2.2.1
  · have := forIdx_ok hparts k hk
    simp only [Except.bind_unit_ok, req_ok] at this
    exact this.2.2.2.2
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
  · intro k hk n b ps bd bas ifs he
    have := forIdx_ok hd k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, he, Except.bind_unit_ok, req_ok, Bool.and_eq_true,
      bne_iff_ne] at this
    exact this.1.1.2
  · intro k hk n b ps bas ifs he
    have := forIdx_ok hd k hk
    simp only [Array.getElem?_eq_getElem hk, Option.getD_some, he, Except.bind_unit_ok, req_ok] at this
    simpa using this.2
  · intro q hq'
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hq'
    have := forIdx_ok hq k hk
    simp only [Except.bind_unit_ok, req_ok, Array.getElem?_eq_getElem hk, Option.getD_some, Bool.and_eq_true] at this
    exact this.1.2

theorem classDecl_mem {n : String} {d : Option String × Array String × Bool} (h : p.classDecl? n = some d) :
    ∃ k, ∃ hk : k < p.typeDecls.size, ∃ bas ifs, p.typeDecls[k] = .cls n d.1 d.2.1 d.2.2 bas ifs := by
  obtain ⟨a, ha, hfa⟩ := Array.exists_of_findSome?_eq_some h
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp ha
  refine ⟨k, hk, ?_⟩
  revert hfa
  cases p.typeDecls[k] with
  | cls m b ps bd bas ifs =>
    intro hfa
    simp only at hfa
    split at hfa
    · rename_i hm; cases hfa; exact ⟨bas, ifs, by rw [beq_iff_eq.mp hm]⟩
    · cases hfa
  | iface | data | enum => intro hfa; cases hfa

/-- The base rule (§8.2.2): a class whose base class is bound is bound. -/
theorem SigmaFacts.bound_of_base (hs : SigmaFacts p) {n b : String} (hb : p.baseOf n = some b)
    (hbb : p.classBound b = true) : p.classBound n = true := by
  unfold Program.baseOf at hb
  cases hd : p.classDecl? n with
  | none => simp [hd] at hb
  | some d =>
    obtain ⟨b', ps, bd⟩ := d
    simp only [hd, Option.bind_some] at hb
    subst hb
    obtain ⟨k, hk, bas, ifs, he⟩ := classDecl_mem hd
    cases bd
    · have := hs.bases k hk n b ps bas ifs he
      simp_all
    · simp [Program.classBound, hd]

theorem SigmaFacts.bound_of_chain (hs : SigmaFacts p) : ∀ {k : Nat} {m n : String},
    n ∈ Program.chain.go p k m → p.classBound n = true → p.classBound m = true
  | 0, m, n, h, hb => by simp [Program.chain.go] at h; subst h; exact hb
  | k + 1, m, n, h, hb => by
    simp only [Program.chain.go, List.mem_cons] at h
    rcases h with rfl | h
    · exact hb
    · cases hbase : p.baseOf m with
      | none => simp [hbase] at h
      | some b =>
        simp [hbase] at h
        exact hs.bound_of_base hbase (hs.bound_of_chain h hb)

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

/-- The references of a class look as its name says. -/
theorem kindOf_cls {t : TyId} {n : String} {r : Ref} (hk : p.kindOf t = .cls r) (hn : p.nameOf t = some n) :
    r = p.classRef n := by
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
          obtain ⟨d, -, hd⟩ := Array.exists_of_findSome?_eq_some hf
          cases d with
          | cls | iface => simp only at hd; split at hd <;> simp_all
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

theorem SigmaFacts.classRef (hs : SigmaFacts p) (n : String) :
    p.classRef n = if n == "Task" then .task else if p.classBound n then .bound else .object := by
  simp [Program.classRef, hs.noIface]

theorem baseOf_mem {n b : String} (h : p.baseOf n = some b) :
    ∃ k, ∃ hk : k < p.typeDecls.size, ∃ ps bd bas ifs, p.typeDecls[k] = .cls n (some b) ps bd bas ifs := by
  unfold Program.baseOf at h
  cases hd : p.classDecl? n with
  | none => simp [hd] at h
  | some d =>
    obtain ⟨b', ps, bd⟩ := d
    simp only [hd, Option.bind_some] at h
    subst h
    obtain ⟨k, hk, bas, ifs, he⟩ := classDecl_mem hd
    exact ⟨k, hk, ps, bd, bas, ifs, he⟩

/-- `Task` stands alone among the classes. -/
theorem SigmaFacts.task_of_chain (hs : SigmaFacts p) : ∀ {k : Nat} {m n : String},
    n ∈ Program.chain.go p k m → (m = "Task" ↔ n = "Task")
  | 0, m, n, h => by simp [Program.chain.go] at h; subst h; rfl
  | k + 1, m, n, h => by
    simp only [Program.chain.go, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · cases hbase : p.baseOf m with
      | none => simp [hbase] at h
      | some b =>
        simp [hbase] at h
        have hb : b ≠ "Task" := by
          obtain ⟨k, hk, ps, bd, bas, ifs, he⟩ := baseOf_mem hbase
          exact hs.noTask k hk _ _ _ _ _ _ he
        have hm : m ≠ "Task" := by
          rintro rfl; rw [hs.taskBase] at hbase; cases hbase
        exact iff_of_false hm fun hn => hb ((hs.task_of_chain h).mpr hn)

/-- What a view to a base class makes of a reference. -/
theorem SigmaFacts.sub_ref (hs : SigmaFacts p) {a t : TyId} (hsub : p.sub a t = true) :
    ∃ ra rt, p.kindOf a = .cls ra ∧ p.kindOf t = .cls rt ∧ ra.viewOk rt = true := by
  obtain ⟨ha, ht⟩ := sub_cls hsub
  obtain ⟨ra, hka⟩ : ∃ r, p.kindOf a = .cls r := by cases h : p.kindOf a <;> simp_all [Kind.isCls]
  obtain ⟨rt, hkt⟩ : ∃ r, p.kindOf t = .cls r := by cases h : p.kindOf t <;> simp_all [Kind.isCls]
  refine ⟨ra, rt, hka, hkt, ?_⟩
  unfold Program.sub Program.className at hsub
  simp only [ha, ht, ite_true] at hsub
  split at hsub
  · rename_i m n hm hn
    have hmem : n ∈ Program.chain.go p p.typeDecls.size m := by simpa [Program.chain] using hsub
    have task := hs.task_of_chain hmem
    have bound := hs.bound_of_chain hmem
    rw [kindOf_cls hka hm, kindOf_cls hkt hn, hs.classRef, hs.classRef]
    by_cases hmt : m = "Task"
    · simp [hmt, task.mp hmt, Ref.viewOk]
    · have hnt : n ≠ "Task" := fun h => hmt (task.mpr h)
      cases hbn : p.classBound n <;> cases hbm : p.classBound m <;> simp_all [Ref.viewOk]
  · contradiction

/-- What is lent as a type above is one of that type. -/
theorem fits_lent {v : Value} {a t u : TyId} (hs : SigmaFacts p) (hk : p.kindOf t = .ref u) (hd : p.deref u = u)
    (h : p.sameLent a u = true) (hv : p.Fits v a) : p.Fits (p.viewVal t v) t := by
  rw [Program.Fits, hasTy_ref (.inl hk) hd]
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · rw [viewVal_same (a := a) (by rwa [deref_ref (.inl hk)])]
    exact fits_same h hv
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ra, ru, ka, ku, hr⟩ := hs.sub_ref h.1
    have : p.viewVal t v = p.viewVal u v := by simp only [Program.viewVal, deref_ref (.inl hk), hd]
    rw [this]
    exact fits_view ka ku hr h.2 hv

/-- A view keeps the object, so the holdings that come with the value. -/
theorem viewVal_tokens (t : TyId) (v : Value) : (p.viewVal t v).tokens = v.tokens := by
  unfold Program.viewVal; split <;> cases v <;> rfl

theorem viewVal_inCtx (t : TyId) (v : Value) (ec : ExecCtx) : (p.viewVal t v).inCtx ec = v.inCtx ec := by
  unfold Program.viewVal; split <;> cases v <;> rfl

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

theorem ctxOf_e (p : Program) (eid : Nat) : (ctxOf p eid).e = p.entry eid := rfl
theorem ctxOf_p (p : Program) (eid : Nat) : (ctxOf p eid).p = p := rfl

theorem entry_facts {eid : Nat} (h : checkEntry p eid = .ok ()) : EntryFacts p eid := by
  simp only [checkEntry, Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, ⟨⟨⟨closed, -⟩, hi⟩, ho⟩, hds, hne, hs, hb, hfp, hbl⟩ := h
  refine ⟨?_, closed, hi, ho, hds, hs, hb, of_decide_eq_true hne, hfp, forIdx_ok hbl⟩
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
  simp only [ctxOf, Program.entry] at hc' ⊢
  rw [hc']; rfl

end CoreK
