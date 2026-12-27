module

public import Front.Proof.Hier
import all Types.Spec.Meet
import all Types.Spec.Wf
import all Types.Dec.Meet
import all Front.Decls
import all Front.Ok

public section

/-
What `legal` accepts is well-formed for the type relations.
-/

namespace Front
open Types
variable {v : DeclView}

theorem wfTy_host (ok : FactsOk v) {Δ : Env} {c : ClassRef} {g : HostClass}
    (h : v.fact (.hostClass c) = some g) : WfTy v.hier Δ (.cls c []) := by
  have e := hostClass_cls ok h
  refine ⟨.cls (e := g.entry) e rfl (by simp), fun u o => ?_⟩
  cases o with
  | self =>
    intro e' he'
    have : v.cls? c = some e' := he'
    rw [e] at this; cases this
    exact ⟨rfl, by simp [HostClass.entry]⟩
  | child m => cases m

theorem wfEnv_nil {H : Hier} : WfEnv H [] := ⟨⟨by simp, by simp⟩, by simp, by simp⟩

theorem cls_wf (ok : FactsOk v) {c : ClassRef} (l : ∀ d e, c = .script d → v.decl? d = some e → Legal v d)
    (e : ClassEntry) (h : v.hier.cls? c = some e) : WfEnv v.hier e.typeParams ∧
      (∀ b, e.base = some b → WfTy v.hier e.typeParams b.ty) ∧ ∀ i ∈ e.implements, WfTy v.hier e.typeParams i.ty := by
  have host {g : HostClass} (hg : v.fact (.hostClass c) = some g) (he : g.entry = e) :
      WfEnv v.hier e.typeParams ∧
        (∀ b, e.base = some b → WfTy v.hier e.typeParams b.ty) ∧ ∀ i ∈ e.implements, WfTy v.hier e.typeParams i.ty := by
    subst he
    refine ⟨wfEnv_nil, fun b hb => ?_, by simp [HostClass.entry]⟩
    simp only [HostClass.entry, Option.map_eq_some_iff] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨g', hg', _⟩ := ok.hostUp _ _ _ hg hb'
    exact wfTy_host ok hg'
  have h : v.cls? c = some e := h
  unfold DeclView.cls? at h
  split at h
  · obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
    exact host hg he
  · rename_i d _
    split at h
    · rename_i x hd
      split at h
      · rename_i k
        cases h
        obtain ⟨⟨e', he', _, env, up⟩, _⟩ := l d x rfl hd
        rw [hd] at he'; cases he'
        have k : x.kind = .cls := by simpa using k
        simp only [DeclView.upperTys, k, List.mem_append, List.mem_cons, List.mem_map] at up
        exact ⟨env, fun b hb => by cases hb; exact up _ (.inl (.inl rfl)),
          fun i m => up _ (.inl (.inr ⟨i, m, rfl⟩))⟩
      · cases h
    · obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
      exact host hg he

theorem iface_wf {d : DeclId} (l : Legal v d) (e : IfaceEntry) (h : v.hier.iface? d = some e) :
    WfEnv v.hier e.typeParams ∧ ∀ i ∈ e.parents, WfTy v.hier e.typeParams i.ty := by
  have h : v.iface? d = some e := h
  obtain ⟨⟨x, hd, _, env, up⟩, _⟩ := l
  simp only [DeclView.iface?, hd] at h
  split at h
  · rename_i k
    cases h
    have k : x.kind = .iface := by simpa using k
    simp only [DeclView.upperTys, k, List.mem_append, List.mem_map] at up
    exact ⟨env, fun i m => up _ (.inl ⟨i, m, rfl⟩)⟩
  · cases h

theorem find_filter {α : Type} (l : List α) (p q : α → Bool) : (l.filter p).find? q = l.find? fun x => p x && q x := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [List.find?_cons, h, ih]

theorem find_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.find?_cons, h x (by simp), ih fun y m => h y (by simp [m])]

/-- What `membersOf` lists is the first of its name and kind. -/
theorem first_member {d : DeclId} {k : DeclKind} {n : NameId} {m : DeclId} (h : (n, m) ∈ v.membersOf d k) :
    (v.fact (.members d)).find? (fun x => (v.decl? x).any (·.name == some n) && (v.decl? x).any (·.kind == k)) =
      some m := by
  unfold DeclView.membersOf at h
  generalize v.fact (.members d) = ms at h ⊢
  induction ms with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldr_cons] at h
    split at h
    · rename_i kind parent name _ _ _ _ _ _ _ _ _ _ _ _ _ hx
      split at h
      · rename_i hk
        rcases List.mem_cons.mp h with h | h
        · cases h
          simp [hx, hk]
        · obtain ⟨a, b⟩ := List.mem_filter.mp h
          have ne : (name == n) = false := by
            simp only [bne_iff_ne, ne_eq] at b
            simp only [beq_eq_false_iff_ne, ne_eq]
            exact fun c => b c.symm
          rw [List.find?_cons_of_neg (by simp [hx, ne])]
          exact ih a
      · rename_i hk
        rw [List.find?_cons_of_neg (by simp [hx, hk])]
        exact ih h
    · rename_i ne
      rw [List.find?_cons_of_neg]
      · exact ih h
      · intro c
        simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at c
        obtain ⟨⟨e, he, hn⟩, _⟩ := c
        cases e
        simp only at hn
        subst hn
        exact ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he

/-- So it is the one that the name finds. -/
theorem first_named (ok : FactsOk v) {d : DeclId} {k : DeclKind} {n : NameId} {m : DeclId}
    (h : (n, m) ∈ v.membersOf d k)
    (own : ∀ x e, x ∈ v.fact (.named d n) → v.decl? x = some e → e.kind = k → e.parent = some d) :
    v.firstOf k (v.fact (.named d n)) = some m := by
  have a := first_member h
  rw [← find_filter, ← ok.order, find_filter] at a
  rw [DeclView.firstOf, ← a]
  refine find_congr fun x m => ?_
  cases e : v.decl? x with
  | none => rfl
  | some e' =>
    by_cases hk : e'.kind = k
    · simp [hk, own x e' m e hk]
    · simp [hk]

/-- Of a kind that no enum has, or in an enum, a name finds only members. -/
theorem named_own (ok : FactsOk v) {d : DeclId} {e : Decl} {k : DeclKind} {n : NameId} (hd : v.decl? d = some e)
    (hk : k ≠ .case ∨ e.kind = .enum_) :
    ∀ x e, x ∈ v.fact (.named d n) → v.decl? x = some e → e.kind = k → e.parent = some d := by
  intro x e' m hx k'
  obtain ⟨e₂, p, h₂, _, hp, c⟩ := (ok.named d n x).mp m
  rw [hx] at h₂; cases h₂
  rcases c with rfl | ⟨c, pe, hpe, ke, _, pp⟩
  · exact hp
  · exfalso
    rcases hk with hk | hk
    · exact hk (k' ▸ c)
    · obtain ⟨_, _, q, hq, i⟩ := ok.parent p pe d hpe pp
      rw [hd] at hq; cases hq
      rw [ke, hk] at i; cases i

/-- The type of a field, in the scope around it. -/
theorem field_wf (ok : FactsOk v) {d m : DeclId} {n : NameId} (h : (n, m) ∈ v.membersOf d .field)
    (l : LegalAlone v m) : WfTy v.hier (v.env d) (v.partTy m .value) := by
  obtain ⟨m1, e1, h1, k1, _⟩ := mem_membersOf h
  obtain ⟨e, he, _, _, up⟩ := l
  rw [h1] at he; cases he
  rw [← env_member ok m1 h1 (by rw [k1]; rfl)]
  exact up _ (by simp [DeclView.partTys, k1])

theorem case_number {c : DeclId} {e x : Decl} {d : DeclId} (l : LegalAlone v c) (he : v.decl? c = some e)
    (k : e.kind = .case) (hp : e.parent = some d) (hd : v.decl? d = some x) (p : x.payload = false) :
    ∃ n, v.item (.const c) = .value (.int n) := by
  obtain ⟨e', he', f, _⟩ := l
  rw [he] at he'; cases he'
  simp only [DeclView.faulty, k, Bool.or_eq_false_iff] at f
  have := f.2
  simp only [hp, Option.bind_some, hd, Option.any_some, p, Bool.not_false, Bool.true_and,
    Bool.not_eq_false'] at this
  split at this
  · exact ⟨_, by assumption⟩
  · cases this

theorem struct_wf (ok : FactsOk v) {d : DeclId} (l : Legal v d) (e : StructEntry) (h : v.hier.struct? d = some e) :
    WfEnv v.hier e.typeParams ∧ ∀ f ∈ e.fields, WfTy v.hier e.typeParams (v.hier.fieldTy d f.name) := by
  have h : v.struct? d = some e := h
  obtain ⟨⟨x, hd, _, env, _⟩, parts⟩ := l
  simp only [DeclView.struct?, hd] at h
  split at h
  · rename_i k
    cases h
    have k : x.kind = .struct_ := by simpa using k
    refine ⟨env, fun f hf => ?_⟩
    obtain ⟨⟨n, m⟩, hm, rfl⟩ := List.mem_map.mp hf
    have := first_named ok hm (named_own ok hd (.inl (by decide)))
    have : v.hier.fieldTy d n = v.partTy m .value := by
      simp [Hier.fieldTy, DeclView.hier, DeclView.fieldTy?, this]
    simp only [this]
    exact field_wf ok hm ((parts x hd).1 (.inl k) _ hm)
  · cases h

theorem enum_wf (ok : FactsOk v) {d : DeclId} (l : Legal v d) (e : EnumEntry) (h : v.hier.enum? d = some e) :
    WfEnv v.hier e.typeParams ∧ match e.cases with
      | .plain cs => cs ≠ [] ∧ ∀ c ∈ cs, (v.hier.caseNumber? d c).isSome = true
      | .payload cs => cs ≠ [] ∧ ∀ c ∈ cs, ∀ f ∈ c.2, WfTy v.hier e.typeParams f.2 := by
  have h : v.enum? d = some e := h
  obtain ⟨⟨x, hd, _, env, _⟩, parts⟩ := l
  simp only [DeclView.enum?, hd] at h
  split at h
  · rename_i k
    cases h
    have k : x.kind = .enum_ := by simpa using k
    obtain ⟨ne, each⟩ := (parts x hd).2 k
    refine ⟨env, ?_⟩
    cases p : x.payload with
    | true =>
      simp only [ite_true]
      refine ⟨by simpa using ne, fun c hc f hf => ?_⟩
      obtain ⟨⟨n, m⟩, hm, rfl⟩ := List.mem_map.mp hc
      obtain ⟨⟨n', m'⟩, hm', rfl⟩ := List.mem_map.mp hf
      obtain ⟨m1, e1, h1, k1, _⟩ := mem_membersOf hm
      have := field_wf ok hm' ((each _ hm).2 _ hm')
      rwa [env_member ok m1 h1 (by rw [k1]; rfl)] at this
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨by simpa using ne, fun c hc => ?_⟩
      obtain ⟨⟨n, m⟩, hm, rfl⟩ := List.mem_map.mp hc
      have := first_named ok hm (named_own ok hd (.inr k))
      simp [DeclView.hier, DeclView.caseNumber?, this]
  · cases h

theorem legal_wf : LegalWfGoal := by
  intro v ok d l
  exact
    { cls := cls_wf ok fun d' _ h _ => by cases h; exact l
      iface := iface_wf l
      struct_ := struct_wf ok l
      plain := fun _ _ h => enum_wf ok l _ h
      payload := fun _ _ h => enum_wf ok l _ h }

theorem kind_of_member {d m : DeclId} {k : DeclKind} {n : NameId} (h : (n, m) ∈ v.membersOf d k) :
    ∃ e, v.decl? m = some e ∧ e.kind = k :=
  have ⟨_, e, he, k, _⟩ := mem_membersOf h
  ⟨e, he, k⟩

/-- A field has no parts of its own that count. -/
theorem legal_field {d m : DeclId} {n : NameId} (h : (n, m) ∈ v.membersOf d .field) : Legal v m ↔ LegalAlone v m := by
  obtain ⟨e, he, k⟩ := kind_of_member h
  refine ⟨(·.1), fun l => ⟨l, fun e' he' => ?_⟩⟩
  rw [he] at he'; cases he'
  simp [k]

theorem legal_case {d m : DeclId} {n : NameId} (h : (n, m) ∈ v.membersOf d .case) :
    Legal v m ↔ LegalAlone v m ∧ ∀ f ∈ v.membersOf m .field, LegalAlone v f.2 := by
  obtain ⟨e, he, k⟩ := kind_of_member h
  refine ⟨fun l => ⟨l.1, (l.2 e he).1 (.inr k)⟩, fun l => ⟨l.1, fun e' he' => ?_⟩⟩
  rw [he] at he'; cases he'
  exact ⟨fun _ => l.2, by simp [k]⟩

theorem legal_at {d : DeclId} {e : Decl} (hd : v.decl? d = some e) : Legal v d ↔ LegalAlone v d ∧
    (e.kind = .struct_ ∨ e.kind = .case → ∀ f ∈ v.membersOf d .field, LegalAlone v f.2) ∧
    (e.kind = .enum_ → v.membersOf d .case ≠ [] ∧ ∀ c ∈ v.membersOf d .case, LegalAlone v c.2 ∧
      ∀ f ∈ v.membersOf c.2 .field, LegalAlone v f.2) := by
  unfold Legal
  constructor
  · exact fun h => ⟨h.1, h.2 e hd⟩
  · refine fun h => ⟨h.1, fun e' he => ?_⟩
    rw [hd] at he; cases he
    exact h.2

theorem parts_iff {d : DeclId} {e : Decl} (hd : v.decl? d = some e) :
    (e.kind = .enum_ → v.membersOf d .case ≠ []) ∧ (∀ m ∈ v.legalParts d, Legal v m) ↔
    (e.kind = .struct_ ∨ e.kind = .case → ∀ f ∈ v.membersOf d .field, LegalAlone v f.2) ∧
    (e.kind = .enum_ → v.membersOf d .case ≠ [] ∧ ∀ c ∈ v.membersOf d .case, LegalAlone v c.2 ∧
      ∀ f ∈ v.membersOf c.2 .field, LegalAlone v f.2) := by
  have fields : (∀ m ∈ (v.membersOf d .field).map (·.2), Legal v m) ↔ ∀ f ∈ v.membersOf d .field, LegalAlone v f.2 := by
    constructor
    · exact fun h f m => (legal_field m).mp (h _ (List.mem_map.mpr ⟨f, m, rfl⟩))
    · intro h m hm
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
      exact (legal_field hf).mpr (h f hf)
  have cases_ : (∀ m ∈ (v.membersOf d .case).map (·.2), Legal v m) ↔ ∀ c ∈ v.membersOf d .case, LegalAlone v c.2 ∧
      ∀ f ∈ v.membersOf c.2 .field, LegalAlone v f.2 := by
    constructor
    · exact fun h f m => (legal_case m).mp (h _ (List.mem_map.mpr ⟨f, m, rfl⟩))
    · intro h m hm
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
      exact (legal_case hf).mpr (h f hf)
  cases k : e.kind <;>
    simp only [DeclView.legalParts, hd, Option.elim_some, k, reduceCtorEq, false_implies, or_false, or_true, or_self,
      true_implies, true_and, and_true, fields, cases_, List.not_mem_nil, implies_true]

theorem legal_iff : LegalGoal := by
  intro v wfTy wfEnv ty env d parts
  cases hd : v.decl? d with
  | none => simp [DeclView.legal, hd, Legal, LegalAlone]
  | some e =>
    have alone : LegalAlone v d ↔ v.faulty d e = false ∧ WfEnv v.hier (v.env d) ∧
        ∀ t ∈ v.upperTys d e ++ v.partTys d e, WfTy v.hier (v.env d) t := by
      constructor
      · rintro ⟨e', he, h⟩; rw [hd] at he; cases he; exact h
      · exact fun h => ⟨e, hd, h⟩
    have all : (v.legalParts d).all (fun m => v.item (.legal m)) = true ↔ ∀ m ∈ v.legalParts d, Legal v m := by
      rw [List.all_eq_true]
      exact forall_congr' fun m => forall_congr' fun hm => parts m hm
    have ne : (e.kind != .enum_ || !(v.membersOf d .case).isEmpty) = true ↔
        (e.kind = .enum_ → v.membersOf d .case ≠ []) := by
      by_cases k : e.kind = .enum_ <;> simp [k]
    rw [legal_at hd, ← parts_iff hd, alone]
    simp only [DeclView.legal, hd, Option.any_some, Bool.and_eq_true, all, env, List.all_eq_true, ty,
      Bool.not_eq_true', ne]
    simp only [and_assoc]

theorem wf_hier : WfHierGoal := by
  intro v ok it l
  have kind {α : Type} {o : Option Decl} {f : Decl → Option α} {a : α}
      (h : (match o with | some e => f e | none => none) = some a) : ∃ e, o = some e ∧ f e = some a := by
    cases o with
    | none => cases h
    | some e => exact ⟨e, rfl, h⟩
  have iface {d : DeclId} {e : IfaceEntry} (h : v.hier.iface? d = some e) : Legal v d := by
    obtain ⟨x, hx, h⟩ := kind (show v.iface? d = some e from h)
    split at h
    · rename_i k; exact l d x hx (by rw [beq_iff_eq.mp k]; rfl)
    · cases h
  have struct_ {d : DeclId} {e : StructEntry} (h : v.hier.struct? d = some e) : Legal v d := by
    obtain ⟨x, hx, h⟩ := kind (show v.struct? d = some e from h)
    split at h
    · rename_i k; exact l d x hx (by rw [beq_iff_eq.mp k]; rfl)
    · cases h
  have enum_ {d : DeclId} {e : EnumEntry} (h : v.hier.enum? d = some e) : Legal v d := by
    obtain ⟨x, hx, h⟩ := kind (show v.enum? d = some e from h)
    split at h
    · rename_i k; exact l d x hx (by rw [beq_iff_eq.mp k]; rfl)
    · cases h
  exact
    { shaped := hier_shaped v ok it
      classes := fun c e h => cls_wf ok (fun d x hc hx => by
        subst hc
        have h : v.cls? (.script d) = some e := h
        simp only [DeclView.cls?, hx] at h
        split at h
        · rename_i k; exact l d x hx (by rw [beq_iff_eq.mp k]; rfl)
        · cases h) e h
      ifaces := fun _ e h => iface_wf (iface h) e h
      structs := fun _ e h => struct_wf ok (struct_ h) e h
      plain := fun _ _ _ h => enum_wf ok (enum_ h) _ h
      payload := fun _ _ _ h => enum_wf ok (enum_ h) _ h }

end Front
