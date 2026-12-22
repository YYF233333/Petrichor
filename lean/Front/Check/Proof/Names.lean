import Front.Check.Names
import Front.Proof.Hier

/-
The lookups of `Front.Check.Names` find what its relations say. Problem P70
(lean/Problems/P70.json) writes this file.
-/

namespace Check
open Out Types
open Front (DeclView FactsOk ItemsOk Item)

theorem subset_length {α : Type} [DecidableEq α] : ∀ (as bs : List α), as.Nodup → (∀ a ∈ as, a ∈ bs) → as.length ≤ bs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, bs, n, h => by
    have n' := List.nodup_cons.mp n
    have : as.length ≤ (bs.erase a).length := subset_length as _ n'.2 fun x m =>
      (List.mem_erase_of_ne (by rintro rfl; exact n'.1 m)).mpr (h x (.tail _ m))
    rw [List.length_erase_of_mem (h a (.head _))] at this
    have : 0 < bs.length := List.length_pos_of_mem (h a (.head _))
    simp only [List.length_cons]; omega

theorem run_bind {α β : Type} (j : Judge St α) (k : α → Judge St β) (v : DeclView) (s : St) (a : α)
    (h : j.run v s = (.ok a, [])) : (j >>= k).run v s = (k a).run v s := by
  show (Judge.bind j k).run v s = _
  simp [Judge.bind, h]

/-- `c` and the scripts' classes above it have their bases. -/
def Based (v : DeclView) (c : ClassRef) : Prop := ∀ c', c = .script c' → ∀ d e, Derives v d c' → v.decl? d = some e →
  e.kind = .cls → v.item (.base d) = some (v.item (.cls d)).says.base

theorem host_total {v : DeclView} (s : St) (n : NameId) (c : ClassRef) (args : List View)
    (no : ∀ d, c = .script d → v.decl? d = none) :
    ∃ x, (inherited.hostOf (σ := St) n c).run v s = (.ok x, []) ∧
      match x with
      | some m => Inherits v n c args m
      | none => ∀ m, ¬ Inherits v n c args m := by
  unfold inherited.hostOf
  cases h : v.fact (.hostMember (.cls c) n) with
  | none =>
    refine ⟨none, ?_, fun m i => ?_⟩
    · show (Judge.bind _ _).run v s = _
      simp [Judge.bind, Judge.fact, h, pure, Judge.pure]
    · cases i with
      | own a => simp [no _ rfl] at a
      | up a => simp [no _ rfl] at a
      | host _ a => simp [h] at a
  | some om =>
    obtain ⟨o, m⟩ := om
    refine ⟨some (.host (o.getD c) m), ?_, .host no h⟩
    show (Judge.bind _ _).run v s = _
    simp [Judge.bind, Judge.fact, h, pure, Judge.pure]

theorem inherited_from {v : DeclView} (facts : FactsOk v) (items : ItemsOk v) (s : St) (n : NameId) {ds : List DeclId}
    (len : ds.length ≤ (v.fact .counts).classes) (all : ∀ d e, v.decl? d = some e → e.kind = .cls → d ∈ ds) :
    ∀ k c args (seen : List DeclId), v.declared c → Based v c → seen.Nodup →
      (∀ d ∈ seen, d ∈ ds ∧ ∀ e, v.cls? c = some e → ∀ e', v.cls? (.script d) = some e' → e.depth < e'.depth) →
      v.walkBound ≤ k + seen.length →
      ∃ x, (inherited (σ := St) n k c args).run v s = (.ok x, []) ∧
      match x with
      | some m => Inherits v n c args m
      | none => ∀ m, ¬ Inherits v n c args m := by
  intro k
  induction k with
  | zero =>
    intro c args seen dc good nd below fuel
    have := subset_length seen ds nd fun d m => (below d m).1
    simp only [DeclView.walkBound] at fuel
    omega
  | succ k ih =>
    intro c args seen dc good nd below fuel
    cases c with
    | engine c =>
      unfold inherited
      exact host_total s n _ args (by intro d h; cases h)
    | script d =>
      cases hd : v.decl? d with
      | none =>
        unfold inherited
        have q : (decl? (σ := St) d).run v s = (.ok none, []) := by
          show (_, _) = _; rw [← hd]; rfl
        simp only [run_bind _ _ v s _ q]
        exact host_total s n _ args (by intro x h; cases h; exact hd)
      | some e =>
        have kind : e.kind = .cls := by
          simp only [DeclView.declared, DeclView.cls?, hd] at dc
          by_cases h : e.kind = .cls
          · exact h
          · simp [h] at dc
        have q : (decl? (σ := St) d).run v s = (.ok (some e), []) := by
          show (_, _) = _; rw [← hd]; rfl
        unfold inherited
        simp only [run_bind _ _ v s _ q]
        cases hn : v.fact (.named d n) with
        | cons m rest =>
          obtain ⟨me, _, hm, _⟩ := (facts.named d n m).mp (by simp [hn])
          have o : (ownMember (σ := St) d n).run v s = (.ok (some (m, me)), []) := by
            unfold ownMember
            rw [run_bind _ _ v s (m :: rest) (by show (_, _) = _; rw [hn])]
            show (Judge.bind _ _).run v s = _
            have : (decl? (σ := St) m).run v s = (.ok (some me), []) := by
              show (_, _) = _; rw [← hm]; rfl
            simp [Judge.bind, this, pure, Judge.pure]
          rw [run_bind _ _ v s _ o]
          exact ⟨some (.script m me args), rfl, .own hd (by simp [hn]) hm⟩
        | nil =>
          have o : (ownMember (σ := St) d n).run v s = (.ok none, []) := by
            unfold ownMember
            rw [run_bind _ _ v s [] (by show (_, _) = _; rw [hn])]
            rfl
          rw [run_bind _ _ v s _ o]
          have hb := good d rfl d e .refl hd kind
          obtain ⟨_, _, up, hup, deep⟩ := items.cls d e hd kind
          generalize hbb : (v.item (.cls d)).says.base = b at hb hup
          have here : v.cls? (.script d) = some ⟨v.env d, some b, (v.item (.cls d)).says.implements, (v.item (.cls d)).says.depth⟩ := by
            simp [DeclView.cls?, hd, kind, hbb]
          have fresh : d ∉ seen := fun m => by
            have := (below d m).2 _ here _ here
            omega
          obtain ⟨x, run, says⟩ := ih b.cls (through (v.scopeIds d) args b.args) (d :: seen) (by simp [DeclView.declared, hup])
            (by
              intro b' eb x ex dx
              obtain ⟨bc, ba⟩ := b
              cases eb
              exact good d rfl x ex (.up hb dx))
            (List.nodup_cons.mpr ⟨fresh, nd⟩) (by
              intro x m
              rcases List.mem_cons.mp m with rfl | m
              · refine ⟨all _ e hd kind, fun e1 h1 e2 h2 => ?_⟩
                rw [hup] at h1; cases h1
                rw [here] at h2; cases h2
                exact deep
              · refine ⟨(below x m).1, fun e1 h1 e2 h2 => ?_⟩
                rw [hup] at h1; cases h1
                have := (below x m).2 _ here _ h2
                simp only at this
                omega) (by simp only [List.length_cons]; omega)
          have i : (Judge.item (σ := St) (.base d)).run v s = (.ok (some b), []) := by
            show (v.answers _, _) = _
            simp [DeclView.answers, hb, Item.failed]
          have p : (paramsAt (σ := St) d).run v s = (.ok (v.scopeIds d), []) := rfl
          rw [run_bind _ _ v s _ i, run_bind _ _ v s _ p]
          refine ⟨x, run, ?_⟩
          cases x with
          | some m => exact .up hd hn hb says
          | none =>
            intro m i
            cases i with
            | own _ a => simp [hn] at a
            | up _ _ a r => rw [hb] at a; cases a; exact says _ r
            | host no => simp [no d rfl] at hd

/-- `inherited` ends, and finds the member that `Inherits` says, or none. -/
theorem inherited_iff {v : DeclView} (facts : FactsOk v) (items : ItemsOk v) (s : St) (n : NameId) {c : ClassRef}
    (args : List View) (dc : v.declared c) (based : Based v c) :
    ∃ x, (inherited (σ := St) n v.walkBound c args).run v s = (.ok x, []) ∧
      match x with
      | some m => Inherits v n c args m
      | none => ∀ m, ¬ Inherits v n c args m := by
  obtain ⟨ds, len, all⟩ := facts.classes
  exact inherited_from facts items s n len all _ c args [] dc based .nil (fun _ m => nomatch m) (by simp)

end Check
