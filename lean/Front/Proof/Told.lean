module

public import Front.Input
import all Front.Decls
import all Front.Resolve
import all Front.Input

public section

/-! A header call without an answer has an error to report, or a reason. -/

namespace Front
open Types
open DeclView (Report Fail)
variable {v : DeclView}

/-- It says something. -/
def Says (r : Report) : Prop := r.errors ≠ [] ∨ r.because ≠ []

theorem says_left {a b : Report} (h : Says a) : Says (a ++ b) := by
  show (a.errors ++ b.errors) ≠ [] ∨ (a.because ++ b.because) ≠ []
  exact h.imp (fun h => by simp [h]) (fun h => by simp [h])

theorem says_right {a b : Report} (h : Says b) : Says (a ++ b) := by
  show (a.errors ++ b.errors) ≠ [] ∨ (a.because ++ b.because) ≠ []
  exact h.imp (fun h => by simp [h]) (fun h => by simp [h])

theorem says_at (n : UInt32) (w : DeclView.Why) : Says (.at_ n w) := .inl (by simp [Report.at_])

theorem says_fail (e : Fail) : Says e.report := by
  cases e with
  | value n => exact says_at _ _
  | error n w => exact says_at _ _
  | quiet w => exact .inr (by simp [Fail.report])

theorem says_above {l : List Out.Reason} (h : l ≠ []) : Says { because := l } := .inr h

theorem ifaces_say (d : DeclId) (ts : List Written) (h : (v.solveIfaces d ts).2.1 = true) :
    Says (v.solveIfaces d ts).2.2 := by
  unfold DeclView.solveIfaces at h ⊢
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    simp only [List.foldr_cons] at h ⊢
    split
    · rename_i e; simp only [e] at h; exact ih h
    · exact says_left (says_at _ _)
    · exact says_left (says_fail _)

theorem params_say (d : DeclId) (ts : List (List Written)) (h : (v.solveParams d ts).1.fault = true) :
    Says (v.solveParams d ts).2 := by
  have one (bs : List Written) (s : Bound × Bool × Report) (hs : s.2.1 = true → Says s.2.2) :
      let x := bs.foldl (init := s) fun (b, fault, r) w =>
        match v.solveBound d b w with
        | .ok b => (b, fault, r)
        | .error e => (b, true, r ++ e.report)
      x.2.1 = true → Says x.2.2 := by
    induction bs generalizing s with
    | nil => exact hs
    | cons w ws ih =>
      refine ih _ ?_
      obtain ⟨b, f, r⟩ := s
      simp only
      split
      · exact hs
      · exact fun _ => says_right (says_fail _)
  have any (l : List (Bound × Bool × Report)) (hl : ∀ x ∈ l, x.2.1 = true → Says x.2.2)
      (h : l.any (·.2.1) = true) : Says (l.foldr (fun x r => x.2.2 ++ r) {}) := by
    induction l with
    | nil => cases h
    | cons x l ih =>
      simp only [List.any_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · exact says_left (hl x (by simp) h)
      · exact says_right (ih (fun y m => hl y (by simp [m])) h)
  refine any _ (fun x m => ?_) h
  obtain ⟨bs, _, rfl⟩ := List.mem_map.mp m
  exact one bs _ (fun c => by cases c)

theorem header_told : ToldGoal := by
  intro v i src a r h f
  cases i with
  | alias k u =>
    simp only [DeclView.header?, Option.some.injEq, DeclView.solveAlias] at h
    split at h <;> cases h
    · cases f
    · cases f
    · exact says_fail _
  | base c =>
    simp only [DeclView.header?, Option.some.injEq] at h
    generalize DeclView.writtenBase src = w at h
    cases w with
    | none => cases h; cases f
    | some w =>
      simp only [DeclView.solveBase] at h
      split at h
      · cases h; cases f
      · split at h <;> cases h
        · cases f
        · exact says_at _ _
      · cases h; exact says_at _ _
      · cases h; exact says_fail _
  | params d =>
    simp only [DeclView.header?, Option.some.injEq] at h
    have e := congrArg Prod.fst h
    have e' := congrArg Prod.snd h
    subst e e'
    exact params_say d _ f
  | cls c =>
    simp only [DeclView.header?, Option.some.injEq, DeclView.solveCls] at h
    cases h
    simp only [Item.failed, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at f
    exact f.elim (fun f => says_left (ifaces_say c _ f)) (fun f => says_right (says_above f))
  | iface i =>
    simp only [DeclView.header?, Option.some.injEq, DeclView.solveIface] at h
    cases h
    simp only [Item.failed, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at f
    exact f.elim (fun f => says_left (ifaces_say i _ f)) (fun f => says_right (says_above f))
  | type d p =>
    cases src with
    | written t =>
      simp only [DeclView.header?, Option.some.injEq, DeclView.solveType] at h
      split at h <;> cases h
      · cases f
      · exact says_fail _
    | _ => cases h
  | _ => cases h

end Front
