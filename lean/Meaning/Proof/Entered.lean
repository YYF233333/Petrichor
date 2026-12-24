/-
What `entry` means where it says that the language refuses the sources.
-/
import Meaning.Entry
import Meaning.Proof.Whole

namespace Meaning.Proof
open Judge

theorem covered_file {n : Names} {is : List Input} (h : coveredFile n is) : ∃ i loc items, is = [i] ∧ i.root = .file loc items ∧ i.said = none ∧
    (∀ x ∈ items, SmallItem x) ∧ n.all.length < 2 ^ 32 ∧ Listed := by
  unfold coveredFile at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, _, rfl, rfl, rfl, fun x m => small_item_of (List.all_eq_true.mp h.1.1.1 x m), h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- **Nothing is called illegal without a reason that is proved.** Either chapter 1 refuses one of the files, or the verifier takes no program at all for them, whoever
made it. -/
theorem illegal_means {files : List Text} {why : List Spot} (h : entry files = .illegal why) :
    (∃ f ∈ files, ∃ e, Grammar.read f.bytes = .error e) ∨
    ∃ os : List Opened, os.map (·.text) = files ∧ (∀ o ∈ os, Grammar.read o.text.bytes = .ok o.source) ∧
      ∀ p : Program, ¬ (p.report (os.map (·.source.source))).accepted := by
  have first : ∀ {fs : List Text} {i : Nat} {e : Spot}, opened i fs = .error e → ∃ f ∈ fs, ∃ e, Grammar.read f.bytes = .error e := by
    intro fs
    induction fs with
    | nil => intro _ _ h; cases h
    | cons f fs ih =>
      intro i e h
      unfold opened at h
      split at h
      · rename_i e' x; exact ⟨f, by simp, e', x⟩
      · cases x : opened (i + 1) fs with
        | ok => rw [x] at h; cases h
        | error => obtain ⟨g, a, b⟩ := ih x; exact ⟨g, by simp [a], b⟩
  unfold entry at h
  split at h
  · rename_i o; exact .inl (first o)
  rename_i os o
  split at h
  · cases h
  · cases h
  rename_i all c
  obtain ⟨a, b⟩ := opened_all o
  obtain ⟨a', _⟩ := claimed_all c
  refine .inr ⟨os, a, b, fun p => ?_⟩
  extract_lets read inputs at h
  generalize e : fill (names os) inputs = r at h
  unfold settled at h
  extract_lets os' lacks report at h
  split at h
  · rename_i some_
    split at h
    · rename_i proved
      obtain ⟨i, loc, items, one, root, said, small, size, listed⟩ := covered_file proved
      obtain ⟨⟨x, told⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.mp (show all.map _ = [i] from one)
      cases a'
      obtain ⟨l, m⟩ := List.exists_mem_of_ne_nil _ (show r.lacks.filter (·.why == .refused) ≠ [] by simpa [lacks] using some_)
      obtain ⟨m, r⟩ := List.mem_filter.mp m
      exact refused_file listed size root said small (by rw [← one, e]; exact m) (by simpa using r) p
    · cases h
  repeat' split at h
  all_goals cases h

/-- info: 'Meaning.Proof.illegal_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms illegal_means

end Meaning.Proof
