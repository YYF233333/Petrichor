/-
What `entry` means where it says that the language refuses the sources.
-/
import Meaning.Proof.Whole

namespace Meaning.Proof
open Judge

theorem covered_one {n : Names} {is : List Input} (h : coveredFile n is) : ∃ i, is = [i] := by
  unfold coveredFile at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- The class of a covered file has no name, so its key comes from the path. -/
theorem numbered_one {o : Opened} {i : Input} {s : Option Said} (e : o.input s = i) (cov : coveredFile (names [o]) [i]) {p : Program} (h : Numbered [o] p) :
    p.names = (names [o]).table ∧ ∀ f ∈ p.files, (f.classes.head?.map fun k => (k.id, k.key)) = some (⟨0, 0⟩, "script." ++ i.path) := by
  obtain ⟨a, b⟩ := h
  refine ⟨a, fun f m => ?_⟩
  obtain ⟨loc, items, root, _, _, small, _⟩ := covered_file cov
  have root : o.source.root = .file loc items := by rw [← e] at root; exact root
  have path : i.path = o.text.path := by rw [← e]; rfl
  have none_ (g : Syntax.Item → Option String) (h : ∀ x ∈ items, (∀ a b c, x ≠ .className a b c) → g x = none) : items.findSome? g = none := by
    rw [List.findSome?_eq_none_iff]
    refine fun x m => h x m fun _ _ _ => ?_
    rintro rfl
    have := small _ m
    simp [coveredItem] at this
  have : (declarations [o]).files.map (fun f => f.classes.head?.map fun k => (k.id, k.key)) = [some (⟨0, 0⟩, "script." ++ o.text.path)] := by
    simp only [declarations, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, shellsOf, Opened.input, Option.isNone_some, Bool.false_eq_true, ite_false, outline,
      programOf, List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil, fileShell, root, rootItems, Shell.class_]
    rw [none_ _ fun x _ n => by cases x <;> first | rfl | exact absurd rfl (n _ _ _)]
    rfl
  replace b := (show p.files.map _ = (declarations [o]).files.map _ from b).trans this
  have := List.mem_map_of_mem (f := fun f : File => f.classes.head?.map fun k => (k.id, k.key)) m
  rw [b, List.mem_singleton] at this
  rw [this, path]

/-- **Nothing is called illegal without a reason that is proved.** Either chapter 1 refuses one of the files, or every program for them breaks a rule of the language: whoever made it, and
also if the verifier leaves something in it open. Only what is left out counts as no program for them, and the names and keys are numbered as `entry` does. -/
theorem illegal_means {files : List Text} {why : List Spot} (h : entry files = .illegal why) :
    (∃ f ∈ files, ∃ e, Grammar.read f.bytes = .error e) ∨
    ∃ os : List Opened, os.map (·.text) = files ∧ (∀ o ∈ os, Grammar.read o.text.bytes = .ok o.source) ∧
      ∀ p : Program, Numbered os p → (∀ f ∈ p.files, f.outside = []) → (p.report (os.map (·.source.source))).breaches ≠ [] := by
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
  refine .inr ⟨os, a, b, fun p num out clear => ?_⟩
  extract_lets read inputs at h
  -- What is said of the only file.
  have one (cov : coveredFile (names os) inputs = true) : (∀ l ∈ (fill (names os) inputs).lacks, l.why ≠ .refused) ∧
      ((fill (names os) inputs).lacks = [] → (fill (names os) inputs).program = p) := by
    obtain ⟨i, one⟩ := covered_one cov
    obtain ⟨⟨x, told⟩, rfl, e⟩ := List.map_eq_singleton_iff.mp (show all.map _ = [i] from one)
    cases a'
    rw [one] at cov ⊢
    obtain ⟨names, head⟩ := numbered_one e cov num
    exact whole_file cov names head out (by rw [← e]; exact clear)
  generalize e : fill (names os) inputs = r at h one
  unfold settled at h
  extract_lets os' lacks report breaches at h
  split at h
  · rename_i some_
    split at h
    · rename_i proved
      obtain ⟨l, m⟩ := List.exists_mem_of_ne_nil _ (show r.lacks.filter (·.why == .refused) ≠ [] by simpa [lacks] using some_)
      obtain ⟨m, r⟩ := List.mem_filter.mp m
      exact (one proved).1 l m (by simpa using r)
    · cases h
  rename_i n1
  split at h
  · cases h
  rename_i n2
  split at h
  · cases h
  rename_i n3
  split at h
  · rename_i some_
    split at h
    · rename_i proved
      simp only [Bool.and_eq_true] at proved
      have none_ : r.lacks = [] := by
        cases x : r.lacks with
        | nil => rfl
        | cons l ls =>
          exfalso
          have m : l ∈ r.lacks := by rw [x]; simp
          have n1 : ∀ l ∈ r.lacks, l.why ≠ .refused := by simpa [lacks] using n1
          have n2 := List.find?_eq_none.mp n2 l m
          have n3 : ∀ l ∈ r.lacks, l.why ≠ .unsettled := by simpa [lacks] using n3
          cases y : l.why with
          | refused => exact n1 l m y
          | misread => simp [y] at n2
          | unsettled => exact n3 l m y
      have := (one proved.1).2 none_
      have empty : report.breaches = [] := by simp only [report, this, os', a', clear]
      rw [empty] at some_; cases some_
    · cases h
  repeat' split at h
  all_goals cases h

/-- info: 'Meaning.Proof.illegal_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms illegal_means

end Meaning.Proof
