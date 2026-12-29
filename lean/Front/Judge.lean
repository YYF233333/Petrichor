module

public import Front.Issue

public section

namespace Front

/-- The items as a judgement asks for them. -/
def DeclView.answers (v : DeclView) (i : Item) : Except Out.Reason i.Ans :=
  if i.failed (v.item i) then .error (.item i) else .ok (v.item i)

end Front

namespace Out
open Front (DeclView Item)

/-- A check reads the declaration view and the current state. It reports diagnostics
even when its result is unavailable. State updates belong to `Check.Step`. -/
structure Judge (σ : Type) (α : Type) where
  run : DeclView → σ → Except Reason α × List Diag

namespace Judge
variable {σ α β : Type}

/-- It fails with an error of its own. -/
@[inline] def refuse (i : Issue) (at_ : Place) (also : List Stand := [])
    (_ : (i.severity == .error) = true := by rfl) : Judge σ α where
  run _ _ := (.error (.here at_), [⟨i, .code at_, also⟩])

/-- It fails for a reason that somebody else has reported: a gap in the source. -/
@[inline] def stop (r : Reason) : Judge σ α where
  run _ _ := (.error r, [])

/-- It reports something and goes on: a warning, or an error that takes no
answer away. -/
@[inline] def report (d : Diag) : Judge σ Unit where
  run _ _ := (.ok (), [d])

@[inline] protected def pure (a : α) : Judge σ α where
  run _ _ := (.ok a, [])

@[inline] protected def bind (j : Judge σ α) (k : α → Judge σ β) : Judge σ β where
  run v s :=
    match j.run v s with
    | (.ok a, ds) => let (b, es) := (k a).run v s; (b, ds ++ es)
    | (.error r, ds) => (.error r, ds)

@[always_inline] instance : Monad (Judge σ) where
  pure := Judge.pure
  bind := Judge.bind

/-- The first report of each key: a method that serves neither of two interfaces has one
error. -/
def firsts : List Diag → List Diag
  | [] => []
  | d :: ds => d :: (firsts ds).filter (·.key != d.key)

theorem firsts_sub {d : Diag} (ds : List Diag) (h : d ∈ firsts ds) : d ∈ ds := by
  induction ds with
  | nil => exact h
  | cons _ _ ih =>
    simp only [firsts, List.mem_cons, List.mem_filter] at h ⊢
    exact h.imp id fun k => ih k.1

theorem firsts_key {d : Diag} (ds : List Diag) (h : d ∈ ds) : ∃ e ∈ firsts ds, e.key = d.key := by
  induction ds with
  | nil => cases h
  | cons e ds ih =>
    simp only [firsts, List.mem_cons, List.mem_filter]
    by_cases c : e.key = d.key
    · exact ⟨e, .inl rfl, c⟩
    · rcases List.mem_cons.mp h with rfl | m
      · exact absurd rfl c
      · obtain ⟨f, hf, k⟩ := ih m
        exact ⟨f, .inr ⟨hf, bne_iff_ne.mpr fun q => c (q.symm.trans k)⟩, k⟩

/-- Each report once, by its key. -/
@[inline] def once (j : Judge σ α) : Judge σ α where
  run v s := let (x, ds) := j.run v s; (x, firsts ds)

/-- Every one of them, so that one that fails keeps back none of the others. The
reason is that of the first that fails. -/
def each : List (Judge σ Unit) → Judge σ Unit
  | [] => Judge.pure ()
  | j :: js =>
    { run v s :=
        let (x, ds) := j.run v s
        let (y, es) := (each js).run v s
        (match x with | .ok _ => y | .error r => .error r, ds ++ es) }

/-- `j`, whose errors at the place `p` stand at `q`. -/
def moved (p q : Place) (j : Judge σ α) : Judge σ α where
  run v s := let r := j.run v s; (r.1.mapError why, r.2.map diag)
where
  place (x : Place) : Place := if x = p then q else x
  why : Reason → Reason
    | .here x => .here (place x)
    | r => r
  diag (d : Diag) : Diag := { d with at_ := match d.at_ with | .code x => .code (place x) | x => x }

/-- Report a failed requirement. A requirement can give an unknown input the
benefit of the doubt, so its success supplies no value to a later judgement. -/
@[inline] def demand (f : DeclView → Bool) (i : Issue) (at_ : Place) (also : List Stand := []) : Judge σ Unit where
  run v _ := (.ok (), if f v then [] else [⟨i, .code at_, also⟩])

/-- Report the reason for a failed requirement at its source. -/
@[inline] def refutedAt (f : DeclView → Option (Issue × List Stand)) (at_ : Stand) : Judge σ Unit where
  run v _ := (.ok (), (f v).toList.map fun x => ⟨x.1, at_, x.2⟩)

@[inline] def refuted (f : DeclView → Option (Issue × List Stand)) (at_ : Place) : Judge σ Unit :=
  refutedAt f (.code at_)

@[inline] def fact (f : Front.Fact) : Judge σ f.Ans where
  run v _ := (.ok (v.fact f), [])

@[inline] def item (i : Item) : Judge σ i.Ans where
  run v _ := (v.answers i, [])

@[inline] def look (f : σ → Except Reason α) : Judge σ α where
  run _ s := (f s, [])

@[inline] def walk (f : DeclView → Except Item α) : Judge σ α where
  run v _ := (match f v with | .ok a => .ok a | .error i => .error (.item i), [])

/-- Check the inputs of a relation before using a view that may contain substitute
answers. Report the first failed dependency, in the order the relation reads them. -/
@[inline] def rests (reads : DeclView → List Item) (f : DeclView → α) : Judge σ α :=
  walk fun v => match (reads v).find? fun i => i.failed (v.item i) with
    | some i => .error i
    | none => .ok (f v)

end Judge
end Out
