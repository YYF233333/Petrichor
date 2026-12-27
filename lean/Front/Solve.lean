/-
How the items get worked out, and why the cycles that C++ reports are the
program's own.

A call of the front end asks one question after another, and what it asks next
depends only on the answers so far. That makes it a `Run`. C++ keeps the
answers it has in a store, works out one item at a time, and hands a call the
answers of the store. When the store lacks one, the call is given up and waits
for that item. Three things follow, for calls of any kind:

- `Run.done_mono`: a call that got every answer gives the same result with
  every larger store, so its result is final.
- `Run.blocked_mono`: a call that waits for `q` waits for `q` in every larger
  store without `q`. So the *first* missing item is a certain dependency, while
  what the call asks after a placeholder is not. C++ keeps only the first, and
  every waiting item waits for exactly one other.
- `cycle_stuck`: items that wait for each other in a circle are never worked
  out, in whatever order the rest is done. So C++ reports a circle as soon as
  following the waits closes it.

`steps_agree` adds that the answers do not depend on the order of work.

The rest is up to the calls: what they do not need, they must not ask for, or
a circle would be the front end's and not the program's.
-/

module

public section

namespace Front

inductive Run (Q : Type) (A : Q → Type) (α : Type) where
  | done (a : α)
  | ask (q : Q) (k : A q → Run Q A α)

variable {Q : Type} {A : Q → Type}

/-- The answers so far. -/
abbrev Store (Q : Type) (A : Q → Type) := (q : Q) → Option (A q)

/-- `t` has every answer of `s`. -/
def Store.le (s t : Store Q A) : Prop := ∀ q a, s q = some a → t q = some a

/-- The result of a call on a store, or the first item that is missing. -/
def Run.on {α : Type} (s : Store Q A) : Run Q A α → Except Q α
  | .done a => .ok a
  | .ask q k =>
    match s q with
    | some a => (k a).on s
    | none => .error q

theorem Run.done_mono {α : Type} {s t : Store Q A} (h : s.le t) {r : Run Q A α} {a : α}
    (d : r.on s = .ok a) : r.on t = .ok a := by
  induction r with
  | done b => exact d
  | ask q k ih =>
    simp only [Run.on] at d ⊢
    cases e : s q with
    | none => simp [e] at d
    | some b => simp only [e, h q b e] at d ⊢; exact ih b d

theorem Run.blocked_mono {α : Type} {s t : Store Q A} (h : s.le t) {r : Run Q A α} {q : Q}
    (b : r.on s = .error q) (n : t q = none) : r.on t = .error q := by
  induction r with
  | done b' => simp [Run.on] at b
  | ask p k ih =>
    simp only [Run.on] at b ⊢
    cases e : s p with
    | none => simp only [e, Except.error.injEq] at b; subst b; simp [n]
    | some a => simp only [e, h p a e] at b ⊢; exact ih a b

/-- One item is worked out: `work q` is the call that does it. -/
structure Step (work : (q : Q) → Run Q A (A q)) (s t : Store Q A) (q : Q) (a : A q) : Prop where
  new  : s q = none
  done : (work q).on s = .ok a
  here : t q = some a
  rest : ∀ p, p ≠ q → t p = s p

inductive Steps (work : (q : Q) → Run Q A (A q)) (s : Store Q A) : Store Q A → Prop where
  | refl : Steps work s s
  | step {t u : Store Q A} {q : Q} {a : A q} : Steps work s t → Step work t u q a → Steps work s u

theorem Step.le {work : (q : Q) → Run Q A (A q)} {s t : Store Q A} {q : Q} {a : A q}
    (h : Step work s t q a) : s.le t := by
  intro p b e
  by_cases c : p = q
  · subst c; simp [h.new] at e
  · rw [h.rest p c, e]

theorem Steps.le {work : (q : Q) → Run Q A (A q)} {s t : Store Q A} (h : Steps work s t) :
    s.le t := by
  induction h with
  | refl => exact fun _ _ e => e
  | step _ h ih => exact fun q a e => h.le q a (ih q a e)

/-- Items of which each waits for another one of them are never worked out. -/
theorem cycle_stuck {work : (q : Q) → Run Q A (A q)} {s t : Store Q A} {c : Q → Prop}
    (none_ : ∀ q, c q → s q = none)
    (waits : ∀ q, c q → ∃ p, c p ∧ (work q).on s = .error p)
    (h : Steps work s t) : ∀ q, c q → t q = none := by
  induction h with
  | refl => exact none_
  | @step t u q a h st ih =>
    intro p cp
    by_cases e : p = q
    · subst e
      obtain ⟨r, cr, w⟩ := waits p cp
      have := Run.blocked_mono h.le w (ih r cr)
      rw [st.done] at this
      cases this
    · rw [st.rest p e]; exact ih p cp

/-- Every answer that some order of work reaches, each longer one has too, once
it has nothing left to do. So two orders that both go on to the end agree. -/
theorem steps_agree {work : (q : Q) → Run Q A (A q)} {s t u : Store Q A}
    (h : Steps work s t) (g : Steps work s u)
    (end_ : ∀ q a, u q = none → (work q).on u ≠ .ok a) : t.le u := by
  have back : ∀ {w : Store Q A}, Steps work s w → ∀ q a, w q = some a → s q = some a ∨
      ∃ x, Steps work s x ∧ x.le w ∧ (work q).on x = .ok a := by
    intro w hw
    induction hw with
    | refl => exact fun q a e => .inl e
    | @step x y q b hx st ih =>
      intro p a e
      by_cases c : p = q
      · subst c
        rw [st.here, Option.some.injEq] at e
        subst e
        exact .inr ⟨x, hx, st.le, st.done⟩
      · rw [st.rest p c] at e
        rcases ih p a e with e | ⟨z, hz, l, d⟩
        · exact .inl e
        · exact .inr ⟨z, hz, fun q a e => st.le q a (l q a e), d⟩
  induction h with
  | refl => exact g.le
  | @step t w q a ht st ih =>
    intro p b e
    by_cases c : p = q
    · subst c
      rw [st.here, Option.some.injEq] at e
      subst e
      have d := Run.done_mono ih st.done
      cases h : u p with
      | none => exact absurd d (end_ p _ h)
      | some a' =>
        rcases back g p a' h with e | ⟨x, _, l, d'⟩
        · exact absurd (ht.le p a' e) (by simp [st.new])
        · have := Run.done_mono l d'
          rw [d] at this
          simpa using this.symm
    · rw [st.rest p c] at e; exact ih p b e

end Front
