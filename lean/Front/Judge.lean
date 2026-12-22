import Front.Quiet

/-
The form of a checker that is quiet (`Out.Quiet`) by the way it is put together.

A checker keeps a state: the types of locals and nodes, what flow has shown, the
heads of loops. It changes on the way, so the checker is no list of judgements
that each look at the answers alone. What takes their place:

**The state says of each thing either what it is or why that is not known**
(`Except Reason`), and states are ordered by that: `s ≤ t` if `t` knows all that
`s` knows, and the same of it (`Info`). A checker is quiet if it keeps this
order: from a state that knows less it goes to one that knows less, and reports
no more. This holds of the whole if it holds of each part, and the two types of
parts here carry it with them:

- `Judge σ α` finds one thing out. It looks at the view and the state, reports,
  and gives an `α` or the reason why there is none. It changes nothing. It is a
  monad, so whatever is written with it is a `Judge` again.
- `Move σ` changes the state. `Move.write` puts what a judge found into it, or
  the reason why it found nothing. Moves follow one another (`Move.andThen`).

A failing judge hands on nothing but its reason. So a type is passed from one
place to another through the state and not as an argument: the type of each node,
and the type that its place wants of it, are tables (`Out.Side`), and the moves
for a tree follow from the tree.

**Where a proof is asked for**, the property could be lost, and nowhere else:

- `Judge.look`: how a part of the state is read. A part that says "nothing yet"
  and not why must not be asked.
- `Judge.rests`: a function of the view, such as a relation between types. It
  takes an answer that has failed for one that has not: with `class D extends
  Nowhere`, the view has `Object` above `D`, so `D ⇒ Base` does not hold, and
  that would be a second error (`Front/Proof/Judge.lean` has the example). So
  whoever uses a relation says which items it rests on (`ReadsOnly`, and
  `Front.Reads` for the relations), and gets no answer if one of them failed.
  `Judge.walk` is for a function that finds the failed item on its own way.
- `Judge.demand`: what a type has to be able to do. It hands nothing on.
- `Move.write`: how the state changes with what was found.
- `Move.cases`: going on in a way that depends on what was found. The way for
  "not known" has to leave no more than each of the others could: what they
  declare is declared, what they assign is assigned, without a type.
- `Move.fork`: how the states of two branches become one.
- Loops, whose rounds are no part of the result (`limit_mono`).
-/

namespace Out
open Front (DeclView Item)

/-! ## Knowing less -/

class Info (σ : Type) where
  le : σ → σ → Prop
  refl : ∀ s, le s s
  trans : ∀ {s t u}, le s t → le t u → le s u

/-- By name or node, what is known of each. -/
abbrev Table (κ β : Type) := κ → Except Reason β

instance {κ β : Type} : Info (Table κ β) where
  le s t := ∀ c x, s c = .ok x → t c = .ok x
  refl _ _ _ h := h
  trans h k c x e := k c x (h c x e)

instance {σ τ : Type} [Info σ] [Info τ] : Info (σ × τ) where
  le s t := Info.le s.1 t.1 ∧ Info.le s.2 t.2
  refl s := ⟨Info.refl s.1, Info.refl s.2⟩
  trans h k := ⟨Info.trans h.1 k.1, Info.trans h.2 k.2⟩

/-- Where nothing is remembered from one judgement to the next. -/
instance : Info Unit where
  le _ _ := True
  refl _ := trivial
  trans _ _ := trivial

/-- Every report of `a` is in `b`, by its key. -/
def fewer (a b : List Diag) : Prop := ∀ d ∈ a, ∃ e ∈ b, e.key = d.key

theorem fewer.refl (a : List Diag) : fewer a a := fun d m => ⟨d, m, rfl⟩

theorem fewer.append {a b c d : List Diag} (h : fewer a b) (k : fewer c d) : fewer (a ++ c) (b ++ d) := by
  intro x m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨e, he, q⟩ := h x m; exact ⟨e, List.mem_append_left _ he, q⟩
  · obtain ⟨e, he, q⟩ := k x m; exact ⟨e, List.mem_append_right _ he, q⟩

theorem fewer.left {a b c : List Diag} (h : fewer a b) : fewer a (b ++ c) := fun x m =>
  let ⟨e, he, q⟩ := h x m; ⟨e, List.mem_append_left _ he, q⟩

/-! ## Finding out -/

/-- What `f` gives rests on the items `reads` alone: if none of them has failed,
no repair elsewhere changes it. They may follow from their own answers, as on the
way through the fields of a struct. -/
structure ReadsOnly {α : Type} (reads : DeclView → List Item) (f : DeclView → α) : Prop where
  firm : ∀ v, ∀ i ∈ reads v, firm i = true
  same : ∀ {v w}, v.Mends w → (∀ i ∈ reads v, i.failed (v.item i) = false) → reads v = reads w ∧ f v = f w

structure Judge (σ : Type) [Info σ] (α : Type) where
  run : DeclView → σ → Except Reason α × List Diag
  known : ∀ {v w s t a}, v.Mends w → Info.le s t → (run v s).1 = .ok a → (run w t).1 = .ok a
  quiet : ∀ {v w s t}, v.Mends w → Info.le s t → fewer (run v s).2 (run w t).2

namespace Judge
variable {σ α β : Type} [Info σ]

/-- It fails with an error of its own. -/
@[inline] def refuse (i : Issue) (at_ : Place) (also : List Stand := [])
    (_ : (i.severity == .error) = true := by rfl) : Judge σ α where
  run _ _ := (.error (.here at_), [⟨i, .code at_, also⟩])
  known _ _ h := by cases h
  quiet _ _ := .refl _

/-- It fails for a reason that somebody else has reported: a gap in the source. -/
@[inline] def stop (r : Reason) : Judge σ α where
  run _ _ := (.error r, [])
  known _ _ h := by cases h
  quiet _ _ := .refl _

/-- It reports something and goes on: a warning, or an error that takes no
answer away. -/
@[inline] def report (d : Diag) : Judge σ Unit where
  run _ _ := (.ok (), [d])
  known _ _ h := h
  quiet _ _ := .refl _

@[inline] protected def pure (a : α) : Judge σ α where
  run _ _ := (.ok a, [])
  known _ _ h := h
  quiet _ _ := .refl _

@[inline] protected def bind (j : Judge σ α) (k : α → Judge σ β) : Judge σ β where
  run v s :=
    match j.run v s with
    | (.ok a, ds) => let (b, es) := (k a).run v s; (b, ds ++ es)
    | (.error r, ds) => (.error r, ds)
  known {v w s t b} m l h := by
    have hj := @j.known v w s t
    rcases e : j.run v s with ⟨a | a, ds⟩ <;> simp only [e] at h hj
    · cases h
    · rcases f : j.run w t with ⟨a' | a', es⟩ <;> simp only [f] at hj ⊢
      · simpa using hj m l rfl
      · have := hj m l rfl
        cases this
        exact (k a).known m l h
  quiet {v w s t} m l := by
    have hj := @j.known v w s t
    have hq := j.quiet m l
    rcases e : j.run v s with ⟨a | a, ds⟩ <;> rcases f : j.run w t with ⟨a' | a', es⟩ <;>
      simp only [e, f] at hj hq ⊢
    · exact hq
    · exact hq.left
    · simpa using hj m l rfl
    · have := hj m l rfl
      cases this
      exact hq.append ((k a).quiet m l)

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
  known m l h := j.known m l h
  quiet m l d h :=
    let ⟨_, he, k⟩ := j.quiet m l d (firsts_sub _ h)
    let ⟨f, hf, q⟩ := firsts_key _ he
    ⟨f, hf, q.trans k⟩

/-- Every one of them, so that one that fails keeps back none of the others. The
reason is that of the first that fails. -/
def each : List (Judge σ Unit) → Judge σ Unit
  | [] => Judge.pure ()
  | j :: js =>
    { run v s :=
        let (x, ds) := j.run v s
        let (y, es) := (each js).run v s
        (match x with | .ok _ => y | .error r => .error r, ds ++ es)
      known {v w s t a} m l h := by
        have hj := @j.known v w s t ()
        cases e : (j.run v s).1 with
        | error r => simp [e] at h
        | ok u =>
          simp only [e] at h
          simp only [hj m l e]
          exact (each js).known m l h
      quiet m l := (j.quiet m l).append ((each js).quiet m l) }

/-- Reports `i` where `f` says no. `f` gives what has an error the benefit of the
doubt, so a no stays one (`Front.mayHave`, `Front.mayBuild`). A yes may be no more
than doubt, so it is not handed on. -/
@[inline] def demand (f : DeclView → Bool) (no : ∀ {v w}, v.Mends w → f v = false → f w = false)
    (i : Issue) (at_ : Place) (also : List Stand := []) : Judge σ Unit where
  run v _ := (.ok (), if f v then [] else [⟨i, .code at_, also⟩])
  known _ _ h := h
  quiet {v w s t} m _ := by
    intro d h
    cases e : f v with
    | true => simp [e] at h
    | false =>
      obtain rfl : d = ⟨i, .code at_, also⟩ := by simpa [e] using h
      exact ⟨_, by simp [no m e], rfl⟩

/-- The same where `f` says what is wrong: why a method cannot override another. That can
be something else after a repair, but it is the same error: one of that code. -/
@[inline] def refutedAt (f : DeclView → Option (Issue × List Stand))
    (no : ∀ {v w}, v.Mends w → ∀ x, f v = some x → ∃ y, f w = some y ∧ y.1.code = x.1.code)
    (at_ : Stand) : Judge σ Unit where
  run v _ := (.ok (), (f v).toList.map fun x => ⟨x.1, at_, x.2⟩)
  known _ _ h := h
  quiet {v w s t} m _ := by
    intro d h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, hy, k⟩ := no m x (Option.mem_toList.mp hx)
    exact ⟨⟨y.1, at_, y.2⟩, by simp [hy], by simp [Diag.key, k]⟩

/-- In code. -/
@[inline] def refuted (f : DeclView → Option (Issue × List Stand))
    (no : ∀ {v w}, v.Mends w → ∀ x, f v = some x → ∃ y, f w = some y ∧ y.1.code = x.1.code)
    (at_ : Place) : Judge σ Unit := refutedAt f no (.code at_)

/-- The answer of C++ to a fact. -/
@[inline] def fact (f : Front.Fact) : Judge σ f.Ans where
  run v _ := (.ok (v.fact f), [])
  known m _ h := by rw [← m.facts]; exact h
  quiet _ _ := .refl _

/-- The answer to an item. One that failed is a reason, and not an answer. -/
@[inline] def item (i : Item) (f : firm i = true := by rfl) : Judge σ i.Ans where
  run v _ := (v.answers i, [])
  known m _ h := answers_mono m i _ f h
  quiet _ _ := .refl _

/-- What the state knows. -/
@[inline] def look (f : σ → Except Reason α) (mono : ∀ {s t a}, Info.le s t → f s = .ok a → f t = .ok a) :
    Judge σ α where
  run _ s := (f s, [])
  known _ l h := mono l h
  quiet _ _ := .refl _

/-- A function of the view that gives its answer, or the first item it reads that
has failed. It has to give the same answer wherever those items are the same. -/
@[inline] def walk (f : DeclView → Except Item α)
    (keeps : ∀ {v w a}, v.Mends w → f v = .ok a → f w = .ok a) : Judge σ α where
  run v _ := (match f v with | .ok a => .ok a | .error i => .error (.item i), [])
  known {v w s t a} m _ h := by
    cases e : f v with
    | error i => simp [e] at h
    | ok b => simp only [e] at h; simp only [keeps m e]; exact h
  quiet _ _ := .refl _

/-- The same for a function that takes a failed answer as it stands, such as a
relation between types: with the items that it rests on. For what is above a class
or an interface the item of that one is enough (`DeclView.Upwards`), so the walk
upwards is not made twice.

An item in `reads` that `f` does not ask for is a dependency that is none. Of
`params`, `cls` and `iface` it can do no more harm, since they wait for nothing
that a judge works for (`DeclView.stratum`). A `type` or a `const` could close a
circle that is not there, so these must be the ones that `f` asks for, in the same
order, up to where `f` stops. No proof shows that; the tests watch the questions. -/
@[inline] def rests (reads : DeclView → List Item) (f : DeclView → α) (only : ReadsOnly reads f) : Judge σ α :=
  walk (fun v => match (reads v).find? fun i => i.failed (v.item i) with
      | some i => .error i
      | none => .ok (f v)) <| by
    intro v w a m h
    cases e : (reads v).find? fun i => i.failed (v.item i) with
    | some i => simp [e] at h
    | none =>
      simp only [e, Except.ok.injEq] at h
      have good : ∀ i ∈ reads v, i.failed (v.item i) = false := by simpa using List.find?_eq_none.mp e
      have same : ∀ i ∈ reads v, v.item i = w.item i := by
        intro i hi
        have r := m.items i
        have g := good i hi
        have f := only.firm v i hi
        cases i <;> simp_all [Front.Item.repaired, firm]
      obtain ⟨hr, hf⟩ := only.same m good
      have e' : (reads w).find? (fun i => i.failed (w.item i)) = none := by
        rw [← hr, List.find?_eq_none]
        intro i hi
        rw [← same i hi]
        simp [good i hi]
      simp only [e', ← hf, h]

end Judge

/-! ## Changing the state -/

structure Move (σ : Type) [Info σ] where
  run : DeclView → σ → σ × List Diag
  keeps : ∀ {v w s t}, v.Mends w → Info.le s t → Info.le (run v s).1 (run w t).1
  quiet : ∀ {v w s t}, v.Mends w → Info.le s t → fewer (run v s).2 (run w t).2

namespace Move
variable {σ α : Type} [Info σ]

@[inline] def stay : Move σ where
  run _ s := (s, [])
  keeps _ l := l
  quiet _ _ := .refl _

@[inline] def andThen (m n : Move σ) : Move σ where
  run v s := let (s, ds) := m.run v s; let (s, es) := n.run v s; (s, ds ++ es)
  keeps h l := n.keeps h (m.keeps h l)
  quiet h l := (m.quiet h l).append (n.quiet h (m.keeps h l))

/-- What the judge finds, or why it finds nothing, goes into the state. -/
@[inline] def write (j : Judge σ α) (put : Except Reason α → σ → σ)
    (mono : ∀ {x y s t}, (∀ a, x = .ok a → y = .ok a) → Info.le s t → Info.le (put x s) (put y t)) :
    Move σ where
  run v s := let (a, ds) := j.run v s; (put a s, ds)
  keeps h l := mono (fun _ e => j.known h l e) l
  quiet h l := j.quiet h l

/-- What the judge finds decides how to go on. `other` is the way without it. -/
@[inline] def cases (j : Judge σ α) (k : α → Move σ) (other : Move σ)
    (less : ∀ {v w s t} a, v.Mends w → Info.le s t →
      Info.le (other.run v s).1 ((k a).run w t).1 ∧ fewer (other.run v s).2 ((k a).run w t).2) :
    Move σ where
  run v s :=
    match j.run v s with
    | (.ok a, ds) => let (s, es) := (k a).run v s; (s, ds ++ es)
    | (.error _, ds) => let (s, es) := other.run v s; (s, ds ++ es)
  keeps {v w s t} h l := by
    have hj := @j.known v w s t
    rcases e : j.run v s with ⟨a | a, ds⟩ <;> rcases f : j.run w t with ⟨a' | a', es⟩ <;>
      simp only [e, f] at hj ⊢
    · exact other.keeps h l
    · exact (less a' h l).1
    · simpa using hj h l rfl
    · have := hj h l rfl
      cases this
      exact (k a).keeps h l
  quiet {v w s t} h l := by
    have hj := @j.known v w s t
    have hq := j.quiet h l
    rcases e : j.run v s with ⟨a | a, ds⟩ <;> rcases f : j.run w t with ⟨a' | a', es⟩ <;>
      simp only [e, f] at hj hq ⊢
    · exact hq.append (other.quiet h l)
    · exact hq.append (less a' h l).2
    · simpa using hj h l rfl
    · have := hj h l rfl
      cases this
      exact hq.append ((k a).quiet h l)

/-- Two ways from one state, which meet again. -/
@[inline] def fork (m n : Move σ) (join : σ → σ → σ)
    (mono : ∀ {a b c d : σ}, Info.le a c → Info.le b d → Info.le (join a b) (join c d)) : Move σ where
  run v s := let (a, ds) := m.run v s; let (b, es) := n.run v s; (join a b, ds ++ es)
  keeps h l := mono (m.keeps h l) (n.keeps h l)
  quiet h l := (m.quiet h l).append (n.quiet h l)

/-- **A checker made of moves is quiet.** `start` is the state it begins with,
such as the types of the parameters. -/
theorem is_quiet (m : Move σ) (start : DeclView → σ)
    (less : ∀ v w, v.Mends w → Info.le (start v) (start w)) :
    Quiet fun v => (m.run v (start v)).2 :=
  fun v w h => m.quiet h (less v w h)

/-! ### Loops

The head of a loop is found in rounds (§3.7.2): `n` rounds from what the way in
gives. The reports of a round are dropped, and the body is checked once more from
the head that they lead to. That head knows of each thing what the rounds settle
on. Of one that they do not settle on it knows nothing, and only of that: if one
of the things a round knows goes on changing, this is an error, and the rest of
the head stands. A thing that some round does not know is neither. -/

def rounds (m : Move σ) (v : DeclView) (s : σ) : Nat → σ
  | 0 => s
  | n + 1 => (m.run v (rounds m v s n)).1

theorem rounds_mono (m : Move σ) {v w : DeclView} (h : v.Mends w) {s t : σ} (l : Info.le s t) (n : Nat) :
    Info.le (m.rounds v s n) (m.rounds w t n) := by
  induction n with
  | zero => exact l
  | succ n ih => exact m.keeps h ih

end Move

section Loops
variable {κ β : Type}

/-- The rounds `a` settle on `x` for `c`. -/
def Settles (a : Nat → Table κ β) (c : κ) (x : β) : Prop := ∃ n, ∀ m, n ≤ m → a m c = .ok x

/-- They go on changing it, among things that they know. -/
def Wanders (a : Nat → Table κ β) (c : κ) : Prop :=
  (∃ n, ∀ m, n ≤ m → ∃ x, a m c = .ok x) ∧ ∀ x, ¬ Settles a c x

/-- `h` is the head that the rounds lead to. -/
def IsLimit (a : Nat → Table κ β) (h : Table κ β) : Prop := ∀ c x, h c = .ok x ↔ Settles a c x

/-- From rounds that know less comes a head that knows less. -/
theorem limit_mono {a b : Nat → Table κ β} {h k : Table κ β} (l : ∀ n, Info.le (a n) (b n))
    (ha : IsLimit a h) (hb : IsLimit b k) : Info.le h k := by
  intro c x e
  obtain ⟨n, hn⟩ := (ha c x).mp e
  exact (hb c x).mpr ⟨n, fun m hm => l m c x (hn m hm)⟩

/-- So the check of the body from that head, which is the one that counts, keeps
the order. -/
theorem Move.head_mono (m : Move (Table κ β)) {v w : DeclView} (h : v.Mends w) {s t a b : Table κ β}
    (l : Info.le s t) (ha : IsLimit (m.rounds v s) a) (hb : IsLimit (m.rounds w t) b) :
    Info.le (m.run v a).1 (m.run w b).1 ∧ fewer (m.run v a).2 (m.run w b).2 :=
  have k := limit_mono (m.rounds_mono h l) ha hb
  ⟨m.keeps h k, m.quiet h k⟩

/-- An error for a thing that does not settle stays too. -/
theorem wanders_mono {a b : Nat → Table κ β} (l : ∀ n, Info.le (a n) (b n)) {c : κ} (h : Wanders a c) :
    Wanders b c := by
  obtain ⟨⟨n, hn⟩, never⟩ := h
  refine ⟨⟨n, fun m hm => ?_⟩, fun x ⟨k, hk⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := hn m hm
    exact ⟨x, l m c x hx⟩
  · refine never x ⟨max n k, fun m hm => ?_⟩
    obtain ⟨y, hy⟩ := hn m (by omega)
    have := l m c y hy
    rw [hk m (by omega)] at this
    cases this
    exact hy

end Loops

end Out
