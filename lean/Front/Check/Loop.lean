import Front.Check.Meet
import Front.Check.Local

/-
The head of a loop (§3.7.2): what is known there, where the way in meets all ways back.

A round runs the body on a head that is assumed, the first one on what the way in knows, and gives
the meeting of the ways that then lead there. If that says the same, the round counts. If not, the
next one assumes it, and nothing of the round stays. So a loop that takes nothing away of what was
known before it is checked once.

The rounds of loops in loops multiply: a loop whose body takes something away takes two for each of
the one around it. `Loop.budget` bounds them, and from `Loop.deep` on there is one. What the last two
rounds do not agree on is not known at the head, and it is an error if both know it.

-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-! ## Comparing what two flows know -/

namespace Flow

instance (k : FlowKey) : DecidableEq k.Val :=
  match k with
  | .live | .empty _ => inferInstanceAs (DecidableEq Bool)
  | .shown _ | .rest => inferInstanceAs (DecidableEq (Option Shown))
  | .held _ => inferInstanceAs (DecidableEq Trace)

def paths (f g : Flow) : List Path := f.shown.map (·.path) ++ g.shown.map (·.path)
def width (f g : Flow) : Nat := max f.now.size g.now.size

/-- All keys of which one of them says something. -/
def keys (f g : Flow) : List FlowKey :=
  .live :: .rest :: (List.range (width f g)).flatMap (fun x => [.empty x, .held x]) ++ (paths f g).map .shown

theorem past {f : Flow} {x : Nat} (h : f.now.size ≤ x) : f.local_ x = ⟨unset, unset⟩ := by
  simp [local_, Array.getD, Nat.not_lt.mpr h]

theorem unsaid {f : Flow} {p : Path} (h : p ∉ f.shown.map (·.path)) : f.at_ (.shown p) = f.at_ .rest := by
  have : f.seen p = none := List.find?_eq_none.mpr fun x m c => h (List.mem_map.mpr ⟨x, m, by simpa using c⟩)
  simp only [at_, this]

/-- What holds for each of these keys, holds for all: of others both know nothing, or what they
know of the rest. -/
theorem of_keys {f g : Flow} {P : {k : FlowKey} → Known k.Val → Known k.Val → Prop}
    (none_ : ∀ {k : FlowKey} (r : Reason), P (k := k) (.error r) (.error r))
    (as_rest : ∀ (p : Path) (a b : Known (Option Shown)), P (k := .rest) a b → P (k := .shown p) a b)
    (h : ∀ k ∈ keys f g, P (f.at_ k) (g.at_ k)) (k : FlowKey) : P (f.at_ k) (g.at_ k) := by
  cases k with
  | live | rest => exact h _ (by simp [keys])
  | empty x | held x =>
    by_cases c : x < width f g
    · exact h _ (by simp [keys, c])
    · have := Nat.max_le.mp (Nat.not_lt.mp c)
      simp only [at_, past this.1, past this.2]
      exact none_ _
  | shown p =>
    by_cases c : p ∈ paths f g
    · exact h _ (by simp [keys, c])
    · simp only [paths, List.mem_append, not_or] at c
      rw [unsaid c.1, unsaid c.2]
      exact as_rest p _ _ (h .rest (by simp [keys]))

section
variable {α : Type} [DecidableEq α]

def sameKnown (a b : Known α) : Bool :=
  match a, b with
  | .ok a, .ok b => a = b
  | .error _, .error _ => true
  | _, _ => false

/-- What both know. `r` says why it is not known if they know different things. -/
def bothKnow (r : Reason) (a b : Known α) : Known α :=
  match a, b with
  | .ok a, .ok b => if a = b then .ok a else .error r
  | .error r, _ | _, .error r => .error r

def differ (a b : Known α) : Bool :=
  match a, b with
  | .ok a, .ok b => a ≠ b
  | _, _ => false

theorem bothKnow_ok {r : Reason} {a b : Known α} {x : α} : bothKnow r a b = .ok x ↔ a = .ok x ∧ b = .ok x := by
  rcases a with _ | a <;> rcases b with _ | b
  case ok.ok =>
    by_cases h : a = b
    · subst h; simp [bothKnow]
    · simp only [bothKnow, h, ite_false, reduceCtorEq, false_iff, Except.ok.injEq]
      exact fun ⟨e, f⟩ => h (e.trans f.symm)
  all_goals simp [bothKnow]

theorem differ_eq {a b : Known α} : differ a b = true ↔ ∃ x y, a = .ok x ∧ b = .ok y ∧ x ≠ y := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [differ]

end

/-- They know the same. -/
def same (f g : Flow) : Bool := (keys f g).all fun k => sameKnown (f.at_ k) (g.at_ k)

theorem same_le {f g : Flow} (h : same f g = true) : Le f g ∧ Le g f := by
  have := of_keys (f := f) (g := g) (P := fun a b => sameKnown a b = true) (fun _ => rfl) (fun _ _ _ h => h)
    (fun k m => List.all_eq_true.mp h k m)
  constructor
  all_goals
    intro k x e
    have := this k
    rw [e] at this
  · rcases d : g.at_ k with _ | y <;> simp_all [sameKnown]
  · rcases d : f.at_ k with _ | y <;> simp_all [sameKnown]

/-- The keys of which they know different things. -/
def clash (f g : Flow) : List FlowKey := (keys f g).filter fun k => differ (f.at_ k) (g.at_ k)

theorem clash_iff {f g : Flow} : clash f g ≠ [] ↔ ∃ k x y, f.at_ k = .ok x ∧ g.at_ k = .ok y ∧ x ≠ y := by
  constructor
  · intro h
    obtain ⟨k, m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨x, y, d⟩ := differ_eq.mp (List.mem_filter.mp m).2
    exact ⟨k, x, y, d⟩
  · intro ⟨k, x, y, d⟩ h
    have := of_keys (f := f) (g := g) (P := fun a b => differ a b = false) (fun _ => rfl) (fun _ _ _ h => h)
      (fun k m => by
        cases e : differ (f.at_ k) (g.at_ k) with
        | false => rfl
        | true => have : k ∈ clash f g := List.mem_filter.mpr ⟨m, e⟩; rw [h] at this; cases this) k
    rw [differ_eq.mpr ⟨x, y, d⟩] at this
    cases this

/-- What both know. -/
def common (r : Reason) (f g : Flow) : Flow where
  live := bothKnow r f.live g.live
  now := Array.ofFn (n := width f g) fun x =>
    { empty := bothKnow r (f.local_ x).empty (g.local_ x).empty, held := bothKnow r (f.local_ x).held (g.local_ x).held }
  shown := (paths f g).map fun p => { path := p, what := bothKnow r (f.at_ (.shown p)) (g.at_ (.shown p)) }
  rest := bothKnow r f.rest g.rest

theorem common_at (r : Reason) (f g : Flow) (k : FlowKey) : (common r f g).at_ k = bothKnow r (f.at_ k) (g.at_ k) := by
  cases k with
  | live | rest => rfl
  | empty x | held x =>
    by_cases c : x < width f g
    · simp [at_, common, local_, Array.getD, c]
    · have := Nat.max_le.mp (Nat.not_lt.mp c)
      have big : (common r f g).now.size ≤ x := by simpa [common] using Nat.not_lt.mp c
      simp only [at_, past this.1, past this.2, past big]
      rfl
  | shown p =>
    simp only [at_, seen, common]
    rw [Meet.find_path (fun _ => rfl)]
    split
    · rename_i x h
      split at h
      · cases h; rfl
      · cases h
    · rename_i h
      split at h
      · cases h
      · rename_i no
        simp only [paths, List.mem_append, not_or] at no
        have a := unsaid no.1
        have b := unsaid no.2
        simp only [at_, seen] at a b
        rw [a, b]

theorem common_ok {r : Reason} {f g : Flow} {k : FlowKey} {x : k.Val} :
    (common r f g).at_ k = .ok x ↔ f.at_ k = .ok x ∧ g.at_ k = .ok x := by rw [common_at, bothKnow_ok]

end Flow

/-! ## Rounds -/

namespace Loop

/-- How often the head may change in a loop with so many loops of its function around it. One
round takes away what the body assigns, and nearly every loop ends with that. -/
def budget (depth : Nat) : Nat := [8, 4, 4, 2, 2, 2, 1, 1].getD depth 0

/-- With so many loops around it, the body runs once, and what it takes away is the error `loop_types`:
a second round of each would double the time with every loop. Nobody nests nine loops that each take away
what a test has shown before them, and a type that is written settles it there too. -/
def deep : Nat := 8

section
variable (again : Way) (meet : DeclView → St → List Flow → Flow)
  (at_ : Place) (told : St → List FlowKey → Issue × List Stand) (once : Bool) (m : Step)

/-- One round from the head `h`. -/
def pass (v : DeclView) (s : St) (h : Flow) : St := m.run v (s.withFlow h)

/-- The head to which the round `p` leads. -/
def next (v : DeclView) (s p : St) : Flow := meet v p (s.flow :: p.to again)

/-- The error of a head that goes on changing. -/
def restless (s : St) (h n : Flow) : List Diag :=
  match h.clash n with
  | [] => []
  | ks => let (i, also) := told s ks; [⟨i, .code at_, also⟩]

/-- The round that counts, after at most so many others. -/
def go (v : DeclView) (s : St) : Nat → Flow → St
  | k, h =>
    let p := pass m v s h
    let n := next again meet v s p
    if h.same n then p else
    match k with
    | 0 =>
      let q := if once then p else pass m v s (h.common (.here at_) n)
      q.say (restless at_ told s h n)
    | k + 1 => go v s k n

/-- The error of a loop at `at_`, if one of these is there. -/
theorem restless_some {s : St} {h n : Flow} (c : h.clash n ≠ []) :
    ∃ ks, restless at_ told s h n = [⟨(told s ks).1, .code at_, (told s ks).2⟩] := by
  unfold restless
  split
  · contradiction
  · exact ⟨_, rfl⟩

theorem restless_none {s : St} {h n : Flow} (c : h.clash n = []) : restless at_ told s h n = [] := by
  unfold restless; rw [c]

theorem told_ (s : St) (ds : List Diag) : St.Le s (s.say ds) := by
  rw [St.say_eq]
  exact ⟨fun _ _ e => e, fun d m => ⟨d, List.mem_append_right _ m, rfl⟩⟩

theorem le_trans {f g h : Flow} (a : Flow.Le f g) (b : Flow.Le g h) : Flow.Le f h := fun k x e => b k x (a k x e)

variable {again meet at_ told once m}
variable (keeps : ∀ {v w s t as bs}, v.Mends w → St.Le s t → Flow.LeAll as bs → Flow.Le (meet v s as) (meet w t bs))
  (code : ∀ s t ks ls, (told s ks).1.code = (told t ls).1.code)
variable {v w : DeclView} (mends : v.Mends w) {s t : St} (l : St.Le s t)

include mends l in
theorem pass_le {h k : Flow} (i : Flow.Le h k) : St.Le (pass m v s h) (pass m w t k) :=
  m.keeps mends (l.onFlow i)

include keeps mends l in
theorem next_le {p q : St} (i : St.Le p q) : Flow.Le (next again meet v s p) (next again meet w t q) :=
  keeps mends i ⟨l.now, i.ways again⟩

include keeps mends l in
/-- A round that counts knows no more than all that come later where more is known. -/
theorem go_after {h : Flow} (stays : Flow.Le h (next again meet v s (pass m v s h))) :
    ∀ (n : Nat) {k : Flow}, Flow.Le h k → St.Le (pass m v s h) (go again meet at_ told once m w t n k) := by
  intro n
  induction n with
  | zero =>
    intro k i
    have p := pass_le (m := m) mends l i
    have q := le_trans stays (next_le keeps mends l p)
    unfold go
    dsimp only
    split
    · exact p
    · refine St.Le.trans' ?_ (told_ _ _)
      split
      · exact p
      · exact pass_le mends l fun c x e => Flow.common_ok.mpr ⟨i c x e, q c x e⟩
  | succ n ih =>
    intro k i
    have p := pass_le (m := m) mends l i
    unfold go
    dsimp only
    split
    · exact p
    · exact ih (le_trans stays (next_le keeps mends l p))

include keeps mends l in
/-- And no less than all rounds where less is known. -/
theorem go_before {k : Flow} (stays : Flow.Le (next again meet w t (pass m w t k)) k) :
    ∀ (n : Nat) {h : Flow}, Flow.Le h k → St.Le (go again meet at_ told once m v s n h) (pass m w t k) := by
  intro n
  induction n with
  | zero =>
    intro h i
    have p := pass_le (m := m) mends l i
    have q := le_trans (next_le (again := again) keeps mends l p) stays
    unfold go
    dsimp only
    split
    · exact p
    · have quiet : restless at_ told s h (next again meet v s (pass m v s h)) = [] := restless_none _ _ <| by
        refine Decidable.byContradiction fun c => ?_
        obtain ⟨c, x, y, a, b, d⟩ := Flow.clash_iff.mp c
        have := (i c x a).symm.trans (q c y b)
        exact d (Except.ok.inj this)
      rw [quiet]
      show St.Le (if once then _ else _ : St) _
      split
      · exact p
      · exact pass_le mends l fun c x e => i c x (Flow.common_ok.mp e).1
  | succ n ih =>
    intro h i
    have p := pass_le (m := m) mends l i
    unfold go
    dsimp only
    split
    · exact p
    · exact ih (le_trans (next_le keeps mends l p) stays)

include keeps code mends l in
/-- **Where more is known, the round that counts knows as much**, whichever that is. -/
theorem go_le : ∀ (n : Nat) {h k : Flow}, Flow.Le h k → St.Le (go again meet at_ told once m v s n h) (go again meet at_ told once m w t n k) := by
  intro n
  induction n with
  | zero =>
    intro h k i
    have p := pass_le (m := m) mends l i
    have q := next_le (again := again) keeps mends l p
    by_cases a : h.same (next again meet v s (pass m v s h)) = true
    · have := go_after (at_ := at_) (told := told) (once := once) keeps mends l (Flow.same_le a).1 0 i
      rw [show go again meet at_ told once m v s 0 h = pass m v s h by unfold go; simp [a]]
      exact this
    · by_cases b : k.same (next again meet w t (pass m w t k)) = true
      · have := go_before (at_ := at_) (told := told) (once := once) keeps mends l (Flow.same_le b).2 0 i
        rw [show go again meet at_ told once m w t 0 k = pass m w t k by unfold go; simp [b]]
        exact this
      · unfold go
        simp only [a, b, Bool.false_eq_true, ite_false]
        refine St.Le.say ?_ ?_
        · split
          · exact p
          · refine pass_le mends l fun c x e => ?_
            obtain ⟨e, f⟩ := Flow.common_ok.mp e
            exact Flow.common_ok.mpr ⟨i c x e, q c x f⟩
        · by_cases c : h.clash (next again meet v s (pass m v s h)) = []
          · rw [restless_none _ _ c]; exact fun _ m => by cases m
          · obtain ⟨c', x, y, e, f, g⟩ := Flow.clash_iff.mp c
            obtain ⟨ks, a⟩ := restless_some at_ told (s := s) c
            obtain ⟨ls, b⟩ := restless_some at_ told (s := t) (Flow.clash_iff.mpr ⟨c', x, y, i c' x e, q c' y f, g⟩)
            rw [a, b]
            intro d mem
            obtain rfl := List.mem_singleton.mp mem
            exact ⟨_, .head _, congrArg (·, _) (code _ _ _ _).symm⟩
  | succ n ih =>
    intro h k i
    have p := pass_le (m := m) mends l i
    have q := next_le (again := again) keeps mends l p
    by_cases a : h.same (next again meet v s (pass m v s h)) = true
    · have := go_after (at_ := at_) (told := told) (once := once) keeps mends l (Flow.same_le a).1 (n + 1) i
      rw [show go again meet at_ told once m v s (n + 1) h = pass m v s h by unfold go; simp [a]]
      exact this
    · by_cases b : k.same (next again meet w t (pass m w t k)) = true
      · have := go_before (at_ := at_) (told := told) (once := once) keeps mends l (Flow.same_le b).2 (n + 1) i
        rw [show go again meet at_ told once m w t (n + 1) k = pass m w t k by unfold go; simp [b]]
        exact this
      · unfold go
        simp only [a, b, Bool.false_eq_true, ite_false]
        exact ih q

end

/-- An assignment in the body: the name on the left, and its node. -/
structure Assigned where
  name  : NameId
  node  : UInt32
  deriving Inhabited

end Loop

/-- The loop at `n`, whose body assigns `xs`. `m` is one round of it, with the condition: it leaves to
`again` for the next one and to `⟨n, .out⟩` for good. -/
def Cx.loops (c : Cx) (n : UInt32) (again : Way) (depth : Nat) (xs : List Loop.Assigned) (m : Step) : Step :=
  c.region ⟨n, .out⟩ <| .counted fun k =>
    let meet := Meet.flow c.Δ k
    let told (s : St) (ks : List FlowKey) : Issue × List Stand :=
      let names := (ks.filterMap fun | .empty x | .held x => (s.locals[x]?).map (·.decl.name) | .shown p => (s.locals[p.local_]?).map (·.decl.name) | _ => none).eraseDups
      (.loopTypes names, (xs.filter fun x => names.contains x.name).map fun x => .code (c.at_ x.node))
    { run := fun v s =>
        let r := Loop.go again meet (c.at_ n) told (Loop.deep ≤ depth) m v s (Loop.budget depth) s.flow
        r.without again
      keeps := fun h l => St.Le.without (Loop.go_le (fun m l h => Meet.flow_le c.Δ k m l h) (fun _ _ _ _ => rfl) h l _ l.now) again }

end Check
