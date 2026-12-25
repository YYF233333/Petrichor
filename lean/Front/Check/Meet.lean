import Front.Check.Cx

/-
Where ways meet (§3.7.1 point 5): what is known from the facts on each path.

A way that is known not to be taken does not count. If none is, what comes after is checked
with what all of them knew before they left, and stays out of reach itself.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-! ## One thing, on each way -/

namespace Meet

/-- Whether a way is taken, and what is known on it. -/
abbrev Side (α : Type) := Known Bool × Known α

section
variable {α : Type}

def allOk : List (Side α) → Known (List α)
  | [] => .ok []
  | (_, .error r) :: _ => .error r
  | (_, .ok a) :: xs => match allOk xs with | .ok as => .ok (a :: as) | .error r => .error r

/-- One value for all of them. Where they are the same, it is that. -/
def one [DecidableEq α] (join : List α → Known α) : List α → Known α
  | [] => unset
  | a :: as => if as.all (· == a) then .ok a else join (a :: as)

def taken (x : Side α) : Bool := !(x.1 matches .ok false)

/-- The first way of which nobody knows whether it is taken. -/
def doubt : List (Side α) → Option Reason
  | [] => none
  | (.error r, _) :: _ => some r
  | _ :: xs => doubt xs

/-- The ways that count: those that are taken. All of them, if none is or if that is not known. -/
def counted (xs : List (Side α)) : List (Side α) := if xs.any taken && (doubt xs).isNone then xs.filter taken else xs

/-- What is known where the ways meet. If it is not known whether one of them is taken, it has to be
the same on all. -/
def settle [DecidableEq α] (join : List α → Known α) (xs : List (Side α)) : Known α :=
  match allOk (counted xs) with
  | .error r => .error r
  | .ok as => one (match doubt xs with | none => join | some r => fun _ => .error r) as

/-- As many ways, and of each as much is known. -/
inductive Sides : List (Side α) → List (Side α) → Prop where
  | nil : Sides [] []
  | cons {a b : Side α} {as bs : List (Side α)} (live : ∀ x, a.1 = .ok x → b.1 = .ok x)
      (val : ∀ x, a.2 = .ok x → b.2 = .ok x) (rest : Sides as bs) : Sides (a :: as) (b :: bs)

theorem Sides.allOk {xs ys : List (Side α)} (h : Sides xs ys) : ∀ {as}, allOk xs = .ok as → Meet.allOk ys = .ok as := by
  induction h with
  | nil => exact id
  | @cons a b xs ys _ val _ ih =>
    intro as e
    obtain ⟨la, a⟩ := a
    obtain ⟨lb, b⟩ := b
    cases a with
    | error r => simp [Meet.allOk] at e
    | ok a =>
      obtain rfl : b = .ok a := val a rfl
      unfold Meet.allOk at e ⊢
      cases f : Meet.allOk xs with
      | error r => simp [f] at e
      | ok bs => rw [f] at e; rw [ih f]; exact e

theorem Sides.doubt {xs ys : List (Side α)} (h : Sides xs ys) (e : doubt xs = none) : Meet.doubt ys = none := by
  induction h with
  | nil => rfl
  | @cons a b xs ys live _ _ ih =>
    obtain ⟨la, a⟩ := a
    obtain ⟨lb, b⟩ := b
    cases la with
    | error r => simp [Meet.doubt] at e
    | ok l =>
      obtain rfl : lb = .ok l := live l rfl
      exact ih e

/-- Without a doubt, the same ways are taken. -/
theorem Sides.taken {xs ys : List (Side α)} (h : Sides xs ys) (e : Meet.doubt xs = none) :
    xs.any taken = ys.any taken ∧ Sides (xs.filter taken) (ys.filter taken) := by
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | @cons a b xs ys live val _ ih =>
    obtain ⟨la, a⟩ := a
    obtain ⟨lb, b⟩ := b
    cases la with
    | error r => simp [Meet.doubt] at e
    | ok l =>
      obtain rfl : lb = .ok l := live l rfl
      obtain ⟨i, j⟩ := ih e
      have same : Meet.taken (.ok l, a) = Meet.taken (.ok l, b) := by cases l <;> rfl
      refine ⟨by rw [List.any_cons, List.any_cons, i, same], ?_⟩
      rw [List.filter_cons, List.filter_cons, same]
      split
      · exact .cons live val j
      · exact j

/-- Where all have the same, they have it whichever are taken. -/
theorem allOk_filter {xs : List (Side α)} {a : α} (p : Side α → Bool) : ∀ {as}, allOk xs = .ok as → (∀ x ∈ as, x = a) →
    ∃ bs, allOk (xs.filter p) = .ok bs ∧ (∀ x ∈ bs, x = a) ∧ (xs.any p = true → bs ≠ []) := by
  induction xs with
  | nil => intro _ _ _; exact ⟨[], rfl, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨l, x⟩ := x
    intro as e h
    cases x with
    | error r => simp [allOk] at e
    | ok y =>
      unfold allOk at e
      cases f : allOk xs with
      | error r => simp [f] at e
      | ok cs =>
        rw [f] at e
        cases e
        obtain ⟨bs, i, j, k⟩ := ih f fun x m => h x (.tail _ m)
        by_cases c : p (l, .ok y) = true
        · refine ⟨y :: bs, by rw [List.filter_cons, c]; simp [allOk, i], ?_, by simp⟩
          intro x m
          rcases List.mem_cons.mp m with rfl | m
          · exact h _ (.head _)
          · exact j x m
        · refine ⟨bs, by rw [List.filter_cons]; simp [c, i], j, ?_⟩
          rw [List.any_cons]; simp only [c, Bool.false_or]; exact k

section
variable [DecidableEq α]

theorem one_same {join : List α → Known α} {a : α} : ∀ {as : List α}, as ≠ [] → (∀ x ∈ as, x = a) → one join as = .ok a
  | b :: bs, _, h => by
    obtain rfl := h b (.head _)
    have : bs.all (· == b) = true := List.all_eq_true.mpr fun x m => by simpa using h x (.tail _ m)
    simp [one, this]

/-- What a doubt lets through is the same on all ways. -/
theorem one_doubt {r : Reason} {a : α} : ∀ {as : List α}, one (fun _ => .error r) as = .ok a → as ≠ [] ∧ ∀ x ∈ as, x = a
  | [], h => by simp [one, unset] at h
  | b :: bs, h => by
    by_cases c : bs.all (· == b) = true
    · obtain rfl : b = a := by simpa [one, c] using h
      refine ⟨by simp, fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · rfl
      · simpa using List.all_eq_true.mp c x m
    · simp [one, c] at h

theorem one_mono {join join' : List α → Known α} (h : ∀ as a, join as = .ok a → join' as = .ok a) {as : List α} {a : α}
    (e : one join as = .ok a) : one join' as = .ok a := by
  cases as with
  | nil => simp [one, unset] at e
  | cons b bs =>
    by_cases c : bs.all (· == b) = true
    · simpa [one, c] using e
    · simp only [one, c, Bool.false_eq_true, ite_false] at e ⊢
      exact h _ _ e

/-- All ways have the same, so it holds where they meet. -/
theorem settle_same {join : List α → Known α} {xs : List (Side α)} {as : List α} {a : α} (e : allOk xs = .ok as)
    (n : as ≠ []) (h : ∀ x ∈ as, x = a) : settle join xs = .ok a := by
  have : ∃ bs, allOk (counted xs) = .ok bs ∧ bs ≠ [] ∧ ∀ x ∈ bs, x = a := by
    unfold counted
    split
    · rename_i c
      obtain ⟨bs, i, j, k⟩ := allOk_filter taken e h
      exact ⟨bs, i, k (Bool.and_eq_true _ _ ▸ c).1, j⟩
    · exact ⟨as, e, n, h⟩
  obtain ⟨bs, i, j, k⟩ := this
  unfold settle
  rw [i]
  exact one_same j k

/-- **Whoever knows more of the ways knows as much where they meet.** -/
theorem settle_mono {join join' : List α → Known α} (h : ∀ as a, join as = .ok a → join' as = .ok a) {xs ys : List (Side α)}
    (l : Sides xs ys) {a : α} (e : settle join xs = .ok a) : settle join' ys = .ok a := by
  unfold settle at e
  cases k : allOk (counted xs) with
  | error r => simp [k] at e
  | ok as =>
    simp only [k] at e
    cases d : doubt xs with
    | none =>
      obtain ⟨i, j⟩ := l.taken d
      have : allOk (counted ys) = .ok as := by
        unfold counted at k ⊢
        rw [d] at k
        rw [l.doubt d, ← i]
        split at k <;> rename_i c <;> simp only [c, ite_true]
        · exact j.allOk k
        · exact l.allOk k
      unfold settle
      rw [this, l.doubt d]
      rw [d] at e
      exact one_mono h e
    | some r =>
      rw [d] at e
      have : counted xs = xs := by unfold counted; simp [d]
      rw [this] at k
      obtain ⟨n, m⟩ := one_doubt e
      exact settle_same (l.allOk k) n m

end

end

/-! ## What is shown -/

/-- `t` without its outer `n` layers of `Option`. -/
def strip : Nat → View → View
  | n + 1, .option t => strip n t
  | _, t => t

/-- The first of `ts` that all of `all` can be read as. If there are more, they are the same type. -/
def widest (Δ : Env) (all : List View) : List View → Judge St (Option View)
  | [] => return none
  | t :: ts => do
    let mut fits := true
    for u in all do
      if u.ty != t.ty && (← isAbove Δ u.ty t.ty).isNone then fits := false
    if fits then return some t else widest Δ all ts

/-- §3.7.1 point 5: the layers that every way has taken off, and then the one view that is known on
some way and holds on all. -/
def agree (Δ : Env) (xs : List (Option Shown)) : Judge St (Option Shown) := do
  let some (a :: as) := xs.mapM (fun x => x) | return none
  let layers := (as.map (·.layers)).foldl min a.layers
  let views := (a :: as).map fun x => if x.layers = layers then x.view else strip layers x.base
  let view := (← widest Δ views views).getD (strip layers a.base)
  if layers = 0 && view.ty == a.base.ty then return none
  return some { a with view, layers }

def Trace.meet (a b : Trace) : Trace where
  origin := if a.origin = b.origin then a.origin else {}
  sig := match a.sig, b.sig with
    | some s, some t => if s.ty == t.ty then some (s.agree t) else none
    | _, _ => none
  bound := a.bound && b.bound
  const := a.const || b.const

/-! ## The flow -/

def sides (es : List Flow) (k : FlowKey) : List (Side k.Val) := es.map fun e => (e.live, e.at_ k)

theorem sides_le {es fs : List Flow} (h : Flow.LeAll es fs) (k : FlowKey) [DecidableEq k.Val] : Sides (sides es k) (sides fs k) := by
  induction es generalizing fs with
  | nil => cases fs with | nil => exact .nil | cons => exact h.elim
  | cons e es ih => cases fs with
    | nil => exact h.elim
    | cons f fs => exact .cons (h.1 .live) (h.1 k) (ih h.2)

/-- One of the ways is taken. -/
def anyLive : List Flow → Known Bool
  | [] => .ok false
  | e :: es => match e.live, anyLive es with
    | .ok true, _ | _, .ok true => .ok true
    | .ok false, l => l
    | .error r, _ => .error r

theorem anyLive_mono : ∀ {es fs : List Flow}, Flow.LeAll es fs → ∀ {b}, anyLive es = .ok b → anyLive fs = .ok b
  | [], [], _, _, e => e
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim
  | e :: es, f :: fs, h, b, k => by
    have i := @anyLive_mono es fs h.2
    have l := h.1 .live
    simp only [Flow.at_] at l
    unfold anyLive at k ⊢
    rcases x : e.live with r | _ | _ <;> rcases y : anyLive es with r' | _ | _ <;> simp only [x, y] at k l
    all_goals first
      | (cases k; done)
      | (rw [l _ rfl]; first | (rw [i y]; exact k) | exact k)
      | (rw [i y]; exact k ▸ by split <;> simp_all)

section
variable (Δ : Env) (n : Nat)

/-- What is known of one thing where the ways meet, which are of the first `n` locals. -/
def known (v : DeclView) (s : St) (es : List Flow) : (k : FlowKey) → Known k.Val
  | .live => anyLive es
  | .empty x => if x < n then settle (fun as => .ok (as.any id)) (sides es (.empty x)) else unset
  | .held x => if x < n then settle (fun as => .ok (as.tail.foldl Trace.meet (as.headD {}))) (sides es (.held x)) else unset
  | .shown p => settle (fun as => ((agree Δ as).run v s).1) (sides es (.shown p))
  | .rest => settle (fun as => ((agree Δ as).run v s).1) (sides es .rest)

/-- It is known that nothing is shown. -/
def silent : Known (Option Shown) → Bool
  | .ok none => true
  | _ => false

theorem silent_eq {a b : Known (Option Shown)} (h : (silent a && silent b) = true) : a = b := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [silent]

/-- The flow where the ways meet. `s` has the flow from before if there are none. -/
def flow (v : DeclView) (s : St) : List Flow → Flow
  | [] => s.flow.only (.ok false)
  | e :: es =>
    let k := known Δ n v s (e :: es)
    let paths := (((e :: es).flatMap (·.shown.map (·.path))).eraseDups).filter fun p => !(silent (k .rest) && silent (k (.shown p)))
    { live := k .live
      now := Array.ofFn (n := n) fun x => { empty := k (.empty x), held := k (.held x) }
      shown := paths.map fun p => { path := p, what := k (.shown p) }
      rest := k .rest }

theorem known_mono {v w : DeclView} {s t : St} (m : v.Mends w) (l : St.Le s t) {es fs : List Flow} (h : Flow.LeAll es fs)
    (k : FlowKey) (x : k.Val) (e : known Δ n v s es k = .ok x) : known Δ n w t fs k = .ok x := by
  cases k with
  | live => exact anyLive_mono h e
  | empty y =>
    by_cases c : y < n
    · simp only [known, c, ite_true] at e ⊢
      exact settle_mono (fun _ _ h => h) (sides_le h _) e
    · simp [known, c, unset] at e
  | held y =>
    by_cases c : y < n
    · simp only [known, c, ite_true] at e ⊢
      exact settle_mono (fun _ _ h => h) (sides_le h _) e
    · simp [known, c, unset] at e
  | shown p => exact settle_mono (fun as a h => (agree Δ as).known m l h) (sides_le h _) e
  | rest => exact settle_mono (fun as a h => (agree Δ as).known m l h) (sides_le h _) e

theorem find_path {ps : List Path} {f : Path → Seen} (h : ∀ p, (f p).path = p) (p : Path) :
    (ps.map f).find? (·.path == p) = if p ∈ ps then some (f p) else none := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    rw [List.map_cons, List.find?_cons, h]
    by_cases c : q = p
    · subst c; simp
    · have : (q == p) = false := by simpa using c
      rw [this, ih]
      simp [Ne.symm c]

/-- What no way speaks of, is on each what the rest is. -/
theorem unseen {es : List Flow} {p : Path} (h : ∀ e ∈ es, p ∉ e.shown.map (·.path)) : sides es (.shown p) = sides es .rest := by
  refine List.map_congr_left fun e m => ?_
  have : e.shown.find? (·.path == p) = none := List.find?_eq_none.mpr fun x k c =>
    h e m (List.mem_map.mpr ⟨x, k, by simpa using c⟩)
  simp only [Flow.at_, Flow.seen, this]

/-- The flow says what is known. -/
theorem flow_at (v : DeclView) (s : St) {es : List Flow} (ne : es ≠ []) (k : FlowKey) :
    (flow Δ n v s es).at_ k = known Δ n v s es k := by
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil ne
  cases k with
  | live | rest => rfl
  | empty x =>
    unfold flow Flow.at_ Flow.local_
    by_cases c : x < n
    · simp [Array.getD, c]
    · simp only [Array.getD, Array.size_ofFn, c, ↓reduceDIte, known, ite_false]
  | held x =>
    unfold flow Flow.at_ Flow.local_
    by_cases c : x < n
    · simp [Array.getD, c]
    · simp only [Array.getD, Array.size_ofFn, c, ↓reduceDIte, known, ite_false]
  | shown p =>
    simp only [flow, Flow.at_, Flow.seen]
    rw [find_path (fun _ => rfl)]
    split
    · rename_i x h
      split at h
      · cases h; rfl
      · cases h
    · rename_i h
      split at h
      · cases h
      · rename_i no
        rw [List.mem_filter, Bool.not_eq_true', not_and] at no
        by_cases c : p ∈ ((e :: es).flatMap (·.shown.map (·.path))).eraseDups
        · exact silent_eq (by simpa using no c)
        · show known Δ n v s (e :: es) .rest = _
          simp only [known]
          rw [unseen fun f m k => c (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨f, m, k⟩))]

theorem flow_le {v w : DeclView} {s t : St} (m : v.Mends w) (l : St.Le s t) {es fs : List Flow} (h : Flow.LeAll es fs) :
    Flow.Le (flow Δ n v s es) (flow Δ n w t fs) := by
  cases es with
  | nil => cases fs with
    | nil => exact l.now.only fun _ h => h
    | cons => exact h.elim
  | cons e es => cases fs with
    | nil => exact h.elim
    | cons f fs =>
      intro k x a
      rw [flow_at Δ n v s (by simp)] at a
      rw [flow_at Δ n w t (by simp)]
      exact known_mono Δ n m l h k x a

end

end Meet

/-- Steps that need the number of the locals. -/
def Step.counted (m : Nat → Step) : Step where
  run v s := (m s.locals.size).run v s
  keeps {v w s t} h l := by
    have e : s.locals.size = t.locals.size := by
      have := congrArg Array.size (Except.ok.inj (l.at_ .locals _ rfl))
      simpa using this.symm
    rw [← e]
    exact (m _).keeps h l

/-- The facts on the ways to `w` after checking `m` (§3.7.1 point 5). -/
def Cx.region (c : Cx) (w : Way) (m : Step) : Step :=
  .counted fun n => .region w (Meet.flow c.Δ n) (fun m l h => Meet.flow_le c.Δ n m l h) m

/-- Whether one of the first ways is taken, and whether one of the others is. -/
def Meet.outcome (as bs : List Flow) : Known (Bool × Bool) :=
  match anyLive as, anyLive bs with
  | .ok a, .ok b => .ok (a, b)
  | .error r, _ | _, .error r => .error r

theorem Meet.outcome_mono {as bs cs ds : List Flow} (h : Flow.LeAll as cs) (k : Flow.LeAll bs ds) (x : Bool × Bool)
    (e : outcome as bs = .ok x) : outcome cs ds = .ok x := by
  unfold outcome at e ⊢
  cases a : anyLive as with
  | error r => simp [a] at e
  | ok i => cases b : anyLive bs with
    | error r => simp [a, b] at e
    | ok j => rw [anyLive_mono h a, anyLive_mono k b]; simpa [a, b] using e

/-- The condition at `n` has just been tested, and its ways to `yes` and `no` have not met others yet: what can come
of it. A test puts its two ways together from those of its parts, so nothing else tells that. -/
def Step.outcome (n : UInt32) (yes no : Way) : Step where
  run _ s := s.put n { s.slot n with outcome := Meet.outcome (s.to yes) (s.to no) }
  keeps _ l := l.put n { l.slot n with outcome := Meet.outcome_mono (l.ways yes) (l.ways no) }

/-- The value of the node `n`, a `bool`, where `m` leaves to `yes` or to `no`. Both ways go on
together. -/
def Cx.truth (c : Cx) (n : UInt32) (yes no : Way) (m : Step) : Step :=
  .counted fun k =>
  Step.seq {
    run := fun v s =>
      let s := m.run v s
      let as := s.to yes
      let bs := (s.without yes).to no
      let s := (s.without yes).without no
      let g := Meet.flow c.Δ k v s (as ++ bs)
      s.withFlow g
    keeps := fun h l => by
      have k := m.keeps h l
      have k' := k.without yes
      exact (k'.without no).onFlow (Meet.flow_le c.Δ _ h (k'.without no) ((k.ways yes).append (k'.ways no))) }
    ((Step.typed n (pure (.builtin .bool))).seq (.trace n (pure {})))

/-- `x if c else y`. `test` leads to `yes` where `x` is taken, and to `no` where `y` is. `a` works `x`
out and `b` works `y` out, each with what the test has shown, and behind both the flow is the one
from before: no expression assigns to a local. The arms stay open until the type of the whole is
decided. -/
def Cx.either (c : Cx) (n x y : UInt32) (yes no : Way) (test a b : Step) : Step :=
  .counted fun k =>
  Step.seq {
    run := fun v s =>
      let before := s.flow
      let s := test.run v s
      let as := s.to yes
      let bs := (s.without yes).to no
      let s := (s.without yes).without no
      let g := Meet.flow c.Δ k v s as
      let h := Meet.flow c.Δ k v s bs
      let s := a.run v (s.withFlow g)
      (b.run v (s.withFlow h)).withFlow before
    keeps := fun h l => by
      have t := test.keeps h l
      have t' := t.without yes
      have u := t'.without no
      have p := a.keeps h (u.onFlow (Meet.flow_le c.Δ k h u (t.ways yes)))
      exact (b.keeps h (p.onFlow (Meet.flow_le c.Δ _ h u (t'.ways no)))).flow l }
    (.record n do return .waits (.cond n (← Step.shape x) (← Step.shape y)))

end Check
