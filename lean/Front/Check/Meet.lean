module

public import Front.Check.Cx

public section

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

/-- One of the ways is taken. -/
def anyLive : List Flow → Known Bool
  | [] => .ok false
  | e :: es => match e.live, anyLive es with
    | .ok true, _ | _, .ok true => .ok true
    | .ok false, l => l
    | .error r, _ => .error r

section
variable (Δ : Env) (n : Nat)

/-- What one way has not shown is not shown behind them all, whatever an error hides of the others. -/
def shownBy (v : DeclView) (s : St) (xs : List (Side (Option Shown))) : Known (Option Shown) :=
  if (doubt xs).isNone && (counted xs).any (·.2 matches .ok none) then .ok none
  else settle (fun as => ((agree Δ as).run v s).1) xs

/-- What is known of one thing where the ways meet, which are of the first `n` locals. -/
def known (v : DeclView) (s : St) (es : List Flow) : (k : FlowKey) → Known k.Val
  | .live => anyLive es
  | .empty x => if x < n then settle (fun as => .ok (as.any id)) (sides es (.empty x)) else unset
  | .held x => if x < n then settle (fun as => .ok (as.tail.foldl Trace.meet (as.headD {}))) (sides es (.held x)) else unset
  | .shown p => shownBy Δ v s (sides es (.shown p))
  | .rest => shownBy Δ v s (sides es .rest)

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

end

end Meet

/-- Steps that need the number of the locals. -/
def Step.counted (m : Nat → Step) : Step where
  run v s := (m s.locals.size).run v s

/-- The facts on the ways to `w` after checking `m` (§3.7.1 point 5). -/
def Cx.region (c : Cx) (w : Way) (m : Step) : Step :=
  .counted fun n => .region w (Meet.flow c.Δ n) m

/-- Whether one of the first ways is taken, and whether one of the others is. -/
def Meet.outcome (as bs : List Flow) : Known (Bool × Bool) :=
  match anyLive as, anyLive bs with
  | .ok a, .ok b => .ok (a, b)
  | .error r, _ | _, .error r => .error r

/-- The condition at `n` has just been tested, and its ways to `yes` and `no` have not met others yet: what can come
of it. A test puts its two ways together from those of its parts, so nothing else tells that. -/
def Step.outcome (n : UInt32) (yes no : Way) : Step where
  run _ s := s.put n { s.slot n with outcome := Meet.outcome (s.to yes) (s.to no) }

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
      s.withFlow g }
    ((Step.typed n (pure (.builtin .bool))).seq (.trace n (pure {})))

/-- `x if c else y`. `test` leads to `yes` where `x` is taken, and to `no` where `y` is. `a` works `x`
out and `b` works `y` out, each with what the test has shown, and behind both the flow is the one
from before: no expression assigns to a local. The arms stay open until the type of the whole is
decided. -/
def Cx.either (c : Cx) (n x y : UInt32) (yes no : Way) (test a b : Step) : Step :=
  .counted fun k =>
  Step.seq {
    run := fun v s =>
      let s := test.run v s
      let as := s.to yes
      let bs := (s.without yes).to no
      let s := (s.without yes).without no
      let g := Meet.flow c.Δ k v s as
      let h := Meet.flow c.Δ k v s bs
      let sa := a.run v (s.withFlow g)
      let sb := b.run v (sa.withFlow h)
      sb.withFlow (Meet.flow c.Δ k v sb [sa.flow, sb.flow]) }
    (.record n do
      if c.inside.gives.isNone then
        let arm (m : UInt32) : Judge St Shape := do
          if (← Judge.look fun s : St => .ok (s.slot m).got) matches .no (.syntax _) then return .waiting m
          Step.shape m
        return .waits (.cond n (← arm x) (← arm y))
      else
        return .waits (.cond n (← Step.shape x) (← Step.shape y)))

end Check
