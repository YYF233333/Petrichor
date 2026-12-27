module

public import Front.Check.Meet
public import Front.Check.Local

public section

/-
The head of a loop (§3.7.2): what is known there, where the way in meets all ways back.

A round runs the body on a head that is assumed, the first one on what the way in knows, and gives
the meeting of the ways that then lead there. If that says the same, the round counts. If not, the
next one assumes it, and nothing of the round stays. So a loop that takes nothing away of what was
known before it is checked once.

A repeated head witnesses oscillation. Running out of trials says only that the checker
has no answer. In either case, check for independent errors with the head facts unknown.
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

def differ (a b : Known α) : Bool :=
  match a, b with
  | .ok a, .ok b => a ≠ b
  | _, _ => false

theorem differ_eq {a b : Known α} : differ a b = true ↔ ∃ x y, a = .ok x ∧ b = .ok y ∧ x ≠ y := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [differ]

end

/-- They know the same. -/
def same (f g : Flow) : Bool := (keys f g).all fun k => sameKnown (f.at_ k) (g.at_ k)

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

theorem same_iff {f g : Flow} : f.same g = true ↔ ∀ k, sameKnown (f.at_ k) (g.at_ k) = true := by
  exact ⟨fun h => of_keys (P := fun a b => sameKnown a b = true)
    (fun _ => rfl) (fun _ _ _ h => h) (List.all_eq_true.mp h), fun h => List.all_eq_true.mpr fun k _ => h k⟩

theorem same_ok {h back : Flow} {k : FlowKey} {x : k.Val} (same : h.same back = true)
    (known : h.at_ k = .ok x) : back.at_ k = .ok x := by
  have e := same_iff.mp same k
  rw [known] at e
  cases b : back.at_ k <;> simp_all [sameKnown]

def combine (h n : Flow) (join : {α : Type} → [DecidableEq α] → Known α → Known α → Known α) : Flow where
  live := join h.live n.live
  now := Array.ofFn (n := width h n) fun x =>
    { empty := join (h.local_ x).empty (n.local_ x).empty, held := join (h.local_ x).held (n.local_ x).held }
  shown := (paths h n).eraseDups.map fun p => { path := p, what := join (h.at_ (.shown p)) (n.at_ (.shown p)) }
  rest := join h.rest n.rest

/-- §3.7.2.2: an undetermined coordinate keeps its hypothesis only for the next trial. -/
def advance (h back : Flow) : Flow := h.combine back fun a b => match b with
  | .ok _ => b
  | .error _ => a

end Flow

/-! ## Rounds -/

namespace Loop

/-- Retries across one outermost loop. Each nested loop can multiply its parent's work. -/
def budget : Nat := 1024

/-- An assignment in the body: the name on the left, and its node. -/
structure Assigned where
  name  : NameId
  node  : UInt32
  deriving Inhabited

/-- Only writes can invalidate a prior projection or the evidence held with a value. A new
local, or one the loop never writes, still has its own type. -/
def uncertain (xs : List Assigned) (s : St) (why : Reason) : Flow :=
  let writes := xs.filterMap fun x => (s.names.getD x.name []).head?
  { s.flow with
    now := s.flow.now.mapIdx fun i x => if writes.contains i then { x with held := .error why } else x
    shown := s.flow.shown.map fun x => if writes.contains x.path.local_ then { x with what := .error why } else x }

def oscillation (seen : List Flow) (h back : Flow) : List FlowKey :=
  if seen.any (·.same back) then h.clash back else []

theorem oscillation_iff {seen : List Flow} {h back : Flow} :
    oscillation seen h back ≠ [] ↔
      (∃ g ∈ seen, ∀ k, Flow.sameKnown (g.at_ k) (back.at_ k) = true) ∧
      (∃ k x y, h.at_ k = .ok x ∧ back.at_ k = .ok y ∧ x ≠ y) := by
  simp only [oscillation, ← Flow.same_iff, ← List.any_eq_true, ← Flow.clash_iff]
  split <;> simp_all

/-- Only facts shared by every head in the cycle can support another diagnostic. -/
def common (why : Reason) (seen : List Flow) (h back : Flow) : Flow :=
  (h :: seen.takeWhile (!·.same back)).foldl (init := back) fun f g =>
    f.combine g fun a b => if Flow.sameKnown a b then a else .error why

section
variable (again : Way) (meet : DeclView → St → List Flow → Flow)
  (at_ : Place) (xs : List Assigned) (told : St → List FlowKey → Issue × List Stand) (m : Step)

/-- Check independent errors without assuming a disputed fact. At the limit nested loops
also get a single pass. -/
def recheck (v : DeclView) (s : St) (left : Nat) (head : Flow) (why : Reason) : St :=
  match left with
  | k + 1 => m.run v { s with flow := head, loopFuel := some (.ok k) }
  | 0 => { m.run v { s with flow := head, loopFuel := some (.error why) } with loopFuel := some (.ok 0) }

/-- A later check with unknown inputs need not rediscover the error that made them unknown. -/
def withCauses (h back : Flow) (p q : St) : St :=
  let reasons := (h.keys back).filterMap fun k => match h.at_ k, back.at_ k with
    | .ok _, .error r => some r
    | _, _ => none
  let blocked := p.reports.filter fun d => d.isError && (match d.at_ with
    | .code x => reasons.contains (.here x) || reasons.contains (.internal x)
    | _ => false) && !q.reports.any (·.key == d.key)
  q.say blocked

def go (v : DeclView) (s : St) (fuel : Nat) (seen : List Flow) (h : Flow) : St :=
  let p := m.run v { s with flow := h, loopFuel := some (.ok fuel) }
  let back := meet v p (s.flow :: p.to again)
  if h.same back then p else
  let left := min fuel ((p.loopFuel.bind Except.toOption).getD 0)
  match oscillation seen h back with
  | ks@(_ :: _) =>
    let (i, also) := told s ks
    let r := Reason.here at_
    (recheck m v s left (common r seen h back) r).say [⟨i, .code at_, also⟩]
  | [] => match _e : left with
    | 0 =>
      let r := Reason.internal at_
      let q := recheck m v s 0 (uncertain xs s r) r
      (withCauses h back p q).say [⟨.internal "loop analysis reached its work limit", .code at_, []⟩]
    | k + 1 =>
      let n := h.advance back
      -- A repeat only after filling unknowns calls for propagating those unknowns.
      let tried := h :: seen
      if tried.any (·.same n) then withCauses h back p (go v s k [] back)
      else go v s k tried n
termination_by fuel
decreasing_by all_goals have : left ≤ fuel := Nat.min_le_left ..; omega

end

end Loop

/-- The loop at `n`, whose body assigns `xs`. `m` is one round of it, with the condition: it leaves to
`again` for the next one and to `⟨n, .out⟩` for good. -/
def Cx.loops (c : Cx) (n : UInt32) (again : Way) (xs : List Loop.Assigned) (m : Step) : Step :=
  c.region ⟨n, .out⟩ <| .counted fun k =>
    let meet := Meet.flow c.Δ k
    let told (s : St) (ks : List FlowKey) : Issue × List Stand :=
      let names := (ks.filterMap fun | .empty x | .held x => (s.locals[x]?).map (·.decl.name) | .shown p => (s.locals[p.local_]?).map (·.decl.name) | _ => none).eraseDups
      (.loopTypes names, (xs.filter fun x => names.contains x.name).map fun x => .code (c.at_ x.node))
    { run := fun v s =>
        let run := Loop.go again meet (c.at_ n) xs told m v s
        let r := match s.loopFuel with
          | none => { run Loop.budget [] s.flow with loopFuel := none }
          | some (.ok fuel) => run fuel [] s.flow
          | some (.error why) => m.run v (s.withFlow (Loop.uncertain xs s why))
        r.without again }

end Check
