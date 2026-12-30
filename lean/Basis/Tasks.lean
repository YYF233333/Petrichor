import Basis.Form

namespace Basis.Tasks

/- Projection of the chosen rules onto live edges. Numbers are fresh in
each sort. All sync entries (including I) and bindings are isolated sinks
until used. Checks unrelated to the graph, e.g. thread checks, are erased. -/
inductive Owner where
  | root (binding : Nat)
  | sync (entry : Nat)
  | run (task : Nat)
  deriving DecidableEq

structure State where
  next : Nat
  link : Nat → Owner → Prop
  sealed : Owner → Prop

def empty : State := ⟨0, fun _ _ => False, fun _ => False⟩

def Live (s : State) (t : Nat) := ∃ o, s.link t o

def Present (s : State) : Owner → Prop
  | .run t => Live s t
  | _ => True

inductive Up (s : State) : Nat → Owner → Prop where
  | one {t o} : s.link t o → Up s t o
  | more {t p o} : s.link t (.run p) → Up s p o → Up s t o

def under (s : State) (o : Owner) : Owner → Prop
  | .run t => o = .run t ∨ Up s t o
  | a => o = a

def closeAt (s : State) (o : Owner) : State :=
  {s with sealed := fun a => s.sealed a ∨ under s o a}

inductive Start where
  | call | settled | ofSignal | delay | all | any | listener

def put (s : State) (t : Nat) (o : Owner) : Nat → Owner → Prop :=
  fun u p => (u = t ∧ p = o) ∨ (u ≠ t ∧ s.link u p)

/-- Only established tasks enter this graph. Rolling back a failed
installation (§5.3.4.2b) is zero steps, as is opening sync i. Reentrant
work during either has its own steps. Only a listener starts directly at
a binding. Cancel and root closure use close. The admission checks on
adopt and detach are choices, not consequences of the forest property. -/
inductive Step (s : State) : State → Prop where
  | adopt (k : Start) (o : Owner) (present : Present s o) (ready : ¬s.sealed o)
      (where_ : match k, o with
        | .listener, .root _ => True
        | .listener, _ | _, .root _ => False
        | _, _ => True) :
      Step s {s with next := s.next + 1, link := put s s.next o}
  | detach (t b : Nat) (ctx : Owner) (own : s.link t ctx)
      (local_ : ∀ i, ctx ≠ .root i) (source : ¬s.sealed ctx) (target : ¬s.sealed (.root b)) :
      Step s {s with link := put s t (.root b)}
  | close (o : Owner) (present : Present s o) :
      Step s (closeAt s o)
  | publish (t : Nat) (closed : s.sealed (.run t)) (leaf : ∀ u, ¬s.link u (.run t)) :
      Step s {s with link := fun u p => u ≠ t ∧ s.link u p}

inductive Steps (s : State) : State → Prop where
  | nil : Steps s s
  | snoc {a b} : Steps s a → Step a b → Steps s b

def age : Owner → Nat
  | .run t => t + 1
  | _ => 0

private def Ordered (s : State) :=
  ∀ t o, s.link t o → t < s.next ∧ age o ≤ t ∧ Present s o ∧ ∀ p, s.link t p → p = o

private theorem put_ordered {s : State} (inv : Ordered s) (u n : Nat) (o : Owner)
    (clock : s.next ≤ n) (idBound : u < n) (ok : Present s o) (earlier : age o ≤ u) :
    Ordered {s with next := n, link := put s u o} := by
  have kept : ∀ p, Present s p → Present {s with next := n, link := put s u o} p := by
    rintro (_ | _ | t) hp
    · trivial
    · trivial
    · obtain ⟨p, e⟩ := hp
      by_cases eq : t = u
      · exact ⟨o, .inl ⟨eq, rfl⟩⟩
      · exact ⟨p, .inr ⟨eq, e⟩⟩
  intro t p edge
  rcases edge with ⟨rfl, rfl⟩ | ⟨ne, edge⟩
  · refine ⟨idBound, earlier, kept _ ok, ?_⟩
    rintro q (⟨_, eq⟩ | ⟨ne, _⟩)
    · exact eq
    · exact (ne rfl).elim
  · obtain ⟨lt, le, live, uniq⟩ := inv _ _ edge
    refine ⟨Nat.lt_of_lt_of_le lt clock, le, kept _ live, ?_⟩
    rintro q (⟨eq, _⟩ | ⟨_, eq⟩)
    · contradiction
    · exact uniq _ eq

private theorem ordered {s : State} (h : Steps empty s) : Ordered s := by
  induction h with
  | nil => intro t o e; contradiction
  | @snoc a _ _ step ih =>
    cases step with
    | adopt k ctx live =>
      apply put_ordered ih _ _ _ (Nat.le_succ _) (Nat.lt_succ_self _) live
      cases ctx with
      | root | sync => exact Nat.zero_le _
      | run t =>
        obtain ⟨o, e⟩ := live
        exact (ih t o e).1
    | detach u i ctx e =>
      exact put_ordered ih u a.next (.root i) (Nat.le_refl _) (ih _ _ e).1 trivial (Nat.zero_le _)
    | close => exact ih
    | publish u _ leaf =>
      rintro t o ⟨_, e⟩
      obtain ⟨lt, le, ok, uniq⟩ := ih _ _ e
      refine ⟨lt, le, ?_, fun p ep => uniq p ep.2⟩
      cases o with
      | root | sync => trivial
      | run p =>
        obtain ⟨q, edge⟩ := ok
        exact ⟨q, fun eq => leaf t (eq ▸ e), edge⟩

def Forest (s : State) :=
  (∀ t o p, s.link t o → s.link t p → o = p) ∧
  (∀ t, ¬Up s t (.run t)) ∧
  (∀ t, Live s t → ∃ i, Up s t (.root i) ∨ Up s t (.sync i))

theorem forest (s : State) (h : Steps empty s) : Forest s := by
  have inv := ordered h
  refine ⟨fun t o p ho hp => (inv t p hp).2.2.2 o ho, ?_, ?_⟩
  · have bound : ∀ t o, Up s t o → age o ≤ t := by
      intro t o path
      induction path with
      | one e => exact (inv _ _ e).2.1
      | more e _ ih => exact Nat.le_trans ih (Nat.le_of_lt (inv _ _ e).2.1)
    exact fun t path => Nat.not_succ_le_self t (bound _ _ path)
  · intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rintro ⟨o, e⟩
      cases o with
      | root i => exact ⟨i, .inl (.one e)⟩
      | sync i => exact ⟨i, .inr (.one e)⟩
      | run p =>
        obtain ⟨_, lt, hp, _⟩ := inv _ _ e
        obtain ⟨i, path⟩ := ih p lt hp
        exact ⟨i, path.imp (.more e) (.more e)⟩

private def started : State := {empty with next := 1, link := put empty 0 (.sync 0)}
theorem forest_ex : Forest started :=
  forest started (.snoc .nil (.adopt .call (.sync 0) trivial (by simp [empty]) trivial))
met forest by forest_ex

/-- Reentry can publish children but cannot add any to an already sealed owner. -/
private theorem closed (s a : State) (o : Owner) (no : s.sealed o) (h : Steps s a) :
    a.sealed o ∧ ∀ t, a.link t o → s.link t o := by
  induction h with
  | nil => exact ⟨no, fun _ e => e⟩
  | snoc _ step ih =>
    cases step with
    | adopt _ _ _ ready | detach _ _ _ _ _ _ ready =>
      refine ⟨ih.1, ?_⟩
      rintro t (⟨_, rfl⟩ | ⟨_, e⟩)
      · exact (ready ih.1).elim
      · exact ih.2 t e
    | close => exact ⟨.inl ih.1, ih.2⟩
    | publish => exact ⟨ih.1, fun t e => ih.2 t e.2⟩

/-- No path from a newly attached descendant can appear in the batch. -/
theorem noNewDescendant (s a : State) (o : Owner) (h : Steps (closeAt s o) a)
    (t : Nat) (path : Up a t o) : Up s t o := by
  have own : (closeAt s o).sealed o := by
    right
    cases o with
    | run => exact .inl rfl
    | root | sync => rfl
  induction path with
  | one edge => exact .one ((closed _ _ _ own h).2 _ edge)
  | @more t p o edge _ ih =>
    specialize ih h own
    have no : (closeAt s o).sealed (.run p) := .inr (.inr ih)
    exact .more ((closed _ _ _ no h).2 _ edge) ih

private def stopped := closeAt started (.sync 0)
private def elsewhere := {stopped with next := 2, link := put stopped 1 (.sync 1)}
private theorem reentry : Steps stopped elsewhere :=
  .snoc .nil (.adopt .delay (.sync 1) trivial (by simp [stopped, closeAt, started, empty, under]) trivial)

theorem child_ex : Up started 0 (.sync 0) :=
  noNewDescendant started elsewhere (.sync 0) reentry 0 (.one (.inr ⟨by decide, .inl ⟨rfl, rfl⟩⟩))
met noNewDescendant by child_ex

/- The first available action at a fixed sealed owner. Children are in
order of adoption. Count a disconnection, a release or a final publication
as one action. Pauses are omitted: every blocked first action must
eventually be handed back, including nested callbacks and installations. -/
inductive Batch where
  | node (beforePublish : Nat) (children : List Batch)

def takeFirst : Batch → Option Batch
  | .node 0 [] => none
  | .node (n+1) [] => some (.node n [])
  | .node n (c :: cs) =>
    match takeFirst c with
    | none => some (.node n cs)
    | some c' => some (.node n (c' :: cs))

private theorem smaller (x : Batch) : ∀ y, takeFirst x = some y → sizeOf y < sizeOf x := by
  induction x using takeFirst.induct with
  | case1 => simp [takeFirst]
  | case2 n => simp [takeFirst]
  | case3 n c cs e _ =>
    simp [takeFirst, e]
    omega
  | case4 n c cs z e ih =>
    have lt := ih z e
    simp [takeFirst, e]
    omega

inductive Count : Batch → Nat → Prop where
  | last {x} : takeFirst x = none → Count x 1
  | more {x y n} : takeFirst x = some y → Count y n → Count x (n+1)

theorem drains (x : Batch) : ∃ n, Count x n := by
  cases eq : takeFirst x with
  | none => exact ⟨1, .last eq⟩
  | some y =>
    obtain ⟨n, done⟩ := drains y
    exact ⟨n+1, .more eq done⟩
termination_by sizeOf x
decreasing_by exact smaller _ _ eq

/- One already delimited invalidation. Direct causes are tested on
the task itself, then on each ancestor up to the root. A prior stop
has already sealed the subtree. -/
inductive Reason where
  | requested | owner | awaited
  deriving DecidableEq

structure Loss where
  binding : Bool
  signal : Bool

def mark (prior : Option Reason) (loss : Loss) : Option Reason :=
  prior.or (if loss.binding then some .owner else if loss.signal then some .awaited else none)

def event (prior : Option Reason) (path : List Loss) : Option Reason :=
  path.foldl mark prior

private theorem stable (r : Reason) (path : List Loss) : event (some r) path = some r := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem nearest (before after : List Loss) (hit : Loss) (yes : hit.binding || hit.signal)
    (miss : ∀ l ∈ before, l.binding = false ∧ l.signal = false) :
    event none (before ++ hit :: after) = some (if hit.binding then .owner else .awaited) := by
  induction before with
  | nil =>
    have e : mark none hit = some (if hit.binding then .owner else .awaited) := by
      cases hit with
      | mk x y => cases x <;> cases y <;> first | rfl | contradiction
    simp only [List.nil_append, event, List.foldl_cons, e]
    exact stable _ _
  | cons l ls ih =>
    obtain ⟨x, y⟩ := miss l (.head _)
    have e : mark none l = none := by simp [mark, x, y]
    simp only [List.cons_append, event, List.foldl_cons, e]
    exact ih fun t h => miss t (.tail _ h)

theorem nearest_ex :
    event none ([⟨false, false⟩] ++ ⟨false, true⟩ :: [⟨true, true⟩]) = some .awaited :=
  nearest [⟨false, false⟩] [⟨true, true⟩] ⟨false, true⟩ rfl (by simp)
met nearest by nearest_ex

/- One finite wave without reentry. Each ticket can nominate at most one
successor. We even allow stale nominations and duplicates for the bound.
The classification (revoked, undecided, decides, ordinary) can depend on
earlier publications and the position in this scan. No user code runs here. -/
inductive Destination where
  | skip | decide (task : Nat) | ordinary (ticket : Nat)

inductive Ticket where
  | waiter (source id : Nat)
  | combination (source : Nat) (decision : List Nat → Option Nat)

def Ticket.source : Ticket → Nat
  | .waiter t _ | .combination t _ => t

def Ticket.receive (past : List Nat) : Ticket → Destination
  | .waiter _ w => .ordinary w
  | .combination _ f => match f past with
    | some t => .decide t
    | none => .skip

structure Queues where
  wave : List Nat
  wake : List Nat
  pending : List Ticket

def schedule (q : Queues) : Destination → Queues
  | .skip => q
  | .decide t => {q with wave := t :: q.wave}
  | .ordinary w => {q with wake := w :: q.wake}

def scan (history : List Nat) (t : Nat) : List Ticket → Queues
  | [] => ⟨[], [], []⟩
  | x :: xs =>
    let q := scan history t xs
    if x.source = t then schedule q (x.receive history)
    else {q with pending := x :: q.pending}

def cost (q : Queues) := q.wave.length + q.wake.length + q.pending.length

private theorem budget (history : List Nat) (t : Nat) (xs : List Ticket) :
    cost (scan history t xs) ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [cost, scan, List.length_cons] at *
    split
    · cases x.receive history <;> simp only [schedule, List.length_cons] <;> omega
    · simp only [List.length_cons]; omega

def advance (past : List Nat) (t : Nat) (ts wake : List Nat) (xs : List Ticket) : Queues :=
  let q := scan past t xs
  ⟨ts ++ q.wave, wake ++ q.wake, q.pending⟩

inductive Process : List Nat → Queues → List Nat → List Nat → Prop where
  | done {past wake xs} : Process past ⟨[], wake, xs⟩ [] wake
  | publish {past t ts ws xs order wake} :
      Process (t :: past) (advance past t ts ws xs) order wake →
      Process past ⟨t :: ts, ws, xs⟩ (t :: order) wake

def Exhausts (past : List Nat) (q : Queues) :=
  ∃ order wake, Process past q order wake ∧ order.length + wake.length ≤ cost q ∧
    q.wave <+: order ∧ q.wake <+: wake

theorem exhausts (past : List Nat) (q : Queues) : Exhausts past q := by
  match q with
  | ⟨[], ws, xs⟩ => exact ⟨[], ws, .done, by simp [cost], by simp, by simp⟩
  | ⟨t :: ts, ws, xs⟩ =>
    have less : cost (advance past t ts ws xs) < cost ⟨t :: ts, ws, xs⟩ := by
      have h := budget past t xs
      simp only [advance, cost, List.length_cons, List.length_append] at *
      omega
    obtain ⟨order, wake, steps, bound, pq, pw⟩ :=
      exhausts (t :: past) (advance past t ts ws xs)
    refine ⟨_, _, .publish steps, ?_, ?_, ?_⟩
    · rw [List.length_cons]; omega
    · obtain ⟨tail, eq⟩ := pq
      exact ⟨(scan past t xs).wave ++ tail, by simp [advance] at eq; simp [eq]⟩
    · exact (List.prefix_append _ _).trans pw
termination_by cost q

def combos := List.filter fun x : Ticket => match x with
  | .combination .. => true
  | _ => false

private def projection (q : Queues) := (q.wave, combos q.pending)

private theorem project_scan (past : List Nat) (t : Nat) (xs : List Ticket) :
    projection (scan past t xs) = projection (scan past t (combos xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [projection, Prod.mk.injEq] at ih
    cases x with
    | waiter s w =>
      by_cases e : s = t <;>
        simp [combos, scan, Ticket.source, Ticket.receive, e, schedule, projection, ih.1,
          show List.filter _ (scan past t xs).pending = _ from ih.2]
    | combination s f =>
      by_cases e : s = t <;> cases h : f past <;>
        simp [combos, scan, Ticket.source, Ticket.receive, e, h, schedule, projection, ih.1,
          show List.filter _ (scan past t xs).pending = _ from ih.2]

/-- Moving or deleting ordinary observers cannot invert the publication
order, even through nested combinations with shared inputs. -/
theorem precedence (past : List Nat) (p q : Queues) (a b x y : List Nat)
    (left : Process past p a x) (right : Process past q b y) (same : projection p = projection q) :
    a = b := by
  induction left generalizing q b y with
  | done =>
    cases right
    · rfl
    · simp [projection] at same
  | @publish past t ts ws xs _ _ _ ih =>
    cases right with
    | done => simp [projection] at same
    | @publish _ u us vs ys =>
      simp only [projection, Prod.mk.injEq, List.cons.injEq] at same
      obtain ⟨⟨rfl, rfl⟩, eq⟩ := same
      have m := (project_scan past t xs).trans (by rw [eq, ← project_scan])
      simp only [projection, Prod.mk.injEq] at m
      congr 1
      apply ih _ _ _ (by assumption)
      simp [projection, advance, m.1, m.2]

private def race : Queues :=
  ⟨[0], [], [.combination 0 (fun _ => some 1), .waiter 1 2, .waiter 0 3]⟩
theorem race_ex : Process [] race [0, 1] [3, 2] ∧
    ∃ b, Process [] ⟨[0], [], combos race.pending⟩ b [] ∧ [0, 1] = b := by
  have left : Process [] race [0, 1] [3, 2] := .publish (.publish .done)
  have right : Process [] ⟨[0], [], combos race.pending⟩ [0, 1] [] := .publish (.publish .done)
  exact ⟨left, _, right, precedence [] race ⟨[0], [], combos race.pending⟩ _ _ _ _
    (.publish (.publish .done)) (.publish (.publish .done)) rfl⟩
met precedence by race_ex

theorem drains_ex : ∃ n, Count (.node 1 [.node 2 [], .node 0 []]) n :=
  drains (.node 1 [.node 2 [], .node 0 []])
met drains by drains_ex

theorem exhausts_ex : Exhausts [] race := exhausts [] race
met exhausts by exhausts_ex

end Basis.Tasks
