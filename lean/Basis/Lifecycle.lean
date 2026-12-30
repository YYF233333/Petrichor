import Basis.Form

namespace Basis.Lifecycle

/-- One script read of a slot of the original binding. The list overapproximates the paths
reaching the read. Each bit says whether that path established the slot. -/
inductive Read where
  | refuse | check | take
  deriving DecidableEq

def direct (paths : List Bool) : Read :=
  if paths.all id then .take else if paths.any id then .check else .refuse

theorem mixed (paths : List Bool) (empty : false ∈ paths) (full : true ∈ paths) :
    direct paths = .check := by
  have no : paths.all id ≠ true := fun h => by simpa using List.all_eq_true.mp h false empty
  have yes : paths.any id = true := List.any_eq_true.mpr ⟨true, full, rfl⟩
  simp [direct, no, yes]

theorem mixed_ex : direct [false, true] = .check := mixed _ (by simp) (by simp)
met mixed by mixed_ex

/-- An indirect read always checks. The binding test also applies to a
direct read for which every path had established a value. -/
def delivers (r : Read) (same full : Bool) : Bool :=
  same && match r with
    | .refuse => false
    | .take => true
    | .check => full

theorem read_safe (paths : List Bool) (full same indirect : Bool) (h : full ∈ paths) :
    delivers (if indirect then .check else direct paths) same full = (same && full) := by
  cases indirect
  · simp only [Bool.false_eq_true, ↓reduceIte, direct]
    split
    · rename_i all
      have := List.all_eq_true.mp all full h
      simp [show full = true from this, delivers]
    · split
      · rfl
      · rename_i none
        have : full ≠ true := fun e => none (List.any_eq_true.mpr ⟨_, h, e⟩)
        simp [delivers, Bool.eq_false_iff.mpr this]
  · rfl

theorem read_ex : delivers (direct [true, false]) true false = (true && false) :=
  read_safe [true, false] false true false (by simp)
met read_safe by read_ex

/-- Dropping an early write by a derived class only changes true to
false in the analysis of the same binding, never the other way round. -/
theorem omitted_write (paths : List Bool) (prefixFull now same indirect : Bool)
    (seen : prefixFull ∈ paths) (kept : same = true → prefixFull = true → now = true) :
    delivers (if indirect then .check else direct paths) same now = true →
      same = true ∧ now = true := by
  cases same with
  | false => simp [delivers]
  | true =>
    cases now with
    | true => simp
    | false =>
      have h : prefixFull = false := Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true (kept rfl yes))
      subst prefixFull
      rw [read_safe paths false true indirect seen]
      simp

theorem omitted_ex : true = true ∧ true = true :=
  omitted_write [false, true] false true true false (by simp) (by simp) rfl
met omitted_write by omitted_ex

theorem false_rejection :
    direct [false] = .refuse ∧ delivers (direct [false]) true true = false ∧
    delivers (direct [false, true]) true true = true := by decide

/- Consequences of the choices in §5.2.2 for one lifetime. Only the
owning I sends drained. The back path is in the known graph only. -/
inductive Phase where
  | cold | running | ready | failed
  deriving DecidableEq, Inhabited

inductive Action where
  | start | use | wait | cycle | previous
  deriving DecidableEq

def gate : Phase → Bool → Bool → Action
  | .cold, _, _ => .start
  | .running, true, _ => .use
  | .running, false, back => if back then .cycle else .wait
  | .ready, _, _ => .use
  | .failed, _, _ => .previous

inductive Event where
  | trigger (own back : Bool)
  | cancel
  | drained (error : Bool)

def publish (error : Bool) : Phase := if error then .failed else .ready

def step (p : Phase) : Event → Phase
  | .trigger o b => if gate p o b = .start then .running else p
  | .cancel => p
  | .drained e => if p = .running then publish e else p

def starts (p : Phase) : List Event → Nat
  | [] => 0
  | x :: xs =>
    let n := match x with
      | .trigger o b => if gate p o b = .start then 1 else 0
      | _ => 0
    n + starts (step p x) xs

theorem once (events : List Event) (p : Phase) :
    starts p events ≤ if p = .cold then 1 else 0 := by
  induction events generalizing p with
  | nil => simp [starts]
  | cons x xs ih =>
    have h := ih (step p x)
    cases x with
    | trigger o b => cases p <;> cases o <;> cases b <;> simp_all [starts, step, gate]
    | cancel => cases p <;> simp_all [starts, step]
    | drained e => cases p <;> cases e <;> simp_all [starts, step, publish]

theorem until_drained (events : List Event) (pending : ∀ e, Event.drained e ∉ events) :
    events.foldl step Phase.running = .running := by
  induction events with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih fun e h => pending e (List.mem_cons_of_mem _ h)
    cases x with
    | trigger o b => cases o <;> cases b <;> exact rest
    | cancel => exact rest
    | drained e => exact (pending e (.head _)).elim

theorem during_ex : [Event.trigger false false, .cancel, .trigger true true].foldl step Phase.running = .running :=
  until_drained _ (by simp)
met until_drained by during_ex

theorem permanent (events : List Event) (error : Bool) :
    events.foldl step (publish error) = publish error := by
  induction events with
  | nil => rfl
  | cons x xs ih =>
    have h : step (publish error) x = publish error := by cases error <;> cases x <;> rfl
    simp [h, ih]

/-- The candidate is the request u → c. The current owner edge c → τ
is already in the known graph. A vertex denotes a thread or a class. -/
abbrev Graph := Nat → Nat → Prop

inductive Path (g : Graph) : Nat → Nat → Prop where
  | edge {x y} : g x y → Path g x y
  | cons {x y z} : g x y → Path g y z → Path g x z

def Acyclic (g : Graph) := ∀ x, ¬ Path g x x

def add (g : Graph) (u c : Nat) : Graph := fun x y => g x y ∨ (x = u ∧ y = c)

private theorem parts {g : Graph} {u c x y : Nat} (p : Path (add g u c) x y) :
    Path g x y ∨ (x = u ∨ Path g x u) ∧ (c = y ∨ Path g c y) := by
  induction p with
  | edge h =>
    rcases h with old | ⟨rfl, rfl⟩
    · exact .inl (.edge old)
    · exact .inr ⟨.inl rfl, .inl rfl⟩
  | cons h _ ih =>
    rcases h with old | ⟨rfl, rfl⟩
    · rcases ih with tail | ⟨rfl | before, after⟩
      · exact .inl (.cons old tail)
      · exact .inr ⟨.inr (.edge old), after⟩
      · exact .inr ⟨.inr (.cons old before), after⟩
    · exact .inr ⟨.inl rfl, ih.elim Or.inr And.right⟩

private theorem join {g : Graph} {x y z : Nat} (p : Path g x y) (q : Path g y z) :
    Path g x z := by
  induction p with
  | edge h => exact .cons h q
  | cons h _ ih => exact .cons h (ih q)

theorem safe_edge (g : Graph) (u c : Nat) (ok : Acyclic g) (diff : u ≠ c) :
    Acyclic (add g u c) ↔ ¬ Path g c u := by
  constructor
  · intro safe p
    apply safe u
    refine .cons (y := c) (.inr ⟨rfl, rfl⟩) ?_
    suffices lift : ∀ {x y}, Path g x y → Path (add g u c) x y from lift p
    intro x y path
    induction path with
    | edge h => exact .edge (.inl h)
    | cons h _ ih => exact .cons (.inl h) ih
  · intro no x loop
    rcases parts loop with old | ⟨rfl | before, after⟩
    · exact ok x old
    · exact after.elim (fun eq => diff eq.symm) no
    · rcases after with rfl | p
      · exact no before
      · exact no (join p before)

theorem edge_ex : Acyclic (add (fun _ _ => False) 0 1) ↔ ¬ Path (fun _ _ => False) 1 0 :=
  safe_edge _ _ _ (by intro x p; cases p <;> contradiction) (by decide)
met safe_edge by edge_ex

/-- The only action of each initializer is a call to the other's empty
method. A blocked call has not returned. Either fault aborts its caller. -/
def afterCall : Action → Phase
  | .use => step .running (.drained false)
  | .previous | .cycle => step .running (.drained true)
  | .wait | .start => .running

/-- Both classes are running. With one thread the inner call returns
first. With separate owners the second request sees the first wait. -/
def mutualCalls (sameThread : Bool) : Phase × Phase :=
  let a := gate .running sameThread false
  let b := gate (afterCall a) sameThread (a == .wait)
  let resumed := if a == .wait then gate (afterCall b) sameThread false else a
  (afterCall resumed, afterCall b)

theorem schedule_matters (xs ys : List Event) :
    let later := fun p : Phase × Phase => (xs.foldl step p.1, ys.foldl step p.2)
    later (mutualCalls true) = (.ready, .ready) ∧
    later (mutualCalls false) = (.failed, .failed) := by
  change (xs.foldl step (publish false), ys.foldl step (publish false)) = _ ∧
    (xs.foldl step (publish true), ys.foldl step (publish true)) = _
  simp only [permanent]
  exact ⟨rfl, rfl⟩

end Basis.Lifecycle
