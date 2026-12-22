import Front.Check.Cx

/-
Where ways meet (§3.7.1 point 5): what is known there, from what is known on each way, and
the join in the code.

A way that is known not to be taken does not count. If none is, what comes after is checked
with what all of them knew before they left, and stays out of reach itself.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)
open CoreE (EVar JParam)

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
  path := if a.path = b.path then a.path else none
  const := if a.const = b.const then a.const else none

/-! ## The flow -/

def sides (es : List Exit) (k : FlowKey) : List (Side k.Val) := es.map fun e => (e.flow.live, e.flow.at_ k)

theorem sides_le {es fs : List Exit} (h : Exit.LeAll es fs) (k : FlowKey) [DecidableEq k.Val] : Sides (sides es k) (sides fs k) := by
  induction es generalizing fs with
  | nil => cases fs with | nil => exact .nil | cons => exact h.elim
  | cons e es ih => cases fs with
    | nil => exact h.elim
    | cons f fs => exact .cons (h.1 .live) (h.1 k) (ih h.2)

/-- One of the ways is taken. -/
def anyLive : List Exit → Known Bool
  | [] => .ok false
  | e :: es => match e.flow.live, anyLive es with
    | .ok true, _ | _, .ok true => .ok true
    | .ok false, l => l
    | .error r, _ => .error r

theorem anyLive_mono : ∀ {es fs : List Exit}, Exit.LeAll es fs → ∀ {b}, anyLive es = .ok b → anyLive fs = .ok b
  | [], [], _, _, e => e
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim
  | e :: es, f :: fs, h, b, k => by
    have i := @anyLive_mono es fs h.2
    have l := h.1 .live
    simp only [Flow.at_] at l
    unfold anyLive at k ⊢
    rcases x : e.flow.live with r | _ | _ <;> rcases y : anyLive es with r' | _ | _ <;> simp only [x, y] at k l
    all_goals first
      | (cases k; done)
      | (rw [l _ rfl]; first | (rw [i y]; exact k) | exact k)
      | (rw [i y]; exact k ▸ by split <;> simp_all)

section
variable (Δ : Env) (n : Nat)

/-- What is known of one thing where the ways meet, which are of the first `n` locals. -/
def known (v : DeclView) (s : St) (es : List Exit) : (k : FlowKey) → Known k.Val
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
def flow (v : DeclView) (s : St) : List Exit → Flow
  | [] => s.flow.only (.ok false)
  | e :: es =>
    let k := known Δ n v s (e :: es)
    let paths := (((e :: es).flatMap (·.flow.shown.map (·.path))).eraseDups).filter fun p => !(silent (k .rest) && silent (k (.shown p)))
    { live := k .live
      now := Array.ofFn (n := n) fun x => { empty := k (.empty x), held := k (.held x) }
      shown := paths.map fun p => { path := p, what := k (.shown p), val := none }
      rest := k .rest }

theorem known_mono {v w : DeclView} {s t : St} (m : v.Mends w) (l : St.Le s t) {es fs : List Exit} (h : Exit.LeAll es fs)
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
theorem unseen {es : List Exit} {p : Path} (h : ∀ e ∈ es, p ∉ e.flow.shown.map (·.path)) : sides es (.shown p) = sides es .rest := by
  refine List.map_congr_left fun e m => ?_
  have : e.flow.shown.find? (·.path == p) = none := List.find?_eq_none.mpr fun x k c =>
    h e m (List.mem_map.mpr ⟨x, k, by simpa using c⟩)
  simp only [Flow.at_, Flow.seen, this]

/-- The flow says what is known. -/
theorem flow_at (v : DeclView) (s : St) {es : List Exit} (ne : es ≠ []) (k : FlowKey) :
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
        by_cases c : p ∈ ((e :: es).flatMap (·.flow.shown.map (·.path))).eraseDups
        · exact silent_eq (by simpa using no c)
        · show known Δ n v s (e :: es) .rest = _
          simp only [known]
          rw [unseen fun f m k => c (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨f, m, k⟩))]

theorem flow_le {v w : DeclView} {s t : St} (m : v.Mends w) (l : St.Le s t) {es fs : List Exit} (h : Exit.LeAll es fs) :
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

/-! ## The code

A join takes as parameters what the ways have different names for. A variable with a holding keeps
its place among what the block holds (`at x`, §8.2.1), and if only some of the ways have given it
a value, it is `Empty+A` from there on. -/

open Emit.Writer (Outer Param)

/-- What the code calls something, if it has it. -/
abbrev Cell := Option Any

def Cell.same : Cell → Cell → Bool
  | none, none => true
  | some a, some b => a.2.x.atom == b.2.x.atom && a.2.x.vacant == b.2.x.vacant
  | _, _ => false

/-- Its variable. -/
def var (v : Any) : Option EVar := match v.2.x.atom with | .var x => some x | .lit _ => none

/-- The name of a value, for another one of the same. -/
def hint (v : Any) : W String := modifyGet fun w => (((var v).bind fun x => w.vars[x.toNat]?).getD "m", w)

/-- `x` stands for something that is kept there. -/
def keptAs (e : Flow) (x : EVar) : Bool := e.kept.any fun k => var k.val == some x

section
variable (N : Names) (loc : CoreK.Loc)

/-- A variable for a `t` that the join has. -/
def param (name : String) (t : Ty) (type : TyId) (vacant : Bool) (hold : CoreE.Hold) (args : List Code) : W (Any × Param) := do
  let y ← modifyGet (·.fresh name type)
  return (⟨t, .ofVar' t { atom := .var y, type := ← N.id t, vacant }⟩, { var := y, type, hold, args })

/-- The place of the variable `x` in its block. -/
def Cell.hold (c : Cell) : CoreE.Hold := match c.bind var with | some x => .at x | none => .append

/-- A variable that is `x` around the block, and is called `xs` on the ways out of it. -/
def variable_ (x : Cell) (xs : List Cell) : W (Cell × Option Param) := do
  if xs.all x.same then return (x, none)
  let some (v :: vs) := xs.mapM fun x => x | return (none, none)
  let vs := v :: vs
  let i ← N.id v.1
  let vacant := vs.any (·.2.x.vacant)
  if !N.owns v.1 then
    if vacant then return (none, none)
    let (y, p) ← param N (← hint v) v.1 i false .none (vs.map fun v => .atom v.2.x.atom)
    return (some y, some p)
  let ty ← if vacant then modifyGet (·.emptyPlus i) else pure i
  let args := vs.map fun v => if vacant && !v.2.x.vacant then .op (.full ty) [.atom v.2.x.atom] .none else .atom v.2.x.atom
  let (y, p) ← param N (← hint v) v.1 ty vacant x.hold args
  return (some y, some p)

/-- What stands in the jump of a way out of `b`, whose code is written already. A value that the
block made can move there. -/
def argument (b : Outer) {t : Ty} (m : W (Val t)) : W Code := do
  let outer ← modifyGet (·.enter { frames := [], last := none, floor := b.floor, parted := 0 })
  return (← (← m).give outer loc).code

/-- `v`, which a test has shown on the way `e`, as a `t`. -/
def as (Δ : Env) (v : DeclView) (s : St) (b : Outer) (e : Flow) (a : Any) (t : Ty) : W (Option Code) := do
  let own := (var a).any fun x => b.floor ≤ x && keptAs e x
  if a.1 = t && !own then
    if !N.owns t then return some (.atom a.2.x.atom)
  match ((convert { at_ := default, is := a.1, wants := t, Δ } a.1 t).run v s).1 with
  | .ok (some h) => return some (← argument loc b (h.run N loc (.ofVar' a.1 { a.2.x with own })))
  | _ => return none

/-- A path that every way shows to be a `t`. The number is that of the place in `Flow.kept` that the
parameter takes. -/
def fact (Δ : Env) (v : DeclView) (s : St) (b : Outer) (before : Flow) (es : List Flow) (p : Path) (t : Ty) :
    W (Cell × Option (Param × Option Nat)) := do
  let cells := es.map fun e => (e.seen p).bind (·.val)
  let some (a :: as_) := cells.mapM fun x => x | return (none, none)
  if (var a).all (· < b.floor) && as_.all fun c => c.2.x.atom == a.2.x.atom then return (some a, none)
  let some args := (← es.zip (a :: as_) |>.mapM fun (e, a) => as N loc Δ v s b e a t).mapM fun x => x | return (none, none)
  let i ← N.id t
  if !N.owns t then
    let (y, q) ← param N (← hint a) t i false .none args
    return (some y, some (q, none))
  -- What the block has found holding it stays the place for it.
  let old : Option Nat := do
    let a ← (before.seen p).bind (·.val)
    let x ← var a
    if a.1 = t then before.kept.findIdx? fun k => var k.val == some x else none
  match old with
  | some k =>
    -- It is there still, whatever else a way has shown.
    let was := before.kept[k]?.map (·.val)
    if es.all fun e => Cell.same was (e.kept[k]?.map (·.val)) then return (was, none)
    let args := (es.zip args).map fun ((e : Flow), arg) =>
      match e.kept[k]?.bind fun c => (var c.val).map (·, c.val.2.x.vacant) with
      | some (x, true) => Code.replace x arg
      | some (x, false) => .atom (.var x)
      | none => arg
    let (y, q) ← param N (← hint a) t i false (Cell.hold (before.kept[k]?.map (·.val))) args
    return (some y, some (q, some k))
  | none =>
    let e ← vacate i
    let (y, q) ← param N (← hint a) t i false (.at e) (args.map (.replace e))
    return (some y, some (q, none))

/-- What the ways hold for the statement around them: temporaries that go where it ends, and that
somebody could see go. With `open_`, each parameter may be empty. -/
def temporaries (b : Outer) (es : List (Flow × Emit.Jump)) (open_ : Bool := false) : W (List Param) := do
  let w ← get
  let depth := w.around.length + 1
  let has := es.map fun ((e : Flow), (j : Emit.Jump)) =>
    (w.held b.floor (j.from_.take (j.from_.length - depth)).flatten).filter fun x =>
      (w.tables.weight (w.types.getD x.toNat 0)).seen && !keptAs e x
  let all := (has.flatten.eraseDups.toArray.qsort (· < ·)).toList
  all.mapM fun x => do
    let i := w.types.getD x.toNat 0
    let (i, empty) := match w.tables.types[i.toNat]? with | some (.emptyPlus a) => (a, true) | _ => (i, false)
    let place ← vacate i
    let e ← modifyGet (·.emptyPlus i)
    let ty := if empty || open_ || !has.all (·.contains x) then e else i
    let y ← modifyGet (·.fresh (w.vars.getD x.toNat "t") ty)
    return { var := y, type := ty, hold := .at place, args := has.map fun xs =>
      if !xs.contains x then .atom (.var place)
      -- One that may be empty itself, of an inner place where ways met.
      else if empty then .replace place (.atom (.var x))
      else if ty = i then .replace place (.atom (.var x))
      else .op (.full e) [.replace place (.atom (.var x))] .none }

/-- What everything is called where the ways out of `b` meet, and the parameters of the join there. -/
def names (Δ : Env) (v : DeclView) (s : St) (before : Flow) (flows : List Flow) (g : Flow) (b : Outer) : W (Flow.Called × List Param) := do
  let shown := g.shown.filterMap fun x => match x.what with | .ok (some t) => some (x.path, t.view.ty) | _ => none
  -- First what is copied: the values that it is copied from can move behind that.
  let facts ← shown.mapM fun (p, t) => do return (p, ← fact N loc Δ v s b before flows p t)
  let places ← (List.range before.kept.size).mapM fun k => do
    let some old := before.kept[k]? | return (none, none)
    match facts.findSome? fun (_, x, q) => match q with | some (_, some m) => if m = k then some x else none | _ => none with
    | some x => return (x.map fun val => { old with val }, none)
    | none =>
      let (x, q) ← variable_ N (some old.val) (flows.map fun f => f.kept[k]?.map (·.val))
      return (x.map fun val => { old with val }, q)
  let vals ← (List.range before.vals.size).mapM fun i => variable_ N (before.vals.getD i none) (flows.map (·.vals.getD i none))
  let new : List Kept := facts.filterMap fun (p, x, q) => match x, q with
    | some val, some (q, none) => if q.hold matches .none then none else some { root := p.local_, val }
    | _, _ => none
  return ({ vals := (vals.map (·.1)).toArray, kept := (places.filterMap (·.1)).toArray ++ new
            seen := fun p => (facts.lookup p).bind (·.1) },
    facts.filterMap (·.2.2.map (·.1)) ++ places.filterMap (·.2) ++ vals.filterMap (·.2))

/-- What everything is called on one way, whose block goes on. -/
def calledOn (e : Flow) : Flow.Called := { vals := e.vals, kept := e.kept, seen := fun p => (e.seen p).bind (·.val) }

/-- The code where the ways out of `b` meet, and what everything is called there. With `keeps`, the
block is a part of an expression, and what it holds stays to the end of the statement. Each way can
have an atom of the type `t` with it, and then the last result is what that is behind the join. -/
def code (Δ : Env) (keeps : Bool) (v : DeclView) (s : St) (before : Flow) (ways : List (Flow × Emit.Jump)) (g : Flow) (b : Outer)
    (t : Ty := .void) (atoms : List Atom := []) : W (Flow.Called × Option (Val t)) := do
  if ways.isEmpty then
    modify (·.meet b [] [])
    return (calledOn before, none)
  if let [(e, j)] := ways then
    if let some frames := b.follow j.label then
      if keeps || ((← get).held b.floor frames).isEmpty then
        modify (·.go frames)
        let i ← N.id t
        return (calledOn e, atoms.head?.map fun atom => .ofVar' t { atom, type := i })
  let (called, ps) ← names N loc Δ v s before (ways.map (·.1)) g b
  let more ← if keeps then temporaries b ways else pure []
  let last ← if atoms.isEmpty then pure none else some <$> do param N "t" t (← N.id t) false .none (atoms.map .atom)
  modify (·.meet b (ways.map (·.2)) (ps ++ more ++ (last.map (·.2)).toList))
  return (called, last.bind fun (x, _) => x.2.checked t)

/-- How the code parts for `x if c else y`: `as` are the ways out of `b` to `x`, and `bs` those to
`y`. What everything is called in each arm comes with it. -/
def fork (Δ : Env) (v : DeclView) (s : St) (before : Flow) (as bs : List (Flow × Emit.Jump)) (g h : Flow) (b : Outer) :
    W (Fork × Flow.Called × Flow.Called) := do
  let on (xs : List (Flow × Emit.Jump)) := ((xs.head?.map (·.1)).map calledOn).getD (calledOn before)
  let go (f : Fork) : W (Fork × Flow.Called × Flow.Called) := do modify (·.go b.frames); return (f, on as, on bs)
  let arm (arms : List (String × List EVar × CoreE.Label)) (l : CoreE.Label) := (arms.find? (·.2.2 = l)).map fun (tag, xs, _) => (tag, xs)
  match b.last, as, bs with
  -- What is known now decides, and one of the arms is never taken.
  | some (.go _), _, [] => return ← go (.value (.bool true))
  | some (.go _), [], _ => return ← go (.value (.bool false))
  | some (.split e arms), [(_, i)], [(_, j)] =>
    if let some x := arm arms i.label then if let some y := arm arms j.label then return ← go (.split e x y)
  | _, _, _ => pure ()
  let (called, ps) ← names N loc Δ v s before (as.map (·.1)) g b
  let (called', qs) ← names N loc Δ v s before (bs.map (·.1)) h b
  let more ← temporaries b (as ++ bs) true
  let n := as.length
  let twice (p : Param) : W (Param × Param × Room) := do
    let y ← modifyGet (·.fresh "kept" p.type)
    let q : Param := { p with var := y, args := p.args.drop n }
    let e := match p.hold with | .at e => e | _ => 0
    return ({ p with args := p.args.take n }, q, { var := e, type := p.type, yes := .atom (.var p.var), no := .atom (.var y) })
  let both ← more.mapM twice
  -- What a test has shown holds a place too, which the other arm leaves empty.
  let single (mine : Bool) (p : Param) : W (Option (Param × Room)) := do
    let .at e := p.hold | return none
    let type ← modifyGet (·.emptyPlus p.type)
    let y ← modifyGet (·.fresh "kept" type)
    let full : Code := .op (.full type) [.atom (.var p.var)] .none
    return some ({ var := y, type, hold := .at e, args := (if mine then bs else as).map fun _ => .atom (.var e) },
      { var := e, type, yes := if mine then full else .atom (.var y), no := if mine then .atom (.var y) else full })
  let mine ← ps.filterMapM (single true)
  let others ← qs.filterMapM (single false)
  let e ← modifyGet (·.whole b)
  let yes ← modifyGet (·.joins (as.map (·.2)) (ps ++ others.map (·.1) ++ both.map (·.1)))
  let no ← modifyGet (·.joins (bs.map (·.2)) (qs ++ mine.map (·.1) ++ both.map (·.2.1)))
  return (.ways e yes no (both.map (·.2.2) ++ mine.map (·.2) ++ others.map (·.2)), called, called')

end

/-- The jumps of ways, each with what is known on it. -/
def jumps (es : List Exit) : List (Flow × Emit.Jump) := es.flatMap fun e => e.jumps.map (e.flow, ·)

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

/-- `m` in a block of its own, and behind it the place where its ways to `w` meet (§3.7.1 point 5).
With `keeps`, it is a part of an expression, and its temporaries stay to the end of the statement. -/
def Cx.region (c : Cx) (w : Way) (m : Step) (keeps : Bool := false) : Step :=
  .counted fun n => .region w (Meet.flow c.Δ n) (fun m l h => Meet.flow_le c.Δ n m l h)
    (fun v s before es g b => (·.1) <$> Meet.code c.N (c.loc w.node) c.Δ keeps v s before (Meet.jumps es) g b) m

/-- The node `n` has a value of the type `t`, of which nothing else is known. -/
def St.valued (s : St) (n : UInt32) (t : View) (made : Option (Val t.ty)) : St :=
  s.put n { s.slot n with got := .val t, made, trace := .ok {} }

theorem St.Le.valued {s t : St} (l : St.Le s t) (n : UInt32) (u : View) (p q : Option (Val u.ty)) :
    St.Le (s.valued n u p) (t.valued n u q) :=
  l.put n ⟨.refl _, (l.slot n).worth, fun _ h => h, (l.slot n).goal, (l.slot n).thing, (l.slot n).callee⟩

/-- The value of the node `n`, a `bool`, where `m` leaves to `yes` or to `no`. Both ways go on
together. -/
def Cx.truth (c : Cx) (n : UInt32) (yes no : Way) (m : Step) : Step :=
  .counted fun k =>
  { run := fun v s =>
      let before := s.flow
      let start := s.emit (·.start)
      let s := m.run v start.2
      let as := s.to yes
      let bs := (s.without yes).to no
      let s := (s.without yes).without no
      let g := Meet.flow c.Δ k v s (as ++ bs)
      let block := s.emit fun c => (c.hand, c.back start.1)
      let s := block.2
      let ways := Meet.jumps as
      let others := Meet.jumps bs
      let r := s.emit (Meet.code c.N (c.loc n) c.Δ true v { s with code := {} } before (ways ++ others) g block.1 (.builtin .bool)
        (ways.map (fun _ => .lit (.bool true)) ++ others.map fun _ => .lit (.bool false)))
      (r.2.withFlow (g.revalue r.1.1)).valued n (.builtin .bool) r.1.2
    keeps := fun h l => by
      have k := m.keeps h (l.emit (·.start) (·.start))
      have k' := k.without yes
      exact St.Le.valued (St.Le.onFlow (St.Le.emit (St.Le.emit (k'.without no) _ _) _ _)
        ((Meet.flow_le c.Δ _ h (k'.without no) ((k.ways yes).append (k'.ways no))).revalue _ _)) n _ _ _ }

/-- The two arms of the node `n`, on the flows `g` and `h`, once the code has parted as `f` says. -/
@[inline] def Step.arms (n x y : UInt32) (a b : Step) (v : DeclView) (before g h : Flow) (f : Fork × Flow.Called × Flow.Called) (s : St) : St :=
  let p := arm a v (g.revalue f.2.1) s.code.epoch s
  let q := arm b v (h.revalue f.2.2) s.code.epoch p.2
  let spot := (q.2.withFlow before).emit Check.mark
  wait n (choice n x y p.1 q.1 f.1 spot.1 spot.2) spot.2

theorem Step.arms_le {v w : DeclView} (m : v.Mends w) {s t : St} (l : St.Le s t) (n x y : UInt32) (a b : Step) {before before' g g' h h' : Flow}
    (i : Flow.Le before before') (j : Flow.Le g g') (k : Flow.Le h h') (f f' : Fork × Flow.Called × Flow.Called) :
    St.Le (arms n x y a b v before g h f s) (arms n x y a b w before' g' h' f' t) := by
  have p := arm_le m a s.code.epoch t.code.epoch (j.revalue f.2.1 f'.2.1) l
  have q := arm_le m b s.code.epoch t.code.epoch (k.revalue f.2.2 f'.2.2) p
  have r := (q.onFlow i).emit Check.mark Check.mark
  exact wait_le r n (choice_le r _ _ _ _ _ _ _ _)

/-- `x if c else y`. `test` leads to `yes` where `x` is taken, and to `no` where `y` is. `a` works `x`
out and `b` works `y` out, each with what the test has shown, and behind both the flow is the one
from before: no expression assigns to a local. The arms stay open until the type of the whole is
decided. -/
def Cx.either (c : Cx) (n x y : UInt32) (yes no : Way) (test a b : Step) : Step :=
  .counted fun k =>
  { run := fun v s =>
      let before := s.flow
      let start := s.emit (·.start)
      let s := test.run v start.2
      let as := s.to yes
      let bs := (s.without yes).to no
      let s := (s.without yes).without no
      let g := Meet.flow c.Δ k v s as
      let h := Meet.flow c.Δ k v s bs
      let block := s.emit fun c => (c.hand, c.back start.1)
      let s := block.2
      let f := s.emit (Meet.fork c.N (c.loc n) c.Δ v { s with code := {} } before (Meet.jumps as) (Meet.jumps bs) g h block.1)
      Step.arms n x y a b v before g h f.1 f.2
    keeps := fun h l => by
      have t := test.keeps h (l.emit (·.start) (·.start))
      have t' := t.without yes
      exact Step.arms_le h (St.Le.emit (St.Le.emit (t'.without no) _ _) _ _) n x y a b l.now (Meet.flow_le c.Δ _ h (t'.without no) (t.ways yes))
        (Meet.flow_le c.Δ _ h (t'.without no) (t'.ways no)) _ _ }

end Check
