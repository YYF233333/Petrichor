import Front.Check.Meet
import Front.Check.Const
import Front.Check.Rows

/-
The locals of a body: a declaration, the block in which a name means it, an assignment to the
whole of it, and what a test shows of it (§2.3, §3.7.1).
-/

namespace Check
open Types CoreK Out
open Front (DeclView)
open CoreE (EVar)

/-- What one of two says, whoever knows more of both knows too. -/
theorem known_ite {α : Type} {c : Prop} [Decidable c] {a b x y : Known α} (h : ∀ i, a = .ok i → x = .ok i)
    (k : ∀ i, b = .ok i → y = .ok i) (i : α) (e : (if c then a else b) = .ok i) : (if c then x else y) = .ok i := by
  by_cases d : c
  · simp only [d, ite_true] at e ⊢; exact h i e
  · simp only [d, ite_false] at e ⊢; exact k i e

/-! ## In the flow -/

namespace Flow

/-- The local `x` has another value, or its first. -/
def give (f : Flow) (x : LocalId) (now : Now) (val : Option Any) : Flow :=
  match f with
  | { live, now := old, vals, shown, rest, kept } =>
    { live, now := old.put x now ⟨unset, unset⟩, vals := vals.put x val none, shown, rest, kept }

theorem give_at (f : Flow) (x : LocalId) (now : Now) (val : Option Any) (k : FlowKey) :
    (f.give x now val).at_ k = match k with
      | .empty y => if y = x then now.empty else f.at_ (.empty y)
      | .held y => if y = x then now.held else f.at_ (.held y)
      | k => f.at_ k := by
  cases k with
  | empty y | held y => simp only [at_, local_, give, Array.getD_put]; split <;> rfl
  | _ => rfl

theorem Le.give {f g : Flow} (h : Le f g) (x : LocalId) {a b : Now} (e : ∀ i, a.empty = .ok i → b.empty = .ok i)
    (t : ∀ i, a.held = .ok i → b.held = .ok i) (p q : Option Any) : Le (f.give x a p) (g.give x b q) := fun k i m => by
  rw [give_at] at m ⊢
  cases k with
  | empty y => exact known_ite e (h (.empty y)) i m
  | held y => exact known_ite t (h (.held y)) i m
  | _ => exact h _ i m

/-- Nothing is said any more of the paths that `gone` names. -/
def forget (f : Flow) (gone : Path → Bool) : Flow := { f with shown := f.shown.filter fun s => !gone s.path }

theorem find_filter (l : List Seen) (gone : Path → Bool) (p : Path) :
    (l.filter fun s => !gone s.path).find? (·.path == p) = if gone p then none else l.find? (·.path == p) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases g : gone a.path <;> by_cases e : a.path = p
    all_goals simp_all

theorem forget_at (f : Flow) (gone : Path → Bool) (k : FlowKey) :
    (f.forget gone).at_ k = match k with
      | .shown p => if gone p then f.rest else f.at_ (.shown p)
      | k => f.at_ k := by
  cases k with
  | shown p =>
    simp only [at_, seen, forget, find_filter]
    by_cases g : gone p <;> simp [g]
  | _ => rfl

theorem Le.forget {f g : Flow} (h : Le f g) (gone : Path → Bool) : Le (f.forget gone) (g.forget gone) := fun k i m => by
  rw [forget_at] at m ⊢
  cases k with
  | shown p => exact known_ite (h .rest) (h (.shown p)) i m
  | _ => exact h _ i m

/-- A test has shown `what` of the path `p`. -/
def show_ (f : Flow) (p : Path) (what : Known (Option Shown)) (val : Option Any) : Flow :=
  let f := f.forget (· == p)
  { f with shown := { path := p, what, val } :: f.shown }

theorem show_at (f : Flow) (p : Path) (what : Known (Option Shown)) (val : Option Any) (k : FlowKey) :
    (f.show_ p what val).at_ k = match k with
      | .shown q => if q = p then what else f.at_ (.shown q)
      | k => f.at_ k := by
  cases k with
  | shown q =>
    by_cases e : q = p
    · subst e; simp [at_, seen, show_]
    · have n : (p == q) = false := by simpa using Ne.symm e
      have r := forget_at f (· == p) (.shown q)
      simp only [at_, seen] at r ⊢
      simp only [show_, List.find?_cons, n, e, ite_false]
      simpa [e] using r
  | _ => rfl

theorem Le.show_ {f g : Flow} (h : Le f g) (p : Path) {a b : Known (Option Shown)} (e : ∀ i, a = .ok i → b = .ok i)
    (u w : Option Any) : Le (f.show_ p a u) (g.show_ p b w) := fun k i m => by
  rw [show_at] at m ⊢
  cases k with
  | shown q => exact known_ite e (h (.shown q)) i m
  | _ => exact h _ i m

/-- A test has an error, and nobody knows what it shows, or of what. -/
def doubt (f : Flow) (r : Reason) : Flow := { f with shown := [], rest := .error r }

theorem doubt_at (f : Flow) (r : Reason) (k : FlowKey) :
    (f.doubt r).at_ k = match k with
      | .shown _ | .rest => .error r
      | k => f.at_ k := by
  cases k <;> rfl

/-- Nobody knows any more what is reached, assigned or shown. -/
def lost (f : Flow) (r : Reason) : Flow :=
  { f with live := .error r, now := f.now.map fun _ => ⟨.error r, .error r⟩, shown := [], rest := .error r }

theorem Le.lost (f g : Flow) (r : Reason) : Le (f.lost r) g := fun k x h => by
  cases k with
  | empty y | held y => cases e : f.now[y]? <;> simp [Flow.at_, Flow.lost, Flow.local_, unset, e] at h
  | _ => simp [Flow.at_, Flow.lost, Flow.seen] at h

/-- What a test with an error shows, is no more than what one without it does. -/
theorem Le.doubt {f g h : Flow} (l : Le f g) (r : Reason) (e : ∀ k, (∀ p, k ≠ .shown p) → k ≠ .rest → h.at_ k = g.at_ k) :
    Le (f.doubt r) h := fun k i m => by
  rw [doubt_at] at m
  cases k with
  | shown _ | rest => cases m
  | _ => rw [e _ (by simp) (by simp)]; exact l _ i m

theorem Le.unsure {f g : Flow} (l : Le f g) (p : Path) (r : Reason) (v : Option Any) : Le (f.show_ p (.error r) v) g := fun k i m => by
  rw [show_at] at m
  cases k with
  | shown q =>
    dsimp only at m
    split at m
    · cases m
    · exact l _ i m
  | _ => exact l _ i m

/-- Other names for what the code holds beside the locals. -/
@[inline] def holding (f : Flow) (kept : Array Kept) : Flow := { f with kept }

theorem Le.holding {f g : Flow} (h : Le f g) (a b : Array Kept) : Le (f.holding a) (g.holding b) := fun k i m => h k i m

end Flow

/-! ## In the state -/

def St.declare (s : St) (l : Local) (now : Now) (val : Option Any) : St :=
  match s with
  | { slots, locals, names, flow, exits, reports, code } =>
    let x := locals.size
    { slots, exits, reports, code, locals := locals.push l, flow := flow.give x now val
      names := names.insert l.decl.name (x :: names.getD l.decl.name []) }

/-- Changes the flow, which nobody else has meanwhile. -/
@[inline] def St.mapFlow (s : St) (f : Flow → Flow) : St :=
  match s with
  | { slots, locals, names, flow, exits, reports, code } => { slots, locals, names, flow := f flow, exits, reports, code }

theorem St.Le.mapFlow {s t : St} (l : St.Le s t) {f g : Flow → Flow} (h : ∀ {x y}, Flow.Le x y → Flow.Le (f x) (g y)) :
    St.Le (s.mapFlow f) (t.mapFlow g) := l.onFlow (h l.now)

theorem St.Le.count {s t : St} (l : St.Le s t) : s.locals.size = t.locals.size := by
  have := congrArg Array.size (Except.ok.inj (l.at_ .locals _ rfl))
  simpa using this.symm

/-- As much is known of the one declaration as of the other. -/
structure Local.Le (a b : Local) : Prop where
  decl     : a.decl = b.decl
  type     : ∀ i, a.type = .ok i → b.type = .ok i
  constant : ∀ i, a.constant = .ok i → b.constant = .ok i
  alias    : ∀ i, a.alias = .ok i → b.alias = .ok i

theorem St.declare_local (s : St) (l : Local) (now : Now) (val : Option Any) (y : LocalId) :
    (s.declare l now val).local y = if y = s.locals.size then l else s.local y := by
  unfold St.local St.declare
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem St.Le.declare {s t : St} (l : St.Le s t) {a b : Local} (h : Local.Le a b) {m n : Now}
    (e : ∀ i, m.empty = .ok i → n.empty = .ok i) (k : ∀ i, m.held = .ok i → n.held = .ok i) (p q : Option Any) :
    St.Le (s.declare a m p) (t.declare b n q) where
  at_ key i x := by
    have c := l.count
    cases key with
    | declared y =>
      simp only [St.at_, St.declare_local, apply_ite Local.type] at x ⊢
      rw [← c]
      exact known_ite h.type (l.at_ (.declared y)) i x
    | constant y =>
      simp only [St.at_, St.declare_local, apply_ite Local.constant] at x ⊢
      rw [← c]
      exact known_ite h.constant (l.at_ (.constant y)) i x
    | alias y =>
      simp only [St.at_, St.declare_local, apply_ite Local.alias] at x ⊢
      rw [← c]
      exact known_ite h.alias (l.at_ (.alias y)) i x
    | now key =>
      have : Flow.Le (s.flow.give s.locals.size m p) (t.flow.give t.locals.size n q) := c ▸ l.now.give _ e k p q
      exact this key i x
    | locals =>
      have old := Except.ok.inj (l.at_ .locals _ rfl)
      simp only [St.at_, St.declare, Array.map_push, Except.ok.injEq] at x ⊢
      rw [old, ← h.decl]; exact x
    | named z =>
      have old := Except.ok.inj (l.at_ (.named z) _ rfl)
      simp only [St.at_, St.declare, Except.ok.injEq, Std.HashMap.getD_insert, ← h.decl, ← c] at x ⊢
      split at x <;> rename_i d <;> simp only [d, ite_true]
      · rw [← x, Except.ok.inj (l.at_ (.named a.decl.name) _ rfl)]
      · rw [← x]; exact old
    | _ => exact l.at_ _ i x
  reports := l.reports

namespace Step

/-- `m` where the names of now mean what they do, and again behind it: a block. -/
def scope (m : Step) : Step where
  run v s := let names := s.names; { m.run v s with names }
  keeps h l := by
    have k := m.keeps h l
    refine ⟨fun q x e => ?_, k.reports⟩
    cases q with
    | named n => exact l.at_ (.named n) x e
    | _ => exact k.at_ _ x e

/-- What the code holds of a local beside it goes, before the local itself is assigned. `gone` says
which of it does. -/
def dropKept (goes : Kept → Bool) (kept : Array Kept) : W (Array Kept) :=
  kept.mapM fun k => do
    if !goes k || k.val.2.x.vacant then return k
    let ⟨t, v⟩ := k.val
    let e ← modifyGet (·.emptyPlus v.x.type)
    let full ← modifyGet (·.bind "old" e (.op (.full e) [.atom v.x.atom] .none))
    let .var y := full.atom | return k
    let gone ← modifyGet (·.var_ "gone" e (.replace y (.op (.empty e) [] .none)))
    modify fun w => ((w.spend v.x).spend full).ends
    return { k with val := ⟨t, .ofVar' t { gone with type := v.x.type, vacant := true }⟩ }

/-- The value of a node, with its type. -/
def _root_.Check.St.any (s : St) (n : UInt32) : Option Any :=
  match s.slot n with
  | { got := .val t, made, .. } => made.map (Sigma.mk t.ty)
  | _ => none

/-- `m` works the node `n` out in a block of its own, and `k` goes on behind it. It gets the code
that gives the value, which decides nothing. `last` is what becomes of the value in the block. -/
@[inline] def out (n : UInt32) (loc : CoreK.Loc) (m : Step) (k : Option ((t : Ty) × Block t) → DeclView → St → St)
    (keeps : ∀ a b {v w s t}, v.Mends w → St.Le s t → St.Le (k a v s) (k b w t)) (last : Any → W Any := pure) : Step where
  run v s :=
    let start := s.emit (·.starts)
    let s := m.run v start.2
    let x := s.any n
    let b := s.emit (match x with
      | some x => do let ⟨t, x⟩ ← last x; return some ⟨t, ← x.out start.1 loc⟩
      | none => fun w => (none, w.doneStatement start.1 loc))
    k b.1 v b.2
  keeps h l := keeps _ _ h ((m.keeps h (l.emit _ _)).emit _ _)

/-- `m` as a statement of its own, at whose end its temporaries go (§4.3.1). -/
def alone (loc : CoreK.Loc) (m : Step) : Step where
  run v s :=
    let start := s.emit (·.starts)
    ((m.run v start.2).emit fun w => ((), w.doneStatement start.1 loc)).2
  keeps h l := (m.keeps h (l.emit _ _)).emit _ _

/-- What a value is known to be when a local has it. That it was read from somewhere, or is part of a
constant, says nothing of the local (§3.5.5 point 1), and of a value that has an error nothing is known. -/
def heldOf (s : St) (n : UInt32) : Known Trace :=
  match (s.slot n).got with
  | .no r => .error r
  | _ => (s.slot n).trace.map ({ · with path := none, const := none })

theorem heldOf_mono {s t : St} (l : St.Le s t) (n : UInt32) (x : Trace) (h : heldOf s n = .ok x) : heldOf t n = .ok x := by
  have lt := (l.slot n).got
  have known (h : (s.slot n).trace.map ({ · with path := none, const := none }) = .ok x) : (t.slot n).trace.map ({ · with path := none, const := none }) = .ok x := by
    cases e : (s.slot n).trace with
    | error r => simp [e, Except.map] at h
    | ok y => rw [(l.slot n).trace y e]; rw [e] at h; exact h
  unfold heldOf at h ⊢
  cases e : (s.slot n).got with
  | no r => simp [e] at h
  | val a => rw [e] at lt h; cases f : (t.slot n).got <;> rw [f] at lt <;> first | exact known h | exact lt.elim
  | waits a => rw [e] at lt h; cases f : (t.slot n).got <;> rw [f] at lt <;> first | exact known h | exact lt.elim

/-- A local that gets its value from the node `n`. That of a constant can be known. -/
def localOf (d : LocalDecl) (n : UInt32) (t : Known View) (alias : Known (Option Front.Named)) (s : St) : Local :=
  { decl := d, type := t, constant := if d.kind = .const then (s.slot n).worth else .error (.syntax d.node), alias }

theorem localOf_le {s t : St} (l : St.Le s t) (d : LocalDecl) (n : UInt32) {a b : Known View} (h : ∀ i, a = .ok i → b = .ok i)
    {x y : Known (Option Front.Named)} (k : ∀ i, x = .ok i → y = .ok i) : Local.Le (localOf d n a x s) (localOf d n b y t) :=
  ⟨rfl, h, known_ite (l.slot n).worth fun _ e => e, k⟩

/-- `var x = e`, where `m` works out `e` at the node `n`. `alias` is the type that `x` stands for from
here on, if it is one (§2.3.7). -/
def declare (N : Names) (d : LocalDecl) (name : String) (n : UInt32) (loc : CoreK.Loc) (t : Judge St View) (m : Step)
    (alias : Judge St (Option Front.Named) := pure none) : Step :=
  out n loc m (fun b v s =>
    let (t, ds) := t.run v s
    let held := heldOf s n
    let (a, es) := alias.run v s
    let x := localOf d n t a s
    let val := s.emit (match b with | some ⟨t, b⟩ => do return some ⟨t, ← b.var N name⟩ | none => pure none)
    (val.2.declare x { empty := .ok false, held } val.1).say (ds ++ es))
  (fun a b {v w s u} h l => by
    exact St.Le.say (St.Le.declare (l.emit _ _) (m := { empty := .ok false, held := heldOf s n }) (n := { empty := .ok false, held := heldOf u n })
      (localOf_le l d n (fun _ e => t.known h l e) fun _ e => alias.known h l e) (fun _ e => e) (heldOf_mono l n) _ _)
      ((t.quiet h l).append (alias.quiet h l)))
  (if d.kind = .const then Rows.frozen N loc else pure)

/-- The local that is `old` now gets the value `v`, and what it was goes at once (§4.3.1 point 2).
Without `old`, it has had none yet. -/
def into (N : Names) (name : String) (loc : CoreK.Loc) (old v : Option Any) : W (Option Any) := do
  let some ⟨t, v⟩ := v | return none
  let b ← v.kept loc
  match old with
  | none => return some ⟨t, ← b.var N name⟩
  | some ⟨_, y⟩ => match y.checked t with
    | some y => return some ⟨t, ← y.assign N name b⟩
    | none => return none

/-- The whole of the local `x` becomes what the node `n` has given. It goes on in the same
statement, whose temporaries go later. -/
def assign (N : Names) (x : LocalId) (name : String) (n : UInt32) (loc : CoreK.Loc) : Step where
  run _ s :=
    let held := heldOf s n
    let old := s.flow.vals.getD x none
    let kept := s.flow.kept
    let v := s.any n
    let r := s.emit do return (← dropKept (·.root = x) kept, ← into N name loc old v)
    r.2.mapFlow fun f => ((f.forget (·.local_ == x)).give x { empty := .ok false, held } r.1.2).holding r.1.1
  keeps {_ _ s u} _ l :=
    (l.emit _ _).mapFlow fun k => ((k.forget _).give x (a := { empty := .ok false, held := heldOf s n })
      (b := { empty := .ok false, held := heldOf u n }) (fun _ e => e) (heldOf_mono l n) _ _).holding _ _

/-- Whether the value of `n` is known now, and which it is. -/
def truth (s : St) (n : UInt32) : Known (Option Bool) := (s.slot n).worth.map Worth.bool?

theorem truth_mono {s t : St} (l : St.Le s t) (n : UInt32) (f : Option Bool → Bool) (x : Bool) (e : (truth s n).map f = .ok x) :
    (truth t n).map f = .ok x := by
  unfold truth at e ⊢
  cases h : (s.slot n).worth with
  | error r => simp [h, Except.map] at e
  | ok y => rw [(l.slot n).worth y h]; rw [h] at e; exact e

/-- The two ways of a condition: whether each can be taken, what it adds to the flow, and where the
code has it. Nothing goes on behind them. -/
@[inline] def _root_.Check.St.forks (s : St) (yes no : Way) (a b : Known Bool) (f g : Flow → Flow)
    (js : List Emit.Jump × List Emit.Jump) : St :=
  ((s.way yes a f js.1).way no b g js.2).mapFlow (·.only (.ok false))

theorem _root_.Check.St.Le.forks {s t : St} (l : St.Le s t) (yes no : Way) {a b a' b' : Known Bool}
    (h : ∀ x, a = .ok x → a' = .ok x) (k : ∀ x, b = .ok x → b' = .ok x) {f g f' g' : Flow → Flow}
    (m : ∀ {x y}, Flow.Le x y → Flow.Le (f x) (f' y)) (n : ∀ {x y}, Flow.Le x y → Flow.Le (g x) (g' y))
    (i j : List Emit.Jump × List Emit.Jump) : St.Le (s.forks yes no a b f g i) (t.forks yes no a' b' f' g' j) :=
  ((l.way yes h m _ _).way no k n _ _).mapFlow (·.only fun _ h => h)

/-- The flow parts by the value of `n`, a `bool`. One that is known now leaves only one way
(§3.7.1 point 5). -/
def split (n : UInt32) (yes no : Way) : Step where
  run _ s :=
    let k := truth s n
    let js := s.emit (match s.any n, k with
      | some ⟨_, v⟩, .ok (some b) => let _ := v; do let j ← modifyGet (·.leave); return if b then (j.toList, []) else ([], j.toList)
      | some ⟨_, v⟩, _ => ways (.atom v.x.atom)
      | none, _ => ways (.gap (.syntax n) []))
    js.2.forks yes no (k.map (· != some false)) (k.map (· != some true)) id id js.1
  keeps _ l := (l.emit _ _).forks yes no (truth_mono l n _) (truth_mono l n _) id id _ _
where
  ways (e : Code) : W (List Emit.Jump × List Emit.Jump) := do
    match ← modifyGet (·.split e [("true", []), ("false", [])]) with
    | some [a, b] => return ([a], [b])
    | _ => return ([], [])

end Step

end Check
