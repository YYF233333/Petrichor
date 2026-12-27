module

public import Front.Check.Meet
public import Front.Check.Const

public section

/-
The locals of a body: a declaration, the block in which a name means it, an assignment to the
whole of it, and what a test shows of it (§2.3, §3.7.1).
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-! ## In the flow -/

namespace Flow

/-- The local `x` has another value, or its first. -/
def give (f : Flow) (x : LocalId) (now : Now) : Flow :=
  { f with now := f.now.put x now ⟨unset, unset⟩ }

theorem give_at (f : Flow) (x : LocalId) (now : Now) (k : FlowKey) :
    (f.give x now).at_ k = match k with
      | .empty y => if y = x then now.empty else f.at_ (.empty y)
      | .held y => if y = x then now.held else f.at_ (.held y)
      | k => f.at_ k := by
  cases k with
  | empty y | held y => simp only [at_, local_, give, Array.getD_put]; split <;> rfl
  | _ => rfl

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

/-- A test has shown `what` of the path `p`. -/
def show_ (f : Flow) (p : Path) (what : Known (Option Shown)) : Flow :=
  let f := f.forget (· == p)
  { f with shown := { path := p, what } :: f.shown }

theorem show_at (f : Flow) (p : Path) (what : Known (Option Shown)) (k : FlowKey) :
    (f.show_ p what).at_ k = match k with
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

end Flow

/-! ## In the state -/

def St.declare (s : St) (l : Local) (now : Now) : St :=
  match s with
  | { slots, locals, names, flow, exits, reports } =>
    let x := locals.size
    { slots, exits, reports, locals := locals.push l, flow := flow.give x now
      names := names.insert l.decl.name (x :: names.getD l.decl.name []) }

/-- Changes the flow, which nobody else has meanwhile. -/
@[inline] def St.mapFlow (s : St) (f : Flow → Flow) : St :=
  s.withFlow (f s.flow)

theorem St.declare_local (s : St) (l : Local) (now : Now) (y : LocalId) :
    (s.declare l now).local y = if y = s.locals.size then l else s.local y := by
  unfold St.local St.declare
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

namespace Step

/-- `m` where the names of now mean what they do, and again behind it: a block. -/
def scope (m : Step) : Step where
  run v s := let names := s.names; { m.run v s with names }

/-- What a value is known to be when a local has it. That it is part of a constant, says nothing of the
local (§3.5.5 point 1), and of a value that has an error nothing is known. -/
def heldOf (s : St) (n : UInt32) : Known Trace :=
  match (s.slot n).got with
  | .no r => .error r
  | .made ⟨.val _ f _, .builtin .bareCallable, _⟩ =>
    (s.slot n).trace.map fun t => { t with const := false, sig := (some f).filter (· matches .func ..) <|> t.sig }
  | _ => (s.slot n).trace.map ({ · with const := false })

/-- A local that gets its value from the node `n`. That of a constant can be known. -/
def localOf (d : LocalDecl) (n : UInt32) (t : Known View) (alias : Known (Option Front.Named)) (s : St) : Local :=
  { decl := d, type := t, constant := if d.kind = .const then (s.slot n).worth else .error (.syntax d.node), alias }

/-- `var x = e`, where `m` works out `e` at the node `n`. `alias` is the type that `x` stands for from
here on, if it is one (§2.3.7). -/
def declare (d : LocalDecl) (n : UInt32) (t : Judge St View) (m : Step)
    (alias : Judge St (Option Front.Named) := pure none) : Step :=
  m.seq {
    run := fun v s =>
      let (t, ds) := t.run v s
      let (a, es) := alias.run v s
      (s.declare (localOf d n t a s) { empty := .ok false, held := heldOf s n }).say (ds ++ es) }

/-- Whether the value of `n` is known now, and which it is. -/
def truth (s : St) (n : UInt32) : Known (Option Bool) := (s.slot n).worth.map Worth.bool?

/-- The two paths of a condition and what each adds to the flow. -/
@[inline] def _root_.Check.St.forks (s : St) (yes no : Way) (a b : Known Bool) (f g : Flow → Flow) : St :=
  ((s.way yes a f).way no b g).mapFlow (·.only (.ok false))

/-- The flow parts by the value of `n`, a `bool`. One that is known now leaves only one way
(§3.7.1 point 5). -/
def split (n : UInt32) (yes no : Way) : Step where
  run _ s :=
    let k := truth s n
    s.forks yes no (k.map (· != some false)) (k.map (· != some true)) id id

end Step

end Check
