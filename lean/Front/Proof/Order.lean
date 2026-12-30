module

public import Front.Input
import all Types.Dec.Meet
import all Front.Decls
import all Front.Resolve
import all Front.Input

public section

/-
What a header call gives does not depend on an item that the order of work keeps
from it (`header_order`). Of the base of a class not even on that base, so
`class X extends Inner` with `Inner` in `X` is no circle (§2.3, `base_first`).
That a call does not ask for more than it needs shows only when it runs
(`front-test`).
-/

namespace Front
open Types Syntax

/-- `w` answers as `v` does to what names are looked up with, but maybe for the
base of `c`. -/
structure SameBut (c : Option DeclId) (v w : DeclView) : Prop where
  facts : v.fact = w.fact
  alias : ∀ k u, v.item (.alias k u) = w.item (.alias k u)
  base : ∀ d, c ≠ some d → v.item (.base d) = w.item (.base d)

variable {c u : Option DeclId} {v w : DeclView}

namespace SameBut

theorem decl (s : SameBut c v w) (d : DeclId) : v.decl? d = w.decl? d := by
  simp [DeclView.decl?, s.facts]

theorem name (s : SameBut c v w) (t : String) : v.name t = w.name t := by simp [DeclView.name, s.facts]

theorem around (s : SameBut c v w) (d : DeclId) : v.around d = w.around d := by
  generalize h : d.path.toNat = n
  induction n using Nat.strongRecOn generalizing d with
  | _ n ih =>
    rw [DeclView.around, DeclView.around, s.decl]
    split
    · split
      · rename_i lt
        rw [ih _ (h ▸ UInt32.lt_iff_toNat_lt.mp lt) _ rfl]
      · rfl
    · rfl

theorem arity (s : SameBut c v w) (d : DeclId) : v.arity d = w.arity d := by simp [DeclView.arity, s.decl]

theorem scopeArgs (s : SameBut c v w) (d : DeclId) : v.scopeArgs d = w.scopeArgs d := by
  simp [DeclView.scopeArgs, s.around, s.arity]

theorem substAt (s : SameBut c v w) (d : DeclId) (as : List Ty) : v.substAt d as = w.substAt d as := by
  simp [DeclView.substAt, s.around, s.arity]

theorem ownMeaning (s : SameBut c v w) (u : Option DeclId) (f : Find) (d : DeclId) (as : List Ty) (n : NameId) :
    v.ownMeaning u f d as n = w.ownMeaning u f d as n := by
  unfold DeclView.ownMeaning
  rw [s.facts]
  congr 1
  funext m
  simp only [s.decl, s.substAt, s.alias m u]

theorem hostMeaning (s : SameBut c v w) (f : Find) (h : HostRef) (n : NameId) :
    v.hostMeaning f h n = w.hostMeaning f h n := by
  simp only [DeclView.hostMeaning, s.facts]

theorem inherited (s : SameBut c v w) (hu : c = none ∨ u = c) (f : Find) (n : NameId) (k : Nat) : ∀ d as seen,
    v.inherited u f n k d as seen = w.inherited u f n k d as seen := by
  induction k with
  | zero => intro d as seen; rfl
  | succ k ih =>
    intro d as seen
    unfold DeclView.inherited
    split
    · rfl
    · rename_i ne
      have : v.item (.base d) = w.item (.base d) := s.base d (by rcases hu with rfl | rfl <;> simp_all)
      simp only [this, s.decl, s.substAt, s.ownMeaning, s.hostMeaning, ih]

theorem walkBound (s : SameBut c v w) : v.walkBound = w.walkBound := by simp [DeclView.walkBound, s.facts]

theorem classMeaning (s : SameBut c v w) (hu : c = none ∨ u = c) (f : Find) (d : DeclId) (as : List Ty)
    (n : NameId) : v.classMeaning u f d as n = w.classMeaning u f d as n := by
  simp only [DeclView.classMeaning, s.ownMeaning, s.inherited hu, s.walkBound]

theorem aroundMeaning (s : SameBut c v w) (hu : c = none ∨ u = c) (n : NameId) (ds : List DeclId) : ∀ f,
    v.aroundMeaning u f n ds = w.aroundMeaning u f n ds := by
  induction ds with
  | nil => intro f; rfl
  | cons d ds ih =>
    intro f
    simp only [DeclView.aroundMeaning, DeclView.levelMeaning, s.decl, s.scopeArgs, s.classMeaning hu, ih]

theorem classNamed (s : SameBut c v w) (r : ClassRef) : v.classNamed r = w.classNamed r := by
  simp only [DeclView.classNamed, s.decl]

theorem globalMeaning (s : SameBut c v w) (f : Find) (n : NameId) : v.globalMeaning f n = w.globalMeaning f n := by
  unfold DeclView.globalMeaning
  rw [s.facts]
  congr 1
  funext g
  cases g <;> simp only [s.classNamed]

theorem meaning (s : SameBut c v w) (sc : Scope) (u : c = none ∨ sc.under = c) (f : Find) (n : NameId) :
    v.meaning sc f n = w.meaning sc f n := by
  simp only [DeclView.meaning, s.around, s.aroundMeaning u, s.globalMeaning]

theorem chain (s : SameBut c v w) (hu : c = none ∨ u = c) (k : Nat) : ∀ d, v.chain u k d = w.chain u k d := by
  induction k with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    unfold DeclView.chain
    rw [s.decl]
    split
    · rfl
    · rename_i ne
      have : v.item (.base d) = w.item (.base d) := s.base d (by rcases hu with rfl | rfl <;> simp_all)
      simp only [this, ih]

theorem hidden (s : SameBut c v w) (hu : c = none ∨ u = c) (ds : List DeclId) : v.hidden u ds = w.hidden u ds := by
  simp only [DeclView.hidden, s.chain hu, s.walkBound, s.decl]

theorem nowhere (s : SameBut c v w) (sc : Scope) (u : c = none ∨ sc.under = c) : v.nowhere sc = w.nowhere sc := by
  simp only [DeclView.nowhere, s.hidden u, s.around, s.facts]

theorem put (s : SameBut c v w) (a : UInt32) (x : Named) (as : List Ty) : v.put a x as = w.put a x as := by
  have scene : v.hier.scene = w.hier.scene := by simp [Hier.scene, DeclView.hier, s.name]
  simp only [DeclView.put, s.arity, s.decl, scene]

theorem takesArgs (s : SameBut c v w) (x : Named) : v.takesArgs x = w.takesArgs x := by
  cases x <;> simp [DeclView.takesArgs, s.arity]

theorem whole (s : SameBut c v w) (void : Bool) (a : UInt32) (x : Named) : v.whole void a x = w.whole void a x := by
  simp only [DeclView.whole, s.put]

theorem memberOf (s : SameBut c v w) (sc : Scope) (u : c = none ∨ sc.under = c) (f : Find) (a : UInt32) (x : Named)
    (n : NameId) : v.memberOf sc f a x n = w.memberOf sc f a x n := by
  simp only [DeclView.memberOf, DeclView.typeMeaning, s.whole, s.decl, s.classMeaning u, s.hostMeaning, s.hidden u, s.facts]

mutual

theorem resolve (s : SameBut c v w) (sc : Scope) (u : c = none ∨ sc.under = c) (f : Find) :
    (t : Written) → v.resolve sc f t = w.resolve sc f t
  | .name a n => by unfold DeclView.resolve; simp only [s.meaning sc u, s.nowhere sc u]
  | .preload a p => by unfold DeclView.resolve; simp only [s.facts, s.classNamed]
  | .member a t n => by unfold DeclView.resolve; simp only [s.resolve sc u f t, s.memberOf sc u]
  | .apply a t ts => by
    unfold DeclView.resolve; simp only [s.resolve sc u f t, s.takesArgs, s.put, s.types sc u _ ts]
  | .option a t => by unfold DeclView.resolve; simp only [s.resolve sc u f t, s.whole]
  | .func a async req opt none none => by
    unfold DeclView.resolve; simp only [s.types sc u _ req, s.types sc u _ opt]
  | .func a async req opt (some r) none => by
    unfold DeclView.resolve; simp only [s.types sc u _ req, s.types sc u _ opt, s.resolve sc u .types r, s.whole]
  | .func a async req opt none (some t) => by
    unfold DeclView.resolve; simp only [s.types sc u _ req, s.types sc u _ opt, s.resolve sc u .types t, s.whole]
  | .func a async req opt (some r) (some t) => by
    unfold DeclView.resolve
    simp only [s.types sc u _ req, s.types sc u _ opt, s.resolve sc u .types r, s.resolve sc u .types t, s.whole]
  | .value a => by unfold DeclView.resolve; rfl
  | .hole a => by unfold DeclView.resolve; rfl

theorem types (s : SameBut c v w) (sc : Scope) (u : c = none ∨ sc.under = c) (void : Bool) :
    (ts : List Written) → v.types sc void ts = w.types sc void ts
  | [] => by unfold DeclView.types; rfl
  | t :: ts => by unfold DeclView.types; simp only [s.resolve sc u .types t, s.whole, s.types sc u void ts]

end

theorem typeAt (s : SameBut c v w) (sc : Scope) (u : c = none ∨ sc.under = c) (void : Bool) (t : Written) :
    v.typeAt sc void t = w.typeAt sc void t := by simp only [DeclView.typeAt, s.resolve sc u, s.whole]

theorem partAt (s : SameBut none v w) (d : DeclId) (p : Part) (t : Written) : v.partAt d p t = w.partAt d p t := by
  have rest : v.isRest d p = w.isRest d p := by cases p <;> simp only [DeclView.isRest, s.decl]
  simp only [DeclView.partAt, s.typeAt { decl := d } (.inl rfl), rest]

theorem solveAlias (s : SameBut c v w) (u : Option DeclId) (hu : c = none ∨ u = c) (k : DeclId) (t : Written) :
    v.solveAlias k u t = w.solveAlias k u t := by
  simp only [DeclView.solveAlias, s.resolve { decl := k, under := u } hu]

theorem solveBase (s : SameBut c v w) (d : DeclId) (hu : c = none ∨ some d = c) (t : Option Written) :
    v.solveBase d t = w.solveBase d t := by
  cases t with
  | none => rfl
  | some t => simp only [DeclView.solveBase, s.typeAt { decl := d, under := some d } hu, s.decl]

end SameBut

/-- Working out the base of `c`, and an alias on the way to it, comes out the same
whatever stands for that base meanwhile. -/
theorem base_first {c : DeclId} (s : SameBut (some c) v w) (t : Option Written) (k : DeclId) (init : Written) :
    v.solveBase c t = w.solveBase c t ∧ v.solveAlias k (some c) init = w.solveAlias k (some c) init :=
  ⟨s.solveBase c (.inr rfl) t, s.solveAlias _ (.inr rfl) k init⟩

theorem solveIfaces_same (s : SameBut none v w) (d : DeclId) (ts : List Written) :
    v.solveIfaces d ts = w.solveIfaces d ts := by
  simp only [DeclView.solveIfaces, s.typeAt { decl := d } (.inl rfl)]

theorem solveParams_same (s : SameBut none v w) (d : DeclId) (ts : List (List Written)) :
    v.solveParams d ts = w.solveParams d ts := by
  have : v.solveBound d = w.solveBound d := by
    funext b t
    simp only [DeclView.solveBound, s.resolve { decl := d } (.inl rfl), s.whole]
  simp only [DeclView.solveParams, this]

/-- Two views that agree on what `i` may ask for give the same answer to `i`. -/
theorem header_order : HeaderOrderGoal := by
  intro v w i src facts items
  have one (j : Item) (hj : v.stratum j = 1) (hi : v.stratum i ≠ 1 ∨ v.asksAlike i j = true) : v.item j = w.item j := by
    refine items j ?_
    have : 1 ≤ v.stratum i := by cases i <;> simp only [DeclView.stratum] <;> first | omega | (split <;> omega)
    simp only [DeclView.mayAsk, hj, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    rcases hi with hi | hi
    · left; omega
    · by_cases e : v.stratum i = 1
      · exact .inr ⟨e.symm, hi⟩
      · left; omega
  have names (hi : v.stratum i ≠ 1 ∨ ∀ j, v.stratum j = 1 → v.asksAlike i j = true) : SameBut none v w :=
    { facts
      alias := fun k u => one _ rfl (hi.imp_right (· _ rfl))
      base := fun d _ => one _ rfl (hi.imp_right (· _ rfl)) }
  have cls_ (c : DeclId) (ts : List Written) (i_ : i = .cls c) : v.solveCls c ts = w.solveCls c ts := by
    subst i_
    have s := names (.inl (by simp [DeclView.stratum]))
    have c' (d : DeclId) : v.item (.cls d) = w.item (.cls d) := items _ (by simp [DeclView.mayAsk, DeclView.stratum, DeclView.asksAlike])
    have i' (d : DeclId) : v.item (.iface d) = w.item (.iface d) := items _ (by simp [DeclView.mayAsk, DeclView.stratum, DeclView.asksAlike])
    have depth (r : ClassRef) : v.classDepth r = w.classDepth r := by
      cases r <;> simp only [DeclView.classDepth, c', s.decl, facts]
    simp only [DeclView.solveCls, solveIfaces_same s, s.base c (by simp), depth,
      DeclView.classFault, DeclView.ifacesFault, DeclView.depthOver, DeclView.ifaceDepth, c', i', s.decl]
  have iface_ (c : DeclId) (ts : List Written) (i_ : i = .iface c) : v.solveIface c ts = w.solveIface c ts := by
    subst i_
    have s := names (.inl (by simp [DeclView.stratum]))
    have i' (d : DeclId) : v.item (.iface d) = w.item (.iface d) := items _ (by simp [DeclView.mayAsk, DeclView.stratum, DeclView.asksAlike])
    simp only [DeclView.solveIface, solveIfaces_same s, DeclView.ifacesFault, DeclView.depthOver, DeclView.ifaceDepth, i']
  have alike (h : ∀ j, v.stratum j = 1 → v.asksAlike i j = true) := names (.inr h)
  have first (j : Item) (hj : v.stratum j = 1) : (∃ k u, j = .alias k u) ∨ ∃ d, j = .base d := by
    cases j <;> simp [DeclView.stratum] at hj ⊢
    split at hj <;> cases hj
  cases i with
  | alias k u =>
    have s := alike fun j hj => by rcases first j hj with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    simp only [DeclView.header?, s.solveAlias u (.inl rfl)]
  | base d =>
    have s := alike fun j hj => by rcases first j hj with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    simp only [DeclView.header?, s.solveBase d (.inl rfl)]
  | params d =>
    have s := names (.inl (by simp [DeclView.stratum]))
    simp only [DeclView.header?, solveParams_same s]
  | cls c => simp only [DeclView.header?, cls_ c _ rfl]
  | iface c => simp only [DeclView.header?, iface_ c _ rfl]
  | type d p =>
    have s := names (.inl (by simp only [DeclView.stratum]; split <;> omega))
    cases src <;> simp only [DeclView.header?, DeclView.solveType, s.partAt]
  | _ => rfl

end Front
