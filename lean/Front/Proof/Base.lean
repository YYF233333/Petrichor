import Front.Resolve

/-
The base of a class is found without any question about that base, so
`class X extends Inner` with `Inner` in `X` is no circle (§2.3).
-/

namespace Front
open Types

/-- `w` answers as `v` does, but maybe for the base of `c`. -/
structure SameBut (c : DeclId) (v w : DeclView) : Prop where
  facts : v.fact = w.fact
  items : ∀ i, i ≠ .base c → v.item i = w.item i

variable {c : DeclId} {v w : DeclView}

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
  simp only [s.decl, s.substAt, s.items (.alias m u) (by simp)]

theorem hostMeaning (s : SameBut c v w) (f : Find) (h : HostRef) (n : NameId) :
    v.hostMeaning f h n = w.hostMeaning f h n := by
  simp only [DeclView.hostMeaning, DeclView.builtinName, s.facts, s.name]

theorem inherited (s : SameBut c v w) (f : Find) (n : NameId) (k : Nat) : ∀ d as,
    v.inherited (some c) f n k d as = w.inherited (some c) f n k d as := by
  induction k with
  | zero => intro d as; rfl
  | succ k ih =>
    intro d as
    unfold DeclView.inherited
    split
    · rfl
    · rename_i ne
      have : v.item (.base d) = w.item (.base d) := s.items _ (by simpa using fun e => ne (by rw [e]))
      simp only [this, s.decl, s.substAt, s.ownMeaning, s.hostMeaning, ih]

theorem walkBound (s : SameBut c v w) : v.walkBound = w.walkBound := by simp [DeclView.walkBound, s.facts]

theorem classMeaning (s : SameBut c v w) (f : Find) (d : DeclId) (as : List Ty) (n : NameId) :
    v.classMeaning (some c) f d as n = w.classMeaning (some c) f d as n := by
  simp only [DeclView.classMeaning, s.ownMeaning, s.inherited, s.walkBound]

theorem aroundMeaning (s : SameBut c v w) (n : NameId) (ds : List DeclId) : ∀ f,
    v.aroundMeaning (some c) f n ds = w.aroundMeaning (some c) f n ds := by
  induction ds with
  | nil => intro f; rfl
  | cons d ds ih =>
    intro f
    simp only [DeclView.aroundMeaning, DeclView.levelMeaning, s.decl, s.scopeArgs, s.classMeaning, ih]

theorem classNamed (s : SameBut c v w) (r : ClassRef) : v.classNamed r = w.classNamed r := by
  simp only [DeclView.classNamed, s.decl]

theorem globalMeaning (s : SameBut c v w) (f : Find) (n : NameId) : v.globalMeaning f n = w.globalMeaning f n := by
  unfold DeclView.globalMeaning
  rw [s.facts]
  congr 1
  funext g
  cases g <;> simp only [s.classNamed, s.name]

theorem meaning (s : SameBut c v w) (sc : Scope) (u : sc.under = some c) (f : Find) (n : NameId) :
    v.meaning sc f n = w.meaning sc f n := by
  simp only [DeclView.meaning, u, s.around, s.aroundMeaning, s.globalMeaning, s.facts]

theorem chain (s : SameBut c v w) (k : Nat) : ∀ d, v.chain (some c) k d = w.chain (some c) k d := by
  induction k with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    unfold DeclView.chain
    rw [s.decl]
    split
    · rfl
    · rename_i ne
      have : v.item (.base d) = w.item (.base d) := s.items _ (by
        intro e
        simp only [Item.base.injEq] at e
        simp [e] at ne)
      simp only [this, ih]

theorem hidden (s : SameBut c v w) (ds : List DeclId) : v.hidden (some c) ds = w.hidden (some c) ds := by
  simp only [DeclView.hidden, s.chain, s.walkBound, s.decl]

theorem nowhere (s : SameBut c v w) (sc : Scope) (u : sc.under = some c) : v.nowhere sc = w.nowhere sc := by
  simp only [DeclView.nowhere, u, s.hidden, s.around, s.facts]

theorem put (s : SameBut c v w) (a : UInt32) (x : Named) (as : List Ty) : v.put a x as = w.put a x as := by
  have scene : v.hier.scene = w.hier.scene := by simp [Hier.scene, DeclView.hier, s.name]
  simp only [DeclView.put, s.arity, s.decl, scene]

theorem takesArgs (s : SameBut c v w) (x : Named) : v.takesArgs x = w.takesArgs x := by
  cases x <;> simp [DeclView.takesArgs, s.arity]

theorem whole (s : SameBut c v w) (void : Bool) (a : UInt32) (x : Named) : v.whole void a x = w.whole void a x := by
  simp only [DeclView.whole, s.put]

theorem memberOf (s : SameBut c v w) (sc : Scope) (u : sc.under = some c) (f : Find) (a : UInt32) (x : Named)
    (n : NameId) : v.memberOf sc f a x n = w.memberOf sc f a x n := by
  simp only [DeclView.memberOf, DeclView.typeMeaning, u, s.whole, s.decl, s.classMeaning, s.hostMeaning, s.hidden]

mutual

theorem resolve (s : SameBut c v w) (sc : Scope) (u : sc.under = some c) (f : Find) :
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

theorem types (s : SameBut c v w) (sc : Scope) (u : sc.under = some c) (void : Bool) :
    (ts : List Written) → v.types sc void ts = w.types sc void ts
  | [] => by unfold DeclView.types; rfl
  | t :: ts => by unfold DeclView.types; simp only [s.resolve sc u .types t, s.whole, s.types sc u void ts]

end

end SameBut

/-- Working out the base of `c`, and an alias on the way to it, comes out the same
whatever stands for that base meanwhile. -/
theorem base_first (s : SameBut c v w) (t : Option Written) (k : DeclId) (init : Written) :
    v.solveBase c t = w.solveBase c t ∧ v.solveAlias k (some c) init = w.solveAlias k (some c) init := by
  constructor
  · cases t with
    | none => simp only [DeclView.solveBase, s.name]
    | some t => simp only [DeclView.solveBase, DeclView.typeAt, s.resolve { decl := c, under := some c } rfl, s.whole, s.decl]
  · simp only [DeclView.solveAlias, s.resolve { decl := k, under := some c } rfl]

end Front
