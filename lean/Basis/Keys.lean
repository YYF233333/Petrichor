import Basis.Form

namespace Basis.Keys

/-- §4.4.3.1. Marks describe constructors and normalized leaves for same-key
comparison. Each dictionary entry has one index for its key (false) and value (true). -/
structure Graph (N M : Type) where
  mark : N → M
  arity : N → Nat
  child : (x : N) → Fin (arity x) → N
  size : N → Nat
  entry : (x : N) → Fin (size x) → Bool → N

variable {N M : Type} (g : Graph N M)

def Fits (agree K R : N → N → Prop) : Prop :=
  ∀ x y, R x y →
    agree x y ∧
    (∃ h : g.arity x = g.arity y, ∀ i, R (g.child x i) (g.child y (i.cast h))) ∧
    ∃ (f : Fin (g.size x) → Fin (g.size y)) (b : Fin (g.size y) → Fin (g.size x)),
      (∀ i, b (f i) = i) ∧ (∀ j, f (b j) = j) ∧
      ∀ i, K (g.entry x i false) (g.entry y (f i) false) ∧
           R (g.entry x i true) (g.entry y (f i) true)

def Marked (x y : N) : Prop := g.mark x = g.mark y

def Same (x y : N) : Prop := ∃ R, Fits g (Marked g) R R ∧ R x y

theorem largest : Fits g (Marked g) (Same g) (Same g) := by
  rintro x y ⟨R, ok, xy⟩
  obtain ⟨m, ⟨h, c⟩, f, b, l, r, e⟩ := ok x y xy
  exact ⟨m, ⟨h, fun i => ⟨R, ok, c i⟩⟩, f, b, l, r,
    fun i => ⟨⟨R, ok, (e i).1⟩, ⟨R, ok, (e i).2⟩⟩⟩

/-- For ==, the local test can reject even a leaf paired with itself (NAN).
Dictionary keys always use the independently computed same-key relation. -/
def Equal (agree : N → N → Prop) (x y : N) : Prop :=
  ∃ R, Fits g agree (Same g) R ∧ R x y

theorem value_largest (agree : N → N → Prop) : Fits g agree (Same g) (Equal g agree) := by
  rintro x y ⟨R, ok, xy⟩
  obtain ⟨m, ⟨h, c⟩, f, b, l, r, e⟩ := ok x y xy
  exact ⟨m, ⟨h, fun i => ⟨R, ok, c i⟩⟩, f, b, l, r,
    fun i => ⟨(e i).1, ⟨R, ok, (e i).2⟩⟩⟩

theorem equivalence : Equivalence (Same g) where
  refl x := by
    refine ⟨Eq, ?_, rfl⟩
    rintro a _ rfl
    exact ⟨rfl, ⟨rfl, fun _ => rfl⟩, id, id, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  symm {x y} xy := by
    refine ⟨fun a b => Same g b a, ?_, xy⟩
    intro a b ba
    obtain ⟨m, ⟨h, c⟩, f, t, l, r, e⟩ := largest g b a ba
    refine ⟨Eq.symm m, ⟨h.symm, fun i => ?_⟩, t, f, r, l, fun i => ?_⟩
    · simpa using c (i.cast h.symm)
    · simpa [r] using e (t i)
  trans {x y z} xy yz := by
    refine ⟨fun a c => ∃ b, Same g a b ∧ Same g b c, ?_, y, xy, yz⟩
    rintro a c ⟨b, ab, bc⟩
    obtain ⟨m, ⟨h, p⟩, f, t, l, r, e⟩ := largest g a b ab
    obtain ⟨n, ⟨j, q⟩, u, v, s, w, d⟩ := largest g b c bc
    exact ⟨Eq.trans m n, ⟨h.trans j, fun i => ⟨_, p i, q _⟩⟩, u ∘ f, t ∘ v,
      fun i => by simp [s, l], fun i => by simp [r, w],
      fun i => ⟨⟨_, (e i).1, (d _).1⟩, ⟨_, (e i).2, (d _).2⟩⟩⟩

/-- At true, a dictionary whose only key is false and whose value is itself. -/
def loop : Graph Bool Bool where
  mark := id
  arity _ := 0
  child _ i := Fin.elim0 i
  size x := if x then 1 else 0
  entry _ _ k := k

theorem loop_met : Equivalence (Same loop) := equivalence loop
met equivalence by loop_met
theorem largest_met : Fits loop (Marked loop) (Same loop) (Same loop) := largest loop
met largest by largest_met
theorem value_met : Fits loop (· && ·) (Same loop) (Equal loop (· && ·)) :=
  value_largest loop (· && ·)
met value_largest by value_met

/-- When a table skips every other hash, even a table of one entry must find it. -/
theorem same_hash (same : N → N → Prop) (hash : N → UInt64) (found : N → N → Prop)
    (complete : ∀ a b, same a b → found a b)
    (skips : ∀ a b, hash a ≠ hash b → ¬ found a b) (a b : N) (h : same a b) :
    hash a = hash b :=
  Decidable.byContradiction fun ne => skips a b ne (complete a b h)

theorem hash_met : (0 : UInt64) = 0 :=
  same_hash (Same loop) (fun _ => 0) (Same loop) (fun _ _ => id)
    (fun _ _ ne => absurd rfl ne) true true ((equivalence loop).refl _)
met same_hash by hash_met

end Basis.Keys
