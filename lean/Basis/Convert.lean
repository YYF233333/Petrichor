import Types.Dec.Conv
import Types.Proof.Dec.Conv
import Basis.Engine
import Basis.Upcast

/-
03 §3.1.1: which assignments convert, and what they make of a value.

Between two of the engine's own types the rule is GDScript's (principle A1.2),
unless an assignment makes one value of two or another container (principle
A4.1), and the exceptions from that are choices. GDScript has no `T?`, `Result`
and `Settled`. There a conversion is allowed where the rules around it leave it
one meaning (principle A2.3): a function that does the same for every type, as
generic code has to (principle A6.1), and keeps two values apart.
-/

namespace Basis
open Types (Builtin Hier Env Ty Origin Conv Has ConvKind)

/-! ## Between two of the engine's types -/

/-- A `bool` is written `true` or `false`. For every other type each literal counts: one that GDScript does not take
there has no answer. -/
def Lit.For : Builtin → Lit → Prop
  | .bool, .truth _ => True
  | .bool, _ => False
  | _, _ => True

def Assigns (gives : Question → String) (s t : Builtin) : Prop := gives (.takes s t) = "compiles"

/-- Two values of `s` that differ are the same as a `t`. -/
def MakesOne (gives : Question → String) (s t : Builtin) : Prop :=
  ∃ a b : Lit, a.For s ∧ b.For s ∧ gives (.loses s t a b) = "true"

/-- What is assigned is an array, and what comes out is another one. -/
def Renews (gives : Question → String) (s t : Builtin) : Prop :=
  s ∈ Builtin.bareArray :: packed ∧ ∃ a, gives (.copies s t a) = "true"

theorem assigns_iff {gives} (h : Takes gives) {s t : Builtin} (ne : s ≠ t) : Assigns gives s t ↔ (s, t) ∈ accepted := by
  have a : gives (.takes s t) = takesAnswer (s, t) := h.says (s, t) (mem_pairs s t)
  unfold Assigns
  rw [a, takesAnswer]
  by_cases m : (s, t) ∈ accepted <;> simp [m, ne]

/-- An exception from principle A4.1 is one that GDScript has too. -/
def Exception (gives : Question → String) (excused : Pair → Bool) : Prop :=
  ∀ p, excused p = true → Assigns gives p.1 p.2 ∧ MakesOne gives p.1 p.2

theorem makes_one {gives} (h : Loses gives) {p : Pair} (m : p ∈ losses.map (·.types)) (nb : p.1 ≠ .bool) : MakesOne gives p.1 p.2 := by
  obtain ⟨l, ml, rfl⟩ := List.mem_map.mp m
  have any (a : Lit) : a.For l.types.1 := by
    revert nb; generalize l.types.1 = s; intro nb
    cases s <;> first | exact absurd rfl nb | trivial
  exact ⟨l.a, l.b, any _, any _, h.says l ml⟩

theorem exceptions {gives} (t : Takes gives) (l : Loses gives) {ps : List Pair}
    (h : ∀ p ∈ ps, p.1 ≠ p.2 ∧ p ∈ accepted ∧ p ∈ losses.map (·.types) ∧ p.1 ≠ .bool) : Exception gives (ps.contains ·) := fun p m =>
  have m := List.contains_iff_mem.mp m
  ⟨(assigns_iff t (h p m).1).mpr (h p m).2.1, makes_one l (h p m).2.2.1 (h p m).2.2.2⟩

theorem no_exceptions {gives} : Exception gives fun _ => false := fun _ h => nomatch h

def wholes : List Pair := [(.int, .float), (.vector2i, .vector2), (.vector3i, .vector3), (.vector4i, .vector4), (.rect2i, .rect2)]
def paths : List Pair := [(.string, .nodePath), (.nodePath, .string)]

/-- An assignment as a program, whose types have the same names in both languages. -/
def assignment (p : Pair) : String := "func f(a: " ++ gd p.1 ++ ") -> " ++ gd p.2 ++ ":\n\treturn a\n"

def rounds {gives} (t : Takes gives) (l : Loses gives) : Choice Pair Bool (Exception gives) where
  what := "A whole number goes to the nearest number with a fraction by itself."
  reopen := "a project loses a number above 2^53, or a position above 2^24, and does not see why"
  taken := (wholes.contains ·)
  other := fun _ => false
  taken_meets := exceptions t l (by decide)
  other_meets := no_exceptions
  source := assignment
  example_ := (.int, .float)
  apart := by decide
  bears := [`Basis.tableRule, `Basis.assignRule]

def tidies {gives} (t : Takes gives) (l : Loses gives) : Choice Pair Bool (Exception gives) where
  what := "A String goes to a NodePath by itself, and back. Two spellings of one path become one, and what is no path becomes the empty one. Two paths of other names become one text, and the text leads back to one of them only. The owner takes it because it is common and seldom does harm."
  reopen := "a project finds nothing at a path that it wrote wrong, or takes one path for another, and sees no error"
  taken := (paths.contains ·)
  other := fun _ => false
  taken_meets := exceptions t l (by decide)
  other_meets := no_exceptions
  source := assignment
  example_ := (.string, .nodePath)
  apart := by decide
  bears := [`Basis.tableRule, `Basis.assignRule]

/-- Nothing is lost by these. The engine means to take them away (godot#40336, godot#112695), and by principle A1.3 no rule rests on what is
about to change. -/
def truths : List Pair := [(.bool, .int), (.bool, .float)]

/-- What is taken loses nothing (principle A4.1). -/
def LosesNothing (gives : Question → String) (take : Pair → Bool) : Prop :=
  ∀ p, take p = true → Assigns gives p.1 p.2 ∧ ¬ (MakesOne gives p.1 p.2 ∨ Renews gives p.1 p.2)

theorem bool_kept {gives} (h : BoolKept gives) {t : Builtin} (m : t = .int ∨ t = .float) : ¬ (MakesOne gives .bool t ∨ Renews gives .bool t) := by
  rintro (⟨a, b, fa, fb, e⟩ | ⟨m, _⟩)
  · cases a <;> first | exact fa.elim | skip
    cases b <;> first | exact fb.elim | skip
    rename_i a b
    have := h.says (t, a, b) (by rcases m with rfl | rfl <;> cases a <;> cases b <;> decide)
    simp only at this
    rw [this] at e
    exact absurd e (by decide)
  · exact absurd m (by decide)

def truthsApart {gives} (t : Takes gives) (b : BoolKept gives) : Choice Pair Bool (LosesNothing gives) where
  what := "A truth value goes to no number by itself: `int(b)` and `float(b)` say it. GDScript takes it, and nothing is lost. The owner refuses it, since Godot 5.0 is to take it away and it hides mistakes: in Godot XR Tools the third `true` of `player_body.move_and_collide(offset, true, true, true)` stands for `safe_margin: float` and makes 0.001 metres 1 metre. The price is an `int(...)` in some 348 places of 87 out of 1,629 projects, counted by the text, which a migration can write."
  reopen := "Godot settles on keeping this conversion, or a migration meets a form that it cannot repair"
  taken := fun _ => false
  other := (truths.contains ·)
  taken_meets := fun _ h => nomatch h
  other_meets p m := by
    have m : p = (.bool, .int) ∨ p = (.bool, .float) := by simpa [truths] using m
    rcases m with rfl | rfl
    · exact ⟨(assigns_iff t (by decide)).mpr (by decide), bool_kept b (.inl rfl)⟩
    · exact ⟨(assigns_iff t (by decide)).mpr (by decide), bool_kept b (.inr rfl)⟩
  source := assignment
  example_ := (.bool, .float)
  apart := by decide
  bears := [`Basis.tableRule, `Basis.assignRule]

/-- GDScript assigns it, and it loses nothing, or stands among the exceptions. Of truth values one that is not `true` for a pair says nothing. -/
def Rule (gives : Question → String) (excused truth : Pair → Bool) (s t : Builtin) : Prop :=
  Assigns gives s t ∧ ((s, t) ∈ truths → truth (s, t) = true) ∧ (MakesOne gives s t ∨ Renews gives s t → excused (s, t) = true)

/-- What the text takes. -/
def ours : List Pair := wholes ++ paths ++ kept

theorem ours_iff {H : Hier} {s t : Builtin} : Types.Widens H (.builtin s) (.builtin t) ↔ (s, t) ∈ ours := by
  constructor
  · intro h; cases h <;> decide
  · intro h
    simp only [ours, wholes, paths, kept, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor

/-- Each assignment of GDScript has its place: taken, or refused as one of a truth value or because something is lost. -/
theorem placed : ∀ p ∈ accepted, p ∈ ours ∨ p ∈ truths ∨ p ∉ wholes ++ paths ∧
    (p ∈ losses.map (·.types) ∧ p.1 ≠ .bool ∨ p ∈ renewals.map (·.1) ∧ p.1 ∈ Builtin.bareArray :: packed) := by
  decide +kernel

/-- **03 §3.1.1 item 2, between two of the engine's types**, is what GDScript does, principle A4.1 and the three choices. -/
theorem table_derived {gives} (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives)
    (keep : Kept gives) {H : Hier} {s t : Builtin} (ne : s ≠ t) :
    Types.Widens H (.builtin s) (.builtin t) ↔
      Rule gives (fun p => (rounds takes loses).taken p || (tidies takes loses).taken p) (truthsApart takes bools).taken s t := by
  have ex : ((rounds takes loses).taken (s, t) || (tidies takes loses).taken (s, t)) = true ↔ (s, t) ∈ wholes ++ paths := by
    simp [rounds, tidies]
  unfold Rule
  rw [ours_iff, assigns_iff takes ne, ex]
  constructor
  · intro h
    have sort : ∀ p ∈ ours, p ∈ accepted ∧ p ∉ truths ∧ (p ∈ wholes ++ paths ∨ p.1 ∉ Builtin.bareArray :: packed ∧ p ∈ kept) := by decide +kernel
    obtain ⟨a, n, e⟩ := sort (s, t) h
    refine ⟨a, fun m => absurd m n, fun r => ?_⟩
    rcases e with e | ⟨c, e⟩
    · exact e
    · rcases r with ⟨a, b, _, _, r⟩ | r
      · exact absurd r (keep.says (s, t) e a b)
      · exact absurd r.1 c
  · rintro ⟨a, n, r⟩
    rcases placed (s, t) a with h | m | ⟨e, h⟩
    · exact h
    · exact nomatch n m
    · rcases h with ⟨h, nb⟩ | ⟨h, c⟩
      · exact (e (r (.inl (makes_one loses h nb)))).elim
      · obtain ⟨x, m, e'⟩ := List.mem_map.mp h
        exact (e (r (.inr ⟨c, x.2, by have := copies.says x m; rw [e'] at this; exact this⟩))).elim

/-! ## Layers of `T?` -/

/-- `f` makes no two values one (principle A4.1). -/
def Apart {A B : Type} (f : A → B) : Prop := ∀ a b, f a = f b → a = b

/-- `A` under `n` layers of `?`. -/
def Opt : Nat → Type → Type
  | 0, A => A
  | n + 1, A => Option (Opt n A)

def Opt.map {A B : Type} (f : A → B) : (n : Nat) → Opt n A → Opt n B
  | 0, a => f a
  | n + 1, o => Option.map (Opt.map f n) o

/-- All `n` layers are there. -/
def full {A : Type} (a : A) : (n : Nat) → Opt n A
  | 0 => a
  | n + 1 => some (full a n)

/-- What `X ⇒ X??…` with `m` layers makes of a value, for every type `X`. -/
abbrev Wrap (m : Nat) := ∀ A : Type, A → Opt m A

/-- Generic code knows of `X` only that it is a type, so it does the same whatever `X` is (principle A6.1). -/
def Wrap.Same {m : Nat} (w : Wrap m) : Prop := ∀ (A B : Type) (f : A → B) (a : A), w B (f a) = Opt.map f m (w A a)

theorem map_const_or_full {A : Type} : (m : Nat) → (x : Opt m Unit) →
    (∀ a b : A, Opt.map (fun _ => a) m x = Opt.map (fun _ => b) m x) ∨ ∀ a : A, Opt.map (fun _ => a) m x = full a m
  | 0, _ => .inr fun _ => rfl
  | _ + 1, none => .inl fun _ _ => rfl
  | m + 1, some x => match map_const_or_full m x with
    | .inl h => .inl fun a b => congrArg some (h a b)
    | .inr h => .inr fun a => congrArg some (h a)

theorem full_of_bool {A : Type} : (m : Nat) → (x : Opt m Unit) → (∀ b : Bool, Opt.map (fun _ => b) m x = full b m) →
    ∀ a : A, Opt.map (fun _ => a) m x = full a m
  | 0, _, _ => fun _ => rfl
  | _ + 1, none, h => absurd (h true) (by simp [Opt.map, full])
  | m + 1, some x, h => fun a => congrArg some (full_of_bool m x (fun b => Option.some.inj (h b)) a)

/-- Of all functions, only one does the same for every type and keeps values apart: the new layers go around the value,
whatever layers it has of its own. So an empty `int?` becomes the `int??` that is `Some(None)`. -/
theorem wrap_unique {m : Nat} (w : Wrap m) (same : w.Same) (apart : ∀ A, Apart (w A)) (A : Type) (a : A) : w A a = full a m := by
  have at_ (B : Type) (b : B) : w B b = Opt.map (fun _ => b) m (w Unit ()) := same Unit B (fun _ => b) ()
  rcases map_const_or_full (A := Bool) m (w Unit ()) with h | h
  · exact absurd (apart Bool true false (by rw [at_, at_ Bool false]; exact h _ _)) (by decide)
  · rw [at_]; exact full_of_bool m _ h a

/-- And there is one. -/
theorem wrap_meets (m : Nat) : Wrap.Same (fun _ a => full a m : Wrap m) ∧ ∀ A, Apart (fun a : A => full a m) := by
  constructor
  · intro A B f a; induction m with
    | zero => rfl
    | succ m ih => exact congrArg some ih
  · intro A a b h; induction m with
    | zero => exact h
    | succ m ih => exact ih (Option.some.inj h)

theorem wrap_met : full (none : Option Int) 1 = some none := (wrap_unique (m := 1) _ (wrap_meets 1).1 (wrap_meets 1).2 _ _).symm
met wrap_unique by wrap_met

/-- What an assignment does inside of a layer that is there, for every conversion `A → B` of what is in it. -/
abbrev Inside := ∀ A B : Type, (A → B) → Option A → Option B

def Inside.Same (u : Inside) : Prop := ∀ (A A' B B' : Type) (f : A → B) (f' : A' → B') (g : A → A') (h : B → B'),
  (∀ a, h (f a) = f' (g a)) → ∀ o, (u A B f o).map h = u A' B' f' (o.map g)

/-- The layer stays and what is in it is converted. -/
theorem inside_unique (u : Inside) (same : u.Same) (apart : ∀ A : Type, Apart (u A A id)) (A B : Type) (f : A → B) (o : Option A) :
    u A B f o = o.map f := by
  cases o with
  | none =>
    have h := same Empty A Empty B id f nofun nofun nofun none
    cases e : u Empty Empty id none with
    | none => rw [e] at h; exact h.symm
    | some x => exact x.elim
  | some a =>
    have at_ (A B : Type) (f : A → B) (a : A) : u A B f (some a) = (u Unit Unit id (some ())).map fun _ => f a :=
      (same Unit A Unit B id f (fun _ => a) (fun _ => f a) (fun _ => rfl) (some ())).symm
    cases h : u Unit Unit id (some ()) with
    | none => exact absurd (apart Bool (some true) (some false) (by rw [at_ Bool, at_ Bool Bool id false, h]; rfl)) (by decide)
    | some x => rw [at_, h]; rfl

theorem inside_meets : Inside.Same (fun _ _ f o => o.map f) ∧ ∀ A : Type, Apart (Option.map (id : A → A)) :=
  ⟨fun _ _ _ _ _ _ _ _ h o => by cases o <;> simp [h], fun _ a b h => by simpa using h⟩

theorem inside_met : (some 3 : Option Nat).map (· + 1) = some 4 :=
  (inside_unique _ inside_meets.1 inside_meets.2 Nat Nat (· + 1) (some 3)).symm.trans rfl
met inside_unique by inside_met

/-! ### No layer less -/

theorem less_apart {A B : Type} (f : Option A → Option B) (h : Apart f) : ∃ g : A → B, Apart g := by
  have two (a : A) : ∃ b, f (some a) = some b ∨ f (some a) = none ∧ f none = some b := by
    cases e : f (some a) with
    | some b => exact ⟨b, .inl rfl⟩
    | none => cases e' : f none with
      | some b => exact ⟨b, .inr ⟨rfl, rfl⟩⟩
      | none => exact nomatch h _ _ (e.trans e'.symm)
  refine ⟨fun a => Classical.choose (two a), fun a b e => ?_⟩
  have ha := Classical.choose_spec (two a)
  have hb := Classical.choose_spec (two b)
  simp only at e
  rw [e] at ha
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Option.some.inj (h _ _ (ha.trans hb.symm))
  · exact nomatch h _ _ (ha.trans hb.2.symm)
  · exact nomatch h _ _ (hb.trans ha.2.symm)
  · exact Option.some.inj (h _ _ (ha.1.trans hb.1.symm))

/-- To fewer layers, no function for every type keeps values apart, whatever it does. So `int??` does not go into `int?`, nor
`T?` into `T`. -/
theorem no_layer_less : {m n : Nat} → m < n → ¬ ∃ f : Opt n Empty → Opt m Empty, Apart f
  | 0, _ + 1, _ => fun ⟨f, _⟩ => (f none).elim
  | _ + 1, _ + 1, l => fun ⟨f, h⟩ => no_layer_less (Nat.lt_of_succ_lt_succ l) (less_apart f h)

theorem less_met : ¬ ∃ f : Opt 2 Empty → Opt 1 Empty, Apart f := no_layer_less (by decide)
met no_layer_less by less_met

/-- The text's condition on layers (03 §3.1.1 item 3), for two types whose own layers are known: no layer is lost, and
what is inside converts. -/
theorem layers_iff {H : Hier} {Δ : Env} {o : Origin} {s t : Ty} (hs : ∀ u, s ≠ .option u) (ht : ∀ u, t ≠ .option u)
    (nil : t = .variant → s ≠ .variant → Has H Δ .notNil s) (v : s ≠ .void) {n m : Nat} (pos : 1 ≤ m) :
    (∃ k, Conv H Δ o (Ty.options n s) (Ty.options m t) k) ↔ (n ≤ m ∨ n = m + 1 ∧ t = .variant ∧ s ≠ .variant) ∧ ∃ k, Conv H Δ o s t k := by
  have kept {n m : Nat} : Types.Keeps H Δ (Ty.options n s) (Ty.options m t) → n = m ∧ Types.Keeps H Δ s t := by
    induction n generalizing m with
    | zero =>
      intro k
      cases m with
      | zero => exact ⟨rfl, k⟩
      | succ m => obtain ⟨u, e, _⟩ := Types.option_right k; exact absurd e (hs u)
    | succ n ih =>
      intro k
      obtain ⟨u, e, k⟩ := Types.option_left k
      cases m with
      | zero => exact absurd e (ht u)
      | succ m => cases e; exact ⟨congrArg _ (ih k).1, (ih k).2⟩
  have up (k : Types.Keeps H Δ s t) : ∃ k, Conv H Δ o s t k := by
    by_cases e : s = t
    · exact e ▸ ⟨_, Conv.same v⟩
    · exact ⟨_, .upcast v e k⟩
  constructor
  · rintro ⟨k, c⟩
    by_cases keep : Types.Keeps H Δ (Ty.options n s) (Ty.options m t)
    · exact ⟨.inl (Nat.le_of_eq (kept keep).1), up (kept keep).2⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
      generalize ea : Ty.options n s = a at c keep
      generalize eb : Ty.options (m + 1) t = b at c keep
      cases c with
      | same => exact absurd (.refl _) keep
      | upcast _ _ k => exact absurd k keep
      | @option _ s' t' n' m' k' hs' ht' _ room _ c =>
        have x := congrArg Types.TyN.peel ea
        have y := congrArg Types.TyN.peel eb
        rw [Types.options_peel hs, Types.options_peel hs'] at x
        rw [Types.options_peel ht, Types.options_peel ht'] at y
        cases x; cases y
        refine ⟨room.imp_right (fun h => ⟨h.1, h.2.1, ?_⟩), _, c⟩
        rintro rfl
        exact Types.not_has_no rfl h.2.2
      | widen _ w => cases w <;> cases eb
      | _ => cases eb
  · rintro ⟨le, k, c⟩
    by_cases keep : Types.Keeps H Δ (Ty.options n s) (Ty.options m t)
    · by_cases e : Ty.options n s = Ty.options m t
      · exact e ▸ ⟨_, Conv.same (by cases n with | zero => exact v | succ => simp [Ty.options])⟩
      · exact ⟨_, .upcast (by cases n with | zero => exact v | succ => simp [Ty.options]) e keep⟩
    · exact ⟨_, .option hs ht pos (le.imp_right fun h => ⟨h.1, h.2.1, nil h.2.1 h.2.2⟩) keep c⟩

theorem layers_met : (∃ k, Conv SpecAudit.H [] {} (Ty.options 1 (.builtin .int)) (Ty.options 2 (.builtin .float)) k) ↔
    1 ≤ 2 ∧ ∃ k, Conv SpecAudit.H [] {} (.builtin .int) (.builtin .float) k :=
  by simpa using layers_iff (H := SpecAudit.H) (Δ := []) (o := {}) (s := .builtin .int) (t := .builtin .float) (n := 1) (m := 2) (by simp) (by simp) (by simp) (by simp) (by omega)
met layers_iff by layers_met

/-! ## Sides -/

/-- What an assignment makes of an `Ok` or an `Err`, for every conversion of either side. -/
abbrev Sides := ∀ A B E F : Type, (A → B) → (E → F) → A ⊕ E → B ⊕ F

def Sides.Same (u : Sides) : Prop := ∀ (A A' B B' E E' F F' : Type) (f : A → B) (f' : A' → B') (g : E → F) (g' : E' → F')
  (a : A → A') (b : B → B') (e : E → E') (d : F → F'), (∀ x, b (f x) = f' (a x)) → (∀ x, d (g x) = g' (e x)) →
  ∀ r, (u A B E F f g r).map b d = u A' B' E' F' f' g' (r.map a e)

/-- Of all functions that do the same for every type, only one is left: each side converts by itself. `Settled[R]` is such
a sum too, of `R` and the reason of a cancellation, which stays (03 §3.1.1 item 4). -/
theorem sides_unique (u : Sides) (same : u.Same) (A B E F : Type) (f : A → B) (g : E → F) (r : A ⊕ E) :
    u A B E F f g r = r.map f g := by
  cases r with
  | inl x =>
    have h := same Unit A Unit B Empty E Empty F id f id g (fun _ => x) (fun _ => f x) nofun nofun (fun _ => rfl) nofun (.inl ())
    cases e : u Unit Unit Empty Empty id id (.inl ()) with
    | inl y => rw [e] at h; exact h.symm
    | inr y => exact y.elim
  | inr x =>
    have h := same Empty A Empty B Unit E Unit F id f id g nofun nofun (fun _ => x) (fun _ => g x) nofun (fun _ => rfl) (.inr ())
    cases e : u Empty Empty Unit Unit id id (.inr ()) with
    | inl y => exact y.elim
    | inr y => rw [e] at h; exact h.symm

theorem sides_meets : Sides.Same (fun _ _ _ _ f g r => r.map f g) := by
  intro A A' B B' E E' F F' f f' g g' a b e d hf hg r
  cases r <;> simp [hf, hg]

theorem sides_met : (Sum.inl 3 : Nat ⊕ Nat).map (· + 1) id = .inl 4 :=
  (sides_unique _ sides_meets Nat Nat Nat Nat (· + 1) id (.inl 3)).symm.trans rfl
met sides_unique by sides_met

theorem sides_apart {A B E F : Type} {f : A → B} {g : E → F} (hf : Apart f) (hg : Apart g) : Apart (Sum.map f g) := by
  intro a b h
  cases a <;> cases b <;> simp at h
  · exact congrArg _ (hf _ _ h)
  · exact congrArg _ (hg _ _ h)

/-- `void` converts to nothing, not even to itself. -/
theorem void_converts {H : Hier} {Δ : Env} {o : Origin} {t : Ty} : ¬ ∃ k, Conv H Δ o .void t k := by
  rintro ⟨k, c⟩
  generalize e : (Types.TyN.void : Ty) = s at c
  induction c with
  | same v | upcast v => exact v e.symm
  | widen _ w => cases w <;> cases e
  | @option _ _ _ n _ _ _ _ _ _ _ _ ih => cases n with | zero => exact ih e | succ => cases e
  | toVariant _ h => subst e; cases h with | native h => exact Types.not_has_no rfl h
  | _ => cases e

/-- The text converts a `Result` and a `Settled` just where the sides convert as what a value holds, `void` only to itself. -/
theorem sides_iff {H : Hier} {Δ : Env} {o : Origin} {a b e f : Ty} (va : a ≠ .void) (ve : e ≠ .void) :
    ((∃ k, Conv H Δ o (.result a e) (.result b f) k) ↔ (∃ k, Conv H Δ .side a b k) ∧ ∃ k, Conv H Δ .side e f k) ∧
    ((∃ k, Conv H Δ o (.settled a) (.settled b) k) ↔ ∃ k, Conv H Δ .side a b k) ∧
    ((∃ k, Conv H Δ o (.settled .void) (.settled b) k) ↔ b = .void) := by
  have up {s t : Ty} (v : s ≠ .void) (k : Types.Keeps H Δ s t) : ∃ k, Conv H Δ .side s t k := by
    by_cases e : s = t
    · exact e ▸ ⟨_, Conv.same v⟩
    · exact ⟨_, .upcast v e k⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨k, c⟩
    generalize x : Types.TyN.result a e = s at c
    generalize y : Types.TyN.result b f = t at c
    cases c with
    | same => cases x; cases y; exact ⟨⟨_, .same va⟩, ⟨_, .same ve⟩⟩
    | upcast _ _ k => subst x; subst y; have := inside_iff.2.2.2.mp k; exact ⟨up va this.1, up ve this.2⟩
    | result _ c d => cases x; cases y; exact ⟨⟨_, c⟩, ⟨_, d⟩⟩
    | @option _ _ _ _ m _ _ _ pos => cases m with | zero => omega | succ => cases y
    | widen _ w => cases w <;> cases y
    | _ => cases y
  · rintro ⟨⟨_, c⟩, ⟨_, d⟩⟩
    by_cases k : Types.Keeps H Δ (.result a e) (.result b f)
    · by_cases e : (Types.TyN.result a e : Ty) = .result b f
      · exact e ▸ ⟨_, Conv.same (by simp)⟩
      · exact ⟨_, .upcast (by simp) e k⟩
    · exact ⟨_, .result k c d⟩
  · rintro ⟨k, c⟩
    generalize x : Types.TyN.settled a = s at c
    generalize y : Types.TyN.settled b = t at c
    cases c with
    | same => cases x; cases y; exact ⟨_, .same va⟩
    | upcast _ _ k => subst x; subst y; exact up va ((inside_iff (e := .void) (f := .void)).2.2.1.mp k)
    | settled _ c => cases x; cases y; exact ⟨_, c⟩
    | @option _ _ _ _ m _ _ _ pos => cases m with | zero => omega | succ => cases y
    | widen _ w => cases w <;> cases y
    | _ => cases y
  · rintro ⟨_, c⟩
    by_cases k : Types.Keeps H Δ (.settled a) (.settled b)
    · by_cases e : (Types.TyN.settled a : Ty) = .settled b
      · exact e ▸ ⟨_, Conv.same (by simp)⟩
      · exact ⟨_, .upcast (by simp) e k⟩
    · exact ⟨_, .settled k c⟩
  · rintro ⟨k, c⟩
    generalize x : (Types.TyN.settled .void : Ty) = s at c
    generalize y : Types.TyN.settled b = t at c
    cases c with
    | same => cases x; cases y; rfl
    | upcast _ _ k => subst x; subst y; exact void_alone.1.mp ((inside_iff (e := .void) (f := .void)).2.2.1.mp k)
    | settled _ c => cases x; exact absurd ⟨_, c⟩ void_converts
    | @option _ _ _ _ m _ _ _ pos => cases m with | zero => omega | succ => cases y
    | widen _ w => cases w <;> cases y
    | _ => cases y
  · rintro rfl; exact ⟨_, .same (by simp)⟩

theorem sides_iff_met : (∃ k, Conv SpecAudit.H [] {} (.settled (.builtin .int)) (.settled (.builtin .float)) k) ↔
    ∃ k, Conv SpecAudit.H [] .side (.builtin .int) (.builtin .float) k :=
  (sides_iff (e := .builtin .int) (f := .builtin .int) (by simp) (by simp)).2.1
met sides_iff by sides_iff_met

/-! ## Conversions that can fail

The functions above are functions of Lean: they cannot fail, read or change nothing, call nobody, and what they give has no identity. For a
layer and a side itself that is so by the language: `T?` is no more than an option (A3.2), and nothing about a value in hand has to be
looked at to put it there. What is inside can fail and read: a script object goes into a `Variant` only while its script is on it (06 §6.1.1).
It runs no code of anybody, so all that it reads it reads at one moment (A6.2), and a conversion comes to `A → Except E B` there.

These are the functions for chapter 4, for any `M` in which its conversions run. -/

def insideM {M : Type → Type} [Monad M] {A B : Type} (f : A → M B) : Option A → M (Option B)
  | none => pure none
  | some a => some <$> f a

def sidesM {M : Type → Type} [Monad M] {A B E F : Type} (f : A → M B) (g : E → M F) : A ⊕ E → M (B ⊕ F)
  | .inl a => .inl <$> f a
  | .inr e => .inr <$> g e

/-- Where nothing fails they are the two from above. -/
theorem insideM_pure {A B : Type} (f : A → B) (o : Option A) : insideM (M := Id) f o = o.map f := by cases o <;> rfl
theorem sidesM_pure {A B E F : Type} (f : A → B) (g : E → F) (r : A ⊕ E) : sidesM (M := Id) f g r = r.map f g := by cases r <;> rfl

/-- What an assignment does inside of a layer, for a conversion that can fail. -/
abbrev InsideFailing := ∀ E A B : Type, (A → Except E B) → Option A → Except E (Option B)

structure InsideFailing.Base (u : InsideFailing) : Prop where
  /-- Where nothing fails it is `Inside`. -/
  pure : ∀ E A B (f : A → B) o, u E A B (fun a => .ok (f a)) o = .ok (o.map f)
  /-- It is the same for every type of errors, and of arguments. -/
  same : ∀ E E' A A' B (h : E → E') (k : A → A') (f : A → Except E B) (f' : A' → Except E' B), (∀ a, f' (k a) = (f a).mapError h) →
    ∀ o, u E' A' B f' (o.map k) = (u E A B f o).mapError h
  /-- A failure is not taken for a value (A7.2, A7.1). -/
  fails : ∀ E A B (f : A → Except E B) a e, f a = .error e → ∀ o, u E A B f (some a) ≠ .ok o

/-- Only one is left: it fails where the conversion fails, and with the same error. -/
theorem inside_failing {u : InsideFailing} (b : u.Base) (E A B : Type) (f : A → Except E B) (o : Option A) : u E A B f o = insideM f o := by
  cases o with
  | none =>
    have := b.same E E Empty A B id Empty.elim (fun e => e.elim) f nofun none
    rw [show (none : Option A) = Option.map Empty.elim (none : Option Empty) from rfl, this,
      show (fun e : Empty => (e.elim : Except E B)) = fun e => .ok (e.elim : B) from funext nofun, b.pure E Empty B (fun e => e.elim)]
    rfl
  | some a =>
    cases h : f a with
    | ok x =>
      have := b.same E E Unit A B id (fun _ => a) (fun _ => .ok x) f (fun _ => h) (some ())
      rw [show some a = Option.map (fun _ => a) (some ()) from rfl, this, b.pure E Unit B fun _ => x]
      simp [insideM, h, Except.mapError, Functor.map, Except.map]
    | error e =>
      have at_ := b.same Unit E Unit A B (fun _ => e) (fun _ => a) (fun _ => .error ()) f (fun _ => h) (some ())
      rw [show some a = Option.map (fun _ => a) (some ()) from rfl, at_]
      cases k : u Unit Unit B (fun _ => .error ()) (some ()) with
      | ok o => exact (b.fails Unit Unit B (fun _ => .error ()) () () rfl o k).elim
      | error e' => simp [insideM, h, Except.mapError, Functor.map, Except.map]

theorem insideM_base : InsideFailing.Base fun _ _ _ f => insideM f where
  pure _ _ _ f o := by cases o <;> rfl
  same _ _ _ _ _ h k f f' e o := by
    cases o with
    | none => rfl
    | some a => simp only [Option.map, insideM, e a]; cases f a <;> rfl
  fails _ _ _ f a e h o := by simp [insideM, h, Functor.map, Except.map]

def notZero (n : Nat) : Except String Nat := if n = 0 then .error "zero" else .ok n

theorem inside_failing_met : insideM notZero (some 0) = .error "zero" := (inside_failing insideM_base _ _ _ notZero _).symm.trans rfl
met inside_failing by inside_failing_met

/-! ## Into a `Variant`

A value goes in by its form at the host, and nothing goes in as `NIL` (06 §6.1.1, there a choice). -/

section
variable {T V : Type}

def crosses (nil : V) (form : T → V) : Option T → V
  | none => nil
  | some t => form t

/-- `T? ⇒ Variant` keeps values apart just where no `T` has the form `NIL`. -/
theorem nullable_crosses (nil : V) (form : T → V) (k : Apart form) : Apart (crosses nil form) ↔ ∀ t, form t ≠ nil := by
  constructor
  · intro h t e; exact nomatch h (some t) none e
  · intro n a b h
    cases a <;> cases b
    · rfl
    · exact absurd h.symm (n _)
    · exact absurd h (n _)
    · exact congrArg some (k _ _ h)

theorem nullable_met : Apart (crosses 0 Nat.succ) := (nullable_crosses 0 Nat.succ (fun _ _ => Nat.succ.inj)).mpr fun _ => nofun
met nullable_crosses by nullable_met

/-- So `Variant?` does not go into a `Variant`. -/
theorem variant_does_not (nil : V) : ¬ Apart (crosses nil (id : V → V)) :=
  fun h => (nullable_crosses nil id fun _ _ => id).mp h nil rfl

theorem variant_met : ¬ Apart (crosses 0 (id : Nat → Nat)) := variant_does_not 0
met variant_does_not by variant_met

/-- `NIL` is the empty layer that a `Variant` has of its own, and a new layer goes around. -/
def pressed (nil : V) (form : T → V) : Option T → Option V := fun o => some (crosses nil form o)

/-- The types that an `int?` goes into: itself, `Variant` and `Variant?`. -/
inductive Side where
  | nullable | variant | around

@[reducible] def Side.Of (T V : Type) : Side → Type
  | .nullable => Option T
  | .variant => V
  | .around => Option V

/-- `==` between the types of a family. On one type it is equality, and it can be turned around and followed on: `a == b` and `b == c` give
`a == c` (principle A3.6). -/
structure Equal {I : Type} (Of : I → Type) (same : ∀ i j, Of i → Of j → Prop) : Prop where
  one : ∀ {i} {a b : Of i}, same i i a b ↔ a = b
  turn : ∀ {i j} {a : Of i} {b : Of j}, same i j a b → same j i b a
  on : ∀ {i j k} {a : Of i} {b : Of j} {c : Of k}, same i j a b → same j k b c → same i k a c

/-- After the assignment `f` the value is equal to what it was (principle A4.1). -/
def Leaves {I : Type} {Of : I → Type} (same : ∀ i j, Of i → Of j → Prop) {i j : I} (f : Of i → Of j) : Prop := ∀ a, same i j a (f a)

/-- Whichever way a value takes to a type, it comes to the same there. -/
theorem one_way {I : Type} {Of : I → Type} {same : ∀ i j, Of i → Of j → Prop} (e : Equal Of same) {i j k : I} {f : Of i → Of j} {g : Of j → Of k}
    {h : Of i → Of k} (hf : Leaves same f) (hg : Leaves same g) (hh : Leaves same h) (a : Of i) : h a = g (f a) :=
  e.one.mp (e.on (e.turn (hh a)) (e.on (hf a) (hg (f a))))

/-- An `==` under which `int? ⇒ Variant` and `Variant ⇒ Variant?` leave a value equal, as they stand in the text. -/
structure Agrees (nil : V) (form : T → V) (same : ∀ i j, Side.Of T V i → Side.Of T V j → Prop) : Prop where
  equal : Equal (Side.Of T V) same
  goes : Leaves same (i := .nullable) (j := .variant) (crosses nil form)
  wraps : Leaves same (i := .variant) (j := .around) some

/-- So one `int? ⇒ Variant?` is left: the empty `int?` is `Some(NIL)`, as by way of a `Variant`. -/
theorem layer_counts {nil : V} {form : T → V} {same : ∀ i j, Side.Of T V i → Side.Of T V j → Prop} (s : Agrees nil form same)
    {w : Option T → Option V} (h : Leaves same (i := .nullable) (j := .around) w) : w = pressed nil form :=
  funext fun a => one_way s.equal s.goes s.wraps h a

/-- And an `int?` equals a `Variant` where it is that `Variant` once assigned: the empty one equals `NIL`. -/
theorem equal_by_form {nil : V} {form : T → V} {same : ∀ i j, Side.Of T V i → Side.Of T V j → Prop} (s : Agrees nil form same) {o : Option T}
    {v : V} : same .nullable .variant o v ↔ crosses nil form o = v :=
  ⟨fun h => s.equal.one.mp (s.equal.on (s.equal.turn (s.goes o)) h), fun h => h ▸ s.goes o⟩

/-- What each of the three is as a `Variant?`. -/
def Side.meant (nil : V) (form : T → V) : (i : Side) → Side.Of T V i → Option V
  | .nullable => pressed nil form
  | .variant => some
  | .around => id

/-- Two values are equal that are one `Variant?`. -/
def Side.same (nil : V) (form : T → V) (i j : Side) (a : Side.Of T V i) (b : Side.Of T V j) : Prop := meant nil form i a = meant nil form j b

/-- There is such an `==`. -/
theorem agrees_meets (nil : V) (form : T → V) (k : Apart form) (n : ∀ t, form t ≠ nil) :
    Agrees nil form (Side.same nil form) where
  equal := {
    one := fun {i a b} => ⟨fun h => match i with
      | .nullable => (nullable_crosses nil form k).mpr n a b (Option.some.inj h)
      | .variant => Option.some.inj h
      | .around => h, fun h => h ▸ rfl⟩
    turn := Eq.symm
    on := Eq.trans }
  goes _ := rfl
  wraps _ := rfl

theorem agrees_nat : Agrees 0 Nat.succ (Side.same 0 Nat.succ) := agrees_meets 0 Nat.succ (fun _ _ => Nat.succ.inj) fun _ => nofun
theorem layer_met : pressed 0 Nat.succ = pressed 0 Nat.succ := layer_counts (w := pressed 0 Nat.succ) agrees_nat fun _ => rfl
met layer_counts by layer_met
theorem equal_met : crosses 0 Nat.succ none = 0 := (equal_by_form agrees_nat (o := none) (v := 0)).mp rfl
met equal_by_form by equal_met
theorem way_met : pressed 0 Nat.succ none = some 0 := one_way agrees_nat.equal agrees_nat.goes agrees_nat.wraps
  (hh := fun a => (rfl : Side.same 0 Nat.succ .nullable .around a (pressed 0 Nat.succ a))) none
met one_way by way_met

/-- What generic code does that sees of its argument only the form at the host. -/
def Blind (w : ∀ X : Type, (X → V) → X → Option V) : Prop := ∀ (X : Type) (form : X → V) (x : X), w X form x = w V id (form x)

/-- `X ⇒ Variant?` is one function for every `X`: the form goes in and a layer around it. For an `X` that is `int?` that is the function above. -/
theorem open_needs_no_type (nil : V) (form : T → V) :
    Blind (fun _ f x => some (f x) : ∀ X : Type, (X → V) → X → Option V) ∧ (fun o => some (crosses nil form o)) = pressed nil form :=
  ⟨fun _ _ _ => rfl, rfl⟩

theorem no_type_met : (fun o => some (crosses 0 Nat.succ o)) = pressed 0 Nat.succ := (open_needs_no_type 0 Nat.succ).2
met open_needs_no_type by no_type_met

/-- `X? ⇒ Variant??` has to know the type put in for `X`, which says how many layers are new: the empty `int?` gets two and is
`Some(Some(NIL))`, the empty `Variant?` gets one and is `Some(None)`. Generic code sees no difference between them. -/
theorem open_needs_the_type (nil : V) (form : T → V) (w : ∀ X : Type, (X → V) → Option X → Option (Option V))
    (atPlain : w T form none = some (some nil)) (atVariant : w V id none = some none) :
    ¬ ∀ (X : Type) (f : X → V) (o : Option X), w X f o = w V id (o.map f) :=
  fun b => nomatch (atPlain.symm.trans (b _ _ _)).trans atVariant

end

/-! An assignment that goes by the type put in, as the text asks for: here `Nat` is the `Variant` and 0 its `NIL`. -/

theorem unit_apart : Unit ≠ Nat := fun h => by
  have one : ∀ a b : Unit, a = b := fun _ _ => rfl
  rw [h] at one
  exact absurd (one 0 1) (by decide)

open Classical in
noncomputable def byType (X : Type) (form : X → Nat) (o : Option X) : Option (Option Nat) :=
  if X = Nat then some (o.map form) else some (pressed 0 form o)

theorem open_met : ¬ ∀ (X : Type) (f : X → Nat) (o : Option X), byType X f o = byType Nat id (o.map f) :=
  open_needs_the_type 0 (fun _ : Unit => 1) byType (by simp [byType, unit_apart, pressed, crosses]) (by simp [byType])
met open_needs_the_type by open_met

/-- An open `X?` goes to at least as many written layers of `Variant`: `X` may bring a layer (03 §3.1.1 item 3). Every
instance of what is allowed is allowed too, by `Types.Conv.subst`. -/
theorem open_room {H : Hier} {Δ : Env} {p : Types.TypeParamId} (native : Has H Δ .native (.param p)) (open_ : ¬ Has H Δ .notNil (.param p)) {n m : Nat}
    (pos : 1 ≤ m) : (∃ k, Conv H Δ {} (Ty.options n (.param p)) (Ty.options m .variant) k) ↔ n ≤ m := by
  have none_ {n m : Nat} : ¬ Types.Keeps H Δ (Ty.options n (.param p)) (Ty.options m .variant) := by
    induction n generalizing m with
    | zero =>
      intro k
      cases m with
      | zero => exact absurd (Types.fixed_right rfl k) (by simp [Ty.options])
      | succ m => obtain ⟨u, e, _⟩ := Types.option_right k; cases e
    | succ n ih =>
      intro k
      obtain ⟨u, e, k⟩ := Types.option_left k
      cases m with
      | zero => cases e
      | succ m => cases e; exact ih k
  constructor
  · rintro ⟨k, c⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
    have keep := none_ (n := n) (m := m + 1)
    generalize ea : Ty.options n (.param p) = a at c keep
    generalize eb : Ty.options (m + 1) .variant = b at c keep
    cases c with
    | same => exact absurd (.refl _) keep
    | upcast _ _ k => exact absurd k keep
    | @option _ s' t' n' m' k' hs' ht' _ room _ c =>
      have x := congrArg Types.TyN.peel ea
      have y := congrArg Types.TyN.peel eb
      rw [Types.options_peel (by simp), Types.options_peel hs'] at x
      rw [Types.options_peel (by simp), Types.options_peel ht'] at y
      cases x; cases y
      exact room.resolve_right fun h => open_ h.2.2
    | widen _ w => cases w <;> cases eb
    | _ => cases eb
  · intro l
    exact ⟨_, .option (by simp) (by simp) pos (.inl l) none_ (.toVariant (by simp) (.native native))⟩

theorem open_room_met : (∃ k, Conv SpecAudit.H SpecAudit.Nat' {} (Ty.options 1 (.param SpecAudit.X)) (Ty.options 1 .variant) k) ↔ 1 ≤ 1 :=
  open_room SpecAudit.x_native (fun h => by obtain ⟨b, e, n⟩ := Types.has_param.mp h; cases e; exact n rfl) (by omega)
met open_room by open_room_met

/-! ## Refused, though GDScript takes them: no value need be there

An `int` to an enum, a `Node` to a `Node2D`, a `Variant` to an `int`. -/

/-- Whatever numbers the cases of an enum have, some `int` is none of them. -/
theorem no_case (cases_ : List Nat) : ∃ n, n ∉ cases_ := by
  suffices h : ∃ n, ∀ m ∈ cases_, m < n from h.elim fun n l => ⟨n, fun m => Nat.lt_irrefl n (l n m)⟩
  induction cases_ with
  | nil => exact ⟨0, nofun⟩
  | cons c cs ih =>
    obtain ⟨n, l⟩ := ih
    refine ⟨max n (c + 1), fun m h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := l m h; omega

/-- Where `s ⊑ t` does not hold, some value of `s` is none of `t` in a world that the declarations allow. -/
theorem no_value_need {H : Hier} {Δ : Env} {s t : Ty} (gs : Good H Δ s) (gt : Good H Δ t)
    (n : ¬ Types.Keeps H Δ s t) : ∃ (W : World H Δ) (v : W.V), W.Is s v ∧ ¬ W.Is t v := by
  refine Classical.byContradiction fun no => n ((keeps_derived gs gt).mpr fun W v is => ?_)
  exact Classical.byContradiction fun not_ => no ⟨W, v, is, not_⟩

theorem no_value_met : ∃ (W : World SpecAudit.H []) (v : W.V), W.Is .variant v ∧ ¬ W.Is (.builtin .int) v :=
  no_value_need (fun _ => .variant) (fun _ => .builtin _) (fun k => by cases Types.fixed_left rfl k)
met no_value_need by no_value_met

/-- One step and no chain: `StringName` goes to `String` and `String` to `NodePath`, and `StringName` not to `NodePath`, as in
GDScript. -/
theorem no_chain {gives} (takes : Takes gives) {H : Hier} : Types.Widens H (.builtin .stringName) (.builtin .string) ∧
    Types.Widens H (.builtin .string) (.builtin .nodePath) ∧ ¬ Types.Widens H (.builtin .stringName) (.builtin .nodePath) ∧
    ¬ Assigns gives .stringName .nodePath :=
  ⟨.ofName, .toPath, nofun, fun a => absurd ((assigns_iff takes (by decide)).mp a) (by decide)⟩

end Basis
