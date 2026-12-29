import Basis.Determined
import Basis.EngineConvert

/-
The whole of `s ⇒ t` (03 §3.1.1), for types without open parameters, written down a second time by single steps. The two are equally long
and agree. That is a check of the one against the other, and no derivation from less.
-/

namespace Basis
open Types

variable {gives : Question → String} {H : Hier} {ex : Pair → Prop} {press truth : Prop} {o : Origin}

/-- What has a meaning as an assignment. An inductive relation has what its steps give and nothing else, and that is principle A2.1: what nothing
gives a meaning is not added. `ex` has the pairs that lose something and are taken all the same, `press` says whether an `X??` goes into
a `Variant?`, and `truth` whether a truth value goes to a number. -/
inductive Meant (gives : Question → String) (H : Hier) (ex : Pair → Prop) (press truth : Prop) : Origin → Ty → Ty → Prop where
  /-- What goes up needs nothing done (A2.3). `void` has no value. -/
  | up {o : Origin} {s t : Ty} : s ≠ .void → Types.Keeps H [] s t → Meant gives H ex press truth o s t
  /-- GDScript's assignments (A1.2), but for what makes one value of two or another container (A4.1), and what is about to change (A1.3). They
  reach the value that is handed over, and nothing that it holds (A4.1). -/
  | own {o : Origin} {s t : Types.Builtin} : o.held = false → Assigns gives s t → ((s, t) ∈ truths → truth) → (MakesOne gives s t ∨ Renews gives s t → ex (s, t)) →
      Meant gives H ex press truth o (.builtin s) (.builtin t)
  /-- An enum goes where its number goes (`EnumToNumber`), in the same reach. -/
  | enum {o : Origin} {e : EnumRef} {as : List Ty} {t : Types.Builtin} : o.held = false → H.isPlainEnum e = true → Meant gives H ex press truth o (.builtin .int) (.builtin t) →
      Meant gives H ex press truth o (.enum_ e as) (.builtin t)
  /-- What crosses to the host (06 §6.1.1) goes into a `Variant` as what crosses. -/
  | host {o : Origin} {s : Ty} : ToHost H [] o s → Meant gives H ex press truth o s .variant
  /-- And to the type of the engine's own that it crosses as: an enum to `int`, a typed container, function or signal to the bare one. -/
  | kind {o : Origin} {s : Ty} {b : Types.Builtin} : ToHost H [] o s → (∀ u, s ≠ .option u) → (o.held = true → ∀ e as, s ≠ .enum_ e as) → Env.hostKind [] s = .kind b →
      Meant gives H ex press truth o s (.builtin b)
  /-- A new layer goes around (`wrap_determined`). -/
  | wrap {o : Origin} {s t : Ty} : Meant gives H ex press truth o s t → Meant gives H ex press truth o s (.option t)
  /-- A layer that is there stays (`inside_determined`). -/
  | inside {o : Origin} {s t : Ty} : Meant gives H ex press truth o s t → (t = .variant → press ∨ ∀ u, s ≠ .option u) →
      Meant gives H ex press truth o (.option s) (.option t)
  /-- Each side by itself (`sides_determined`), as what a value holds. -/
  | sides {o : Origin} {a b e f : Ty} : Meant gives H ex press truth .side a b → Meant gives H ex press truth .side e f → Meant gives H ex press truth o (.result a e) (.result b f)
  | settled {o : Origin} {a b : Ty} : Meant gives H ex press truth .side a b → Meant gives H ex press truth o (.settled a) (.settled b)

/-! ## The choice of layers for a `Variant` -/

/-- An `Opt (m + 1) A` with its innermost layer pressed into a value that can be `none`. -/
def pressIn (A : Type) : (m : Nat) → Opt (m + 1) A → Opt m (Option A)
  | 0 => id
  | m + 1 => Option.map (pressIn A m)

theorem pressIn_apart (A : Type) (m : Nat) : Apart (pressIn A m) := by
  induction m with
  | zero => exact fun _ _ => id
  | succ m ih =>
    intro a b h
    match a, b with
    | none, none => rfl
    | some _, some _ => exact congrArg some (ih _ _ (Option.some.inj h))
    | none, some _ | some _, none => cases h

def fillIn (A : Type) : (m : Nat) → Opt m A → Opt m (Option A)
  | 0 => some
  | m + 1 => Option.map (fillIn A m)

theorem fillIn_apart (A : Type) (m : Nat) : Apart (fillIn A m) := by
  induction m with
  | zero => exact fun _ _ => Option.some.inj
  | succ m ih =>
    intro a b h
    match a, b with
    | none, none => rfl
    | some _, some _ => exact congrArg some (ih _ _ (Option.some.inj h))
    | none, some _ | some _, none => cases h

/-- For a target `Variant?…` with a layer of its own: may the source have `d` layers more? What is taken keeps values apart. -/
def KeepsLayers (may : Nat → Bool) : Prop := ∀ d, may d = true → ∀ m, ∃ g : Opt (m + 1 + d) Nat → Opt (m + 1) (Option Nat), Apart g

/-- `int?? ⇒ Variant?` would be `None` to `None`, `Some(None)` to `Some(NIL)`: a meaning that the other steps give, and nothing is lost. -/
def no_press : Choice Nat Bool KeepsLayers where
  what := "`Conv` does not yet take an int?? for a Variant?, which 03 §3.1.1 item 3 allows since a Variant has a layer of its own. Nothing would be lost."
  reopen := "`Types.Conv` counts the layer of a Variant: then this choice goes"
  taken d := d == 0
  other d := decide (d ≤ 1)
  taken_meets d h m := by obtain rfl : d = 0 := by simpa using h
                          exact ⟨fillIn Nat (m + 1), fillIn_apart _ _⟩
  other_meets d h m := by
    match d, h with
    | 0, _ => exact ⟨fillIn Nat (m + 1), fillIn_apart _ _⟩
    | 1, _ => exact ⟨pressIn Nat (m + 1), pressIn_apart _ _⟩
    | d + 2, h => simp at h
  source d := "func f(n: int?" ++ (if d = 0 then "" else "?") ++ ") -> Variant?:\n\treturn n\n"
  example_ := 1
  apart := by decide
  bears := [`Basis.assignRule]

/-! ## The text has just this meaning -/

theorem closed_known {s : Ty} (w : ShapedTy H [] s) (nv : s ≠ .variant) (no : ∀ u, s ≠ .option u) : Has H [] .notNil s :=
  notNil_known (by rintro rfl; cases w) nv no (by rintro p rfl; cases w with | param h => simp [Env.bound?] at h)

theorem shaped_layers {n : Nat} {s : Ty} (w : ShapedTy H [] (Ty.options n s)) : ShapedTy H [] s := by
  induction n with
  | zero => exact w
  | succ n ih => cases w with | option w => exact ih w

theorem shaped_void {s : Ty} (w : ShapedTy H [] s) : s ≠ .void := by rintro rfl; cases w

theorem known_layers {s t : Ty} (w : ShapedTy H [] s) (hs : ∀ u, s ≠ .option u) (ht : ∀ u, t ≠ .option u) {n m : Nat} (pos : 1 ≤ m) :
    (∃ k, Conv H [] o (Ty.options n s) (Ty.options m t) k) ↔ n ≤ m ∧ ∃ k, Conv H [] o s t k :=
  layers_iff hs ht (fun _ nv => closed_known w nv hs) (shaped_void w) pos

/-- A nullable source and a target without a layer: only a `Variant`. -/
theorem from_nullable {u t : Ty} {k : ConvKind} (c : Conv H [] o (.option u) t k) (nt : ∀ v, t ≠ .option v) :
    t = .variant ∧ (∀ v, u ≠ .option v) ∧ ∃ k, Conv H [] o u .variant k := by
  have host (h : ToHost H [] o (.option u)) : (∀ v, u ≠ .option v) ∧ ∃ k, Conv H [] o u .variant k := by
    cases h with
    | native h =>
      have n := has_part h rfl (.tail _ (.head _))
      exact ⟨by rintro v rfl; exact not_has_no rfl n, _, .toVariant (by rintro rfl; exact not_has_no rfl n) (.native (has_part h rfl (.head _)))⟩
    | nullable e p => exact ⟨by simp, _, .toVariant (by simp) (.signal e p)⟩
  generalize e : Types.TyN.option u = s at c
  cases c with
  | same => exact (nt _ e.symm).elim
  | upcast _ _ k => subst e; obtain ⟨v, rfl, _⟩ := option_left k; exact (nt _ rfl).elim
  | widen _ w => cases w <;> cases e
  | @option _ _ _ _ m _ _ _ pos => cases m with
    | zero => omega
    | succ => exact (nt _ rfl).elim
  | toVariant _ h => subst e; exact ⟨rfl, host h⟩
  | _ => cases e

theorem conv_wrap {s t : Ty} (w : ShapedTy H [] s) (c : ∃ k, Conv H [] o s t k) : ∃ k, Conv H [] o s (.option t) k := by
  obtain ⟨es, hs⟩ := options_of_peel s
  obtain ⟨et, ht⟩ := options_of_peel t
  generalize s.peel.1 = n at es; generalize s.peel.2 = a at es hs
  generalize t.peel.1 = m at et; generalize t.peel.2 = b at et ht
  subst es et
  have wa := shaped_layers w
  refine (known_layers (m := m + 1) wa hs ht (by omega)).mpr ?_
  cases m with
  | succ m => obtain ⟨l, c⟩ := (known_layers wa hs ht (by omega)).mp c; exact ⟨by omega, c⟩
  | zero =>
    cases n with
    | zero => exact ⟨by omega, c⟩
    | succ n =>
      obtain ⟨k, c⟩ := c
      obtain ⟨e, no, k⟩ := from_nullable c ht
      cases n with
      | zero => rw [show b = .variant from e]; exact ⟨by omega, k⟩
      | succ => exact (no _ rfl).elim

theorem conv_inside {s t : Ty} (w : ShapedTy H [] s) (c : ∃ k, Conv H [] o s t k) (room : t = .variant → ∀ u, s ≠ .option u) :
    ∃ k, Conv H [] o (.option s) (.option t) k := by
  obtain ⟨es, hs⟩ := options_of_peel s
  obtain ⟨et, ht⟩ := options_of_peel t
  generalize s.peel.1 = n at es; generalize s.peel.2 = a at es hs
  generalize t.peel.1 = m at et; generalize t.peel.2 = b at et ht
  subst es et
  have wa := shaped_layers w
  refine (known_layers (n := n + 1) (m := m + 1) wa hs ht (by omega)).mpr ?_
  cases m with
  | succ m => obtain ⟨l, c⟩ := (known_layers wa hs ht (by omega)).mp c; exact ⟨by omega, c⟩
  | zero =>
    cases n with
    | zero => exact ⟨by omega, c⟩
    | succ n =>
      obtain ⟨k, c⟩ := c
      exact (room (from_nullable c ht).1 _ rfl).elim

theorem meant_layers {s t : Ty} (h : Meant gives H ex press truth o s t) (hs : ∀ u, s ≠ .option u) {n m : Nat} (le : n ≤ m) :
    Meant gives H ex press truth o (Ty.options n s) (Ty.options m t) := by
  induction n generalizing m with
  | zero => induction m with
    | zero => exact h
    | succ m ih => exact .wrap (ih (by omega))
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) le)
    refine .inside (ih (by omega)) fun e => .inr ?_
    cases n with
    | zero => exact hs
    | succ n => cases m with
      | zero => omega
      | succ => simp [Ty.options] at e

theorem no_meaning {t : Ty} : ¬ Meant gives H ex press truth o .void t := by
  intro h
  generalize e : (Types.TyN.void : Ty) = s at h
  induction h with
  | up v => exact v e.symm
  | host h | kind h => subst e; cases h with | native h => exact not_has_no rfl h
  | wrap _ ih => exact ih e
  | _ => cases e

/-- What GDScript's table and the two exceptions excuse. -/
def Excused (p : Pair) : Prop := p ∈ wholes ++ paths

theorem table_any {s t : Types.Builtin} : Types.Widens H (.builtin s) (.builtin t) ↔ tableRule s t := ours_iff.trans ours_iff.symm

/-- Where one of the engine's own types goes among the others: to itself, or where the table says. -/
theorem own_goes {Δ : Env} {s t : Types.Builtin} (free : o.held = false) :
    (∃ k, Conv H Δ o (.builtin s) (.builtin t) k) ↔ t = s ∨ Types.Widens H (.builtin s) (.builtin t) := by
  constructor
  · rintro ⟨k, c⟩
    generalize a : (Types.TyN.builtin s : Ty) = s' at c
    generalize e : (Types.TyN.builtin t : Ty) = u at c
    cases c with
    | same => subst a; cases e; exact .inl rfl
    | upcast _ _ k => subst a; subst e; cases fixed_left rfl k; exact .inl rfl
    | widen _ w => subst a; subst e; exact .inr w
    | @option _ s _ n m _ _ _ pos => cases m with
      | zero => omega
      | succ => cases e
    | _ => first | cases a; done | cases e
  · rintro (rfl | w)
    · exact ⟨_, .same (by simp)⟩
    · exact ⟨_, .widen free w⟩

/-- An enum goes just where its number goes, so it needs no rule of its own (E3.3), and it is rounded as its number is. -/
theorem enum_goes {e : EnumRef} {as : List Ty} {t : Types.Builtin} (free : o.held = false) (p : H.isPlainEnum e = true) :
    Types.Widens H (.enum_ e as) (.builtin t) ↔ ∃ k, Conv H [] o (.builtin .int) (.builtin t) k := by
  rw [own_goes free]
  constructor
  · intro w; cases w with
    | enumInt => exact .inl rfl
    | enumFloat => exact .inr .int
  · rintro (rfl | w)
    · exact .enumInt p
    · cases w; exact .enumFloat p

theorem enum_goes_met : Types.Widens SpecAudit.H SpecAudit.Dir (.builtin .float) :=
  (enum_goes (o := {}) rfl rfl).mpr ⟨_, .widen rfl .int⟩
met enum_goes by enum_goes_met

/-- The text (`Conv`) and what has a meaning are one, for types without open parameters. -/
theorem conv_meant (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives) (keep : Kept gives)
    {s t : Ty} (w : ShapedTy H [] s) : (∃ k, Conv H [] o s t k) ↔ Meant gives H Excused False False o s t := by
  have table {s t : Types.Builtin} (ne : s ≠ t) := table_facts takes loses copies bools keep (s := s) (t := t) ne
  constructor
  · rintro ⟨k, c⟩
    clear w
    induction c with
    | same v => exact .up v (.refl _)
    | upcast v _ k => exact .up v k
    | @widen o s t free w =>
      have own {s t : Types.Builtin} (w : Types.Widens H (.builtin s) (.builtin t)) : Meant gives H Excused False False o (.builtin s) (.builtin t) := by
        have r := table_any.mp w
        have f := (table (widens_apart r)).mp r
        exact .own free f.1 (fun m => absurd m f.2.1) f.2.2
      cases w with
      | enumInt p => exact .kind (.native (has_yes (by simp) (by simp [Hier.asks, p, ask]))) (by simp) (by simp [free]) rfl
      | enumFloat p => exact .enum free p (own .int)
      | _ => exact own (by constructor)
    | @option _ s t n m _ hs ht pos le _ _ _ ih => exact meant_layers ih hs le
    | result _ _ _ i j => exact .sides i j
    | settled _ _ i => exact .settled i
    | toVariant _ h => exact .host h
    | toArray h => exact .kind (.native h) (by simp) (by simp) rfl
    | toDict h => exact .kind (.native h) (by simp) (by simp) rfl
    | toCallable h => exact .kind (.native h) (by simp) (by simp) rfl
    | toSignal h => exact .kind h (by simp) (by simp) rfl
  · intro h
    induction h with
    | @up _ s t v k =>
      by_cases e : s = t
      · subst e; exact ⟨_, .same v⟩
      · exact ⟨_, .upcast v e k⟩
    | @own _ s t free a n l =>
      by_cases e : s = t
      · subst e; exact ⟨_, .same (by simp)⟩
      · exact ⟨_, .widen free (table_any.mpr ((table e).mpr ⟨a, n, l⟩))⟩
    | enum free p _ ih =>
      rcases (own_goes free).mp (ih (.builtin _)) with rfl | w
      · exact ⟨_, .widen free (.enumInt p)⟩
      · cases w; exact ⟨_, .widen free (.enumFloat p)⟩
    | @host o s h =>
      by_cases e : s = .variant
      · subst e; exact ⟨_, .same (by simp)⟩
      · exact ⟨_, .toVariant e h⟩
    | @kind o s b h no apart e =>
      cases s with
      | builtin b' => cases e; exact ⟨_, .same (by simp)⟩
      | enum_ e' as =>
        cases e
        refine ⟨_, .widen (by simpa using fun h => apart h _ _ rfl) (.enumInt ?_)⟩
        cases h with | native h =>
        by_cases p : H.isPlainEnum e' = true
        · exact p
        · exact (not_has_no (by simp [Hier.asks, ask, p]) h).elim
      | array => cases e; cases h with | native h => exact ⟨_, .toArray h⟩
      | dict => cases e; cases h with | native h => exact ⟨_, .toDict h⟩
      | func => cases e; cases h with | native h => exact ⟨_, .toCallable h⟩
      | signal => cases e; exact ⟨_, .toSignal h⟩
      | option => exact (no _ rfl).elim
      | param p => cases w with | param h => simp [Env.bound?] at h
      | _ => cases e
    | wrap _ ih => exact conv_wrap w (ih w)
    | inside _ room ih => cases w with | option w => exact conv_inside w (ih w) fun e => (room e).resolve_left id
    | sides _ _ i j => cases w with | result x y => exact (sides_iff (shaped_void x) (shaped_void y)).1.mpr ⟨i x, j y⟩
    | @settled o a b h i =>
      cases w with
      | settled x =>
        by_cases v : a = .void
        · subst v; exact (no_meaning h).elim
        · exact (sides_iff (e := .variant) (f := .variant) v (by simp)).2.1.mpr (i (x v))

/-! ## So the whole is determined -/

/-- `Meant` as a rule on types that the declarations allow. -/
def meantRule (gives : Question → String) (H : Hier) (ex : Pair → Prop) (press truth : Prop) : Origin → Shape H [] → Shape H [] → Prop :=
  fun o s t => Meant gives H ex press truth o s.1 t.1

def assignRule (H : Hier) : Origin → Shape H [] → Shape H [] → Prop := fun o s t => ∃ k, Conv H [] o s.1 t.1 k

/-- What is assigned is what has a meaning, by some list of exceptions out of the two that are written down, and either answer on layers and
on truth values. -/
def AssignBase (gives : Question → String) (H : Hier) (r : Origin → Shape H [] → Shape H [] → Prop) : Prop :=
  ∃ ex press truth, (∀ p, ex p → Excused p) ∧ r = meantRule gives H ex press truth

theorem meant_own {s t : Types.Builtin} (h : Meant gives H ex press truth o (.builtin s) (.builtin t)) :
    s = t ∨ Assigns gives s t ∧ ((s, t) ∈ truths → truth) ∧ (MakesOne gives s t ∨ Renews gives s t → ex (s, t)) := by
  cases h with
  | up _ k => left; have := fixed_left rfl k; cases this; rfl
  | own _ a n l => exact .inr ⟨a, n, l⟩
  | kind _ _ _ e => cases e; exact .inl rfl

abbrev intInInt : Ty := .option (.option (.builtin .int))

theorem meant_press : Meant gives H ex press truth {} intInInt (.option .variant) ↔ press := by
  have crosses : Has H [] .native (.option (.builtin .int)) :=
    has_of_parts (by simp) rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]; rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact has_yes (by simp) rfl)
  have no : ¬ Meant gives H ex press truth {} intInInt .variant := by
    intro h
    cases h with
    | up _ k => cases fixed_right rfl k
    | host h => cases h with | native h => exact not_has_no rfl (has_part h rfl (.tail _ (.head _)))
  constructor
  · intro h
    cases h with
    | up _ k => obtain ⟨_, e, k⟩ := option_left k; cases e; cases fixed_right rfl k
    | wrap h => exact (no h).elim
    | inside _ room => exact (room rfl).resolve_right fun n => n _ rfl
  · exact fun p => .inside (.host (.native crosses)) fun _ => .inl p

open Classical in
/-- Does the rule take the pair of the engine's own types? -/
noncomputable def takesOwn (r : Origin → Shape H [] → Shape H [] → Prop) (p : Pair) : Bool := decide (r {} ⟨.builtin p.1, .builtin _⟩ ⟨.builtin p.2, .builtin _⟩)

open Classical in
theorem takesOwn_iff (r : Origin → Shape H [] → Shape H [] → Prop) (p : Pair) :
    takesOwn r p = true ↔ r {} ⟨.builtin p.1, .builtin _⟩ ⟨.builtin p.2, .builtin _⟩ := by unfold takesOwn; exact decide_eq_true_iff

theorem shaped_ints : {n : Nat} → ShapedTy H [] (Ty.options n (.builtin .int))
  | 0 => .builtin _
  | _ + 1 => .option shaped_ints

open Classical in
/-- Does it take an `int` under `d` layers more than the target `Variant?` has? -/
noncomputable def takesLayers (r : Origin → Shape H [] → Shape H [] → Prop) (d : Nat) : Bool :=
  decide (r {} ⟨Ty.options (1 + d) (.builtin .int), shaped_ints⟩ ⟨.option .variant, .option .variant⟩)

open Classical in
theorem takesLayers_iff (r : Origin → Shape H [] → Shape H [] → Prop) (d : Nat) :
    takesLayers r d = true ↔ r {} ⟨Ty.options (1 + d) (.builtin .int), shaped_ints⟩ ⟨.option .variant, .option .variant⟩ := by
  unfold takesLayers; exact decide_eq_true_iff

/-- That each of the four choices is needed for `s ⇒ t` as a whole, for types without open parameters (03 §3.1.1). A pair of GDScript's that loses
something, a truth value for a number and an `X??` for a `Variant?` are taken or refused by these choices only.

This is not one of the rules that follow from something smaller. `Meant` is as long as `Conv` and its steps are those of `Conv`: what
`conv_meant` shows is that two ways to write the relation down agree, one by a count of layers and one by single steps. What crosses to the host
(`ToHost`, 06 §6.1.1) stands in both of them. For open type parameters see `open_room`. -/
theorem assign_determined (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives) (keep : Kept gives) :
    Determined (AssignBase gives H)
      [⟨rounds takes loses, takesOwn⟩, ⟨tidies takes loses, takesOwn⟩, ⟨no_press, takesLayers⟩, ⟨truthsApart takes bools, takesOwn⟩] (assignRule H) := by
  have rule_eq : assignRule H = meantRule gives H Excused False False :=
    funext fun o => funext fun s => funext fun t => propext (conv_meant takes loses copies bools keep s.2)
  have listed : ∀ p ∈ wholes ++ paths, p.1 ≠ p.2 ∧ p ∈ accepted ∧ p ∈ losses.map (·.types) ∧ p.1 ≠ .bool ∧ p ∉ truths := by decide +kernel
  have own_iff (ex : Pair → Prop) (press truth : Prop) {p : Pair} (m : p ∈ wholes ++ paths) :
      takesOwn (meantRule gives H ex press truth) p = true ↔ ex p := by
    obtain ⟨ne, a, l, nb, n⟩ := listed p m
    rw [takesOwn_iff]
    constructor
    · intro h
      exact ((meant_own h).resolve_left ne).2.2 (.inl (makes_one loses l nb))
    · exact fun h => .own rfl ((assigns_iff takes ne).mpr a) (fun m => absurd m n) fun _ => h
  have truth_iff (ex : Pair → Prop) (press truth : Prop) {p : Pair} (m : p ∈ truths) :
      takesOwn (meantRule gives H ex press truth) p = true ↔ truth := by
    have ne : p.1 ≠ p.2 := by revert p; decide
    have more := (truthsApart takes bools).other_meets p (by simpa [truthsApart] using m)
    rw [takesOwn_iff]
    exact ⟨fun h => ((meant_own h).resolve_left ne).2.1 m, fun h => .own rfl more.1 (fun _ => h) fun l => absurd l more.2⟩
  have says_own {c : Choice Pair Bool (Exception gives)} {ps : List Pair} (h : c.taken = (ps.contains ·)) (e : c.other = fun _ => false)
      (sub : ∀ p ∈ ps, p ∈ wholes ++ paths) (ex : Pair → Prop) (press truth : Prop) :
      (Entry.mk (α := Origin → Shape H [] → Shape H [] → Prop) c takesOwn).Says (meantRule gives H ex press truth) ↔ ∀ p ∈ ps, ex p := by
    simp only [Entry.Says, h, e]
    constructor
    · intro k p m
      have := k p (by simp [m])
      exact (own_iff ex press truth (sub p m)).mp (by simpa [m] using this)
    · intro k p n
      have m : p ∈ ps := by simpa using n
      simpa [m] using (own_iff ex press truth (sub p m)).mpr (k p m)
  have says_truth (ex : Pair → Prop) (press truth : Prop) :
      (Entry.mk (α := Origin → Shape H [] → Shape H [] → Prop) (truthsApart takes bools) takesOwn).Says (meantRule gives H ex press truth) ↔ ¬ truth := by
    simp only [Entry.Says, truthsApart]
    constructor
    · intro k h
      have := k (.bool, .int) (by decide)
      rw [(truth_iff ex press truth (by decide)).mpr h] at this
      cases this
    · intro h p n
      have m : p ∈ truths := by simpa using n
      simpa using mt (truth_iff ex press truth m).mp h
  have says_layers (ex : Pair → Prop) (press truth : Prop) :
      (Entry.mk (α := Origin → Shape H [] → Shape H [] → Prop) no_press takesLayers).Says (meantRule gives H ex press truth) ↔ ¬ press := by
    have one : takesLayers (meantRule gives H ex press truth) 1 = true ↔ press :=
      (takesLayers_iff _ 1).trans meant_press
    constructor
    · intro k p
      have : takesLayers (meantRule gives H ex press truth) 1 = false := k 1 (by simp [no_press])
      rw [one.mpr p] at this
      cases this
    · intro np d n
      match d, n with
      | 0, n => exact (n rfl).elim
      | 1, _ =>
        have : takesLayers (meantRule gives H ex press truth) 1 = false := by simpa using mt one.mp np
        exact this
      | d + 2, n => exact (n (by simp [no_press])).elim
  have w (ex) (press truth) := says_own (c := rounds takes loses) rfl rfl (fun _ => List.mem_append_left _) ex press truth
  have p (ex) (press truth) := says_own (c := tidies takes loses) rfl rfl (fun _ => List.mem_append_right _) ex press truth
  have other {ex : Pair → Prop} {press truth : Prop} (h : meantRule gives H ex press truth = meantRule gives H Excused False False) :
      (∀ p ∈ wholes ++ paths, ex p) ∧ ¬ press ∧ ¬ truth := by
    refine ⟨fun p m => (own_iff ex press truth m).mp ?_, (says_layers ex press truth).mp ?_, (says_truth ex press truth).mp ?_⟩
    · rw [h]; exact (own_iff _ _ _ m).mpr m
    · rw [h]; exact (says_layers _ _ _).mpr id
    · rw [h]; exact (says_truth _ _ _).mpr id
  rw [rule_eq]
  refine ⟨⟨⟨Excused, False, False, fun _ => id, rfl⟩, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(w _ _ _).mpr fun _ => List.mem_append_left _, (p _ _ _).mpr fun _ => List.mem_append_right _, (says_layers _ _ _).mpr id, (says_truth _ _ _).mpr id⟩
  · rintro _ ⟨ex, press, truth, sub, rfl⟩ c
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at c
    have e : ex = Excused := funext fun q => propext ⟨sub q, fun m => (List.mem_append.mp m).elim ((w _ _ _).mp c.1 q) ((p _ _ _).mp c.2.1 q)⟩
    have e' : press = False := propext ⟨(says_layers _ _ _).mp c.2.2.1, False.elim⟩
    have e'' : truth = False := propext ⟨(says_truth _ _ _).mp c.2.2.2, False.elim⟩
    rw [e, e', e'']
  · intro i l
    match i, l with
    | 0, _ =>
      refine ⟨_, ⟨(· ∈ paths), False, False, fun _ => List.mem_append_right _, rfl⟩, fun j e h n => ?_, fun e => ?_⟩
      · match j, h with
        | 0, _ => exact (n rfl).elim
        | 1, h => cases h; exact (p _ _ _).mpr fun _ => id
        | 2, h => cases h; exact (says_layers _ _ _).mpr id
        | 3, h => cases h; exact (says_truth _ _ _).mpr id
      · exact absurd ((other e).1 (.int, .float) (by decide)) (by decide)
    | 1, _ =>
      refine ⟨_, ⟨(· ∈ wholes), False, False, fun _ => List.mem_append_left _, rfl⟩, fun j e h n => ?_, fun e => ?_⟩
      · match j, h with
        | 0, h => cases h; exact (w _ _ _).mpr fun _ => id
        | 1, _ => exact (n rfl).elim
        | 2, h => cases h; exact (says_layers _ _ _).mpr id
        | 3, h => cases h; exact (says_truth _ _ _).mpr id
      · exact absurd ((other e).1 (.string, .nodePath) (by decide)) (by decide)
    | 2, _ =>
      refine ⟨_, ⟨Excused, True, False, fun _ => id, rfl⟩, fun j e h n => ?_, fun e => (other e).2.1 trivial⟩
      match j, h with
      | 0, h => cases h; exact (w _ _ _).mpr fun _ => List.mem_append_left _
      | 1, h => cases h; exact (p _ _ _).mpr fun _ => List.mem_append_right _
      | 2, _ => exact (n rfl).elim
      | 3, h => cases h; exact (says_truth _ _ _).mpr id
    | 3, _ =>
      refine ⟨_, ⟨Excused, False, True, fun _ => id, rfl⟩, fun j e h n => ?_, fun e => (other e).2.2 trivial⟩
      match j, h with
      | 0, h => cases h; exact (w _ _ _).mpr fun _ => List.mem_append_left _
      | 1, h => cases h; exact (p _ _ _).mpr fun _ => List.mem_append_right _
      | 2, h => cases h; exact (says_layers _ _ _).mpr id
      | 3, _ => exact (n rfl).elim

end Basis
