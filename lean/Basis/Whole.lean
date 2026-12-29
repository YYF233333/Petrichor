import Basis.Determined
import Basis.EngineConvert

/-
The whole of `s ⇒ t` (03 §3.1.1), for types without open parameters, written down a second time by single steps. The two are equally long
and agree. That is a check of the one against the other, and no derivation from less.
-/

namespace Basis
open Types

variable {gives : Question → String} {H : Hier} {ex : Pair → Prop} {truth : Prop} {o : Origin}

/-- What has a meaning as an assignment. An inductive relation has what its steps give and nothing else, and that is principle A2.1: what nothing
gives a meaning is not added. `ex` has the pairs that lose something and are taken all the same, and `truth` says whether a truth value goes to a number. -/
inductive Meant (gives : Question → String) (H : Hier) (ex : Pair → Prop) (truth : Prop) : Origin → Ty → Ty → Prop where
  /-- What goes up needs nothing done (A2.3). `void` has no value. -/
  | up {o : Origin} {s t : Ty} : s ≠ .void → Types.Keeps H [] s t → Meant gives H ex truth o s t
  /-- GDScript's assignments (A1.2), but for what makes one value of two or another container (A4.1), and what is about to change (A1.3). They
  reach the value that is handed over, and nothing that it holds (A4.1). -/
  | own {o : Origin} {s t : Types.Builtin} : o.held = false → Assigns gives s t → ((s, t) ∈ truths → truth) → (MakesOne gives s t ∨ Renews gives s t → ex (s, t)) →
      Meant gives H ex truth o (.builtin s) (.builtin t)
  /-- An enum goes where its number goes (`EnumToNumber`), in the same reach. -/
  | enum {o : Origin} {e : EnumRef} {as : List Ty} {t : Types.Builtin} : o.held = false → H.isPlainEnum e = true → Meant gives H ex truth o (.builtin .int) (.builtin t) →
      Meant gives H ex truth o (.enum_ e as) (.builtin t)
  /-- What crosses to the host (06 §6.1.1) goes into a `Variant` as what crosses. -/
  | host {o : Origin} {s : Ty} : ToHost H [] o s → Meant gives H ex truth o s .variant
  /-- And to the type of the engine's own that it crosses as: an enum to `int`, a typed container, function or signal to the bare one. -/
  | kind {o : Origin} {s : Ty} {b : Types.Builtin} : ToHost H [] o s → (∀ u, s ≠ .option u) → (o.held = true → ∀ e as, s ≠ .enum_ e as) → Env.hostKind [] s = .kind b →
      Meant gives H ex truth o s (.builtin b)
  /-- A new layer goes around (`wrap_determined`). -/
  | wrap {o : Origin} {s t : Ty} : Meant gives H ex truth o s t → Meant gives H ex truth o s (.option t)
  /-- A layer that is there stays (`inside_determined`). -/
  | inside {o : Origin} {s t : Ty} : Meant gives H ex truth o s t →
      Meant gives H ex truth o (.option s) (.option t)
  /-- Each side by itself (`sides_determined`), as what a value holds. -/
  | sides {o : Origin} {a b e f : Ty} : Meant gives H ex truth .side a b → Meant gives H ex truth .side e f → Meant gives H ex truth o (.result a e) (.result b f)
  | settled {o : Origin} {a b : Ty} : Meant gives H ex truth .side a b → Meant gives H ex truth o (.settled a) (.settled b)

/-! ## The text has just this meaning -/

theorem closed_known {s : Ty} (w : ShapedTy H [] s) (nv : s ≠ .variant) (no : ∀ u, s ≠ .option u) : Has H [] .notNil s :=
  notNil_known (by rintro rfl; cases w) nv no (by rintro p rfl; cases w with | param h => simp [Env.bound?] at h)

theorem shaped_layers {n : Nat} {s : Ty} (w : ShapedTy H [] (Ty.options n s)) : ShapedTy H [] s := by
  induction n with
  | zero => exact w
  | succ n ih => cases w with | option w => exact ih w

theorem shaped_void {s : Ty} (w : ShapedTy H [] s) : s ≠ .void := by rintro rfl; cases w

theorem known_layers {s t : Ty} (w : ShapedTy H [] s) (hs : ∀ u, s ≠ .option u) (ht : ∀ u, t ≠ .option u) {n m : Nat} (pos : 1 ≤ m) :
    (∃ k, Conv H [] o (Ty.options n s) (Ty.options m t) k) ↔ (n ≤ m ∨ n = m + 1 ∧ t = .variant ∧ s ≠ .variant) ∧ ∃ k, Conv H [] o s t k :=
  layers_iff hs ht (fun _ nv => closed_known w nv hs) (shaped_void w) pos

/-- Of targets without a written question mark, only `Variant` accepts an optional. -/
theorem from_nullable {u t : Ty} {k : ConvKind} (c : Conv H [] o (.option u) t k) (nt : ∀ v, t ≠ .option v) :
    t = .variant ∧ Has H [] .notNil u ∧ ∃ k, Conv H [] o u .variant k := by
  have host (h : ToHost H [] o (.option u)) : Has H [] .notNil u ∧ ∃ k, Conv H [] o u .variant k := by
    cases h with
    | native h =>
      have n := has_part h rfl (.tail _ (.head _))
      exact ⟨n, _, .toVariant (by rintro rfl; exact not_has_no rfl n) (.native (has_part h rfl (.head _)))⟩
    | nullable e p => exact ⟨has_yes (by simp) rfl, _, .toVariant (by simp) (.signal e p)⟩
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

theorem conv_more {s t : Ty} (w : ShapedTy H [] s) (c : ∃ k, Conv H [] o s t k) :
    (∃ k, Conv H [] o s (.option t) k) ∧ ∃ k, Conv H [] o (.option s) (.option t) k := by
  obtain ⟨es, hs⟩ := options_of_peel s
  obtain ⟨et, ht⟩ := options_of_peel t
  generalize s.peel.1 = n at es; generalize s.peel.2 = a at es hs
  generalize t.peel.1 = m at et; generalize t.peel.2 = b at et ht
  subst es et
  have wa := shaped_layers w
  have prior : (n ≤ m ∨ n = m + 1 ∧ b = .variant ∧ a ≠ .variant) ∧ ∃ k, Conv H [] o a b k := by
    cases m with
    | succ m => exact (known_layers wa hs ht (by omega)).mp c
    | zero =>
      cases n with
      | zero => exact ⟨.inl (by omega), c⟩
      | succ n =>
        obtain ⟨k, c⟩ := c
        obtain ⟨e, nn, k⟩ := from_nullable c ht
        cases n with
        | zero =>
          rw [show b = .variant from e]
          exact ⟨.inr ⟨rfl, rfl, by rintro rfl; exact not_has_no rfl nn⟩, k⟩
        | succ => exact (not_has_no rfl nn).elim
  obtain ⟨le, inner⟩ := prior
  exact ⟨(known_layers (n := n) (m := m + 1) wa hs ht (by omega)).mpr ⟨.inl (by rcases le with h | ⟨h, _⟩ <;> omega), inner⟩,
    (known_layers (n := n + 1) (m := m + 1) wa hs ht (by omega)).mpr
      ⟨le.imp Nat.succ_le_succ (fun h => ⟨congrArg Nat.succ h.1, h.2⟩), inner⟩⟩

theorem meant_layers {s t : Ty} (h : Meant gives H ex truth o s t) {n m : Nat} (r : Conv.Room H [] n m s t) :
    Meant gives H ex truth o (Ty.options n s) (Ty.options m t) := by
  induction n generalizing m with
  | zero =>
    clear r
    induction m with
    | zero => exact h
    | succ m ih => exact .wrap ih
  | succ n ih =>
    cases m with
    | succ m => exact .inside (ih (r.imp Nat.le_of_succ_le_succ (fun p => ⟨Nat.succ.inj p.1, p.2⟩)))
    | zero =>
      obtain ⟨eq, rfl, nn⟩ := r.resolve_left (by omega)
      obtain rfl := Nat.succ.inj eq
      apply Meant.host
      cases h with
      | up _ k => cases fixed_right rfl k; exact (not_has_no rfl nn).elim
      | host host =>
        cases host with
        | signal e p => exact .nullable e p
        | nullable => exact (not_has_no rfl nn).elim
        | native v =>
          refine .native (has_of_parts (by simp [Ty.options]) rfl ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption

theorem no_meaning {t : Ty} : ¬ Meant gives H ex truth o .void t := by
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
    {s t : Ty} (w : ShapedTy H [] s) : (∃ k, Conv H [] o s t k) ↔ Meant gives H Excused False o s t := by
  have table {s t : Types.Builtin} (ne : s ≠ t) := table_facts takes loses copies bools keep (s := s) (t := t) ne
  constructor
  · rintro ⟨k, c⟩
    clear w
    induction c with
    | same v => exact .up v (.refl _)
    | upcast v _ k => exact .up v k
    | @widen o s t free w =>
      have own {s t : Types.Builtin} (w : Types.Widens H (.builtin s) (.builtin t)) : Meant gives H Excused False o (.builtin s) (.builtin t) := by
        have r := table_any.mp w
        have f := (table (widens_apart r)).mp r
        exact .own free f.1 (fun m => absurd m f.2.1) f.2.2
      cases w with
      | enumInt p => exact .kind (.native (has_yes (by simp) (by simp [Hier.asks, p, ask]))) (by simp) (by simp [free]) rfl
      | enumFloat p => exact .enum free p (own .int)
      | _ => exact own (by constructor)
    | option _ _ _ r _ _ ih => exact meant_layers ih r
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
    | wrap _ ih => exact (conv_more w (ih w)).1
    | inside _ ih => cases w with | option w => exact (conv_more w (ih w)).2
    | sides _ _ i j => cases w with | result x y => exact (sides_iff (shaped_void x) (shaped_void y)).1.mpr ⟨i x, j y⟩
    | @settled o a b h i =>
      cases w with
      | settled x =>
        by_cases v : a = .void
        · subst v; exact (no_meaning h).elim
        · exact (sides_iff (e := .variant) (f := .variant) v (by simp)).2.1.mpr (i (x v))

/-! ## So the whole is determined -/

/-- `Meant` as a rule on types that the declarations allow. -/
def meantRule (gives : Question → String) (H : Hier) (ex : Pair → Prop) (truth : Prop) : Origin → Shape H [] → Shape H [] → Prop :=
  fun o s t => Meant gives H ex truth o s.1 t.1

def assignRule (H : Hier) : Origin → Shape H [] → Shape H [] → Prop := fun o s t => ∃ k, Conv H [] o s.1 t.1 k

/-- What is assigned is what has a meaning, by some list of exceptions out of the two that are written down, and either answer on
truth values. -/
def AssignBase (gives : Question → String) (H : Hier) (r : Origin → Shape H [] → Shape H [] → Prop) : Prop :=
  ∃ ex truth, (∀ p, ex p → Excused p) ∧ r = meantRule gives H ex truth

theorem meant_own {s t : Types.Builtin} (h : Meant gives H ex truth o (.builtin s) (.builtin t)) :
    s = t ∨ Assigns gives s t ∧ ((s, t) ∈ truths → truth) ∧ (MakesOne gives s t ∨ Renews gives s t → ex (s, t)) := by
  cases h with
  | up _ k => left; have := fixed_left rfl k; cases this; rfl
  | own _ a n l => exact .inr ⟨a, n, l⟩
  | kind _ _ _ e => cases e; exact .inl rfl

open Classical in
/-- Does the rule take the pair of the engine's own types? -/
noncomputable def takesOwn (r : Origin → Shape H [] → Shape H [] → Prop) (p : Pair) : Bool := decide (r {} ⟨.builtin p.1, .builtin _⟩ ⟨.builtin p.2, .builtin _⟩)

open Classical in
theorem takesOwn_iff (r : Origin → Shape H [] → Shape H [] → Prop) (p : Pair) :
    takesOwn r p = true ↔ r {} ⟨.builtin p.1, .builtin _⟩ ⟨.builtin p.2, .builtin _⟩ := by unfold takesOwn; exact decide_eq_true_iff

/-- The three choices for `s ⇒ t` as a whole, for types without open parameters (03 §3.1.1).

This is not one of the rules that follow from something smaller. `Meant` is as long as `Conv` and its steps are those of `Conv`: what
`conv_meant` shows is that two ways to write the relation down agree, one by a count of layers and one by single steps. What crosses to the host
(`ToHost`, 06 §6.1.1) stands in both of them. For open type parameters see `open_room`. -/
theorem assign_determined (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives) (keep : Kept gives) :
    Determined (AssignBase gives H)
      [⟨rounds takes loses, takesOwn⟩, ⟨tidies takes loses, takesOwn⟩, ⟨truthsApart takes bools, takesOwn⟩] (assignRule H) := by
  have rule_eq : assignRule H = meantRule gives H Excused False :=
    funext fun o => funext fun s => funext fun t => propext (conv_meant takes loses copies bools keep s.2)
  have listed : ∀ p ∈ wholes ++ paths, p.1 ≠ p.2 ∧ p ∈ accepted ∧ p ∈ losses.map (·.types) ∧ p.1 ≠ .bool ∧ p ∉ truths := by decide +kernel
  have own_iff (ex : Pair → Prop) (truth : Prop) {p : Pair} (m : p ∈ wholes ++ paths) :
      takesOwn (meantRule gives H ex truth) p = true ↔ ex p := by
    obtain ⟨ne, a, l, nb, n⟩ := listed p m
    rw [takesOwn_iff]
    constructor
    · intro h
      exact ((meant_own h).resolve_left ne).2.2 (.inl (makes_one loses l nb))
    · exact fun h => .own rfl ((assigns_iff takes ne).mpr a) (fun m => absurd m n) fun _ => h
  have truth_iff (ex : Pair → Prop) (truth : Prop) {p : Pair} (m : p ∈ truths) :
      takesOwn (meantRule gives H ex truth) p = true ↔ truth := by
    have ne : p.1 ≠ p.2 := by revert p; decide
    have more := (truthsApart takes bools).other_meets p (by simpa [truthsApart] using m)
    rw [takesOwn_iff]
    exact ⟨fun h => ((meant_own h).resolve_left ne).2.1 m, fun h => .own rfl more.1 (fun _ => h) fun l => absurd l more.2⟩
  have says_own {c : Choice Pair Bool (Exception gives)} {ps : List Pair} (h : c.taken = (ps.contains ·)) (e : c.other = fun _ => false)
      (sub : ∀ p ∈ ps, p ∈ wholes ++ paths) (ex : Pair → Prop) (truth : Prop) :
      (Entry.mk (α := Origin → Shape H [] → Shape H [] → Prop) c takesOwn).Says (meantRule gives H ex truth) ↔ ∀ p ∈ ps, ex p := by
    simp only [Entry.Says, h, e]
    constructor
    · intro k p m
      have := k p (by simp [m])
      exact (own_iff ex truth (sub p m)).mp (by simpa [m] using this)
    · intro k p n
      have m : p ∈ ps := by simpa using n
      simpa [m] using (own_iff ex truth (sub p m)).mpr (k p m)
  have says_truth (ex : Pair → Prop) (truth : Prop) :
      (Entry.mk (α := Origin → Shape H [] → Shape H [] → Prop) (truthsApart takes bools) takesOwn).Says (meantRule gives H ex truth) ↔ ¬ truth := by
    simp only [Entry.Says, truthsApart]
    constructor
    · intro k h
      have := k (.bool, .int) (by decide)
      rw [(truth_iff ex truth (by decide)).mpr h] at this
      cases this
    · intro h p n
      have m : p ∈ truths := by simpa using n
      simpa using mt (truth_iff ex truth m).mp h
  have w (ex) (truth) := says_own (c := rounds takes loses) rfl rfl (fun _ => List.mem_append_left _) ex truth
  have p (ex) (truth) := says_own (c := tidies takes loses) rfl rfl (fun _ => List.mem_append_right _) ex truth
  have other {ex : Pair → Prop} {truth : Prop} (h : meantRule gives H ex truth = meantRule gives H Excused False) :
      (∀ p ∈ wholes ++ paths, ex p) ∧ ¬ truth := by
    refine ⟨fun p m => (own_iff ex truth m).mp ?_, (says_truth ex truth).mp ?_⟩
    · rw [h]; exact (own_iff _ _ m).mpr m
    · rw [h]; exact (says_truth _ _).mpr id
  rw [rule_eq]
  refine ⟨⟨⟨Excused, False, fun _ => id, rfl⟩, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(w _ _).mpr fun _ => List.mem_append_left _, (p _ _).mpr fun _ => List.mem_append_right _, (says_truth _ _).mpr id⟩
  · rintro _ ⟨ex, truth, sub, rfl⟩ c
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at c
    have e : ex = Excused := funext fun q => propext ⟨sub q, fun m => (List.mem_append.mp m).elim ((w _ _).mp c.1 q) ((p _ _).mp c.2.1 q)⟩
    have e' : truth = False := propext ⟨(says_truth _ _).mp c.2.2, False.elim⟩
    rw [e, e']
  · intro i l
    match i, l with
    | 0, _ =>
      refine ⟨_, ⟨(· ∈ paths), False, fun _ => List.mem_append_right _, rfl⟩, fun j e h n => ?_, fun e => ?_⟩
      · match j, h with
        | 0, _ => exact (n rfl).elim
        | 1, h => cases h; exact (p _ _).mpr fun _ => id
        | 2, h => cases h; exact (says_truth _ _).mpr id
      · exact absurd ((other e).1 (.int, .float) (by decide)) (by decide)
    | 1, _ =>
      refine ⟨_, ⟨(· ∈ wholes), False, fun _ => List.mem_append_left _, rfl⟩, fun j e h n => ?_, fun e => ?_⟩
      · match j, h with
        | 0, h => cases h; exact (w _ _).mpr fun _ => id
        | 1, _ => exact (n rfl).elim
        | 2, h => cases h; exact (says_truth _ _).mpr id
      · exact absurd ((other e).1 (.string, .nodePath) (by decide)) (by decide)
    | 2, _ =>
      refine ⟨_, ⟨Excused, True, fun _ => id, rfl⟩, fun j e h n => ?_, fun e => (other e).2 trivial⟩
      match j, h with
      | 0, h => cases h; exact (w _ _).mpr fun _ => List.mem_append_left _
      | 1, h => cases h; exact (p _ _).mpr fun _ => List.mem_append_right _
      | 2, _ => exact (n rfl).elim

end Basis
