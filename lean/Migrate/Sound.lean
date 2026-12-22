import Migrate.Spec
import Types.Proof.Bounds

/-
What the delivered text has, and what a round never does. Everything here
follows from the relation `Round`, so it holds for any program that computes
it.
-/

namespace Migrate
open Types

variable {P : Type} {H : Hier} {F : Facts P} {σ : Choices}

/-! ## Types that take values unchanged -/

theorem Takes.refl (t : Ty) : Takes H t t := .keeps (.refl t) fun _ => rfl

/-- What goes up to a bare container is that container. -/
theorem keeps_bare {k : Kind} {s : Ty} (h : Keeps H [] s k.bare) : s = k.bare := by
  cases k <;> cases h with | sub h => exact h.tail.resolve_right (by simp [Kind.bare, IsObject])

theorem bare_keeps {k : Kind} {t : Ty} (h : Keeps H [] k.bare t) : t = k.bare := by
  cases k <;> cases h with | sub h => exact (h.head.resolve_right (by simp [Kind.bare, IsObject])).symm

/-- A bare container takes the containers of its kind only. -/
theorem takes_bare {k : Kind} {s : Ty} (h : Takes H k.bare s) : s = k.bare ∨ k.holds s = true := by
  generalize e : k.bare = t at h
  cases h with
  | keeps h => subst e; exact .inl (keeps_bare h)
  | nullable | callable | signal => cases k <;> cases e
  | @bare l _ h => cases k <;> cases l <;> first | exact .inr h | cases e

/-- What takes a bare container is that container. -/
theorem bare_takes {k : Kind} {t : Ty} (h : Takes H t k.bare) : t = k.bare := by
  generalize e : k.bare = s at h
  cases h with
  | keeps h => subst e; exact bare_keeps h
  | nullable o => subst e; cases k <;> exact o.elim
  | @bare l _ h => subst e; cases k <;> cases l <;> cases h
  | callable | signal => cases k <;> cases e

/-- What takes a typed container is that type or the bare container. -/
theorem holds_takes {k : Kind} {s t : Ty} (hs : k.holds s = true) (h : Takes H t s) :
    t = s ∨ t = k.bare := by
  cases h with
  | keeps h =>
    cases k <;> cases s <;> simp [Kind.holds] at hs <;>
      cases h with | sub h => exact .inl (h.head.resolve_right (by simp [IsObject])).symm
  | nullable o => cases k <;> cases s <;> first | exact o.elim | cases hs
  | callable | signal => cases k <;> cases hs
  | @bare l _ h => cases k <;> cases l <;> cases s <;> simp [Kind.holds] at hs h <;> exact .inr rfl

/-- What goes in unchanged goes in by a conversion of the language (03:9-23), from
any expression; a signal only from one that is known to be open to the host. So
the text that is delivered passes the checker at every place that `delivered`
speaks of, but for signals of scripts that go to a `Signal`. -/
theorem Takes.converts {s t : Ty} (h : Takes H t s) (n : s ≠ .void) (o : Origin)
    (open_ : ∀ ps, s = .signal () ps → t ≠ s → o.signal = .host) : ∃ k, Conv H [] o s t k := by
  have up {s t : Ty} (n : s ≠ .void) (h : Keeps H [] s t) : ∃ k, Conv H [] o s t k := by
    by_cases e : s = t
    · subst e; exact ⟨_, .same n⟩
    · exact ⟨_, .upcast n e h⟩
  cases h with
  | keeps h => exact up n h
  | @nullable _ t os l =>
    have ot : IsObject [] t := l.tail.elim (fun e => e ▸ os) id
    obtain ⟨k, c⟩ := up n (.sub l)
    refine ⟨_, .option (n := 0) (m := 1) ?_ ?_ (Nat.le_refl _) (Nat.zero_le _) ?_ ?_ c⟩
    · rintro u rfl; exact os
    · rintro u rfl; exact ot
    · rintro rfl; exact ot.elim
    · intro h
      cases (show Keeps H [] s (.option t) from h) with
      | sub h => exact h.tail.elim (fun e => by subst e; exact os) id
      | option => exact os
  | @bare k _ h a => cases k <;> cases s <;> first | exact ⟨_, .toArray a⟩ | exact ⟨_, .toDict a⟩ | cases h
  | callable a => exact ⟨_, .toCallable a⟩
  | signal a => exact ⟨_, .toSignal (.signal (open_ _ rfl (by simp)) a)⟩

/-- What takes a type of the engine's values, such as `Callable`, is that type. -/
theorem builtin_takes {b : Builtin} {t : Ty}
    (h : Takes H t (.builtin b)) : t = .builtin b := by
  generalize e : (TyN.builtin b : Ty) = s at h
  cases h with
  | keeps h => subst e; exact fixed_left rfl h
  | nullable o => subst e; exact o.elim
  | @bare k _ h => subst e; cases k <;> cases h
  | callable | signal => cases e

theorem Kind.bare_inj {k l : Kind} (h : k.bare = l.bare) : k = l := by
  cases k <;> cases l <;> first | rfl | cases h

theorem Kind.not_holds_bare {k l : Kind} : k.holds l.bare = false := by
  cases k <;> cases l <;> rfl

theorem Kind.holds_unique {k l : Kind} {t : Ty} (h : k.holds t = true) (h' : l.holds t = true) :
    k = l := by
  cases k <;> cases l <;> cases t <;> simp [Kind.holds] at h h' ⊢

theorem Takes.antisymm (wf : Shaped H) {s t : Ty} (hs : ShapedTy H [] s) (ht : ShapedTy H [] t)
    (h : Takes H t s) (h' : Takes H s t) : s = t := by
  cases h with
  | keeps k =>
    cases h' with
    | keeps k' => exact k.antisymm wf hs ht k'
    | nullable o =>
      have := (k.sub_of_object o).head
      rcases this with e | e
      · exact e
      · exact e.elim
    | bare => exact (bare_keeps k).symm
    | callable | signal => exact (fixed_left rfl k).symm
  | nullable o =>
    cases h' with
    | keeps k' =>
      rcases (k'.sub_of_object o).head with e | e
      · exact e.symm
      · exact e.elim
    | nullable o' => exact o'.elim
    | @bare l _ h => cases l <;> cases h
  | bare => exact bare_takes h'
  | callable => exact builtin_takes h'
  | signal => exact builtin_takes h'

/-! ## One answer for each place -/

theorem Joins.unique (wf : Shaped H) {p : Part} {S : Value → Prop} {s t : Ty} (h : Joins H p S s)
    (h' : Joins H p S t) : s = t :=
  Takes.antisymm wf h.2.1.plain.shaped h'.2.1.plain.shaped (h.2.2.2 t h'.2.1 h'.2.2.1)
    (h'.2.2.2 s h.2.1 h.2.2.1)

theorem Says.unique (wf : Shaped H) {last : Prop} {p : Part} {S : Value → Prop} {a b : Answer}
    (h : Says H last p S a) (h' : Says H last p S b) : a = b := by
  cases h with
  | open_ o l =>
    cases h' with
    | open_ | none => rfl
    | type n | wait n => exact absurd ⟨o, l⟩ n
  | none e j =>
    cases h' with
    | open_ | none => rfl
    | type _ j' => exact absurd ⟨_, j'⟩ j
    | wait _ nu ne => exact (e.elim nu ne).elim
  | type n j =>
    cases h' with
    | open_ o l => exact absurd ⟨o, l⟩ n
    | none _ j' => exact absurd ⟨_, j⟩ j'
    | type _ j' => rw [j.unique wf j']
    | wait _ _ ne => exact absurd j.1 ne
  | wait n nu ne =>
    cases h' with
    | open_ o l => exact absurd ⟨o, l⟩ n
    | none e => exact (e.elim nu ne).elim
    | type _ j => exact absurd j.1 ne
    | wait => rfl

theorem Says.total (H : Hier) (last : Prop) (p : Part) (S : Value → Prop) :
    ∃ a, Says H last p S a := by
  by_cases o : S .open_ ∧ last
  · exact ⟨_, .open_ o.1 o.2⟩
  by_cases j : ∃ t, Joins H p S t
  · obtain ⟨t, j⟩ := j; exact ⟨_, .type o j⟩
  by_cases e : S .unknown ∨ ∃ s, S (.of s)
  · exact ⟨_, .none e j⟩
  · exact ⟨_, .wait o (fun h => e (.inl h)) fun h => e (.inr h)⟩

/-- A type that is said takes every value. -/
theorem Says.takes {last : Prop} {p : Part} {S : Value → Prop} {t : Ty}
    (h : Says H last p S (.type t)) (l : last) {v : Value} (m : S v) : TakesValue H t v := by
  cases h with
  | type n j => exact j.2.2.1 v m (by rintro rfl; exact n ⟨m, l⟩)

/-! ## Slots with one container -/

theorem About.linked {s t : Slot} {f : Fact Slot} (h : About F s f) (l : Linked F s t) :
    About F t f := by
  obtain ⟨u, m, e, l'⟩ := h
  exact ⟨u, m, e, l'.trans l⟩

theorem Own.about {s : Slot} {f : Fact Slot} (h : Own F s f) : About F s f := by
  obtain ⟨u, m, e, rfl⟩ := h
  exact ⟨u, m, e, .refl _⟩

theorem Use.own {u : Use Slot P} (m : u ∈ F.uses) : Own F u.slot u.fact := ⟨u, m, rfl, rfl⟩

theorem Content.linked {s t : Slot} (l : Linked F s t) {p : Part} {v : Value}
    (h : Content F σ s p v) : Content F σ t p v := by
  cases h with
  | put a => exact .put (a.linked l)
  | beside b e =>
    refine .beside ?_ e
    cases b with
    | put a => exact .put (a.linked l)
    | flow a n c => exact .flow (a.linked l) n c
  | held a e => exact .held (a.linked l) e

theorem content_eq {s t : Slot} (l : Linked F s t) (p : Part) :
    Content F σ s p = Content F σ t p := by
  funext v; exact propext ⟨.linked l, .linked l.symm⟩

theorem Loose.linked {s t : Slot} {k : Kind} (l : Linked F s t) (h : Loose H F σ s k) :
    Loose H F σ t k := by
  cases h with
  | escapes a => exact .escapes (a.linked l)
  | slot l' c => exact .slot (l'.trans l) c
  | content m c => exact .content m (content_eq l _ ▸ c)
  | empty m d c => exact .empty m d (content_eq l _ ▸ c)

theorem parts_ext {k : Kind} {s t : Ty} (hs : k.holds s = true) (ht : k.holds t = true)
    (h : ∀ p ∈ k.parts, partOf s p = partOf t p) : s = t := by
  cases k <;> cases s <;> simp [Kind.holds] at hs <;>
    cases t <;> simp [Kind.holds] at ht <;> simp_all [Kind.parts, partOf]

/-- One container has one type, whichever slot it is asked through. -/
theorem BoxValue.unique (wf : Shaped H) {s t : Slot} {k : Kind} (l : Linked F s t) {v w : Value}
    (h : BoxValue H F σ s k v) (h' : BoxValue H F σ t k w) : v = w := by
  cases h with
  | bare a =>
    cases h' with
    | bare => rfl
    | typed n | open_ n => exact absurd (a.linked l) n
  | typed n hs ps =>
    cases h' with
    | bare a => exact absurd (a.linked l.symm) n
    | typed _ ht qs =>
      refine congrArg Value.of (parts_ext hs ht fun p m => ?_)
      obtain ⟨u, e, a⟩ := ps p m
      obtain ⟨u', e', a'⟩ := qs p m
      cases (content_eq l p ▸ a).unique wf a'
      rw [e, e']
    | open_ _ m a' => obtain ⟨_, _, a⟩ := ps _ m; cases (content_eq l _ ▸ a).unique wf a'
  | open_ n m a =>
    cases h' with
    | bare b => exact absurd (b.linked l.symm) n
    | typed _ _ qs => obtain ⟨_, _, a'⟩ := qs _ m; cases (content_eq l _ ▸ a).unique wf a'
    | open_ => rfl

theorem BoxValue.total (H : Hier) (F : Facts P) (σ : Choices) (s : Slot) (k : Kind) :
    ∃ v, BoxValue H F σ s k v := by
  by_cases l : Loose H F σ s k
  · exact ⟨_, .bare l⟩
  by_cases w : ∃ p ∈ k.parts, Says H (Last F σ) p (Content F σ s p) .wait
  · obtain ⟨p, m, w⟩ := w; exact ⟨_, .open_ l m w⟩
  have all : ∀ p ∈ k.parts, ∃ u, Says H (Last F σ) p (Content F σ s p) (.type u) := fun p m => by
    obtain ⟨a, h⟩ := Says.total H (Last F σ) p (Content F σ s p)
    cases a with
    | wait => exact absurd ⟨p, m, h⟩ w
    | none => exact absurd (.content m h) l
    | type u => exact ⟨u, h⟩
  cases k with
  | array =>
    obtain ⟨u, h⟩ := all .elem (.head _)
    refine ⟨.of (.array u), .typed l rfl fun p m => ?_⟩
    cases List.mem_singleton.mp m; exact ⟨u, rfl, h⟩
  | dict =>
    obtain ⟨u, h⟩ := all .key (.head _)
    obtain ⟨v, h'⟩ := all .val (.tail _ (.head _))
    refine ⟨.of (.dict u v), .typed l rfl fun p m => ?_⟩
    simp only [Kind.parts, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ⟨u, rfl, h⟩
    · exact ⟨v, rfl, h'⟩

/-! ## A round has one result -/

theorem OnlyBox.unique {s : Slot} {k l : Kind} (h : OnlyBox H F σ s k) (h' : OnlyBox H F σ s l) :
    k = l := by
  obtain ⟨⟨v, g⟩, a⟩ := h
  have a := a v g
  have b := h'.2 v g
  cases v with
  | of t =>
    rcases takes_bare a with rfl | c
    · exact (Kind.bare_inj (bare_takes b)).symm
    · rcases takes_bare b with rfl | d
      · rw [Kind.not_holds_bare] at c; cases c
      · exact Kind.holds_unique c d
  | null => obtain ⟨_, e⟩ := a; cases k <;> cases e
  | unknown | open_ => exact a.elim

theorem Falls.unique {s : Slot} {c d : Choice} (h : Falls H F σ s c) (h' : Falls H F σ s d) :
    c = d := by
  cases h with
  | bare o g =>
    cases h' with
    | bare o' _ => rw [o.unique o']
    | variant n => exact absurd ⟨_, o, g⟩ n
  | variant n =>
    cases h' with
    | bare o g => exact absurd ⟨_, o, g⟩ n
    | variant => rfl

theorem Falls.total (H : Hier) (F : Facts P) (σ : Choices) (s : Slot) : ∃ c, Falls H F σ s c := by
  by_cases h : ∃ k, OnlyBox H F σ s k ∧ ∀ u, σ s = .typed u → Grows H u k.bare
  · obtain ⟨k, o, g⟩ := h; exact ⟨_, .bare o g⟩
  · exact ⟨_, .variant h⟩

theorem Raised.unique (wf : Shaped H) {s : Slot} {c d : Choice} (h : Raised H F σ s c)
    (h' : Raised H F σ s d) : c = d := by
  cases h with
  | stays e =>
    cases h' with
    | stays | none => rfl
    | typed n => exact absurd e n
    | undecided e' | turned e' => rw [e] at e'; cases e'
  | none n a =>
    cases h' with
    | stays | none => rfl
    | typed _ b | undecided _ b => cases a.unique wf b
    | turned _ b x =>
      cases a.unique wf b
      rcases x with x | ⟨_, x, _⟩ <;> cases x
  | typed n a g =>
    cases h' with
    | stays e => exact absurd e n
    | none _ b | undecided _ b => cases a.unique wf b
    | typed _ b _ => cases a.unique wf b; rfl
    | turned e b x =>
      cases a.unique wf b
      rcases x with x | ⟨_, x, ng⟩
      · cases x
      · cases x; exact absurd (g _ e) ng
  | undecided e a =>
    cases h' with
    | stays e' | turned e' => rw [e] at e'; cases e'
    | none _ b | typed _ b => cases a.unique wf b
    | undecided => rfl
  | turned e a x f =>
    cases h' with
    | stays e' | undecided e' => rw [e] at e'; cases e'
    | none _ b =>
      cases a.unique wf b
      rcases x with x | ⟨_, x, _⟩ <;> cases x
    | typed _ b g =>
      cases a.unique wf b
      rcases x with x | ⟨_, x, ng⟩
      · cases x
      · cases x; exact absurd (g _ e) ng
    | turned _ _ _ f' => exact f.unique f'

theorem Raised.total (H : Hier) (F : Facts P) (σ : Choices) (s : Slot) :
    ∃ c, Raised H F σ s c := by
  obtain ⟨a, h⟩ := Says.total H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s)
  obtain ⟨c, f⟩ := Falls.total H F σ s
  cases e : σ s with
  | variant => exact ⟨_, .stays e⟩
  | undecided =>
    have n : σ s ≠ .variant := by rw [e]; simp
    cases a with
    | none => exact ⟨_, .none n h⟩
    | type t => exact ⟨_, .typed n h (by rw [e]; simp)⟩
    | wait => exact ⟨_, .undecided e h⟩
  | typed u =>
    have n : σ s ≠ .variant := by rw [e]; simp
    cases a with
    | none => exact ⟨_, .none n h⟩
    | wait => exact ⟨_, .turned e h (.inl rfl) f⟩
    | type t =>
      by_cases g : Grows H u t
      · exact ⟨_, .typed n h fun x ex => by rw [e] at ex; cases ex; exact g⟩
      · exact ⟨_, .turned e h (.inr ⟨t, rfl, g⟩) f⟩

theorem Raise.unique (wf : Shaped H) {ρ ρ' : Choices} (h : Raise H F σ ρ) (h' : Raise H F σ ρ') :
    ρ = ρ' := by
  funext s
  by_cases l : s < F.size
  · exact ((h s).1 l).unique wf ((h' s).1 l)
  · rw [(h s).2 l, (h' s).2 l]

/-- Some slots fall and the others stay. -/
theorem falls_on {Q : Slot → Prop} {τ τ' : Choices}
    (a : ∀ s, (Q s → Falls H F σ s (τ s)) ∧ (¬ Q s → τ s = σ s))
    (b : ∀ s, (Q s → Falls H F σ s (τ' s)) ∧ (¬ Q s → τ' s = σ s)) : τ = τ' := by
  funext s
  rcases Classical.em (Q s) with c | c
  · exact ((a s).1 c).unique ((b s).1 c)
  · rw [(a s).2 c, (b s).2 c]

/-- A round has at most one result, so it does not depend on the order in which
files are read or facts are listed: `Round` only asks which facts there
are. -/
theorem Round.unique (wf : Shaped H) {τ τ' : Choices} (h : Round H F σ τ) (h' : Round H F σ τ') :
    τ = τ' := by
  cases h with
  | raise r n =>
    cases h' with
    | raise r' _ => exact r.unique wf r'
    | clash r' | settle r' => exact absurd (r.unique wf r') n
  | clash r c a =>
    cases h' with
    | raise r' n => exact absurd (r'.unique wf r) n
    | clash _ _ b => exact falls_on a b
    | settle _ c' => exact absurd c c'
  | settle r c _ a =>
    cases h' with
    | raise r' n => exact absurd (r'.unique wf r) n
    | clash _ c' => exact absurd c' c
    | settle _ _ _ b => exact falls_on a b

/-! ## A run goes on or is over -/

theorem Raise.total (H : Hier) (F : Facts P) (σ : Choices) : ∃ ρ, Raise H F σ ρ := by
  refine ⟨fun s => open Classical in if s < F.size then (Raised.total H F σ s).choose else σ s,
    fun s => ⟨fun l => ?_, fun l => by simp [l]⟩⟩
  simp only [l, ↓reduceIte]
  exact (Raised.total H F σ s).choose_spec

theorem round_or_done (H : Hier) (F : Facts P) (σ : Choices) :
    (∃ τ, Round H F σ τ) ∨ Done H F σ := by
  have fall (Q : Slot → Prop) :
      ∃ τ : Choices, ∀ s, (Q s → Falls H F σ s (τ s)) ∧ (¬ Q s → τ s = σ s) := by
    refine ⟨fun s => open Classical in if Q s then (Falls.total H F σ s).choose else σ s,
      fun s => ⟨fun l => ?_, fun l => by simp [l]⟩⟩
    simp only [l, ↓reduceIte]
    exact (Falls.total H F σ s).choose_spec
  obtain ⟨ρ, r⟩ := Raise.total H F σ
  by_cases n : ρ = σ
  · subst n
    by_cases c : ∃ s, s < F.size ∧ Clash H F ρ s
    · obtain ⟨τ, a⟩ := fall _; exact .inl ⟨τ, .clash r c a⟩
    · by_cases l : Last F ρ
      · exact .inr ⟨r, fun s l h => c ⟨s, l, h⟩, l⟩
      · obtain ⟨τ, a⟩ := fall _; exact .inl ⟨τ, .settle r c l a⟩
  · exact .inl ⟨ρ, .raise r n⟩

theorem Done.no_round (wf : Shaped H) {τ : Choices} (d : Done H F σ) : ¬ Round H F σ τ := by
  intro r
  cases r with
  | raise r n => exact n (r.unique wf d.raised)
  | clash _ x => obtain ⟨s, l, c⟩ := x; exact d.clash s l c
  | settle _ _ x => exact x d.decided

/-! ## The delivered text (T1, T2) -/

/-- **T2.** A type in the delivered text is the least that can be written there
and takes every value that goes in; or it is a bare container, and only
containers of that kind go in. -/
theorem least (d : Done H F σ) {s : Slot} (l : s < F.size) {t : Ty} (e : σ s = .typed t) :
    Says H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s) (.type t) ∨
      ∃ k : Kind, t = k.bare ∧ OnlyBox H F σ s k := by
  have r := (d.raised s).1 l
  rw [e] at r
  cases r with
  | typed _ a _ => exact .inl a
  | turned _ _ _ f => cases f with | bare o _ => exact .inr ⟨_, rfl, o⟩

/-- The type migration gives a container is one that the host can hold. -/
theorem BoxValue.native {s : Slot} {k : Kind} {t : Ty} (h : BoxValue H F σ s k (.of t)) :
    Has H [] .native t := by
  cases h with
  | bare => cases k <;> exact has_yes (by simp [Kind.bare]) rfl
  | typed _ h c =>
    have fits {p : Part} (m : p ∈ k.parts) : ∃ u, partOf t p = some u ∧ Fits H p u := by
      obtain ⟨u, e, s⟩ := c p m
      cases s with | type _ j => exact ⟨u, e, j.2.1⟩
    cases k <;> cases t <;> first | (cases h; done) | skip
    · obtain ⟨u, e, f⟩ := fits (p := .elem) (.head _)
      cases e
      exact has_of_parts (by simp) rfl (by simpa using f.elem (by simp))
    · obtain ⟨u, e, f⟩ := fits (p := .key) (.head _)
      obtain ⟨v, e', g⟩ := fits (p := .val) (.tail _ (.head _))
      cases e; cases e'
      refine has_of_parts (by simp) rfl fun Q u m => ?_
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact f.elem (by simp)
      · exact g.elem (by simp)
      · exact f.key rfl

/-- When the run is over, something is known of every container. -/
theorem BoxValue.known (d : Done H F σ) {s : Slot} {k : Kind} {v : Value}
    (h : BoxValue H F σ s k v) : v = .of k.bare ∧ Loose H F σ s k ∨
      ∃ t, v = .of t ∧ k.holds t = true ∧ ¬ Loose H F σ s k := by
  cases h with
  | bare l => exact .inl ⟨rfl, l⟩
  | typed n h _ => exact .inr ⟨_, rfl, h, n⟩
  | open_ n m a => exact absurd (.empty m d.decided a) n

theorem Done.takes (d : Done H F σ) {s : Slot} (l : s < F.size) {t : Ty} (e : σ s = .typed t)
    {v : Value} (g : Gets F σ (BoxValue H F σ s) s v) : TakesValue H t v := by
  rcases least d l e with a | ⟨k, rfl, o⟩
  · exact a.takes d.decided g
  · cases g with
    | put a => exact o.2 _ (.put a)
    | flow a c => exact o.2 _ (.flow a c)
    | @box k' _ b h =>
      have c : Takes H k.bare k'.bare := o.2 _ (.box b rfl)
      cases Kind.bare_inj (bare_takes c)
      rcases h.known d with ⟨rfl, _⟩ | ⟨t, rfl, h, _⟩
      · exact .refl _
      · exact .bare h (BoxValue.native ‹_›)

/-- A slot that is typed and holds a container that starts as a literal has the
type of that container. -/
theorem box_type (d : Done H F σ) {s : Slot} (l : s < F.size) {t : Ty} (e : σ s = .typed t)
    {k : Kind} (b : Boxed F s k) {v : Value} (h : BoxValue H F σ s k v) : v = .of t := by
  have a := d.takes l e (.box b h)
  rcases h.known d with ⟨rfl, _⟩ | ⟨u, rfl, hu, n⟩
  · rw [bare_takes a]
  · rcases holds_takes hu a with rfl | rfl
    · rfl
    · exact absurd (.slot (.refl s) (.inr ⟨_, e, Kind.not_holds_bare⟩)) n

/-- **T1.** In the delivered text, everything recorded about a typed slot
agrees with its type `t`. A value that goes in, or into the typed container
that the slot holds, goes in unchanged. A slot that `t` comes from is typed,
and as `t` itself where it holds a container that starts as a literal. Such a
container has its type wherever else it goes, and is bare if it goes to a
place without a type. -/
theorem delivered (wf : Shaped H) (wF : WfFacts H F) (d : Done H F σ) {u : Use Slot P}
    (m : u ∈ F.uses) {t : Ty} (e : σ u.slot = .typed t) :
    match u.fact with
    | .put p v => ∀ w, partOf t p = some w → TakesValue H w v
    | .fresh k => k.holds t = true ∨ t = k.bare
    | .flow s => ∃ x, σ s = .typed x ∧ Takes H t x ∧ ((∃ k, Boxed F s k) → x = t)
    | .held v => (∃ k, Boxed F u.slot k ∧ k.holds t = true) → v = t
    | .escapes => ∀ k, Boxed F u.slot k → t = k.bare := by
  obtain ⟨l, wu⟩ := wF u m
  have o := Use.own m
  have c := d.clash _ l
  generalize ef : u.fact = f at o wu
  cases f with
  | put p v =>
    intro w ew
    by_cases hp : p = .whole
    · subst hp; cases ew; exact d.takes l e (.put o)
    · exact Classical.byContradiction fun n => c (.put e o hp ew n fun _ => d.decided)
  | fresh k =>
    have b : Boxed F u.slot k := .fresh m ef
    obtain ⟨v, h⟩ := BoxValue.total H F σ u.slot k
    have ev := box_type d l e b h
    rcases h.known d with ⟨rfl, _⟩ | ⟨x, rfl, hx, _⟩ <;> cases ev
    · exact .inr rfl
    · exact .inl hx
  | flow s =>
    cases es : σ s with
    | undecided => exact absurd es (d.decided s wu)
    | variant =>
      have := d.takes l e (.flow o (.inr es))
      rw [es] at this; exact this.elim
    | typed x =>
      refine ⟨x, es, ?_⟩
      by_cases b : ∃ k, Boxed F s k
      · obtain ⟨k, b⟩ := b
        obtain ⟨v, h⟩ := BoxValue.total H F σ s k
        obtain ⟨w, h'⟩ := BoxValue.total H F σ u.slot k
        have a := box_type d wu es b h
        have a' := box_type d l e (.flow m ef b) h'
        have := h.unique wf (.flow m ef b) h'
        rw [a, a'] at this
        cases this
        exact ⟨.refl _, fun _ => rfl⟩
      · have := d.takes l e (.flow o (.inl fun k h => b ⟨k, h⟩))
        rw [es] at this
        exact ⟨this, fun h => absurd h b⟩
  | held v =>
    rintro ⟨k, b, h⟩
    exact Classical.byContradiction fun n => c (.held e b h o.about n)
  | escapes =>
    intro k b
    have := box_type d l e b (.bare (.escapes o.about))
    cases this; rfl

/-! ## No needless fallback (T3) -/

/-- **T3.** A slot that a round makes a `Variant` has a reason: no type takes all
that goes in, or something unknown does; or it has to fall and not only
containers of one kind go in. It has to fall when the type chosen before does
not lead to the one asked for now, or when, although nothing changes any more,
it clashes with how it is used or is still undecided. Why a container is bare
is `Loose`. -/
theorem variant_reason {τ : Choices} (r : Round H F σ τ) {s : Slot} (l : s < F.size)
    (b : τ s = .variant) (n : σ s ≠ .variant) :
    Says H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s) .none ∨
    (¬ ∃ k, OnlyBox H F σ s k ∧ ∀ u, σ s = .typed u → Grows H u k.bare) ∧
      ((∃ u a, σ s = .typed u ∧ Says H (Last F σ) .whole (Gets F σ (BoxValue H F σ s) s) a ∧
          (a = .wait ∨ ∃ t, a = .type t ∧ ¬ Grows H u t)) ∨
        Raise H F σ σ ∧ (Clash H F σ s ∨ σ s = .undecided)) := by
  have fall {c : Choice} (f : Falls H F σ s c) (e : c = .variant) :
      ¬ ∃ k, OnlyBox H F σ s k ∧ ∀ u, σ s = .typed u → Grows H u k.bare := by
    cases f with
    | bare => cases e
    | variant h => exact h
  cases r with
  | raise h _ =>
    have h := (h s).1 l
    rw [b] at h
    cases h with
    | stays e => exact absurd e n
    | none _ a => exact .inl a
    | turned e a x f => exact .inr ⟨fall f rfl, .inl ⟨_, _, e, a, x⟩⟩
  | clash h _ a =>
    rcases Classical.em (s < F.size ∧ Clash H F σ s) with c | c
    · exact .inr ⟨fall ((a s).1 c) b, .inr ⟨h, .inl c.2⟩⟩
    · exact absurd ((a s).2 c ▸ b) n
  | settle h _ _ a =>
    rcases Classical.em (s < F.size ∧ σ s = .undecided) with c | c
    · exact .inr ⟨fall ((a s).1 c) b, .inr ⟨h, .inr c.2⟩⟩
    · exact absurd ((a s).2 c ▸ b) n

end Migrate
