import Basis.Upcast
import SpecAudit.Reading
import Types.Proof.Dec.Conv
import Types.Proof.Downcast

/-
03 §3.6.1 and §3.6.2: what a type can do, when its declaration names itself, and
which values can be built at all.
-/

namespace Basis
open Types

variable {H : Hier}

/-! ## A capability is refused only for something that is really there

The table of §3.6.1 (`Hier.asks`) says of the outermost shape what it needs. Of a declaration that names itself this alone settles
nothing: "it has it" and "it has it not" would both fit. -/

/-- `S` fits the table: whoever is in it has nothing outside of it that the table asks for. -/
structure FitsTable (H : Hier) (S : Facet → Ty → Prop) : Prop where
  no : ∀ P t, S P t → H.asks P t ≠ .no
  parts : ∀ P t ps, S P t → H.asks P t = .parts ps → ∀ q ∈ ps, S q.1 q.2
  fields : ∀ P t ps args tys, S P t → H.asks P t = .fields ps args tys → ∀ f ∈ tys, S P ((f ()).subst (.of ps args))

theorem void_only {σ : Subst Unit} (nv : ∀ p, σ.get p ≠ .void) {t : Ty} (h : t.subst σ = .void) : t = .void := by
  cases t with
  | void => rfl
  | param p => rw [subst_param] at h; exact absurd h (nv p)
  | func => rw [subst_func] at h; cases ‹Option Ty› <;> simp [Ty.mkFunc] at h
  | _ => simp at h

theorem lookup_there {l : List (TypeParamId × Ty)} {p : TypeParamId} {t : Ty} (h : l.lookup p = some t) : ∃ q, (q, t) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact ⟨a.1, .head _⟩
    · exact (ih h).imp fun _ => .tail _

theorem no_void {ps : List TypeParam} {args : List Ty} (h : ∀ a ∈ args, a ≠ .void) (p : TypeParamId) : (Subst.of ps args).get p ≠ .void := by
  unfold Subst.get
  split
  · rename_i t e
    obtain ⟨q, m⟩ := lookup_there e
    exact h _ (List.of_mem_zip m).2
  · simp

theorem shaped_not_void {Δ : Env} {t : Ty} (w : ShapedTy H Δ t) : t ≠ .void := by rintro rfl; cases w

/-- What the table asks of a type, it asks of the type with its arguments put in. -/
theorem asks_forward {σ : Subst Unit} (nv : ∀ p, σ.get p ≠ .void) {P Q : Facet} {t u : Ty} {ps : List (Facet × Ty)}
    (a : H.asks P t = .parts ps) (m : (Q, u) ∈ ps) : ∃ qs, H.asks P (t.subst σ) = .parts qs ∧ (Q, u.subst σ) ∈ qs := by
  have func (xs ys : List Ty) (r : Option Ty) (t : Ty) (m : (Q, u) ∈ funcParts xs ys r t) : ∃ zs,
      (∀ a, Ty.subst σ (.func a xs ys r t) = .func a (xs.map (Ty.subst σ)) zs (r.map (Ty.subst σ)) (t.subst σ)) ∧
      (Q, u.subst σ) ∈ funcParts (xs.map (Ty.subst σ)) zs (r.map (Ty.subst σ)) (t.subst σ) := by
    simp only [funcParts, List.mem_map, List.mem_append, Prod.mk.injEq] at m
    obtain ⟨v, m, rfl, rfl⟩ := m
    have ret (m : v ∈ if t = .void then [] else [t]) : v.subst σ ∈ if t.subst σ = .void then [] else [t.subst σ] := by
      split at m
      · cases m
      · rename_i ne
        cases List.mem_singleton.mp m
        rw [ite_eq_right (mt (void_only nv) ne)]
        exact .head _
    cases r with
    | none =>
      refine ⟨ys.map (Ty.subst σ), fun _ => subst_func .., ?_⟩
      refine List.mem_map.mpr ⟨v.subst σ, ?_, rfl⟩
      simp only [Option.toList_none, List.not_mem_nil, or_false, Option.map_none, List.mem_append] at m ⊢
      rcases m with (m | m) | m
      · exact .inl (.inl (List.mem_map_of_mem m))
      · exact .inl (.inr (List.mem_map_of_mem m))
      · exact .inr (ret m)
    | some r =>
      refine ⟨dropTail (r.subst σ) (ys.map (Ty.subst σ)), fun _ => subst_func .., ?_⟩
      refine List.mem_map.mpr ⟨v.subst σ, ?_, rfl⟩
      simp only [Option.toList_some, Option.map_some, List.mem_append, List.mem_singleton] at m ⊢
      rcases m with ((m | m) | m) | m
      · exact .inl (.inl (.inl (List.mem_map_of_mem m)))
      · obtain ⟨n, e⟩ := dropTail_append (r.subst σ) (ys.map (Ty.subst σ))
        have : v.subst σ ∈ ys.map (Ty.subst σ) := List.mem_map_of_mem m
        rw [e] at this
        rcases List.mem_append.mp this with h | h
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr (List.eq_of_mem_replicate h))
      · cases m; exact .inl (.inr rfl)
      · exact .inr (ret m)
  cases t with
  | param p => cases P <;> (simp only [Hier.asks, yes, Ask.parts.injEq] at a; subst a; cases m)
  | func b xs ys r t =>
    rcases asks_func H P b with h | h | h
    · rw [h] at a; cases a
    · rw [h] at a; cases a; cases m
    · rw [h] at a
      cases a
      obtain ⟨zs, e, m⟩ := func xs ys r t m
      exact ⟨_, by rw [e, h], m⟩
  | struct_ s as =>
    exfalso
    cases P <;> simp only [Hier.asks, Hier.askFields, ask, yes, reduceCtorEq] at a
    all_goals (repeat' (split at a)) <;> first | (cases a; done) | (cases a; cases m)
  | enum_ e as =>
    exfalso
    cases e <;> cases P <;> simp only [Hier.asks, Hier.askFields, ask, yes, reduceCtorEq] at a
    all_goals (repeat' (split at a)) <;> first | (cases a; done) | (cases a; cases m)
  | builtin b =>
    exfalso
    cases P <;> simp only [Hier.asks, ask, yes, reduceCtorEq] at a
    all_goals (repeat' (split at a)) <;> first | (cases a; done) | (cases a; cases m)
  | _ =>
    cases P <;> simp only [Hier.asks, yes, reduceCtorEq, Ask.parts.injEq] at a <;>
      first
      | (cases a; done)
      | (subst a; cases m; done)
      | (subst a; simp only [subst_option, subst_array, subst_dict, subst_result, subst_signal, subst_record, Hier.asks]
         exact ⟨_, rfl, by simp only [List.mem_cons, List.mem_map, Prod.mk.injEq, List.not_mem_nil, or_false] at m ⊢; grind⟩)

/-- What fits the table lacks nothing that a finite path through the declarations reaches. -/
theorem FitsTable.lacks_nothing (wf : Shaped H) {S : Facet → Ty → Prop} (f : FitsTable H S) {P : Facet} {t : Ty} {r : Need}
    (n : Needs H P t r) : ∀ {Δ : Env}, ShapedTy H Δ t → ∀ σ : Subst Unit, (∀ p, σ.get p ≠ .void) → S P (t.subst σ) →
      r ≠ .never ∧ ∀ p Q, r = .of p Q → S Q (σ.get p) := by
  rename_i Δ
  induction n generalizing Δ with
  | @never P t a =>
    intro _ σ _ s
    have np : ∀ p, t ≠ .param p := by rintro p rfl; cases P <;> cases a
    obtain ⟨_, hp, hf⟩ := asks_subst (H := H) σ (P := P) np
    refine absurd ?_ (f.no _ _ s)
    cases e : H.asks P (t.subst σ) with
    | no => rfl
    | parts ps => obtain ⟨_, e, _⟩ := hp _ e; rw [a] at e; cases e
    | fields ps args tys => obtain ⟨_, e, _⟩ := hf _ _ _ e; rw [a] at e; cases e
  | param P p =>
    intro _ σ _ s
    refine ⟨by simp, fun q Q e => ?_⟩
    cases e
    simpa using s
  | part a m _ ih =>
    intro w σ nv s
    obtain ⟨qs, e, m'⟩ := asks_forward nv a m
    exact ih (wf_part w a m) σ nv (f.parts _ _ _ s e _ m')
  | @field P t ps args tys g a m _ ih =>
    intro w σ nv s
    obtain ⟨l, wa, wt⟩ := wf_fields wf w a
    exact absurd rfl (ih (wt g m) _ (args_apart wa nv) (field_there f nv a m s)).1
  | @arg P Q t ps args tys g p r a m n₁ _ ih₁ ih₂ =>
    intro w σ nv s
    obtain ⟨l, wa, wt⟩ := wf_fields wf w a
    have mp := needs_scope wf n₁ (wt g m) p Q rfl
    have := (ih₁ (wt g m) _ (args_apart wa nv) (field_there f nv a m s)).2 p Q rfl
    rw [get_of_map _ _ _ _ l mp] at this
    exact ih₂ (wa _ (get_mem l mp)) σ nv this
where
  args_apart {Δ : Env} {ps : List TypeParam} {args : List Ty} {σ : Subst Unit} (wa : ∀ a ∈ args, ShapedTy H Δ a)
      (nv : ∀ p, σ.get p ≠ .void) : ∀ p, (Subst.of ps (args.map (Ty.subst σ))).get p ≠ .void :=
    no_void fun a m => by
      obtain ⟨b, mb, rfl⟩ := List.mem_map.mp m
      exact fun e => shaped_not_void (wa b mb) (void_only nv e)
  field_there {S : Facet → Ty → Prop} (f : FitsTable H S) {P : Facet} {t : Ty} {ps : List TypeParam} {args : List Ty} {tys : List (Unit → Ty)} {g : Unit → Ty}
      {σ : Subst Unit} (_ : ∀ p, σ.get p ≠ .void) (a : H.asks P t = .fields ps args tys) (m : g ∈ tys) (s : S P (t.subst σ)) :
      S P ((g ()).subst (.of ps (args.map (Ty.subst σ)))) := by
    have np : ∀ p, t ≠ .param p := by rintro p rfl; cases P <;> cases a
    obtain ⟨hn, hp, hf⟩ := asks_subst (H := H) σ (P := P) np
    cases e : H.asks P (t.subst σ) with
    | no => rw [hn e] at a; cases a
    | parts ps => obtain ⟨_, e, _⟩ := hp _ e; rw [a] at e; cases e
    | fields ps' args' tys' =>
      obtain ⟨as, e', rfl⟩ := hf _ _ _ e
      rw [a] at e'; cases e'
      exact f.fields _ _ _ _ _ s e g m

/-- **The capabilities of §3.6.1 are the largest that fit the table**: a type has one unless a finite path through the declarations comes to
something that lacks it. So `Chain[X]` is ordered where `X` is, though its tail is a `Chain[X]` again (principle 4.22: a refusal needs
something wrong). -/
theorem has_largest (wf : Shaped H) :
    FitsTable H (fun P t => ShapedTy H [] t ∧ Has H [] P t) ∧
    ∀ S, FitsTable H S → ∀ P t, ShapedTy H [] t → S P t → Has H [] P t := by
  refine ⟨⟨fun P t h a => not_has_no a h.2, fun P t ps h a q m => ⟨wf_part h.1 a m, has_part h.2 a m⟩, fun P t ps args tys h a f m => ?_⟩,
    fun S f P t w s r n => ?_⟩
  · obtain ⟨l, wa, wt⟩ := wf_fields wf h.1 a
    refine ⟨(wt f m).subst (of_shaped l wa), fun r n => ?_⟩
    rcases needs_subst wf n (wt f m) rfl with n | ⟨p, Q, n, n'⟩
    · exact (h.2 _ (.field a m n)).elim
    · exact h.2 _ (.arg a m n n')
  · have := f.lacks_nothing wf n w [] (by simp [Subst.get]) (by rwa [subst_nil w])
    cases r with
    | never => exact absurd rfl this.1
    | of p Q => exact absurd (needs_scope wf n w p Q rfl) (by simp)

theorem largest_met : FitsTable SpecAudit.H (fun P t => ShapedTy SpecAudit.H [] t ∧ Has SpecAudit.H [] P t) := (has_largest SpecAudit.shaped).1
met has_largest by largest_met

/-! ## A type is finite just where it has a value

A value is a tree, and a tree in Lean has an end. -/

inductive Tree where
  /-- An object, a task, a function, a signal, an empty container or an empty `T?`: made in one step. -/
  | leaf
  /-- A value of a type parameter, which the caller has made. -/
  | given
  | ok (v : Tree)
  | err (v : Tree)
  | fields (vs : List Tree)
  | plain
  | case (name : NameId) (vs : List Tree)

mutual
/-- `v` is a value of `t`, given values of the parameters in `Φ`. -/
def Tree.Is (H : Hier) (Φ : TypeParamId → Prop) : Tree → Ty → Prop
  | .leaf, t => t.isLeaf = true
  | .given, t => ∃ p, t = .param p ∧ Φ p
  | .ok v, t => ∃ a e, t = .result a e ∧ v.Is H Φ a
  | .err v, t => ∃ a e, t = .result a e ∧ v.Is H Φ e
  | .fields vs, t => (∃ ns ts, t = .record ns ts ∧ Tree.Are H Φ vs ts) ∨
      ∃ s args e, t = .struct_ s args ∧ H.struct? s = some e ∧
        Tree.Are H Φ vs (e.fields.map fun f => (H.fieldTy s f.name).subst (.of e.typeParams args))
  | .plain, t => ∃ e args, t = .enum_ e args ∧ H.isPlainEnum e = true
  | .case c vs, t => ∃ d args ps cs fs, t = .enum_ (.script d) args ∧ H.enum? d = some ⟨ps, .payload cs⟩ ∧ (c, fs) ∈ cs ∧
        Tree.Are H Φ vs (fs.map fun f => f.2.subst (.of ps args))

def Tree.Are (H : Hier) (Φ : TypeParamId → Prop) : List Tree → List Ty → Prop
  | [], [] => True
  | v :: vs, t :: ts => v.Is H Φ t ∧ Tree.Are H Φ vs ts
  | _, _ => False
end

theorem Tree.all {Φ : TypeParamId → Prop} {ts : List Ty} (h : ∀ t ∈ ts, ∃ v : Tree, v.Is H Φ t) : ∃ vs, Tree.Are H Φ vs ts := by
  induction ts with
  | nil => exact ⟨[], trivial⟩
  | cons t ts ih =>
    obtain ⟨v, hv⟩ := h t (.head _)
    obtain ⟨vs, hvs⟩ := ih fun t m => h t (.tail _ m)
    exact ⟨v :: vs, hv, hvs⟩

theorem Tree.finite {Φ : TypeParamId → Prop} (v : Tree) : ∀ t : Ty, v.Is H Φ t → Finite H Φ t := by
  induction v using Tree.rec (motive_2 := fun vs => ∀ ts : List Ty, Tree.Are H Φ vs ts → ∀ t ∈ ts, Finite H Φ t) with
  | leaf => intro t h; exact .leaf h
  | given => rintro _ ⟨p, rfl, h⟩; exact .param h
  | ok v ih => rintro _ ⟨a, e, rfl, h⟩; exact .ok (ih _ h)
  | err v ih => rintro _ ⟨a, e, rfl, h⟩; exact .err (ih _ h)
  | fields vs ih =>
    rintro _ (⟨ns, ts, rfl, h⟩ | ⟨s, args, e, rfl, hs, h⟩)
    · exact .record (ih _ h)
    · exact .struct_ hs fun f m => ih _ h _ (List.mem_map_of_mem (f := fun f : Field => (H.fieldTy s f.name).subst (.of e.typeParams args)) m)
  | plain => rintro _ ⟨e, args, rfl, h⟩; exact .plain h
  | case c vs ih =>
    rintro _ ⟨d, args, ps, cs, fs, rfl, he, m, h⟩
    exact .case he m fun f mf => ih _ h _ (List.mem_map_of_mem (f := fun f : NameId × Ty => f.2.subst (.of ps args)) mf)
  | nil => rename_i ts h t m; cases ts with | nil => cases m | cons => exact h.elim
  | cons v vs hv hvs =>
    rename_i ts h u m
    cases ts with
    | nil => cases m
    | cons t ts =>
      rcases List.mem_cons.mp m with rfl | m
      · exact hv _ h.1
      · exact hvs _ h.2 u m

/-- **A type is finite (§3.6.2) just where some value of it can be made in finitely many steps.** -/
theorem finite_derived {Φ : TypeParamId → Prop} {t : Ty} : Finite H Φ t ↔ ∃ v : Tree, v.Is H Φ t := by
  refine ⟨fun f => ?_, fun ⟨v, h⟩ => v.finite _ h⟩
  induction f with
  | leaf h => exact ⟨.leaf, h⟩
  | param h => exact ⟨.given, _, rfl, h⟩
  | ok _ ih => obtain ⟨v, h⟩ := ih; exact ⟨.ok v, _, _, rfl, h⟩
  | err _ ih => obtain ⟨v, h⟩ := ih; exact ⟨.err v, _, _, rfl, h⟩
  | record _ ih => obtain ⟨vs, h⟩ := Tree.all ih; exact ⟨.fields vs, .inl ⟨_, _, rfl, h⟩⟩
  | struct_ hs _ ih =>
    obtain ⟨vs, h⟩ := Tree.all (H := H) fun t m => by obtain ⟨f, mf, rfl⟩ := List.mem_map.mp m; exact ih f mf
    exact ⟨.fields vs, .inr ⟨_, _, _, rfl, hs, h⟩⟩
  | plain h => exact ⟨.plain, _, _, rfl, h⟩
  | @case d args ps cs c he m _ ih =>
    obtain ⟨vs, h⟩ := Tree.all (H := H) fun t m => by obtain ⟨f, mf, rfl⟩ := List.mem_map.mp m; exact ih f mf
    exact ⟨.case c.1 vs, _, _, _, _, _, rfl, he, m, h⟩

/-- An `Ok` has a value inside. That an `Err` could be made does not help it. -/
theorem side_needed {Φ : TypeParamId → Prop} {v : Tree} {a e : Ty} :
    ((Tree.ok v).Is H Φ (.result a e) ↔ v.Is H Φ a) ∧ ((Tree.err v).Is H Φ (.result a e) ↔ v.Is H Φ e) := by
  constructor <;> constructor
  · rintro ⟨_, _, h, i⟩; cases h; exact i
  · exact fun i => ⟨_, _, rfl, i⟩
  · rintro ⟨_, _, h, i⟩; cases h; exact i
  · exact fun i => ⟨_, _, rfl, i⟩

theorem side_met : (Tree.ok .leaf).Is SpecAudit.H (fun _ => True) (.result SpecAudit.int .void) := side_needed.1.mpr rfl
met side_needed by side_met

/-- `struct Loop: var next: Loop = f()` has a default value and an order, going by its fields, and no value (§3.6.2). So a bound `Default` asks
for a finite type beside. -/
theorem default_builds_nothing : Has SpecAudit.H [] .default SpecAudit.Loop ∧ ¬ ∃ v : Tree, v.Is SpecAudit.H (fun _ => True) SpecAudit.Loop :=
  ⟨SpecAudit.loop_default, fun h => SpecAudit.loop_not_finite _ (finite_derived.mpr h)⟩

/-- Of `enum Grow[X] { End, Link(x: X, tail: Grow[Task[X]]) }` no type is ordered or can be encoded: the tail needs it of a task. -/
theorem grow_never : (∀ t, ¬ Has SpecAudit.H [] .ord (SpecAudit.Grow t)) ∧ ∀ t, ¬ Has SpecAudit.H [] .data (SpecAudit.Grow t) :=
  ⟨fun t => SpecAudit.grow_never t _ (.inl rfl), fun t => SpecAudit.grow_never t _ (.inr rfl)⟩

/-- `enum Chain[X] { End, Link(x: X, tail: Chain[X]) }` is ordered just where `X` is. -/
theorem chain_ordered {t : Ty} (w : ShapedTy SpecAudit.H [] t) :
    Has SpecAudit.H [] .ord (SpecAudit.Chain t) ↔ Has SpecAudit.H [] .ord t := by
  have asks : ∃ g, SpecAudit.H.asks .ord (SpecAudit.Chain t) = .fields [SpecAudit.par (SpecAudit.did 40) 0] [t] g ∧
      ∀ f ∈ g, f () = SpecAudit.pOf (SpecAudit.did 40) 0 ∨ f () = SpecAudit.Chain (SpecAudit.pOf (SpecAudit.did 40) 0) :=
    ⟨_, rfl, by intro f m; simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> simp⟩
  have first : ∃ g, SpecAudit.H.asks .ord (SpecAudit.Chain t) = .fields [SpecAudit.par (SpecAudit.did 40) 0] [t] g ∧
      ∃ f ∈ g, f () = SpecAudit.pOf (SpecAudit.did 40) 0 := ⟨_, rfl, _, .head _, rfl⟩
  have wc : ShapedTy SpecAudit.H [] (SpecAudit.Chain t) := .enum_ rfl rfl (by simpa using w)
  have fits := (has_largest SpecAudit.shaped).1
  constructor
  · intro h
    obtain ⟨g, a, f, m, e⟩ := first
    have := fits.fields .ord _ _ _ _ ⟨wc, h⟩ a f m
    rw [e] at this
    exact this.2
  · intro h
    obtain ⟨g, b, all⟩ := asks
    refine (has_largest SpecAudit.shaped).2 (fun P u => P = .ord ∧ u = SpecAudit.Chain t ∨ ShapedTy SpecAudit.H [] u ∧ Has SpecAudit.H [] P u)
      ⟨?_, ?_, ?_⟩ .ord _ wc (.inl ⟨rfl, rfl⟩)
    · rintro _ _ (⟨rfl, rfl⟩ | k) a
      · rw [b] at a; cases a
      · exact fits.no _ _ k a
    · rintro _ _ ps (⟨rfl, rfl⟩ | k) a q m
      · rw [b] at a; cases a
      · exact .inr (fits.parts _ _ _ k a q m)
    · rintro _ _ ps args tys (⟨rfl, rfl⟩ | k) a f m
      · rw [b] at a; cases a
        rcases all f m with e | e <;> rw [e]
        · exact .inr ⟨w, h⟩
        · exact .inl ⟨rfl, rfl⟩
      · exact .inr (fits.fields _ _ _ _ _ k a f m)

theorem chain_met : Has SpecAudit.H [] .ord (SpecAudit.Chain SpecAudit.int) := (chain_ordered (.builtin _)).mpr (has_yes (by simp) rfl)
met chain_ordered by chain_met

/-- There is a function that says which types have a capability, and a function in Lean comes to an end: also for a declaration that names
itself with other arguments, as `Grow` does. -/
theorem capability_decided (wf : Shaped H) {Δ : Env} {P : Facet} {t : Ty} (w : ShapedTy H Δ t) : has H Δ P t = true ↔ Has H Δ P t := has_iff wf w

theorem decided_met : has SpecAudit.H [] .ord (SpecAudit.Chain SpecAudit.int) = true ↔ Has SpecAudit.H [] .ord (SpecAudit.Chain SpecAudit.int) :=
  capability_decided SpecAudit.shaped (.enum_ rfl rfl (by simpa using .builtin _))
met capability_decided by decided_met

/-- What crosses can be encoded, and a key of a shared dictionary crosses (§3.6.1 item 3). -/
theorem capability_implies {Δ : Env} (t : Ty) : (Has H Δ .native t → Has H Δ .data t) ∧ (Has H Δ .key t → Has H Δ .native t ∧ Has H Δ .data t) :=
  have i := has_implies (H := H) (Δ := Δ) t
  ⟨i.1, fun k => ⟨(i.2.2 k).2, i.1 (i.2.2 k).2⟩⟩

/-- Of what can stand at the place of a type, only a `Variant` and a nullable one can be empty (§3.6.1 item 1). -/
theorem two_can_be_empty {t : Ty} (w : ShapedTy H [] t) : Has H [] .notNil t ∨ t = .variant ∨ ∃ u, t = .option u := by
  cases t with
  | variant => exact .inr (.inl rfl)
  | option u => exact .inr (.inr ⟨u, rfl⟩)
  | void => cases w
  | param p => cases w with | param h => simp [Env.bound?] at h
  | _ => exact .inl (has_yes (by simp) rfl)

theorem two_met : Has SpecAudit.H [] .notNil SpecAudit.int ∨ SpecAudit.int = .variant ∨ ∃ u, SpecAudit.int = .option u := two_can_be_empty (.builtin _)
met two_can_be_empty by two_met

/-- Every type that `T: NativeKey & Ord` lets in has no empty value, so its `T?` crosses. The text does not draw this from two bounds together. -/
theorem key_and_order {t : Ty} (w : ShapedTy H [] t) (key : Has H [] .key t) (ord : Has H [] .ord t) : Has H [] .native (.option t) := by
  have n := (capability_implies t).2 key |>.1
  refine has_two (by simp) rfl n ?_
  rcases two_can_be_empty w with h | rfl | ⟨u, rfl⟩
  · exact h
  · exact absurd key (not_has_no rfl)
  · have o := has_part (Q := .object) key rfl (.head _)
    have k := has_part (Q := .ord) ord rfl (.head _)
    have w : ShapedTy H [] u := by cases w; assumption
    cases u with
    | param p => cases w with | param h => simp [Env.bound?] at h
    | cls | iface | packedScene => exact absurd k (not_has_no rfl)
    | _ => exact absurd o (not_has_no rfl)

theorem key_and_order_met : Has SpecAudit.H [] .native (.option SpecAudit.int) :=
  key_and_order (.builtin _) (has_yes (by simp) rfl) (has_yes (by simp) rfl)
met key_and_order by key_and_order_met

/-! ## What holds of a body holds of each use (02 §2.7.3)

Whatever the type arguments are, as long as they meet the bounds. -/

theorem checked_once (wf : Shaped H) {Δ Δ' : Env} {σ : Subst Unit} (m : Meets H Δ Δ' σ) (fill : Fills H Δ Δ' σ) {s : Ty} (w : ShapedTy H Δ s) :
    (∀ t, Sub H Δ s t → Sub H Δ' (s.subst σ) (t.subst σ)) ∧ (∀ t, Keeps H Δ s t → Keeps H Δ' (s.subst σ) (t.subst σ)) ∧
    (∀ P, Has H Δ P s → Has H Δ' P (s.subst σ)) ∧
    ∀ o t k, Conv H Δ o s t k → ∃ k', Conv H Δ' o (s.subst σ) (t.subst σ) k' :=
  ⟨fun _ h => h.subst wf m, fun _ h => h.subst wf m, fun _ h => h.subst wf m w, fun _ _ _ h => h.subst wf m fill w⟩

theorem once_met : Sub SpecAudit.H [] (SpecAudit.A.subst []) (SpecAudit.I.subst []) :=
  (checked_once (Δ := []) (Δ' := []) (σ := []) SpecAudit.shaped nofun (by simp [Fills, Env.bound?]) (SpecAudit.shaped_cls rfl rfl)).1 _
    (by simpa [IfaceApp.ty] using Sub.implements (Δ := []) (args := []) (i := ⟨SpecAudit.did 20, []⟩) rfl rfl (.head _))
met checked_once by once_met

/-- The type arguments have to meet every bound, each by itself, and nothing else: just then each view and each capability that is proved in the
body holds of the arguments too (02 §2.7.1 item 2, §2.7.2 item 1). -/
theorem bounds_derived (wf : Shaped H) {Δ Δ' : Env} {σ : Subst Unit} :
    Meets H Δ Δ' σ ↔ (∀ s t, Sub H Δ s t → Sub H Δ' (s.subst σ) (t.subst σ)) ∧ ∀ P s, ShapedTy H Δ s → Has H Δ P s → Has H Δ' P (s.subst σ) := by
  refine ⟨fun m => ⟨fun _ _ h => h.subst wf m, fun _ _ w h => h.subst wf m w⟩, fun ⟨sub, has_⟩ p b e => ⟨fun u m => ?_, fun c m => ?_⟩⟩
  · exact sub (.param p) u.ty (.param e m)
  · have g : b.Grants c.facet := by cases c <;> simp [Cap.facet, Bound.Grants, m]
    exact has_ c.facet (.param p) (.param (by rw [e]; rfl)) (has_param.mpr ⟨b, e, g⟩)

/-- With `X ≤ A` for a bound and `A` itself for the argument. -/
theorem meets_met : Meets SpecAudit.H SpecAudit.BelowA [] [(SpecAudit.X, SpecAudit.A)] := by
  intro p b h
  by_cases e : p = SpecAudit.X
  · subst e
    simp only [Env.bound?, List.find?, beq_self_eq_true, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨fun u m => ?_, by simp⟩
    cases List.mem_singleton.mp m
    exact .refl _
  · simp [Env.bound?, Ne.symm e] at h

theorem derived_met : Meets SpecAudit.H SpecAudit.BelowA [] [(SpecAudit.X, SpecAudit.A)] :=
  (bounds_derived SpecAudit.shaped).mpr ⟨fun _ _ h => h.subst SpecAudit.shaped meets_met, fun _ _ w h => h.subst SpecAudit.shaped meets_met w⟩
met bounds_derived by derived_met

/-- A type parameter without a bound proves nothing of itself. -/
theorem open_proves_nothing {Δ : Env} {p : TypeParamId} (b : Δ.bound? p = some {}) (P : Facet) : ¬ Has H Δ P (.param p) := by
  rw [has_param]
  rintro ⟨c, e, g⟩
  cases b.symm.trans e
  cases P <;> simp [Bound.Grants] at g

theorem open_met_nothing : ¬ Has SpecAudit.H [⟨SpecAudit.X, {}⟩] .ord (.param SpecAudit.X) := open_proves_nothing rfl _
met open_proves_nothing by open_met_nothing

/-- `X ≤ I[X]` goes one step: the type arguments of the bound stand as they are written. -/
theorem bound_steps_once {Δ : Env} {p : TypeParamId} {b : Bound} {u : Upper} (e : Δ.bound? p = some b) (m : u ∈ b.uppers) : Sub H Δ (.param p) u.ty :=
  .param e m

theorem steps_met : Sub SpecAudit.H SpecAudit.BelowA (.param SpecAudit.X) SpecAudit.A := bound_steps_once rfl (u := .cls ⟨.script (SpecAudit.did 12), []⟩) (.head _)
met bound_steps_once by steps_met

/-- Each bound is taken by itself: no two of them together give a third (03 §3.6.1 item 3). -/
theorem bounds_apart {Δ : Env} {p : TypeParamId} {b : Bound} (e : Δ.bound? p = some b) (P : Facet) : Has H Δ P (.param p) ↔ b.Grants P := by
  rw [has_param]
  exact ⟨fun ⟨c, e', g⟩ => by cases e.symm.trans e'; exact g, fun g => ⟨b, e, g⟩⟩

theorem bounds_met : Has SpecAudit.H SpecAudit.Nat' .native (.param SpecAudit.X) ↔ (⟨[], [.native]⟩ : Bound).Grants .native := bounds_apart rfl _
met bounds_apart by bounds_met

end Basis
