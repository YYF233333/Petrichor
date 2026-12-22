import Front.Proof.Hier
import Types.Proof.Subst

/-
A written type that resolves names only what exists, with the right number of
type arguments, and so every call that works out a header gives an answer that
meets its item's condition.
-/

namespace Front
open Types
variable {v : DeclView}

/-! ## Type arguments of a scope -/

theorem scope_ids (d : DeclId) :
    ((v.around d).reverse.flatMap fun e => (List.range (v.arity e)).map (⟨e, ·⟩)) = (v.env d).map (·.id) := by
  unfold DeclView.env
  rw [List.map_flatMap]
  congr 1
  funext e
  exact (ownParams_ids e).symm

theorem substAt_eq (d : DeclId) (args : List Ty) : v.substAt d args = Subst.of (v.env d) args := by
  unfold DeclView.substAt Subst.of
  rw [scope_ids]

theorem scopeArgs_eq (d : DeclId) : v.scopeArgs d = (v.env d).map fun p => .param p.id := by
  have := congrArg (List.map fun p => (TyN.param p : Ty)) (scope_ids (v := v) d)
  simpa [DeclView.scopeArgs, List.map_flatMap, Function.comp_def] using this

/-- `args` are type arguments for all parameters in scope in `d`, with a legal
shape in `Δ`. -/
def ArgsOk (v : DeclView) (Δ : Env) (d : DeclId) (args : List Ty) : Prop :=
  args.length = (v.env d).length ∧ ∀ a ∈ args, ShapedTy v.hier Δ a

theorem scopeArgs_ok (d : DeclId) : ArgsOk v (v.env d) d (v.scopeArgs d) := by
  rw [scopeArgs_eq]
  refine ⟨by simp, fun a m => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
  refine .param ?_
  simp only [Env.bound?, Option.isSome_map, List.find?_isSome]
  exact ⟨p, hp, by simp⟩

theorem ArgsOk.fills {Δ : Env} {d : DeclId} {args : List Ty} (h : ArgsOk v Δ d args) :
    Fills v.hier (v.env d) Δ (v.substAt d args) := by
  rw [substAt_eq]; exact of_shaped h.1 h.2

theorem NamedOk.subst {Δ Δ' : Env} {σ : Subst Unit} {x : Named} (h : NamedOk v Δ x)
    (hσ : Fills v.hier Δ Δ' σ) : NamedOk v Δ' (x.subst σ) := by
  cases x with
  | type t => exact ShapedTy.subst h hσ
  | decl d outer =>
    refine ⟨h.1, by simpa using h.2.1, fun a m => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp m
    exact ShapedTy.subst (h.2.2 b hb) hσ
  | _ => trivial

theorem NamedOk.weaken {Δ Δ' : Env} (h : ∀ p, (Δ.bound? p).isSome = true → (Δ'.bound? p).isSome = true)
    {x : Named} (o : NamedOk v Δ x) : NamedOk v Δ' x := by
  cases x with
  | type t => exact ShapedTy.weaken h o
  | decl d outer => exact ⟨o.1, o.2.1, fun a m => ShapedTy.weaken h (o.2.2 a m)⟩
  | _ => trivial

/-! ## What a declaration looks like in the hierarchy -/

theorem hier_cls {d : DeclId} {e : Decl} (h : v.decl? d = some e) (k : e.kind = .cls) :
    ∃ c, v.hier.cls? (.script d) = some c ∧ c.typeParams = v.env d := by
  exact ⟨_, by simp [DeclView.hier, DeclView.cls?, h, k]; rfl, rfl⟩

theorem tyOf_ok {Δ : Env} {d : DeclId} {e : Decl} {args : List Ty} {t : Ty} (h : v.decl? d = some e)
    (ha : ArgsOk v Δ d args) (ht : DeclView.tyOf e.kind d args = some t) : ShapedTy v.hier Δ t := by
  unfold DeclView.tyOf at ht
  split at ht <;> cases ht
  · rename_i k
    obtain ⟨c, hc, hp⟩ := hier_cls h k
    exact .cls hc (by rw [hp]; exact ha.1) ha.2
  · rename_i k
    exact .struct_ (e := _) (by simp [DeclView.hier, DeclView.struct?, h, k]; rfl) ha.1 ha.2
  · rename_i k
    exact .iface (e := _) (by simp [DeclView.hier, DeclView.iface?, h, k]; rfl) ha.1 ha.2
  · rename_i k
    exact .enum_ (e := _) (by simp [DeclView.hier, DeclView.enum?, h, k]; rfl) ha.1 ha.2

theorem env_child (ok : FactsOk v) {d m : DeclId} {e : Decl} (he : v.decl? m = some e)
    (hp : e.parent = some d) : v.env m = v.env d ++ v.ownParams m := by
  unfold DeclView.env
  rw [around_cons ok he hp]
  simp

theorem flatMap_own_nil (ds : List DeclId) (h : ∀ a ∈ ds, v.arity a = 0) : ds.flatMap v.ownParams = [] := by
  rw [List.flatMap_eq_nil_iff]
  exact fun a m => by simp [DeclView.ownParams, h a m]

theorem env_free (ok : FactsOk v) {d : DeclId} (h : v.free d) : (v.env d).length = v.arity d := by
  have n := around_nodup ok d
  have key : ∃ ds, v.around d = d :: ds := by
    rw [DeclView.around]; split
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨ds, e⟩ := key
  unfold DeclView.env
  rw [e] at n ⊢
  have : ∀ a ∈ ds.reverse, v.arity a = 0 := fun a m => by
    have m := List.mem_reverse.mp m
    refine (h a (by simp [e, m])).resolve_left ?_
    rintro rfl
    exact (List.nodup_cons.mp n).1 m
  simp [flatMap_own_nil _ this, ownParams_length]

/-- A class of the host, or of a file. -/
theorem classNamed_ok (ok : FactsOk v) {Δ : Env} {c : ClassRef} (h : v.topClass c) :
    NamedOk v Δ (v.classNamed c) := by
  obtain ⟨hd, top⟩ := h
  have host (h : v.fact (.hostClass c) ≠ none) : ShapedTy v.hier Δ (.cls c []) := by
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp h
    exact .cls (e := g.entry) (hostClass_cls ok hg) rfl (by simp)
  cases c with
  | engine n =>
    refine host ?_
    simp only [DeclView.declared, DeclView.cls?, Option.isSome_map] at hd
    exact Option.isSome_iff_ne_none.mp hd
  | script d =>
    unfold DeclView.classNamed
    cases e : v.decl? d with
    | none =>
      simp only [DeclView.declared, DeclView.cls?, e, Option.isSome_map] at hd
      simp only [e, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact host (Option.isSome_iff_ne_none.mp hd)
    | some x =>
      have a := top d rfl (by simp [e])
      have k : x.kind = .cls := by
        simp only [DeclView.declared, DeclView.cls?, e] at hd
        by_cases k : x.kind = .cls
        · exact k
        · simp [k] at hd
      simp only [e, Option.isSome_some, ite_true]
      exact ⟨⟨x, e, by rw [k]; rfl⟩, by simp [env_free ok a], by simp⟩

theorem enumNamed_ok {Δ : Env} {o : Option NameId} {n : NameId} {b : Bool}
    (h : b = false → v.openEnum o n) : NamedOk v Δ (DeclView.enumNamed o n b) := by
  cases b with
  | true => exact .builtin _
  | false =>
    obtain ⟨e, he, hb⟩ := h rfl
    exact .engineEnum (e := ⟨e.hasZero⟩) (by simp [DeclView.hier, he, hb])

/-! ## Names -/

/-- The items of the first stratum meet their conditions. -/
def NamesOk (v : DeclView) : Prop := ∀ i, v.stratum i = 1 → i.Ok v (v.item i)

def MeaningOk (v : DeclView) (Δ : Env) (m : Option Meaning) : Prop :=
  ∀ x, m = some (.named x) → NamedOk v Δ x

theorem MeaningOk.orElse {Δ : Env} {a b : Option Meaning} (ha : MeaningOk v Δ a) (hb : MeaningOk v Δ b) :
    MeaningOk v Δ (a <|> b) := by
  cases a with
  | none => simpa using hb
  | some m => simpa using ha

theorem ownMeaning_ok (ok : FactsOk v) (nm : NamesOk v) {Δ : Env} {u : Option DeclId} {f : Find}
    {d : DeclId} {args : List Ty} {n : NameId} (ha : ArgsOk v Δ d args) :
    MeaningOk v Δ (v.ownMeaning u f d args n) := by
  intro x hx
  unfold DeclView.ownMeaning at hx
  obtain ⟨m, hm, hx⟩ := List.exists_of_findSome?_eq_some hx
  simp only at hx
  obtain ⟨e, p, he, _, hp, hd⟩ := (ok.named d n m).mp hm
  have decl (k : e.kind.isType = true) (hx : Named.decl m args = x) : NamedOk v Δ x := by
    subst hx
    have : p = d := by
      rcases hd with hd | ⟨c, _⟩
      · exact hd
      · rw [c] at k; cases k
    subst this
    exact ⟨⟨e, he, k⟩, by rw [env_child ok he hp, List.length_append, ownParams_length, ha.1], ha.2⟩
  split at hx
  · rename_i h; rw [he] at h; cases h; exact decl rfl (by simpa using hx)
  · rename_i h; rw [he] at h; cases h; exact decl rfl (by simpa using hx)
  · rename_i h; rw [he] at h; cases h; exact decl rfl (by simpa using hx)
  · rename_i h; rw [he] at h; cases h; exact decl rfl (by simpa using hx)
  · rename_i h
    rw [he] at h; cases h
    split at hx
    · rename_i y hy
      simp only [Option.some.injEq, Meaning.named.injEq] at hx
      subst hx
      have := nm (.alias m u) rfl
      rw [hy] at this
      have pd : p = d := by
        rcases hd with hd | ⟨c, _⟩
        · exact hd
        · cases c
      subst pd
      have e' : v.env m = v.env p := by
        rw [env_child ok he hp]
        have tp := ok.generic m _ he rfl
        have : v.arity m = 0 := by simp only at tp; simp [DeclView.arity, he, tp]
        simp [DeclView.ownParams, this]
      simp only [Item.Ok, e'] at this
      exact this.subst ha.fills
    · split at hx <;> simp at hx
    · simp at hx
  · split at hx <;> simp at hx
  · simp at hx

theorem hostMeaning_ok (ok : FactsOk v) {Δ : Env} {f : Find} {h : HostRef} {n : NameId} :
    MeaningOk v Δ (v.hostMeaning f h n) := by
  intro x hx
  cases e : v.fact (.hostMember h n) with
  | none => simp [DeclView.hostMeaning, e] at hx
  | some om =>
    obtain ⟨o, m⟩ := om
    have w := (ok.hostMember h n o m e).2
    unfold DeclView.hostMeaning at hx
    simp only [e] at hx
    cases m with
    | enum_ b =>
      cases h with
      | builtin t =>
        simp only [Option.some.injEq, Meaning.named.injEq] at hx
        subst hx
        exact enumNamed_ok fun hb => by subst hb; exact w
      | cls c =>
        cases o with
        | none => simp only at hx; split at hx <;> simp at hx
        | some o =>
          cases o with
          | script d => simp only at hx; split at hx <;> simp at hx
          | engine c =>
            simp only [Option.some.injEq, Meaning.named.injEq] at hx
            subst hx
            exact enumNamed_ok fun hb => by subst hb; exact w
    | cls c =>
      simp only [Option.some.injEq, Meaning.named.injEq] at hx
      subst hx
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp w
      exact .cls (e := g.entry) (hostClass_cls ok hg) rfl (by simp)
    | _ => simp only at hx; split at hx <;> simp at hx

theorem inherited_ok (ok : FactsOk v) (nm : NamesOk v) {Δ : Env} {u : Option DeclId} {f : Find}
    {n : NameId} (k : Nat) {d : DeclId} {args : List Ty} (ha : ArgsOk v Δ d args) :
    MeaningOk v Δ (v.inherited u f n k d args) := by
  induction k generalizing d args with
  | zero => intro x hx; simp [DeclView.inherited] at hx
  | succ k ih =>
    unfold DeclView.inherited
    split
    · intro x hx; simp at hx
    · split
      · intro x hx; simp at hx
      · rename_i b as hb
        have := nm (.base d) rfl
        rw [hb] at this
        obtain ⟨sb, own⟩ := this
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (own b rfl)
        simp only [he, Option.isSome_some, ite_true]
        have ha' : ArgsOk v Δ b (as.map (Ty.subst (v.substAt d args))) := by
          cases sb with
          | cls hc hl hs =>
            have : v.cls? (.script b) = some _ := hc
            simp only [DeclView.cls?, he] at this
            split at this
            · cases this
              refine ⟨by simpa using hl, fun a m => ?_⟩
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp m
              exact (hs t ht).subst ha.fills
            · cases this
        exact (ownMeaning_ok ok nm ha').orElse (ih ha')
      · exact hostMeaning_ok ok

theorem classMeaning_ok (ok : FactsOk v) (nm : NamesOk v) {Δ : Env} {u : Option DeclId} {f : Find}
    {d : DeclId} {args : List Ty} {n : NameId} (ha : ArgsOk v Δ d args) :
    MeaningOk v Δ (v.classMeaning u f d args n) :=
  (ownMeaning_ok ok nm ha).orElse (inherited_ok ok nm _ ha)

theorem levelMeaning_ok (ok : FactsOk v) (nm : NamesOk v) {u : Option DeclId} {f : Find}
    {d : DeclId} {n : NameId} : MeaningOk v (v.env d) (v.levelMeaning u f n d) := by
  unfold DeclView.levelMeaning
  split
  · intro x hx; simp at hx
  · rename_i e he
    split
    · rename_i i hi
      intro x hx
      simp only [Option.some.injEq, Meaning.named.injEq] at hx
      subst hx
      have lt : i < v.arity d := by
        have := (List.idxOf?_eq_some_iff.mp hi).1
        simpa [DeclView.arity, he] using this
      refine .param ?_
      simp only [Env.bound?, Option.isSome_map, List.find?_isSome]
      have : (⟨d, i⟩ : TypeParamId) ∈ (v.ownParams d).map (·.id) := by
        rw [ownParams_ids]; simpa using lt
      obtain ⟨p, hp, e⟩ := List.mem_map.mp this
      refine ⟨p, ?_, by simp [e]⟩
      simp only [DeclView.env, List.mem_flatMap, List.mem_reverse]
      exact ⟨d, around_self d, hp⟩
    · split
      · exact classMeaning_ok ok nm (scopeArgs_ok d)
      · intro x hx; simp at hx

theorem aroundMeaning_ok (ok : FactsOk v) (nm : NamesOk v) {u : Option DeclId} {n : NameId} {d : DeclId}
    (ds : List DeclId) (h : ∀ a ∈ ds, a ∈ v.around d) (f : Find) :
    MeaningOk v (v.env d) (v.aroundMeaning u f n ds) := by
  induction ds generalizing f with
  | nil => intro x hx; simp [DeclView.aroundMeaning] at hx
  | cons a ds ih =>
    refine MeaningOk.orElse (fun x hx => ?_) (ih (fun b m => h b (by simp [m])) _)
    exact (levelMeaning_ok ok nm x hx).weaken fun p b => env_bound ok (h a (by simp)) b

theorem node_top (ok : FactsOk v) : v.topClass (.engine (v.name "Node")) := by
  obtain ⟨g, hg, _⟩ := ok.core "Node" "Object" (by simp)
  exact ⟨by simp [DeclView.declared, hostClass_cls ok hg], by simp⟩

theorem globalMeaning_ok (ok : FactsOk v) {Δ : Env} {f : Find} {n : NameId} :
    MeaningOk v Δ (v.globalMeaning f n) := by
  intro x hx
  unfold DeclView.globalMeaning at hx
  obtain ⟨g, hg, hx⟩ := List.exists_of_findSome?_eq_some hx
  have := ok.global n g hg
  split at hx
  · simp only [Option.some.injEq, Meaning.named.injEq] at hx
    subst hx
    exact ⟨this.1, by simp [env_free ok this.2], by simp⟩
  · rename_i c
    split at hx
    · simp only [Option.some.injEq, Meaning.named.injEq] at hx
      subst hx
      cases c with
      | none => exact classNamed_ok ok (node_top ok)
      | some c => exact classNamed_ok ok this
    · simp at hx
  · simp only [Option.some.injEq, Meaning.named.injEq] at hx
    subst hx; exact classNamed_ok ok this
  · simp only [Option.some.injEq, Meaning.named.injEq] at hx
    subst hx; exact enumNamed_ok this
  · split at hx <;> simp at hx
  · split at hx <;> simp at hx

theorem languageType_ok {Δ : Env} (s : String) (x : Named) (h : languageType s = some x) : NamedOk v Δ x := by
  unfold languageType at h
  split at h <;> try (cases h; first | trivial | exact .variant)
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨b, _, rfl⟩ := h
  exact .builtin b

theorem meaning_ok (ok : FactsOk v) (nm : NamesOk v) (sc : Scope)
    (hl : ∀ n y, (n, y) ∈ sc.locals → NamedOk v (v.env sc.decl) y) (f : Find) (n : NameId) :
    MeaningOk v (v.env sc.decl) (v.meaning sc f n) := by
  unfold DeclView.meaning
  refine MeaningOk.orElse ?_ (MeaningOk.orElse ?_ (MeaningOk.orElse ?_ ?_))
  · intro x hx
    cases e : sc.locals.lookup n with
    | none => simp [e] at hx
    | some y =>
      simp only [e, Option.map_some, Option.some.injEq, Meaning.named.injEq] at hx
      subst hx
      exact hl n y (by
        obtain ⟨l₁, l₂, h, _⟩ := List.lookup_eq_some_iff.mp e
        simp [h])
  · exact aroundMeaning_ok ok nm _ (fun _ m => m) f
  · exact globalMeaning_ok ok
  · intro x hx
    cases e : languageType (v.fact (.text n)) with
    | none => simp [e] at hx
    | some y =>
      simp only [e, Option.map_some, Option.some.injEq, Meaning.named.injEq] at hx
      subst hx
      exact languageType_ok _ _ e

/-! ## Types -/

open DeclView in
theorem bind_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem scene_ok (ok : FactsOk v) {Δ : Env} : ShapedTy v.hier Δ v.hier.scene := by
  obtain ⟨g, hg, _⟩ := ok.core "PackedScene" "Resource" (by simp)
  exact .cls (e := g.entry) (hostClass_cls ok hg) rfl (by simp)

open DeclView in
theorem put_ok (ok : FactsOk v) {Δ : Env} {a : UInt32} {x : Named} {args : List Ty} {t : Ty}
    (hx : NamedOk v Δ x) (ha : ∀ u ∈ args, u ≠ .void ∨ takesVoid x = true) (hs : ∀ u ∈ args, u ≠ .void → ShapedTy v.hier Δ u)
    (h : v.put a x args = .ok t) : ShapedTy v.hier Δ t := by
  unfold DeclView.put at h
  simp only at h
  have one (u : Ty) (m : u ∈ args) (n : takesVoid x = false) : ShapedTy v.hier Δ u :=
    hs u m ((ha u m).resolve_right (by simp [n]))
  split at h <;> try (first | (cases h; done) | cases h)
  · exact hx
  · split at h
    · rename_i d outer _ l
      obtain ⟨⟨e, he, _⟩, len, sh⟩ := hx
      simp only [he, Option.bind_some] at h
      split at h
      · rename_i t' ht
        cases h
        refine tyOf_ok he ⟨by simp [l, len], fun u m => ?_⟩ ht
        rcases List.mem_append.mp m with m | m
        · exact sh u m
        · exact one u m rfl
      · cases h
    · cases h
  · exact .builtin _
  · exact .array (one _ (by simp) rfl)
  · exact .builtin _
  · exact .dict (one _ (by simp) rfl) (one _ (by simp) rfl)
  · exact scene_ok ok
  · exact .packedScene (one _ (by simp) rfl)
  · exact .result (one _ (by simp) rfl) (one _ (by simp) rfl)
  · exact .task (hs _ (by simp))
  · exact .settled (hs _ (by simp))

theorem whole_ok (ok : FactsOk v) {Δ : Env} {void : Bool} {a : UInt32} {x : Named} {t : Ty}
    (hx : NamedOk v Δ x) (h : v.whole void a x = .ok t) :
    t ≠ .void ∧ ShapedTy v.hier Δ t ∨ void = true ∧ t = .void := by
  unfold DeclView.whole at h
  split at h
  · rename_i c
    cases h
    exact .inr ⟨by simp_all, rfl⟩
  · have := put_ok ok hx (args := []) (by simp) (by simp) h
    exact .inl ⟨(by rintro rfl; cases this), this⟩

theorem typeMeaning_ok (ok : FactsOk v) (nm : NamesOk v) {u : Option DeclId} {f : Find} {Δ : Env} {t : Ty}
    {n : NameId} (st : ShapedTy v.hier Δ t) : MeaningOk v Δ (v.typeMeaning u f t n) := by
  unfold DeclView.typeMeaning
  split
  · rename_i d args
    split
    · rename_i own
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp own
      refine classMeaning_ok ok nm ?_
      cases st with
      | cls hc hl hs =>
        have : v.cls? (.script d) = some _ := hc
        simp only [DeclView.cls?, he] at this
        split at this
        · cases this; exact ⟨hl, hs⟩
        · cases this
    · exact hostMeaning_ok ok
  · exact hostMeaning_ok ok
  · exact hostMeaning_ok ok
  · intro x hx; simp at hx

theorem memberOf_ok (ok : FactsOk v) (nm : NamesOk v) {sc : Scope} {f : Find} {Δ : Env} {a : UInt32}
    {x y : Named} {n : NameId} (hx : NamedOk v Δ x) (h : v.memberOf sc f a x n = .ok y) :
    NamedOk v Δ y := by
  unfold DeclView.memberOf at h
  obtain ⟨t, ht, h⟩ := bind_ok h
  have st := ((whole_ok ok hx ht).resolve_right (by simp)).2
  split at h
  · rename_i hy; cases h; exact typeMeaning_ok ok nm st _ hy
  · cases h
  · cases h
  · cases h

mutual

theorem resolve_ok (ok : FactsOk v) (nm : NamesOk v) (sc : Scope)
    (hl : ∀ n y, (n, y) ∈ sc.locals → NamedOk v (v.env sc.decl) y) (f : Find) :
    (w : Written) → (x : Named) → v.resolve sc f w = .ok x → NamedOk v (v.env sc.decl) x
  | .name a n, x, h => by
    unfold DeclView.resolve at h
    have := meaning_ok ok nm sc hl f n
    split at h
    · rename_i y hy; cases h; exact this _ hy
    all_goals cases h
  | .preload a p, x, h => by
    unfold DeclView.resolve at h
    split at h
    · rename_i c hc; cases h; exact classNamed_ok ok (ok.resource _ _ _ hc)
    all_goals cases h
  | .member a w n, x, h => by
    unfold DeclView.resolve at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    exact memberOf_ok ok nm (resolve_ok ok nm sc hl f w y hy) h
  | .apply a w ws, x, h => by
    unfold DeclView.resolve at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · cases h
    · obtain ⟨ts, hts, h⟩ := bind_ok h
      obtain ⟨t, ht, h⟩ := bind_ok h
      cases h
      have := types_ok ok nm sc hl (DeclView.takesVoid y) ws ts hts
      exact put_ok ok (resolve_ok ok nm sc hl f w y hy)
        (fun u m => (this u m).imp (·.1) (·.1)) (fun u m n => ((this u m).resolve_right (fun c => n c.2)).2) ht
  | .option a w, x, h => by
    unfold DeclView.resolve at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨t, ht, h⟩ := bind_ok h
    cases h
    have := whole_ok ok (resolve_ok ok nm sc hl f w y hy) ht
    exact .option (this.resolve_right (by simp)).2
  | .func a async req opt rest ret, x, h => by
    unfold DeclView.resolve at h
    obtain ⟨ps, hps, h⟩ := bind_ok h
    obtain ⟨qs, hqs, h⟩ := bind_ok h
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨t, ht, h⟩ := bind_ok h
    cases h
    refine shaped_mkFunc
      (fun u m => ((types_ok ok nm sc hl false req ps hps u m).resolve_right (by simp)).2)
      (fun u m => ((types_ok ok nm sc hl false opt qs hqs u m).resolve_right (by simp)).2) ?_ ?_
    · rintro u rfl
      cases rest with
      | none => cases hr
      | some w =>
        simp only at hr
        obtain ⟨y, hy, hr⟩ := bind_ok hr
        obtain ⟨s, hs, hr⟩ := bind_ok hr
        have := (whole_ok ok (resolve_ok ok nm sc hl .types w y hy) hs).resolve_right (by simp)
        unfold DeclView.restOf at hr
        split at hr
        · cases hr
          cases this.2 with
          | array a => exact a
        · cases hr; exact .variant
        · cases hr
    · intro n
      cases ret with
      | none => cases ht; exact absurd rfl n
      | some w =>
        simp only at ht
        obtain ⟨y, hy, ht⟩ := bind_ok ht
        exact ((whole_ok ok (resolve_ok ok nm sc hl .types w y hy) ht).resolve_right (fun c => n c.2)).2
  | .value a, x, h => by unfold DeclView.resolve at h; cases h
  | .hole a, x, h => by unfold DeclView.resolve at h; cases h

theorem types_ok (ok : FactsOk v) (nm : NamesOk v) (sc : Scope)
    (hl : ∀ n y, (n, y) ∈ sc.locals → NamedOk v (v.env sc.decl) y) (void : Bool) :
    (ws : List Written) → (ts : List Ty) → v.types sc void ws = .ok ts →
      ∀ t ∈ ts, t ≠ .void ∧ ShapedTy v.hier (v.env sc.decl) t ∨ void = true ∧ t = .void
  | [], ts, h => by unfold DeclView.types at h; cases h; simp
  | w :: ws, ts, h => by
    unfold DeclView.types at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨t, ht, h⟩ := bind_ok h
    obtain ⟨us, hus, h⟩ := bind_ok h
    cases h
    intro u m
    rcases List.mem_cons.mp m with rfl | m
    · exact whole_ok ok (resolve_ok ok nm sc hl .types w y hy) ht
    · exact types_ok ok nm sc hl void ws us hus u m

end

theorem typeAt_ok (ok : FactsOk v) (nm : NamesOk v) {sc : Scope} (hl : sc.locals = []) {void : Bool}
    {w : Written} {t : Ty} (h : v.typeAt sc void w = .ok t) :
    t ≠ .void ∧ ShapedTy v.hier (v.env sc.decl) t ∨ void = true ∧ t = .void := by
  unfold DeclView.typeAt at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  exact whole_ok ok (resolve_ok ok nm sc (by rw [hl]; exact fun _ _ m => nomatch m) .types w y hy) h

/-! ## The calls that work out headers -/

theorem object_ok (ok : FactsOk v) {Δ : Env} : ShapedTy v.hier Δ v.object.ty := by
  obtain ⟨g, hg, _⟩ := ok.object
  exact .cls (e := g.entry) (hostClass_cls ok hg) rfl (fun _ m => nomatch m)

theorem solveAlias_ok (ok : FactsOk v) (nm : NamesOk v) (k : DeclId) (u : Option DeclId) (w : Written) :
    (Item.alias k u).Ok v (v.solveAlias k u w).1 := by
  unfold DeclView.solveAlias
  split
  · rename_i x h
    exact resolve_ok ok nm { decl := k, under := u } (by simp) .all w x h
  all_goals trivial

theorem solveBase_ok (ok : FactsOk v) (nm : NamesOk v) (c : DeclId) (w : Option Written) :
    (Item.base c).Ok v (v.solveBase c w).1 := by
  unfold DeclView.solveBase
  cases w with
  | none =>
    obtain ⟨g, hg, _⟩ := ok.core "RefCounted" "Object" (by simp)
    exact ⟨.cls (e := g.entry) (hostClass_cls ok hg) rfl (by simp), by simp⟩
  | some w =>
    simp only
    split
    · rename_i h
      exact ⟨((typeAt_ok ok nm rfl h).resolve_right (by simp)).2, by simp⟩
    · rename_i h
      split
      · rename_i own
        exact ⟨((typeAt_ok ok nm rfl h).resolve_right (by simp)).2, by rintro _ ⟨⟩; exact own⟩
      · trivial
    all_goals trivial

theorem solveBound_ok (ok : FactsOk v) (nm : NamesOk v) {d : DeclId} {b b' : Bound} {w : Written}
    (hb : ∀ u ∈ b.uppers, ShapedTy v.hier (v.env d) u.ty) (h : v.solveBound d b w = .ok b') :
    ∀ u ∈ b'.uppers, ShapedTy v.hier (v.env d) u.ty := by
  unfold DeclView.solveBound at h
  split at h
  · cases h; exact hb
  · rename_i x hx _
    have nx := resolve_ok ok nm { decl := d } (by simp) .types w x ‹_›
    obtain ⟨t, ht, h⟩ := bind_ok h
    have st := ((whole_ok ok nx ht).resolve_right (by simp)).2
    split at h
    · cases h
      intro u m
      rcases List.mem_append.mp m with m | m
      · exact hb u m
      · simp only [List.mem_singleton] at m; subst m; exact st
    · cases h
      intro u m
      rcases List.mem_append.mp m with m | m
      · exact hb u m
      · simp only [List.mem_singleton] at m; subst m; exact st
    · cases h
  · cases h

theorem solveParams_ok (ok : FactsOk v) (nm : NamesOk v) (d : DeclId) (ws : List (List Written)) :
    (Item.params d).Ok v (v.solveParams d ws).1 := by
  intro b hb
  simp only [DeclView.solveParams, List.map_map, List.mem_map, Function.comp_apply] at hb
  obtain ⟨bs, _, rfl⟩ := hb
  suffices ∀ (bs : List Written) (s : Bound × Bool × DeclView.Errors),
      (∀ u ∈ s.1.uppers, ShapedTy v.hier (v.env d) u.ty) →
      ∀ u ∈ (bs.foldl (init := s) fun (b, fault, es) w =>
        match v.solveBound d b w with
        | .ok b => (b, fault, es)
        | .error e => (b, true, es ++ e.report)).1.uppers, ShapedTy v.hier (v.env d) u.ty from
    this bs ({}, false, []) (by simp)
  intro bs
  induction bs with
  | nil => exact fun s h => h
  | cons w ws ih =>
    intro s h
    refine ih _ ?_
    obtain ⟨b, f, es⟩ := s
    simp only
    split
    · exact solveBound_ok ok nm h ‹_›
    · exact h

theorem solveIfaces_ok (ok : FactsOk v) (nm : NamesOk v) (d : DeclId) (ws : List Written) :
    ∀ i ∈ (v.solveIfaces d ws).1, ShapedTy v.hier (v.env d) i.ty := by
  unfold DeclView.solveIfaces
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons]
    split
    · rename_i h
      intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact ((typeAt_ok ok nm rfl h).resolve_right (by simp)).2
      · exact ih j m
    · exact ih
    · exact ih

theorem depthOver_lt (is : List IfaceApp) : ∀ i ∈ is, v.ifaceDepth i.iface < v.depthOver is := by
  induction is with
  | nil => simp
  | cons a is ih =>
    intro i m
    have : v.depthOver (a :: is) = max (v.depthOver is) (v.ifaceDepth a.iface + 1) := rfl
    rw [this]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih i m; omega

theorem ifaces_declared {d : DeclId} {i : IfaceApp} (h : ShapedTy v.hier (v.env d) i.ty) :
    ∃ e, v.iface? i.iface = some e ∧ e.depth = v.ifaceDepth i.iface := by
  cases h with
  | iface hi _ _ =>
    have h : v.iface? i.iface = some _ := hi
    refine ⟨_, h, ?_⟩
    unfold DeclView.iface? at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h

theorem ifacesOk (ok : FactsOk v) (nm : NamesOk v) {d : DeclId} {ws : List Written} {n : Nat}
    (hn : v.depthOver (v.solveIfaces d ws).1 ≤ n) : IfacesOk v d (v.solveIfaces d ws).1 n := by
  intro i m
  have s := solveIfaces_ok ok nm d ws i m
  obtain ⟨e, he, hd⟩ := ifaces_declared s
  exact ⟨s, e, he, by have := depthOver_lt (v := v) _ i m; omega⟩

theorem cls_depth {c : ClassRef} {e : ClassEntry} (h : v.cls? c = some e) : e.depth = v.classDepth c := by
  unfold DeclView.cls? at h
  unfold DeclView.classDepth
  cases c with
  | engine n =>
    simp only [Option.map_eq_some_iff] at h ⊢
    obtain ⟨g, hg, rfl⟩ := h
    simp [hg, HostClass.entry]
  | script d =>
    simp only at h ⊢
    cases hd : v.decl? d with
    | none =>
      simp only [hd, Option.map_eq_some_iff] at h
      obtain ⟨g, hg, rfl⟩ := h
      simp [hg, HostClass.entry]
    | some x =>
      simp only [hd] at h
      split at h
      · cases h; simp
      · cases h

theorem base_declared {Δ : Env} {b : ClassApp} (h : ShapedTy v.hier Δ b.ty) : ∃ e, v.cls? b.cls = some e := by
  cases h with
  | cls hc _ _ => exact ⟨_, hc⟩

theorem solveCls_ok (ok : FactsOk v) (nm : NamesOk v) (c : DeclId) (ws : List Written) :
    (Item.cls c).Ok v (v.solveCls c ws).1 := by
  have hb : BaseOk v c ((v.item (.base c)).getD v.object) := by
    have := nm (.base c) rfl
    cases e : v.item (.base c) with
    | none => exact ⟨object_ok ok, by simp [DeclView.object]⟩
    | some b => rw [e] at this; exact this
  refine ⟨hb, ifacesOk ok nm (Nat.le_max_right _ _), ?_⟩
  obtain ⟨e, he⟩ := base_declared hb.1
  exact ⟨e, he, by rw [cls_depth he]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)⟩

theorem nameds_nil (ts : List Ty) (i : Nat) (h : ∀ t ∈ ts, (Ty.named [] t).ty = t) :
    TyN.tys (Ty.nameds [] i ts) = ts := by
  induction ts generalizing i with
  | nil => simp [Ty.nameds, TyN.tys]
  | cons t ts ih =>
    simp only [Ty.nameds, nthChild, List.map_nil, TyN.tys]
    rw [h t (by simp), ih (i + 1) (fun u m => h u (by simp [m]))]

/-- A type without a source of signal names is still that type. -/
theorem named_nil_ty {H : Hier} {Δ : Env} {t : Ty} (h : ShapedTy H Δ t) : (Ty.named [] t).ty = t := by
  induction h with
  | func _ _ _ _ nf h₁ h₂ h₃ h₄ =>
    rename_i a ps qs r t _ _ _ _
    have ht : (Ty.named [] t).ty = t := by
      by_cases c : t = .void
      · subst c; simp [Ty.named, TyN.ty]
      · exact h₄ c
    cases r with
    | none =>
      simp [Ty.named, TyN.ty, Ty.named?, TyN.ty?, nthChild, nameds_nil _ _ h₁, nameds_nil _ _ h₂, ht, Ty.mkFunc]
    | some r =>
      simp [Ty.named, TyN.ty, Ty.named?, TyN.ty?, nthChild, nameds_nil _ _ h₁, nameds_nil _ _ h₂, ht, h₃ r rfl,
        Ty.mkFunc, dropTail_of_getLast r qs (by simpa using nf rfl)]
  | task _ ih =>
    rename_i t _
    by_cases c : t = .void
    · subst c; simp [Ty.named, TyN.ty]
    · simp [Ty.named, TyN.ty, nthChild, ih c]
  | settled _ ih =>
    rename_i t _
    by_cases c : t = .void
    · subst c; simp [Ty.named, TyN.ty]
    · simp [Ty.named, TyN.ty, nthChild, ih c]
  | cls _ _ _ ih | iface _ _ _ ih | struct_ _ _ _ ih | enum_ _ _ _ ih | signal _ ih | record _ _ _ _ ih =>
    simp [Ty.named, TyN.ty, nameds_nil _ _ ih]
  | dict _ _ a b | result _ _ a b => simp [Ty.named, TyN.ty, nthChild, a, b]
  | packedScene _ ih | option _ ih | array _ ih => simp [Ty.named, TyN.ty, nthChild, ih]
  | _ => simp [Ty.named, TyN.ty, Ty.nameds, TyN.tys]

theorem solveType_ok (ok : FactsOk v) (nm : NamesOk v) (d : DeclId) (p : Part) (w : Written) :
    (Item.type d p).Ok v (v.solveType d p w).1 := by
  unfold DeclView.solveType
  split
  · rename_i t h
    rcases typeAt_ok ok nm rfl h with ⟨_, s⟩ | ⟨r, rfl⟩
    · exact .inr (by rw [named_nil_ty s]; exact s)
    · exact .inl ⟨by simpa using r, rfl⟩
  · trivial

theorem cycle_ok (ok : FactsOk v) (i : Item) : i.Ok v (v.onCycle i) := by
  cases i with
  | cls c =>
    refine ⟨⟨object_ok ok, by simp [DeclView.onCycle, DeclView.object]⟩, by simp [IfacesOk, DeclView.onCycle], ?_⟩
    obtain ⟨g, hg, z⟩ := ok.object
    exact ⟨g.entry, hostClass_cls ok hg, by simp [HostClass.entry, z, DeclView.onCycle]⟩
  | iface i => simp [Item.Ok, IfacesOk, DeclView.onCycle]
  | params d => intro b hb; cases hb
  | _ => trivial

theorem solve_goal : SolveOkGoal := fun _ ok nm =>
  { alias := solveAlias_ok ok nm
    base := fun c _ w _ => solveBase_ok ok nm c w
    params := solveParams_ok ok nm
    cls := fun c _ ws _ _ => solveCls_ok ok nm c ws
    iface := fun _ _ => ifacesOk ok nm (Nat.le_refl _)
    type := solveType_ok ok nm
    cycle := cycle_ok ok }

theorem resolve_goal : ResolveOkGoal := fun _ sc f w x ok nm hl h => resolve_ok ok nm sc hl f w x h

end Front
