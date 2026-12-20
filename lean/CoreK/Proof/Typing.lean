/-
Typing of values and atoms, and primitives.
-/
import CoreK.Proof.Basic

namespace CoreK

variable {p : Program}

/-! ## Kinds and values -/

theorem kindOf_noRef (h : p.types.size < noRef.toNat) : p.kindOf noRef = .other := by
  have : p.types[noRef.toNat]? = none := by simp; omega
  simp [Program.kindOf, this]

theorem findTy_kind {k : Kind} (h : p.findTy k ≠ noRef) : p.kindOf (p.findTy k) = k := by
  unfold Program.findTy at *
  split
  · rename_i i hi
    have := List.find?_some hi
    exact beq_iff_eq.mp this
  · rename_i hn; simp [hn] at h

theorem subsetTy_ne_noRef (hs : p.types.size < noRef.toNat) {t : TyId} (h : p.subsetTy t = true) :
    t ≠ noRef := by
  intro e; subst e
  simp [Program.subsetTy, kindOf_noRef hs, Kind.isBase] at h

theorem hasTy_base {v : Value} {t : TyId} (hk : (p.kindOf t).isBase = true) :
    p.hasTy v t = v.ofKind (p.kindOf t) := by
  unfold Program.hasTy
  split <;> simp_all [Kind.isBase]

theorem subsetTy_of_base {t : TyId} (hk : (p.kindOf t).isBase = true) : p.subsetTy t = true := by
  unfold Program.subsetTy; split <;> simp_all [Kind.isBase]

theorem hasTy_ofKind {v : Value} {t : TyId} (h : v.ofKind (p.kindOf t) = true) : p.hasTy v t = true := by
  have hb : (p.kindOf t).isBase = true := by
    cases v <;> cases hk : p.kindOf t <;> simp [hk, Value.ofKind, Kind.isBase] at h ⊢
  rw [hasTy_base hb]; exact h

theorem hasTy_ref {v : Value} {t a : TyId} (hk : p.kindOf t = .ref a) :
    p.hasTy v t = v.ofKind (p.kindOf a) := by
  cases v <;> simp [Program.hasTy, hk]

theorem hasTy_of_full {v : Value} {t a : TyId} (hk : p.kindOf t = .opt a)
    (h : p.hasTy (.full v) t = true) : p.hasTy v a = true := by
  simp only [Program.hasTy, hk] at h
  split at h
  · rename_i c hc
    rw [hasTy_ref hc]; exact h
  · exact hasTy_ofKind h

/-- A class or a borrow of a class. -/
def Program.ClassLike (p : Program) (t : TyId) : Prop :=
  p.kindOf t = .cls ∨ p.isBorrow t = true

/-- A class declaration can share a builtin name. For example, declaring
`int` as a subclass of `A` lets `view` produce an integer at type `A`.
No primitive or case split requires a class value to be an object, so the
invariant leaves its shape open, including in borrows and `Full` payloads.
Holdings still use the actual value's tokens. -/
def Program.Fits (p : Program) (v : Value) (t : TyId) : Prop :=
  p.hasTy v t = true ∨ p.ClassLike t ∨
    ∃ a w, p.kindOf t = .opt a ∧ v = .full w ∧ p.ClassLike a

theorem fits_class {v : Value} {t : TyId} (hk : p.kindOf t = .cls) : p.Fits v t :=
  .inr (.inl (.inl hk))

theorem fits_base {v : Value} {t : TyId} (hk : (p.kindOf t).isBase = true) :
    p.Fits v t ↔ v.ofKind (p.kindOf t) = true ∨ p.kindOf t = .cls := by
  rw [Program.Fits, hasTy_base hk]
  cases h : p.kindOf t <;> simp [h, Kind.isBase] at hk <;>
    simp [Program.ClassLike, Program.isBorrow, h]

theorem fits_ref {v : Value} {t a : TyId} (hk : p.kindOf t = .ref a) :
    p.Fits v t ↔ v.ofKind (p.kindOf a) = true ∨ p.kindOf a = .cls := by
  simp [Program.Fits, Program.ClassLike, Program.isBorrow, hasTy_ref hk, hk]

theorem ofKind_of_fits {v : Value} {t : TyId} {k : Kind} (hk : p.kindOf t = k)
    (hb : k.isBase = true ∧ k ≠ .cls) (h : p.Fits v t) : v.ofKind k = true := by
  rw [fits_base (by rw [hk]; exact hb.1), hk] at h
  exact h.resolve_right hb.2

theorem opt_payload {t a : TyId} (hk : p.kindOf t = .opt a) (hs : p.subsetTy t = true) :
    p.subsetTy a = true ∧ ∀ v, p.Fits (.full v) t ↔ p.Fits v a := by
  simp only [Program.subsetTy, hk, Program.isBorrow] at hs
  cases ha : p.kindOf a <;> simp [ha, Kind.isBase] at hs <;>
    simp [Program.subsetTy, Program.Fits, Program.ClassLike, Program.isBorrow, Program.hasTy, Kind.isBase, *]

theorem fits_opt {v : Value} {t a : TyId} (hk : p.kindOf t = .opt a) (h : p.Fits v t) :
    v = .empty ∨ ∃ w, v = .full w ∧ p.Fits w a := by
  rcases h with h | h | ⟨b, w, hb, rfl, hw⟩
  · cases v with
    | empty => exact .inl rfl
    | full w => exact .inr ⟨w, rfl, .inl (hasTy_of_full hk h)⟩
    | _ => simp [Program.hasTy, hk, Value.ofKind] at h
  · simp [Program.ClassLike, Program.isBorrow, hk] at h
  · rw [hk] at hb; cases hb
    exact .inr ⟨w, rfl, .inr (.inl hw)⟩

theorem Lit.fits_value {l : Lit} {k : Kind} (h : l.fits k = true) :
    ∃ v, l.value = some v ∧ v.ofKind k = true ∧ k.isBase = true := by
  cases l <;> cases k <;> simp_all [Lit.fits, Lit.value, Value.ofKind, Kind.isBase]

theorem fits_lit {l : Lit} {t : TyId} (h : l.fits (p.kindOf t) = true) :
    ∃ v, l.value = some v ∧ p.Fits v t := by
  obtain ⟨v, hv, hk, -⟩ := Lit.fits_value h
  exact ⟨v, hv, .inl (hasTy_ofKind hk)⟩

theorem hasTys_length : ∀ {vs : List Value} {ts : List TyId}, p.hasTys vs ts = true → vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Program.hasTys] at h; simp [hasTys_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Program.hasTys] at h

theorem hasTys_get : ∀ {vs : List Value} {ts : List TyId}, p.hasTys vs ts = true →
    ∀ j (h1 : j < vs.length) (h2 : j < ts.length), p.hasTy vs[j] ts[j] = true
  | [], [], _, _, h1, _ => by simp at h1
  | v :: vs, t :: ts, h, j, h1, h2 => by
    simp [Program.hasTys] at h
    cases j with
    | zero => simpa using h.1
    | succ j => simpa using hasTys_get h.2 j (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [Program.hasTys] at h

def Program.FitsList (p : Program) (vs : List Value) (ts : List TyId) : Prop :=
  vs.length = ts.length ∧ ∀ j (h1 : j < vs.length) (h2 : j < ts.length), p.Fits vs[j] ts[j]

theorem fitsList_of_hasTys {vs : List Value} {ts : List TyId} (h : p.hasTys vs ts = true) :
    p.FitsList vs ts :=
  ⟨hasTys_length h, fun j h1 h2 => .inl (hasTys_get h j h1 h2)⟩

/-! ## Atoms -/

theorem evalAtoms_spec {env : Env} : ∀ {as : List Atom} {vs : List Value}, evalAtoms env as = some vs →
    vs.length = as.length ∧ ∀ j (h1 : j < as.length) (h2 : j < vs.length), evalAtom env as[j] = some vs[j]
  | [], vs, h => by simp [evalAtoms] at h; subst h; simp
  | a :: as, vs, h => by
    simp only [evalAtoms] at h
    cases ha : evalAtom env a with
    | none => simp [ha] at h
    | some v =>
      cases hs : evalAtoms env as with
      | none => simp [ha, hs] at h
      | some ws =>
        simp [ha, hs] at h; subst h
        obtain ⟨hl, hg⟩ := evalAtoms_spec hs
        refine ⟨by simp [hl], fun j h1 h2 => ?_⟩
        cases j with
        | zero => simpa using ha
        | succ j => simpa using hg j (by simpa using h1) (by simpa using h2)

theorem evalAtoms_of_get {env : Env} : ∀ {as : List Atom},
    (∀ j (h : j < as.length), ∃ v, evalAtom env as[j] = some v) → ∃ vs, evalAtoms env as = some vs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨v, hv⟩ := h 0 (by simp)
    have hv' : evalAtom env a = some v := hv
    obtain ⟨vs, hvs⟩ := evalAtoms_of_get (as := as) (fun j hj => h (j + 1) (by simp; omega))
    exact ⟨v :: vs, by simp [evalAtoms, hv', hvs]⟩

/-! ## Facts -/

def CArg.eval (env : Env) : CArg → Option Value
  | .var x => env.get x
  | .lit l => l.value
  | .pos _ => none

/-- Fact `f` holds in `env`: its primitive gives `true` on its arguments. -/
def Fact.Holds (env : Env) (f : Fact) : Prop :=
  ∃ q, Prim.byName f.pred = some q ∧ ∃ vs, f.args.toList.mapM (CArg.eval env) = some vs ∧ q.eval vs = some (.bool true)

theorem mapM_lit (env : Env) : ∀ (l : List CArg) (vs : List Value),
    l.mapM CArg.litValue = some vs → l.mapM (CArg.eval env) = some vs
  | [], vs, h => by simpa using h
  | .lit c :: l, vs, h => by
    simp only [List.mapM_cons, CArg.litValue] at h
    cases hc : c.value with
    | none => simp [hc] at h
    | some v =>
      cases hl : l.mapM CArg.litValue with
      | none => simp [hc, hl] at h
      | some ws =>
        simp only [hc, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        simp [CArg.eval, hc, mapM_lit env l ws hl, h]
  | .var _ :: _, _, h | .pos _ :: _, _, h => by simp [CArg.litValue] at h

/-- A fact on literals alone that its primitive makes true holds everywhere. -/
theorem Fact.ground_holds {f : Fact} (h : f.ground = true) (env : Env) : f.Holds env := by
  unfold Fact.ground at h
  split at h
  · rename_i q vs hq hvs
    exact ⟨q, hq, vs, mapM_lit env _ vs hvs, by simpa using h⟩
  · simp at h

/-- What a block knows holds there. -/
theorem knows_holds {cx : Ctx} {b : Nat} {extra : List Fact} {f : Fact} {env : Env}
    (h : cx.knows b extra f = true) (hf : ∀ g ∈ (cx.facts b).toList ++ extra, g.Holds env) :
    f.Holds env := by
  simp only [Ctx.knows, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact Fact.ground_holds h env
  · exact hf f h

theorem Prim.byName_name (q : Prim) : Prim.byName q.name = some q := by
  cases q <;> rfl

theorem mapM_ofAtom (env : Env) : ∀ as : List Atom, (as.map CArg.ofAtom).mapM (CArg.eval env) = evalAtoms env as
  | [] => rfl
  | a :: as => by
    have ha : CArg.eval env (CArg.ofAtom a) = evalAtom env a := by cases a <;> rfl
    simp only [List.map_cons, List.mapM_cons, ha, mapM_ofAtom env as, evalAtoms]

theorem factOf_args (q : Prim) (as : List Atom) : (factOf q as).args.toList = as.map CArg.ofAtom := by
  simp [factOf]

theorem factOf_holds {env : Env} {q : Prim} {as : List Atom} {vs : List Value}
    (hvs : evalAtoms env as = some vs) (hq : q.eval vs = some (.bool true)) : (factOf q as).Holds env :=
  ⟨q, Prim.byName_name q, vs, by rw [factOf_args, mapM_ofAtom]; exact hvs, hq⟩

theorem factOf_holds_iff {env : Env} {q : Prim} {as : List Atom} (h : (factOf q as).Holds env) :
    ∃ vs, evalAtoms env as = some vs ∧ q.eval vs = some (.bool true) := by
  obtain ⟨q', hq', vs, hvs, he⟩ := h
  rw [show (factOf q as).pred = q.name from rfl, Prim.byName_name] at hq'
  cases hq'
  rw [factOf_args, mapM_ofAtom] at hvs
  exact ⟨vs, hvs, he⟩

theorem mapM_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (List.mem_cons_self ..), mapM_congr (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- A fact holds in another environment that agrees on its variables. -/
theorem Fact.holds_congr {env env' : Env} {f : Fact} (h : f.Holds env)
    (he : ∀ y, CArg.var y ∈ f.args.toList → env'.get y = env.get y) : f.Holds env' := by
  obtain ⟨q, hq, vs, hvs, hv⟩ := h
  refine ⟨q, hq, vs, ?_, hv⟩
  rw [mapM_congr (g := CArg.eval env) (fun a ha => ?_)]
  · exact hvs
  · cases a with
    | var y => exact he y ha
    | _ => rfl

/-- The operands at positions `ks` of atoms that evaluate to `vs`. -/
theorem evalAtoms_pick {env : Env} {as : List Atom} {vs : List Value} (h : evalAtoms env as = some vs) :
    ∀ {ks : List Nat}, (∀ k ∈ ks, k < as.length) →
      evalAtoms env (ks.map fun k => as[k]?.getD (.lit .none)) = some (ks.map fun k => vs.getD k default)
  | [], _ => rfl
  | k :: ks, hk => by
    obtain ⟨hl, hg⟩ := evalAtoms_spec h
    have h1 : k < as.length := hk k (List.mem_cons_self ..)
    have e1 := hg k h1 (by omega)
    simp only [List.map_cons, evalAtoms, List.getElem?_eq_getElem h1, Option.getD_some, e1,
      evalAtoms_pick h (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < vs.length by omega)]
    rfl

/-- Every variable in scope at position `i` of block `b` has a value with the required shape. -/
def EnvOk (p : Program) (cx : Ctx) (b i : Nat) (env : Env) : Prop :=
  ∀ x, cx.inScope b i x = true → ∃ v, env.get x = some v ∧ p.Fits v (cx.varTy x)

/-- Each payload name has a value. When its type is in the subset,
the value has the required shape. -/
def ArmOk (p : Program) (arm : ArmCtx) (env : Env) : Prop :=
  ∀ k (hk : k < arm.size), ∃ v, env.get arm[k].1 = some v ∧ (p.subsetTy arm[k].2 = true → p.Fits v arm[k].2)

theorem ArmOk.empty {env : Env} : ArmOk p #[] env := fun k hk => by simp at hk

theorem atomOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {arm : ArmCtx} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (harm : ArmOk p arm env) (hsub : p.subsetTy t = true)
    (h : cx.atomOk b i arm a t = true) : ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  subst hcx
  cases a with
  | lit l => exact fits_lit (by simpa [Ctx.atomOk, Ctx.kind] using h)
  | var x =>
    simp only [evalAtom]
    simp only [Ctx.atomOk] at h
    split at h
    · rename_i y u hf
      obtain ⟨hp, k, hk, hk2, -⟩ := Array.find?_eq_some_iff_getElem.mp hf
      have hx : arm[k].1 = x := by rw [hk2]; simpa using hp
      have hu : arm[k].2 = t := by rw [hk2]; simpa using h
      obtain ⟨v, hv, hty⟩ := harm k hk
      rw [hx] at hv; rw [hu] at hty
      exact ⟨v, hv, hty hsub⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨v, hv, hty⟩ := henv x h.1
      exact ⟨v, hv, h.2 ▸ hty⟩

theorem atomKindOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {k : Kind}
    (henv : EnvOk p cx b i env) (hb : k.isBase = true ∧ k ≠ .cls)
    (h : cx.atomKindOk b i a k = true) : ∃ v, evalAtom env a = some v ∧ v.ofKind k = true := by
  subst hcx
  cases a with
  | lit l =>
    obtain ⟨v, hv, hk, -⟩ := Lit.fits_value (by simpa [Ctx.atomKindOk] using h)
    exact ⟨v, hv, hk⟩
  | var x =>
    simp only [Ctx.atomKindOk, Bool.and_eq_true, beq_iff_eq, Ctx.kind] at h
    obtain ⟨v, hv, hty⟩ := henv x h.1
    exact ⟨v, hv, ofKind_of_fits h.2 hb hty⟩

theorem atomOk_lendOk {cx : Ctx} {b i : Nat} {a : Atom} {t : TyId}
    (h : cx.atomOk b i #[] a t = true) : cx.lendOk b i a t = true := by
  cases a <;> simp [Ctx.atomOk, Ctx.lendOk] at h ⊢
  · exact ⟨h.1, Or.inl h.2⟩
  · exact h

theorem lendOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (h : cx.lendOk b i a t = true) :
    ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  subst hcx
  cases a with
  | lit l => exact fits_lit (by simpa [Ctx.lendOk, Ctx.kind] using h)
  | var x =>
    simp only [Ctx.lendOk, Ctx.kind, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨v, hv, ht⟩ := henv x h.1
    refine ⟨v, hv, ?_⟩
    rcases h.2 with rfl | href
    · exact ht
    · rw [fits_ref href] at ht
      exact ht.elim (fun h => .inl (hasTy_ofKind h)) fits_class

theorem inputOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (hs : p.subsetTy t = true) (h : cx.inputOk b i a t = true) :
    ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  simp only [Ctx.inputOk, Ctx.kind, hcx] at h
  split at h
  · rename_i u hk
    have hu : p.kindOf u = .cls := by simpa [Program.subsetTy, hk] using hs
    obtain ⟨v, hv, -⟩ := lendOk_eval hcx henv h
    exact ⟨v, hv, (fits_ref hk).mpr (.inr hu)⟩
  · exact atomOk_eval hcx henv ArmOk.empty hs h

/-- Each argument check yields a list of values with the required shapes. -/
theorem atoms_eval_of_typed {env : Env} {as : Array Atom} {ts : Array TyId} (hlen : as.size = ts.size)
    (h : ∀ j, j < as.size → ∃ v, evalAtom env (as[j]?.getD (.lit .none)) = some v ∧
      p.Fits v (ts[j]?.getD noRef)) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ p.FitsList vs ts.toList := by
  have each : ∀ j (hj : j < as.size), ∃ v, evalAtom env as[j] = some v ∧ p.Fits v ts[j] := by
    intro j hj
    have := h j hj
    rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem (hlen ▸ hj)] at this
    exact this
  obtain ⟨vs, hvs⟩ := evalAtoms_of_get (env := env) (as := as.toList)
    (fun j hj => by obtain ⟨v, hv, -⟩ := each j (by simpa using hj); exact ⟨v, by simpa using hv⟩)
  obtain ⟨hl, hg⟩ := evalAtoms_spec hvs
  refine ⟨vs, hvs, by simp [hl, hlen], fun j h1 h2 => ?_⟩
  have hj : j < as.size := by simp at hl; omega
  obtain ⟨v, hv, ht⟩ := each j hj
  have := hg j (by simpa using hj) h1
  simp only [Array.getElem_toList] at this ⊢
  rw [hv] at this; cases this; exact ht

theorem atoms_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {arm : ArmCtx} {env : Env}
    {as : Array Atom} {ts : Array TyId}
    (henv : EnvOk p cx b i env) (harm : ArmOk p arm env) (hlen : as.size = ts.size)
    (hsub : ∀ j (h : j < ts.size), p.subsetTy ts[j] = true)
    (h : ∀ j, j < as.size → cx.atomOk b i arm (as[j]?.getD (.lit .none)) (ts[j]?.getD noRef) = true) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ p.FitsList vs ts.toList := by
  apply atoms_eval_of_typed hlen
  intro j hj
  refine atomOk_eval hcx henv harm ?_ (h j hj)
  simpa [Array.getElem?_eq_getElem (hlen ▸ hj : j < ts.size)] using hsub j (hlen ▸ hj)

/-! ## Primitives -/

def Value.hasKinds : List Value → List Kind → Bool
  | [], [] => true
  | v :: vs, k :: ks => v.ofKind k && Value.hasKinds vs ks
  | _, _ => false

theorem Value.hasKinds_of_get : ∀ {vs : List Value} {ks : List Kind}, vs.length = ks.length →
    (∀ j (h1 : j < vs.length) (h2 : j < ks.length), vs[j].ofKind ks[j] = true) → Value.hasKinds vs ks = true
  | [], [], _, _ => rfl
  | v :: vs, k :: ks, hl, h => by
    simp only [Value.hasKinds, Bool.and_eq_true]
    exact ⟨h 0 (by simp) (by simp),
      Value.hasKinds_of_get (by simpa using hl) (fun j h1 h2 => h (j + 1) (by simp; omega) (by simp; omega))⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem Prim.eval_ok (pr : Prim) (vs : List Value) (h : Value.hasKinds vs pr.sig.args = true) :
    ∃ v, pr.eval vs = some v ∧ v.ofKind pr.sig.res = true := by
  cases pr <;>
  (rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp only [Prim.sig, Value.hasKinds, Bool.and_eq_true, Bool.false_eq_true, and_false,
      and_true] at h) <;>
  (first
    | (cases a <;> cases b <;> simp_all [Value.ofKind, Prim.eval, Prim.sig])
    | (cases a <;> simp_all [Value.ofKind, Prim.eval, Prim.sig]))

end CoreK
