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

/-- The shape required of a value in the frame or the store. -/
abbrev Program.Fits (p : Program) (v : Value) (t : TyId) : Prop := p.hasTy v t = true

theorem ofKind_of_fits {v : Value} {t : TyId} {k : Kind} (hk : p.kindOf t = k)
    (hb : k.isBase = true) (h : p.Fits v t) : v.ofKind k = true := by
  rwa [Program.Fits, hasTy_base (by rw [hk]; exact hb), hk] at h

theorem sub_cls {a t : TyId} (hs : p.sub a t = true) : (p.kindOf a).isCls = true := by
  unfold Program.sub at hs
  split at hs
  · rename_i m n hm _
    unfold Program.className at hm
    split at hm
    · rename_i hk _; rw [hk]; rfl
    · contradiction
  · contradiction

/-- A view keeps the object, and the binding where `t`'s values carry one; `hb`
is the base rule: a class derived from a bound class is bound. -/
theorem fits_view {v : Value} {a t : TyId} {bt : Bool} (hk : p.kindOf t = .cls bt)
    (hs : p.sub a t = true) (hb : bt = true → p.kindOf a = .cls true) (h : p.Fits v a) :
    p.Fits (p.viewVal t v) t := by
  obtain ⟨ba, ha⟩ : ∃ ba, p.kindOf a = .cls ba := by
    have := sub_cls hs
    cases e : p.kindOf a <;> simp_all [Kind.isCls]
  have hv := ofKind_of_fits ha rfl h
  apply hasTy_ofKind
  rw [hk]
  cases bt
  · cases v <;> cases ba <;> simp_all [Program.viewVal, Value.ofKind, Value.unbind]
  · obtain rfl : ba = true := by simpa [ha] using hb rfl
    simpa [Program.viewVal, hk] using hv

theorem opt_payload {t a : TyId} (hk : p.kindOf t = .opt a) (hs : p.subsetTy t = true) :
    p.subsetTy a = true ∧ ∀ v, p.Fits (.full v) t ↔ p.Fits v a := by
  simp only [Program.subsetTy, hk, Program.isBorrow] at hs
  cases ha : p.kindOf a <;> simp [ha, Kind.isBase] at hs <;>
    simp [Program.subsetTy, Program.Fits, Program.hasTy, Kind.isBase, *]

theorem fits_opt {v : Value} {t a : TyId} (hk : p.kindOf t = .opt a) (h : p.Fits v t) :
    v = .empty ∨ ∃ w, v = .full w ∧ p.Fits w a := by
  cases v with
  | empty => exact .inl rfl
  | full w => exact .inr ⟨w, rfl, hasTy_of_full hk h⟩
  | _ => simp [Program.Fits, Program.hasTy, hk, Value.ofKind] at h

theorem Lit.fits_value {l : Lit} {k : Kind} (h : l.fits k = true) :
    ∃ v, l.value = some v ∧ v.ofKind k = true ∧ k.isBase = true := by
  cases l <;> cases k <;> simp_all [Lit.fits, Lit.value, Value.ofKind, Kind.isBase]

theorem fits_lit {l : Lit} {t : TyId} (h : l.fits (p.kindOf t) = true) :
    ∃ v, l.value = some v ∧ p.Fits v t := by
  obtain ⟨v, hv, hk, -⟩ := Lit.fits_value h
  exact ⟨v, hv, hasTy_ofKind hk⟩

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
  ⟨hasTys_length h, fun j h1 h2 => hasTys_get h j h1 h2⟩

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

def Fact.Holds (p : Program) (store : Store) (env : Env) (f : Fact) : Prop :=
  f.test p store env = true

variable {store : Store} {env : Env}

theorem mapM_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (List.mem_cons_self ..), mapM_congr (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem evalAtoms_mapM (env : Env) (as : List Atom) : evalAtoms env as = as.mapM (evalAtom env) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [evalAtoms, List.mapM_cons, ih]

theorem CArg.value_ofAtom (p : Program) (store : Store) (env : Env) (a : Atom) :
    (CArg.ofAtom a).value p store env = evalAtom env a := by cases a <;> rfl

theorem mapM_lit (p : Program) (store : Store) (env : Env) : ∀ (l : List CArg) (vs : List Value),
    l.mapM CArg.litValue = some vs → l.mapM (CArg.value p store env) = some vs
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
        simp [CArg.value, hc, mapM_lit p store env l ws hl, h]
  | .var _ :: _, _, h | .read .. :: _, _, h => by simp [CArg.litValue] at h

theorem Prim.byName_name (q : Prim) : Prim.byName q.name = some q := by
  cases q <;> rfl

theorem Prim.name_nonempty (q : Prim) : q.name.isEmpty = false := by
  cases q <;> rfl

theorem Fact.ground_holds {f : Fact} (h : f.ground = true) (p : Program) (store : Store) (env : Env) :
    f.Holds p store env := by
  unfold Fact.ground at h
  split at h
  · rename_i q vs hq hvs
    have hn : f.pred.isEmpty = false := by
      have he : q.name = f.pred := by
        unfold Prim.byName at hq
        simpa using Array.find?_some hq
      rw [← he, Prim.name_nonempty]
    simpa only [Fact.Holds, Fact.test, mapM_lit p store env _ vs hvs, predHolds, hn, Bool.false_eq_true,
      ite_false, hq] using h
  · simp at h

theorem Fact.knownIn_holds {known : List Fact} {f : Fact} (h : f.knownIn known = true)
    (hf : ∀ g ∈ known, g.Holds p store env) : f.Holds p store env := by
  simp only [Fact.knownIn, Bool.or_eq_true, List.contains_iff_mem] at h
  exact h.elim (fun hg => Fact.ground_holds hg p store env) (hf f)

theorem knows_holds {cx : Ctx} {b : Nat} {f : Fact} (h : cx.knows b [] f = true)
    (hf : ∀ g ∈ (cx.facts b).toList, g.Holds p store env) : f.Holds p store env := by
  apply Fact.knownIn_holds (known := (cx.facts b).toList) _ hf
  simpa only [Ctx.knows, List.append_nil, Fact.knownIn] using h

theorem factOf_holds_iff {q : Prim} {as : List Atom} (h : (factOf q as).Holds p store env) :
    ∃ vs, evalAtoms env as = some vs ∧ q.eval vs = some (.bool true) := by
  simp only [Fact.Holds, Fact.test, factOf, List.toList_toArray, List.mapM_map, Function.comp_def,
    CArg.value_ofAtom, ← evalAtoms_mapM] at h
  split at h
  · rename_i vs he
    exact ⟨vs, he, by simpa [predHolds, Prim.name_nonempty, Prim.byName_name] using h⟩
  · contradiction

/-- The direct variables and the slot locators are exactly what a fact reads from the frame. -/
theorem Fact.mem_vars {f : Fact} {y : VarId} :
    y ∈ f.vars ↔ CArg.var y ∈ f.args.toList ∨
      ∃ s ts ls, CArg.read s ts ls ∈ f.args.toList ∧ Atom.var y ∈ ls.toList := by
  rw [Fact.vars, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hy⟩
    cases a with
    | var x => simp only [List.mem_singleton] at hy; exact .inl (hy ▸ ha)
    | read s ts ls =>
      obtain ⟨a, hm, he⟩ := List.mem_filterMap.mp hy
      cases a <;> cases he
      exact .inr ⟨s, ts, ls, ha, hm⟩
    | _ => simp at hy
  · rintro (h | ⟨s, ts, ls, h, hy⟩)
    · exact ⟨.var y, h, List.mem_singleton_self _⟩
    · exact ⟨.read s ts ls, h, List.mem_filterMap.mpr ⟨.var y, hy, rfl⟩⟩

theorem Fact.test_congr {env' : Env} {store' : Store} {f : Fact}
    (he : ∀ y ∈ f.vars, env'.get y = env.get y)
    (hs : ∀ s ts ls, CArg.read s ts ls ∈ f.args.toList → p.readSlot store' s = p.readSlot store s) :
    f.test p store' env' = f.test p store env := by
  unfold Fact.test
  rw [mapM_congr (g := CArg.value p store env) (fun a ha => ?_)]
  cases a with
  | var y => exact he y (mem_vars.mpr (.inl ha))
  | read s ts ls =>
    simp only [CArg.value, hs s ts ls ha, evalAtoms_mapM]
    rw [mapM_congr (g := evalAtom env) (fun a hm => ?_)]
    cases a with
    | var y => exact he y (mem_vars.mpr (.inr ⟨s, ts, ls, ha, hm⟩))
    | lit _ => rfl
  | _ => rfl

theorem Fact.holds_congr {env' : Env} {f : Fact} (h : f.Holds p store env)
    (he : ∀ y ∈ f.vars, env'.get y = env.get y) : f.Holds p store env' :=
  (Fact.test_congr he (fun _ _ _ _ => rfl)).trans h

/-- Substituting the operands and then testing uses the same values, even inside a read. -/
theorem Pre.test_inst {as : Array Atom} {vs : List Value} (h : evalAtoms env as.toList = some vs)
    (pr : Pre) (p : Program) (store : Store) : (pr.inst as).test p store env = pr.holds p store vs := by
  let atom : PArg → Atom
    | .arg i => as[i]?.getD (.lit .none)
    | .lit l => .lit l
  let arg : PArg → Option Value
    | .arg i => vs[i]?
    | .lit l => l.value
  have ha : ∀ a, evalAtom env (atom a) = arg a := by
    rintro (i | l)
    · obtain ⟨hl, hg⟩ := evalAtoms_spec h
      simp only [Array.length_toList] at hl
      by_cases hi : i < as.size
      · have hi' : i < vs.length := by omega
        have hgi := hg i (by simpa using hi) hi'
        rw [Array.getElem_toList] at hgi
        simpa [atom, arg, Array.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using hgi
      · have h1 : as[i]? = none := by simp; omega
        have h2 : vs[i]? = none := by simp; omega
        simp [atom, arg, h1, h2, evalAtom, Lit.value]
    · rfl
  simp only [Pre.inst, Fact.test, List.toList_toArray, List.mapM_map, Pre.holds]
  let leaf : PLeaf → Option Value
    | .val a => arg a
    | .read s _ ls => (ls.mapM arg).bind (p.readSlot store s)
  rw [mapM_congr (g := leaf) (fun a _ => ?_)]
  · rfl
  cases a with
  | val a => exact (CArg.value_ofAtom p store env (atom a)).trans (ha a)
  | read s ts ls =>
    change (evalAtoms env (ls.map atom).toArray.toList).bind (p.readSlot store s) =
      (ls.mapM arg).bind (p.readSlot store s)
    simp [evalAtoms_mapM, Function.comp_def, ha]

theorem pres_hold {cx : Ctx} {b : Nat} {as : Array Atom} {vs : List Value} {pres : List Pre}
    (h : pres.all (fun pr => cx.knows b [] (pr.inst as)) = true)
    (hf : ∀ f ∈ (cx.facts b).toList, f.Holds p store env) (he : evalAtoms env as.toList = some vs) :
    pres.all (·.holds p store vs) = true := by
  apply List.all_eq_true.mpr
  intro pr hm
  rw [← Pre.test_inst he]
  exact knows_holds (List.all_eq_true.mp h pr hm) hf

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
    (henv : EnvOk p cx b i env) (hb : k.isBase = true)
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
    · rw [Program.Fits, hasTy_ref href] at ht
      exact hasTy_ofKind ht

theorem inputOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (hs : p.subsetTy t = true) (h : cx.inputOk b i a t = true) :
    ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  simp only [Ctx.inputOk, Ctx.kind, hcx] at h
  split at h
  · rename_i u hk
    obtain ⟨bu, hu⟩ : ∃ bu, p.kindOf u = .cls bu := by
      have : (p.kindOf u).isCls = true := by simpa [Program.subsetTy, hk] using hs
      cases e : p.kindOf u <;> simp_all [Kind.isCls]
    obtain ⟨v, hv, ht⟩ := lendOk_eval hcx henv h
    refine ⟨v, hv, ?_⟩
    rw [Program.Fits, hasTy_ref hk, hu]
    exact ofKind_of_fits hu rfl ht
  · exact atomOk_eval hcx henv ArmOk.empty hs h

/-- Atoms that each have a value with `P` have a list of such values. -/
theorem atoms_eval_each {env : Env} {as : Array Atom} {P : Nat → Value → Prop}
    (each : ∀ j (hj : j < as.size), ∃ v, evalAtom env as[j] = some v ∧ P j v) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ vs.length = as.size ∧ ∀ j (h : j < vs.length), P j vs[j] := by
  obtain ⟨vs, hvs⟩ := evalAtoms_of_get (env := env) (as := as.toList)
    (fun j hj => by obtain ⟨v, hv, -⟩ := each j (by simpa using hj); exact ⟨v, by simpa using hv⟩)
  obtain ⟨hl, hg⟩ := evalAtoms_spec hvs
  replace hl : vs.length = as.size := by simpa using hl
  refine ⟨vs, hvs, hl, fun j h => ?_⟩
  obtain ⟨v, hv, hp⟩ := each j (hl ▸ h)
  have := hg j (by simpa [hl] using h) h
  rw [Array.getElem_toList, hv] at this
  cases this
  exact hp

/-- Each argument check yields a list of values with the required shapes. -/
theorem atoms_eval_of_typed {env : Env} {as : Array Atom} {ts : Array TyId} (hlen : as.size = ts.size)
    (h : ∀ j, j < as.size → ∃ v, evalAtom env (as[j]?.getD (.lit .none)) = some v ∧
      p.Fits v (ts[j]?.getD noRef)) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ p.FitsList vs ts.toList := by
  have each (j) (hj : j < as.size) : ∃ v, evalAtom env as[j] = some v ∧ p.Fits v (ts[j]?.getD noRef) := by
    have := h j hj
    rwa [Array.getElem?_eq_getElem hj, Option.getD_some] at this
  obtain ⟨vs, hvs, hl, hg⟩ := atoms_eval_each each
  refine ⟨vs, hvs, by simp [hl, hlen], fun j h1 h2 => ?_⟩
  simpa [Array.getElem?_eq_getElem (show j < ts.size by simpa using h2)] using hg j h1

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
