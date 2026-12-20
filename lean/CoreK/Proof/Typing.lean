/-
Typing of values and atoms, primitives, and the recorded dominator tree.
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

theorem ofKind_of_hasTy {v : Value} {t : TyId} {k : Kind} (hk : p.kindOf t = k) (hb : k.isBase = true)
    (h : p.hasTy v t = true) : v.ofKind k = true := by
  rw [hasTy_base (by rw [hk]; exact hb), hk] at h; exact h

theorem Lit.fits_value {l : Lit} {k : Kind} (h : l.fits k = true) :
    ∃ v, l.value = some v ∧ v.ofKind k = true ∧ k.isBase = true := by
  cases l <;> cases k <;> simp_all [Lit.fits, Lit.value, Value.ofKind, Kind.isBase]

theorem hasTy_lit {l : Lit} {t : TyId} (h : l.fits (p.kindOf t) = true) :
    ∃ v, l.value = some v ∧ p.hasTy v t = true := by
  obtain ⟨v, hv, hk, hb⟩ := Lit.fits_value h
  exact ⟨v, hv, by rw [hasTy_base hb]; exact hk⟩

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

theorem hasTys_of_get : ∀ {vs : List Value} {ts : List TyId}, vs.length = ts.length →
    (∀ j (h1 : j < vs.length) (h2 : j < ts.length), p.hasTy vs[j] ts[j] = true) → p.hasTys vs ts = true
  | [], [], _, _ => rfl
  | v :: vs, t :: ts, hl, h => by
    simp only [Program.hasTys, Bool.and_eq_true]
    exact ⟨h 0 (by simp) (by simp),
      hasTys_of_get (by simpa using hl) (fun j h1 h2 => h (j + 1) (by simp; omega) (by simp; omega))⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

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

/-- Every variable in scope at position `i` of block `b` has a value of its type. -/
def EnvOk (p : Program) (cx : Ctx) (b i : Nat) (env : Env) : Prop :=
  ∀ x, cx.inScope b i x = true → ∃ v, env.get x = some v ∧ p.hasTy v (cx.varTy x) = true

/-- The payload names of the arm being taken have values; of their type when
that type is in the subset. -/
def ArmOk (p : Program) (arm : ArmCtx) (env : Env) : Prop :=
  ∀ k (hk : k < arm.size), ∃ v, env.get arm[k].1 = some v ∧ (p.subsetTy arm[k].2 = true → p.hasTy v arm[k].2 = true)

theorem ArmOk.empty {env : Env} : ArmOk p #[] env := fun k hk => by simp at hk

theorem atomOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {arm : ArmCtx} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (harm : ArmOk p arm env) (hsub : p.subsetTy t = true)
    (h : cx.atomOk b i arm a t = true) : ∃ v, evalAtom env a = some v ∧ p.hasTy v t = true := by
  subst hcx
  cases a with
  | lit l => exact hasTy_lit (by simpa [Ctx.atomOk, Ctx.kind] using h)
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
    exact ⟨v, hv, ofKind_of_hasTy h.2 hb hty⟩

/-- Typed atoms evaluate to a typed list. -/
theorem atoms_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {arm : ArmCtx} {env : Env}
    {as : Array Atom} {ts : Array TyId}
    (henv : EnvOk p cx b i env) (harm : ArmOk p arm env) (hlen : as.size = ts.size)
    (hsub : ∀ j (h : j < ts.size), p.subsetTy ts[j] = true)
    (h : ∀ j, j < as.size → cx.atomOk b i arm (as[j]?.getD (.lit .none)) (ts[j]?.getD noRef) = true) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ p.hasTys vs ts.toList = true := by
  have each : ∀ j (hj : j < as.size), ∃ v, evalAtom env as[j] = some v ∧ p.hasTy v ts[j] = true := by
    intro j hj
    have := h j hj
    rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem (hlen ▸ hj)] at this
    exact atomOk_eval hcx henv harm (hsub j (hlen ▸ hj)) this
  obtain ⟨vs, hvs⟩ := evalAtoms_of_get (env := env) (as := as.toList)
    (fun j hj => by obtain ⟨v, hv, -⟩ := each j (by simpa using hj); exact ⟨v, by simpa using hv⟩)
  obtain ⟨hl, hg⟩ := evalAtoms_spec hvs
  refine ⟨vs, hvs, hasTys_of_get (by simp [hl, hlen]) (fun j h1 h2 => ?_)⟩
  have hj : j < as.size := by simp at hl; omega
  obtain ⟨v, hv, ht⟩ := each j hj
  have := hg j (by simpa using hj) h1
  simp only [Array.getElem_toList] at this ⊢
  rw [hv] at this; cases this; exact ht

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

/-! ## The recorded dominator tree -/

theorem Dom.climb_add (d : Dom) : ∀ (m n b : Nat), d.climb (m + n) b = (d.climb n b).bind (d.climb m)
  | m, 0, b => by simp [Dom.climb]
  | m, n + 1, b => by
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [Dom.climb]
    split
    · exact Dom.climb_add d m n _
    · rfl

theorem Dom.isAnc_iff {d : Dom} {a b : Nat} :
    d.isAnc a b = true ↔ d.depthOf a ≤ d.depthOf b ∧ d.climb (d.depthOf b - d.depthOf a) b = some a := by
  simp [Dom.isAnc]

theorem Dom.isAnc_trans {d : Dom} {a b c : Nat} (h1 : d.isAnc a b = true) (h2 : d.isAnc b c = true) :
    d.isAnc a c = true := by
  rw [Dom.isAnc_iff] at *
  refine ⟨by omega, ?_⟩
  have : d.depthOf c - d.depthOf a = (d.depthOf b - d.depthOf a) + (d.depthOf c - d.depthOf b) := by omega
  rw [this, Dom.climb_add, h2.2]
  simpa using h1.2

/-- A proper ancestor of `t` is an ancestor of its recorded immediate dominator. -/
theorem Dom.isAnc_idom {d : Dom} {a t m : Nat} (hm : d.idomOf t = some m)
    (hdep : d.depthOf t = d.depthOf m + 1) (h : d.isAnc a t = true) (hne : a ≠ t) : d.isAnc a m = true := by
  rw [Dom.isAnc_iff] at *
  obtain ⟨hle, hc⟩ := h
  cases hk : d.depthOf t - d.depthOf a with
  | zero => rw [hk] at hc; simp [Dom.climb] at hc; exact absurd hc.symm hne
  | succ k =>
    rw [hk] at hc
    simp only [Dom.climb, hm] at hc
    refine ⟨by omega, ?_⟩
    rw [show d.depthOf m - d.depthOf a = k by omega]
    exact hc

theorem Dom.isAnc_zero {d : Dom} {a : Nat} (h0 : d.depthOf 0 = 0) (h : d.isAnc a 0 = true) : a = 0 := by
  rw [Dom.isAnc_iff, h0] at h
  have : d.depthOf 0 - d.depthOf a = 0 := by omega
  rw [h0] at this
  rw [this] at h
  simp [Dom.climb] at h
  exact h.2.symm

end CoreK
