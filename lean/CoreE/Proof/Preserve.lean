/-
Theorem 2: what keeps the continuation relation when one side writes.

A step changes the context that `KontRel` reads (`Ctx`): Core-K binds
variables, Core-E binds names, holdings come and go, the renaming grows. The
pending continuation reads only the Core-K variables its static frames
mention (`SFrame.vars`, which cover the merge blocks' and `join` definitions'
configurations through `Cfg.live`), the Core-E names of the pending scopes,
and values whose tags are below the next fresh tag. So any change that keeps
every agreement on such atoms and values, and those names' values, keeps the
continuation relation.
-/
module

public import CoreE.Proof.Match
public import CoreK.Proof.Basic
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-! ## What a configuration can read -/

theorem mem_atomVars {z : VarId} {as : List Atom} : z ∈ atomVars as ↔ Atom.var z ∈ as := by
  simp only [atomVars, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩
    cases a with
    | var y => cases e; exact ha
    | lit _ => cases e
  · intro h; exact ⟨_, h, rfl⟩

/-- What `gam` still names once some names retired, it named before. -/
theorem names_forget {gam : Array (Option Atom)} {ks : List VarId} {z : VarId}
    (h : z ∈ atomVars ((forget gam ks).toList.filterMap id)) : z ∈ atomVars (gam.toList.filterMap id) := by
  rw [mem_atomVars, List.mem_filterMap] at h ⊢
  obtain ⟨a, ha, eq⟩ := h
  rw [forget, Array.toList_map, List.mem_map] at ha
  obtain ⟨v, hv, rfl⟩ := ha
  refine ⟨v, hv, ?_⟩
  cases v with
  | none => exact eq
  | some a =>
    cases a with
    | lit => exact eq
    | var x =>
      simp only [id_eq] at eq
      split at eq <;> first | contradiction | exact eq

/-- After a step that ends the loans from slots, nothing more is live. -/
theorem passed_live {c : Cfg} {z : VarId} (h : z ∈ c.passed.live) : z ∈ c.live := by
  simp only [Cfg.live, List.mem_eraseDups, List.mem_append] at h ⊢
  exact h.imp_left (Or.imp_left (Or.imp_left (Or.imp_left names_forget)))

theorem atomVars_map_var (l : List VarId) : atomVars (l.map .var) = l := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [atomVars] at ih ⊢; exact ih

theorem mem_live_gam {c : Cfg} {v : Nat} {z : VarId} (h : c.gam[v]? = some (some (.var z))) : z ∈ c.live := by
  unfold Cfg.live
  rw [List.mem_eraseDups]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  rw [mem_atomVars, List.mem_filterMap]
  exact ⟨some (.var z), Array.mem_toList_iff.mpr (Array.mem_of_getElem? h), rfl⟩

theorem mem_live_sk {c : Cfg} {z : VarId} (h : z ∈ c.sk.flatMap SFrame.vars) : z ∈ c.live := by
  unfold Cfg.live
  rw [List.mem_eraseDups]
  exact List.mem_append_left _ (List.mem_append_right _ h)

/-! ## Keeping agreements -/

/-- Moving from `x` to `x'` keeps every agreement between a value with tags
below `n` and an atom over the variables `V`, and the values of the Core-E
names `vsE`. -/
structure Keeps (x x' : Ctx) (V : List VarId) (n : Nat) (vsE : List EVar) : Prop where
  agree : ∀ ev a, (∀ z, a = .var z → z ∈ V) → ev.Below n → VAgree x ev a → VAgree x' ev a
  envE : ∀ v ∈ vsE, (x'.envE[v.toNat]?).join = (x.envE[v.toNat]?).join
  envTags : ∀ v ∈ vsE, ∀ ev, (x.envE[v.toNat]?).join = some ev → ev.Below n

theorem LRel.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → l1.length = l2.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [LRel.length_eq t]

theorem LRel.get {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → ∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ t, i + 1, h1, h2 => LRel.get t i (by simpa using h1) (by simpa using h2)

theorem LRel.imp {α β : Type} {R R' : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → (∀ a ∈ l1, ∀ b ∈ l2, R a b → R' a b) → LRel R' l1 l2
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H =>
    .cons (H _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) h)
      (LRel.imp t fun a ha b hb r => H a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) r)

/-- Agreeing lists of values and atoms stay agreeing. -/
theorem LRel.keep {x x' : Ctx} {V : List VarId} {n : Nat} {vsE : List EVar} (hk : Keeps x x' V n vsE)
    {vs : List EV} {as : List Atom} (h : LRel (VAgree x) vs as) (hV : ∀ z ∈ atomVars as, z ∈ V)
    (hb : ∀ ev ∈ vs, ev.Below n) : LRel (VAgree x') vs as :=
  LRel.imp h fun ev hev a ha r => hk.agree ev a (fun z hz => hV z (mem_atomVars.mpr (hz ▸ ha))) (hb ev hev) r

theorem Agree.keep {x x' : Ctx} {V : List VarId} {n : Nat} {vsE : List EVar} (hk : Keeps x x' V n vsE)
    {gam : Array (Option Atom)} {vs : List EVar} (h : Agree x gam vs) (hvs : ∀ v ∈ vs, v ∈ vsE)
    (hgam : ∀ v ∈ vs, ∀ z, gam[v.toNat]? = some (some (.var z)) → z ∈ V) : Agree x' gam vs := by
  intro v hv a ha
  obtain ⟨ev, he, hva⟩ := h v hv a ha
  refine ⟨ev, by rw [hk.envE v (hvs v hv)]; exact he, hk.agree ev a ?_ (hk.envTags v (hvs v hv) ev he) hva⟩
  intro z hz
  subst hz
  exact hgam v hv z ha

theorem FrameRel.keep {x x' : Ctx} {V : List VarId} {n : Nat} {vsE : List EVar} (hk : Keeps x x' V n vsE)
    {f : Frame} {sf : SFrame} (h : FrameRel x f sf) (hV : ∀ z ∈ sf.vars, z ∈ V) (hb : ∀ ev ∈ f.evs, ev.Below n)
    (hrep : ∀ y, f = .replace y → y ∈ vsE) : FrameRel x' f sf := by
  cases f <;> cases sf <;> simp only [FrameRel] at h ⊢
  all_goals first
    | exact h
    | exact ⟨h.1, LRel.keep hk h.2 hV hb⟩
    | exact ⟨h.1, h.2.1, LRel.keep hk h.2.2 hV hb⟩
    | skip
  · -- `replace y`: `y` keeps its value, which agrees with the variable holding it.
    rename_i y y' yk
    obtain ⟨rfl, ev, he, hva⟩ := h
    have hy := hrep y rfl
    refine ⟨rfl, ev, by rw [hk.envE y hy]; exact he, hk.agree ev _ ?_ (hk.envTags y hy ev he) hva⟩
    intro z hz; cases hz; exact hV _ (by simp [SFrame.vars])

theorem FrameOk.replace_mem {e : EEntry} {vs : List EVar} {ls : List Label} {f : Frame}
    (h : FrameOk e vs ls f) : ∀ y, f = .replace y → y ∈ vs := by
  intro y hy; subst hy; exact h

/-- The continuation relation survives any change that keeps what it reads. -/
theorem KontRel.keep {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg}
    {x x' : Ctx} {V : List VarId} {n : Nat} {vsE : List EVar} (hk : Keeps x x' V n vsE) :
    ∀ {kE : List Frame} {sk : List SFrame} {joins : List JInfo} {vk : List EVar},
      KontRel cx ke T W x kE sk joins vk → (∀ z ∈ sk.flatMap SFrame.vars, z ∈ V) → (∀ v ∈ vk, v ∈ vsE) →
      (∀ f ∈ kE, ∀ ev ∈ f.evs, ev.Below n) → KontRel cx ke T W x' kE sk joins vk
  | _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, .frame hf hok hsub hkr, hV, hvs, hb =>
    .frame (FrameRel.keep hk hf (fun z hz => hV z (List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., hz⟩))
        (hb _ (List.mem_cons_self ..)) fun y hy => hvs y (FrameOk.replace_mem hok y hy))
      hok hsub
      (KontRel.keep hk hkr (fun z hz => hV z (by
          obtain ⟨sf, hsf, hz⟩ := List.mem_flatMap.mp hz
          exact List.mem_flatMap.mpr ⟨sf, List.mem_cons_of_mem _ hsf, hz⟩))
        (fun v hv => hvs v (hsub v hv)) (fun f hf => hb f (List.mem_cons_of_mem _ hf)))
  | _, _, _, _, @KontRel.outCase _ _ _ _ _ _ b live base _ hlive hW hkr hag hd, hV, hvs, hb => by
    have hL : ∀ z ∈ base.live, z ∈ V := by
      intro z hz
      apply hV z
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SFrame.vars, atomVars_map_var]
      rw [hlive]; exact hz
    exact .outCase hlive hW
      (KontRel.keep hk hkr (fun z hz => hL z (mem_live_sk hz)) hvs hb)
      (Agree.keep hk hag hvs fun v _ z hz => hL z (mem_live_gam hz)) hd
  | _, _, _, _, @KontRel.outJoin _ _ _ _ _ defs _ b live c atK plans vj _ hj hkr hsub hag hd hsc hnd hfr,
      hV, hvs, hb => by
    have hL : ∀ z ∈ live, z ∈ V := by
      intro z hz
      apply hV z
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SFrame.vars, atomVars_map_var]
      exact hz
    rw [hj.live_eq] at hL
    exact .outJoin hj
      (KontRel.keep hk hkr (fun z hz => hL z (mem_live_sk (c := { joinBase c atK with
          held := c.held.filter fun (_, v) => !(atK.map (·.2)).contains v }) hz))
        (fun v hv => hvs v (hsub v hv)) (fun f hf => hb f (List.mem_cons_of_mem _ hf)))
      hsub
      (Agree.keep hk hag hvs fun v _ z hz => hL z (mem_live_gam (c := { joinBase c atK with
          held := c.held.filter fun (_, v) => !(atK.map (·.2)).contains v }) hz))
      hd hsc hnd hfr

/-! ## The four kinds of change -/

theorem EEnv.get_bind_not_mem {env : Array (Option EV)} {xs : List EVar} {vs : List EV} {v : EVar}
    (h : v ∉ xs) : ((EEnv.bind env xs vs)[v.toNat]?).join = (env[v.toNat]?).join := by
  induction xs generalizing env vs with
  | nil => simp [EEnv.bind]
  | cons x xs ih =>
    cases vs with
    | nil => simp [EEnv.bind]
    | cons w ws =>
      simp only [List.mem_cons, not_or] at h
      simp only [EEnv.bind]
      rw [ih h.2]
      have : x.toNat ≠ v.toNat := fun e => h.1 (UInt32.toNat_inj.mp e).symm
      simp [this]

theorem evalAtom_bind_not_mem {env : Env} {ys : List VarId} {ws : List Value} {a : Atom}
    (h : ∀ z, a = .var z → z ∉ ys) : evalAtom (Env.bind env ys ws) a = evalAtom env a := by
  cases a with
  | var z => exact Env.get_bind_not_mem (h z rfl)
  | lit _ => rfl

/-- Core-K binds variables that the continuation does not read. -/
theorem keeps_bindK {x : Ctx} {ys : List VarId} {ws : List Value} {V : List VarId} {n : Nat} {vsE : List EVar}
    (hy : ∀ y ∈ ys, y ∉ V) (htags : ∀ v ∈ vsE, ∀ ev, (x.envE[v.toNat]?).join = some ev → ev.Below n) :
    Keeps x { x with envK := Env.bind x.envK ys ws } V n vsE where
  agree := fun ev a hV _ h => ⟨by
      rw [evalAtom_bind_not_mem (fun z hz hm => hy z hm (hV z hz))]; exact h.1, h.2⟩
  envE := fun _ _ => rfl
  envTags := htags

/-- Core-E binds names outside the pending scopes. -/
theorem keeps_bindE {x : Ctx} {xs : List EVar} {evs : List EV} {V : List VarId} {n : Nat} {vsE : List EVar}
    (hx : ∀ v ∈ xs, v ∉ vsE) (htags : ∀ v ∈ vsE, ∀ ev, (x.envE[v.toNat]?).join = some ev → ev.Below n) :
    Keeps x { x with envE := EEnv.bind x.envE xs evs } V n vsE where
  agree := fun _ _ _ _ h => h
  envE := fun v hv => EEnv.get_bind_not_mem (fun hm => hx v hm hv)
  envTags := htags

/-- One holding goes on both sides. -/
theorem keeps_drop {x : Ctx} {t : Nat} {V : List VarId} {n : Nat} {vsE : List EVar}
    (htags : ∀ v ∈ vsE, ∀ ev, (x.envE[v.toNat]?).join = some ev → ev.Below n) :
    Keeps x { x with hE := x.hE.filter (·.tag != t), hS := x.hS.filter (·.2 != x.σ t) } V n vsE where
  agree := by
    intro ev a _ _ ⟨he, h1, h2, h3⟩
    refine ⟨he, fun t' ht' hm => h1 t' ht' (by
      simp only [List.any_eq_true, List.mem_filter] at hm ⊢
      obtain ⟨h, ⟨hh, -⟩, e⟩ := hm; exact ⟨h, hh, e⟩), fun z hz hm => ?_, h3⟩
    simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq, beq_iff_eq] at hm
    obtain ⟨s, ⟨hs, hsne⟩, rfl⟩ := hm
    obtain ⟨t', ht', hσ, hlive⟩ := h2 s.2 hz (List.any_eq_true.mpr ⟨s, hs, by simp⟩)
    refine ⟨t', ht', hσ, ?_⟩
    simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq, beq_iff_eq] at hlive ⊢
    obtain ⟨h, hh, e⟩ := hlive
    refine ⟨h, ⟨hh, ?_⟩, e⟩
    intro et
    exact hsne (by rw [← hσ, ← e, et])
  envE := fun _ _ => rfl
  envTags := htags

/-- A new holding, with a fresh tag and a variable the continuation does not
read, joins both sides. -/
theorem keeps_add {x : Ctx} {h : HoldE} {s : Nat × VarId} {V : List VarId} {n : Nat} {vsE : List EVar}
    (hn : n ≤ h.tag) (hsV : s.2 ∉ V) (hlt : ∀ h' ∈ x.hE, h'.tag < n)
    (htags : ∀ v ∈ vsE, ∀ ev, (x.envE[v.toNat]?).join = some ev → ev.Below n) :
    Keeps x { x with σ := fun t => if t = h.tag then s.2 else x.σ t, hE := x.hE ++ [h], hS := x.hS ++ [s] }
      V n vsE where
  agree := by
    intro ev a hV hb ⟨he, h1, h2, h3⟩
    refine ⟨he, fun t ht hm => ?_, fun z hz hm => ?_, h3⟩
    · have htn : t ≠ h.tag := fun e => by have := hb t ht; omega
      simp only [List.any_append, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false,
        beq_iff_eq] at hm
      rcases hm with hm | hm
      · simp only [htn, ite_false]; exact h1 t ht hm
      · exact absurd hm.symm htn
    · simp only [List.any_append, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false,
        beq_iff_eq] at hm
      rcases hm with hm | hm
      · obtain ⟨t, ht, hσ, hlive⟩ := h2 z hz hm
        have htn : t ≠ h.tag := by
          obtain ⟨h', hh', e⟩ := List.any_eq_true.mp hlive
          have := hlt h' hh'
          simp only [beq_iff_eq] at e
          omega
        refine ⟨t, ht, by simp [htn, hσ], ?_⟩
        simp [List.any_append, hlive]
      · exact absurd (hm ▸ hV z hz) hsV
  envE := fun _ _ => rfl
  envTags := htags

theorem Keeps.trans {x x' x'' : Ctx} {V : List VarId} {n : Nat} {vsE : List EVar}
    (h1 : Keeps x x' V n vsE) (h2 : Keeps x' x'' V n vsE) : Keeps x x'' V n vsE where
  agree := fun ev a hV hb h => h2.agree ev a hV hb (h1.agree ev a hV hb h)
  envE := fun v hv => (h2.envE v hv).trans (h1.envE v hv)
  envTags := h1.envTags

end CoreE
