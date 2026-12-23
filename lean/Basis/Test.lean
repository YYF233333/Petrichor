import Basis.Upcast
import Types.Proof.Dec.Conv
import Types.Proof.Bounds
import Types.Proof.Downcast

/-
03 §3.1.3: `is` and `as`. What `e as T` has to give, and which two classes one
object can have.
-/

namespace Basis
open Types

/-- `e as T` of a value that is there has the type `T` just where every value of the one is one of the other, and `T?` elsewhere: by
`no_value_need` some value is none then, and `T` has no room to say so (03 §3.1.3, table). -/
theorem cast_type {H : Hier} {Δ : Env} {s t r : Ty} (n : ∀ u, s ≠ .option u) (c : CastsTo H Δ s t r) :
    (Keeps H Δ s t → r = t) ∧ (¬ Keeps H Δ s t → r = .option t) := by
  cases c with
  | sure _ _ k => exact ⟨fun _ => rfl, fun x => absurd k x⟩
  | tested _ u _ => exact ⟨fun k => (u.resolve_left (fun ⟨x, e⟩ => n x e) k).elim, fun _ => rfl⟩

theorem cast_met : (.builtin .int : Ty) = .builtin .int :=
  (cast_type (H := SpecAudit.H) (Δ := []) (s := .builtin .int) (t := .builtin .int) (by simp) (.sure trivial (by simp) (.refl _))).1 (.refl _)
met cast_type by cast_met

/-- With layers around the value, `as` gives `T?` always: one of them may be empty. -/
theorem cast_nullable {H : Hier} {Δ : Env} {s t r : Ty} (c : CastsTo H Δ (.option s) t r) : r = .option t := by
  cases c with
  | sure _ n _ => exact absurd rfl (n s)
  | tested => rfl

theorem cast_nullable_met : (.option (.builtin .int) : Ty) = .option (.builtin .int) :=
  cast_nullable (H := SpecAudit.H) (Δ := []) (s := .builtin .int) (t := .builtin .int) (.tested trivial (.inl ⟨_, rfl⟩) (.keeps (.refl _)))
met cast_nullable by cast_nullable_met

/-! ## One object

An object of the host has a native class, and at most one script. The script sits on the class that it extends or on one below it. -/

structure OneObject (H : Hier) where
  native : NameId
  script : Option Ty
  declared : ShapedTy H [] (.cls (.engine native) [])
  isScript : ∀ s, script = some s → ShapedTy H [] s ∧ ∃ c as, s = .cls (.script c) as
  below : ∀ s, script = some s → ∀ m as, Sub H [] s (.cls (.engine m) as) → Sub H [] (.cls (.engine native) []) (.cls (.engine m) as)

def OneObject.Is {H : Hier} (o : OneObject H) (t : Ty) : Prop :=
  Sub H [] (.cls (.engine o.native) []) t ∨ ∃ s, o.script = some s ∧ Sub H [] s t

theorem no_env (H : Hier) : ShapedEnv H [] := ⟨by simp, by simp⟩

/-- Above a class of the engine stand only classes of the engine. -/
theorem above_engine {H : Hier} (wf : Shaped H) : ∀ s : Ty, (∃ n as, s = .cls (.engine n) as) → ∀ {t}, Sub H [] s t →
    ∃ m bs, t = .cls (.engine m) bs := by
  intro s
  induction s using (Lower.wf H).induction with
  | h s ih =>
    rintro ⟨n, as, rfl⟩ t h
    rcases h.first with rfl | ⟨v, u, h⟩ | ⟨_, _, e, _⟩
    · exact ⟨n, as, rfl⟩
    · have low := u.lower wf
      cases u with
      | base hc _ hb =>
        obtain ⟨m, e⟩ := ((wf.classes _ _ hc).engine n rfl).2.2 _ hb
        exact ih _ low ⟨m, _, (subst_class_app _ _).trans (by rw [e])⟩ h
      | implements hc _ hi =>
        have := ((wf.classes _ _ hc).engine n rfl).2.1
        rw [this] at hi; cases hi
    · cases e

/-- The class of the engine that a class extends, over any number of scripts. -/
theorem native_base {H : Hier} (wf : Shaped H) : ∀ s : Ty, ShapedTy H [] s → (∃ c as, s = .cls c as) →
    ∃ n, ShapedTy H [] (.cls (.engine n) []) ∧ Sub H [] s (.cls (.engine n) []) ∧
      ∀ m as, Sub H [] s (.cls (.engine m) as) → Sub H [] (.cls (.engine n) []) (.cls (.engine m) as) := by
  intro s
  induction s using (Lower.wf H).induction with
  | h s ih =>
    rintro w ⟨c, as, rfl⟩
    cases c with
    | engine n =>
      cases w with
      | @cls _ e _ hc l ws =>
        have none_ := ((wf.classes _ _ hc).engine n rfl).1
        have : as = [] := List.eq_nil_of_length_eq_zero (by rw [l, none_]; rfl)
        subst this
        exact ⟨n, .cls hc l ws, .refl _, fun _ _ h => h⟩
    | script d =>
      cases w with
      | @cls _ e _ hc l ws =>
        have root := (wf.classes _ _ hc).root
        cases hb : e.base with
        | none => exact absurd (root.mp hb) (by simp)
        | some b =>
          have up : Up H [] (.cls (.script d) as) _ := .base hc l hb
          have shaped := up.shaped wf (no_env H) (.cls hc l ws)
          obtain ⟨n, wn, below, all⟩ := ih _ (up.lower wf) shaped ⟨_, _, subst_class_app _ _⟩
          refine ⟨n, wn, up.sub.trans below, fun m bs h => ?_⟩
          rcases h.first with e | ⟨v, u, h⟩ | ⟨_, _, e, _⟩
          · cases e
          · cases u with
            | base hc' _ hb' =>
              cases hc.symm.trans hc'; cases hb.symm.trans hb'
              exact all m bs h
            | implements hc' _ hi =>
              have top := above_iface wf _ ⟨_, _, subst_iface_app _ _⟩ h
              rw [top]
              exact cls_below_object wf (no_env H) _ wn ⟨_, _, rfl⟩
          · cases e

/-- **Two classes exclude each other just where no object can have both** (03 §3.1.3 point 1, on bases). Whether the project has such an
object is another question. -/
theorem bases_derived {H : Hier} (wf : Shaped H) {c d : ClassRef} {as bs : List Ty} (wc : ShapedTy H [] (.cls c as)) (wd : ShapedTy H [] (.cls d bs)) :
    BasesMeet H [] (.cls c as) (.cls d bs) ↔ ∃ o : OneObject H, o.Is (.cls c as) ∧ o.Is (.cls d bs) := by
  constructor
  · intro ⟨engines, scripts⟩
    have self {s : Ty} : Sub H [] s s := .refl s
    -- A script on the lower one of its own base and a class of the engine that lies on one chain with it.
    have mixed {c : DeclId} {as : List Ty} {e : NameId} {bs : List Ty} (wc : ShapedTy H [] (.cls (.script c) as)) (wd : ShapedTy H [] (.cls (.engine e) bs))
        (chain : ∀ m as', Sub H [] (.cls (.script c) as) (.cls (.engine m) as') → OnOneChain H [] (.cls (.engine m) as') (.cls (.engine e) bs)) :
        ∃ o : OneObject H, o.Is (.cls (.script c) as) ∧ o.Is (.cls (.engine e) bs) := by
      obtain ⟨n, wn, below, all⟩ := native_base wf _ wc ⟨_, _, rfl⟩
      obtain ⟨e', we, down, _⟩ := native_base wf _ wd ⟨_, _, rfl⟩
      have same : (.cls (.engine e) bs : Ty) = .cls (.engine e) [] := by
        cases wd with
        | cls hc l _ =>
          have : bs = [] := List.eq_nil_of_length_eq_zero (by rw [l, ((wf.classes _ _ hc).engine e rfl).1]; rfl)
          rw [this]
      rcases chain n [] below with h | h
      · exact ⟨⟨n, some _, wn, fun s e => by cases e; exact ⟨wc, _, _, rfl⟩, fun s e => by cases e; exact all⟩, .inr ⟨_, rfl, self⟩, .inl h⟩
      · rw [same] at h wd ⊢
        exact ⟨⟨e, some _, wd, fun s e => by cases e; exact ⟨wc, _, _, rfl⟩, fun s e => by cases e; exact fun m as' k => h.trans (all m as' k)⟩,
          .inr ⟨_, rfl, self⟩, .inl self⟩
    cases c with
    | script c =>
      cases d with
      | script d =>
        have pair {s t : Ty} (ws : ShapedTy H [] s) (is : ∃ c as, s = .cls (.script c) as) (h : Sub H [] s t) : ∃ o : OneObject H, o.Is s ∧ o.Is t := by
          obtain ⟨c, as, rfl⟩ := is
          obtain ⟨n, wn, _, all⟩ := native_base wf _ ws ⟨_, _, rfl⟩
          exact ⟨⟨n, some _, wn, fun s e => by cases e; exact ⟨ws, _, _, rfl⟩, fun s e => by cases e; exact all⟩, .inr ⟨_, rfl, self⟩, .inr ⟨_, rfl, h⟩⟩
        rcases scripts _ _ _ _ self self with h | h
        · exact pair wc ⟨_, _, rfl⟩ h
        · obtain ⟨o, a, b⟩ := pair wd ⟨_, _, rfl⟩ h
          exact ⟨o, b, a⟩
      | engine e => exact mixed wc wd fun m as' h => engines _ _ _ _ h self
    | engine e =>
      cases d with
      | script d =>
        obtain ⟨o, a, b⟩ := mixed wd wc fun m as' h => (engines _ _ _ _ self h).symm
        exact ⟨o, b, a⟩
      | engine f =>
        have only {e : NameId} {bs : List Ty} (w : ShapedTy H [] (.cls (.engine e) bs)) : bs = [] := by
          cases w with | cls hc l _ => exact List.eq_nil_of_length_eq_zero (by rw [l, ((wf.classes _ _ hc).engine e rfl).1]; rfl)
        cases only wc; cases only wd
        rcases engines _ _ _ _ self self with h | h
        · exact ⟨⟨e, none, wc, nofun, nofun⟩, .inl self, .inl h⟩
        · exact ⟨⟨f, none, wd, nofun, nofun⟩, .inl h, .inl self⟩
  · rintro ⟨o, hc, hd⟩
    have to_native {t : Ty} (h : o.Is t) {m as'} (k : Sub H [] t (.cls (.engine m) as')) : Sub H [] (.cls (.engine o.native) []) (.cls (.engine m) as') := by
      rcases h with h | ⟨s, e, h⟩
      · exact h.trans k
      · exact o.below s e m as' (h.trans k)
    have to_script {t : Ty} (h : o.Is t) {m as'} (k : Sub H [] t (.cls (.script m) as')) : ∃ s, o.script = some s ∧ Sub H [] s (.cls (.script m) as') := by
      rcases h with h | ⟨s, e, h⟩
      · obtain ⟨_, _, e⟩ := above_engine wf _ ⟨_, _, rfl⟩ (h.trans k); cases e
      · exact ⟨s, e, h.trans k⟩
    refine ⟨fun m as' n bs' a b => ?_, fun c' as' d' bs' a b => ?_⟩
    · exact on_line wf (no_env H) _ o.declared (by simp) (to_native hc a) (to_native hd b)
    · obtain ⟨s, e, a⟩ := to_script hc a
      obtain ⟨s', e', b⟩ := to_script hd b
      cases e.symm.trans e'
      obtain ⟨w, _, _, rfl⟩ := o.isScript s e
      exact on_line wf (no_env H) _ w (by simp) a b

/-- An interface leaves the base open, so on bases it excludes nothing. -/
theorem interface_free {H : Hier} (wf : Shaped H) {i : DeclId} {as : List Ty} {c : ClassRef} {bs : List Ty} (w : ShapedTy H [] (.cls c bs)) :
    BasesMeet H [] (.iface i as) (.cls c bs) := by
  have top {d : ClassRef} {ds : List Ty} (h : Sub H [] (.iface i as) (.cls d ds)) : (.cls d ds : Ty) = H.object := above_iface wf _ ⟨_, _, rfl⟩ h
  refine ⟨fun m as' n bs' a b => ?_, fun d as' e bs' a _ => by have := top a; simp [Hier.object] at this⟩
  rw [top a]
  exact .inr (cls_below_object wf (no_env H) _ (b.shaped wf (no_env H) w) ⟨_, _, rfl⟩)

theorem interface_met : BasesMeet SpecAudit.H [] SpecAudit.I SpecAudit.Button := interface_free SpecAudit.shaped (SpecAudit.shaped_cls rfl rfl)
met interface_free by interface_met

theorem bases_met : BasesMeet SpecAudit.H [] SpecAudit.MyCtrl SpecAudit.Button ↔ ∃ o : OneObject SpecAudit.H, o.Is SpecAudit.MyCtrl ∧ o.Is SpecAudit.Button :=
  bases_derived SpecAudit.shaped (SpecAudit.shaped_cls rfl rfl) (SpecAudit.shaped_cls rfl rfl)
met bases_derived by bases_met

end Basis
