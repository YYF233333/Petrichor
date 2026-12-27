module

public import Types.Dec.Shape
import all Types.Ty
import all Types.Dec.Shape

public section

namespace Types

theorem shapedTy_iff (H : Hier) (Δ : Env) (t : Ty) :
    shapedTy H Δ t = true ↔ ShapedTy H Δ t := by
  induction t using TyN.rec
    (motive_2 := fun ts => shapedTy.all H Δ ts = true ↔ ∀ u ∈ ts, ShapedTy H Δ u)
    (motive_3 := fun r => shapedTy.rest H Δ r = true ↔ ∀ u, r = some u → ShapedTy H Δ u) with
  | nil => simp [shapedTy.all]
  | cons u us hu hus => rw [shapedTy.all, Bool.and_eq_true, hu, hus, List.forall_mem_cons]
  | none => simp [shapedTy.rest]
  | some u hu => simp [shapedTy.rest, hu]
  | void => constructor <;> intro h <;> cases h
  | variant => exact ⟨fun _ => .variant, fun _ => rfl⟩
  | builtin b => exact ⟨fun _ => .builtin b, fun _ => rfl⟩
  | cls c ts ih =>
    simp only [shapedTy, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, ih]
    exact ⟨fun ⟨_, h, l, w⟩ => .cls h l w, fun | .cls h l w => ⟨_, h, l, w⟩⟩
  | iface i ts ih =>
    simp only [shapedTy, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, ih]
    exact ⟨fun ⟨_, h, l, w⟩ => .iface h l w, fun | .iface h l w => ⟨_, h, l, w⟩⟩
  | struct_ s ts ih =>
    simp only [shapedTy, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, ih]
    exact ⟨fun ⟨_, h, l, w⟩ => .struct_ h l w, fun | .struct_ h l w => ⟨_, h, l, w⟩⟩
  | enum_ e ts ih =>
    cases e with
    | script d =>
      simp only [shapedTy, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, ih]
      exact ⟨fun ⟨_, h, l, w⟩ => .enum_ h l w, fun | .enum_ h l w => ⟨_, h, l, w⟩⟩
    | engine o n =>
      simp only [shapedTy, Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists]
      constructor
      · rintro ⟨rfl, _, h⟩
        exact .engineEnum h
      · exact fun | .engineEnum h => ⟨rfl, _, h⟩
  | packedScene u ih | option u ih | array u ih | signal _ u ih =>
    rw [shapedTy, ih]
    constructor
    · intro h; constructor; exact h
    · intro h; cases h; assumption
  | dict u v hu hv | result u v hu hv =>
    rw [shapedTy, Bool.and_eq_true, hu, hv]
    constructor
    · rintro ⟨h, k⟩; constructor <;> assumption
    · intro h; cases h; constructor <;> assumption
  | task u ih | settled u ih =>
    rw [shapedTy, Bool.or_eq_true, beq_iff_eq, ih, Decidable.or_iff_not_imp_left]
    constructor
    · intro h; constructor; exact h
    · intro h; cases h; assumption
  | func a ps qs r u hp hq hr hu =>
    have norm : (r.isNone || qs.getLast? != r) = true ↔ (r.isSome = true → qs.getLast? ≠ r) := by
      cases r <;> simp
    simp only [shapedTy, Bool.and_eq_true, norm, hp, hq, hr, Bool.or_eq_true, beq_iff_eq, hu,
      Decidable.or_iff_not_imp_left, and_assoc]
    exact ⟨fun ⟨n, p, q, r, u⟩ => .func p q r u n, fun | .func p q r u n => ⟨n, p, q, r, u⟩⟩
  | record ns ts ih =>
    simp only [shapedTy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ih, and_assoc]
    exact ⟨fun ⟨l, n, d, w⟩ => .record l n d w, fun | .record l n d w => ⟨l, n, d, w⟩⟩
  | param p => exact ⟨.param, fun | .param h => h⟩

theorem shapedEnv_iff (H : Hier) (Δ : Env) : shapedEnv H Δ = true ↔ ShapedEnv H Δ := by
  simp only [shapedEnv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, shapedTy_iff]
  exact ⟨fun ⟨ids, us⟩ => ⟨ids, us⟩, fun h => ⟨h.ids, h.uppers⟩⟩

theorem shapedParent_iff (H : Hier) (Δ : Env) (depth : Nat) (i : IfaceApp) :
    shapedParent H Δ depth i = true ↔
      ShapedTy H Δ i.ty ∧ ∃ d, H.iface? i.iface = some d ∧ d.depth < depth := by
  rw [← shapedTy_iff, IfaceApp.ty, shapedTy]
  cases h : H.iface? i.iface <;> simp [shapedParent, h, and_assoc, and_comm]

theorem shapedClass_iff (H : Hier) (c : ClassRef) (e : ClassEntry) :
    shapedClass H c e = true ↔ ShapedClass H c e := by
  have root : (e.base.isNone == (c == .engine H.objectId)) = true ↔
      (e.base = none ↔ c = .engine H.objectId) := by
    rw [beq_iff_eq, Bool.eq_iff_iff, Option.isNone_iff_eq_none, beq_iff_eq]
  have base (b : ClassApp) :
      (H.cls? b.cls).any (fun d =>
        d.depth < e.depth && b.args.length == d.typeParams.length && shapedTy.all H e.typeParams b.args)
        = true ↔ ShapedTy H e.typeParams b.ty ∧ ∃ d, H.cls? b.cls = some d ∧ d.depth < e.depth := by
    rw [← shapedTy_iff, ClassApp.ty, shapedTy]
    cases h : H.cls? b.cls <;> simp [and_assoc, and_comm]
  have native (b : ClassApp) : (b.cls matches .engine _) = true ↔ ∃ m, b.cls = .engine m := by
    cases b.cls <;> simp
  unfold shapedClass
  simp only [Bool.and_eq_true, root, Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq,
    shapedEnv_iff, Option.all_eq_true, base, List.all_eq_true, shapedParent_iff, and_assoc]
  constructor
  · rintro ⟨r, _, eng, p, b, is⟩
    refine ⟨p, r, b, is, ?_⟩
    rintro n rfl
    simpa only [Bool.and_eq_true, List.isEmpty_iff, Option.all_eq_true, ← native, and_assoc] using! eng
  · intro w
    refine ⟨w.root, ?_, ?_, w.params, w.base, w.ifaces⟩
    · cases h : e.base with
      | none => exact .inl rfl
      | some b =>
        obtain ⟨_, _, lt⟩ := (w.base b h).2
        exact .inr (Nat.zero_lt_of_lt lt)
    · cases c with
      | script => rfl
      | engine n =>
        simpa only [Bool.and_eq_true, List.isEmpty_iff, Option.all_eq_true, ← native, and_assoc]
          using! w.engine n rfl

theorem shapedIface_iff (H : Hier) (e : IfaceEntry) :
    shapedIface H e = true ↔ ShapedIface H e := by
  simp only [shapedIface, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    shapedEnv_iff, List.all_eq_true, shapedParent_iff]
  refine ⟨fun ⟨⟨_, p⟩, is⟩ => ⟨p, is⟩, fun w => ⟨⟨?_, w.params⟩, w.parents⟩⟩
  cases h : e.parents with
  | nil => exact .inl rfl
  | cons i _ =>
    obtain ⟨_, _, lt⟩ := (w.parents i (by simp [h])).2
    exact .inr (Nat.zero_lt_of_lt lt)

theorem shapedStruct_iff (H : Hier) (s : DeclId) (e : StructEntry) :
    shapedStruct H s e = true ↔ ShapedStruct H s e := by
  simp only [shapedStruct, Bool.and_eq_true, shapedEnv_iff, List.all_eq_true, Option.any_eq_true,
    shapedTy_iff]
  exact ⟨fun ⟨p, fs⟩ => ⟨p, fs⟩, fun h => ⟨h.params, h.fields⟩⟩

theorem shapedEnum_iff (H : Hier) (e : EnumEntry) :
    shapedEnum H e = true ↔ ShapedEnum H e := by
  unfold shapedEnum
  rw [Bool.and_eq_true, shapedEnv_iff]
  constructor
  · rintro ⟨p, fs⟩
    refine ⟨p, fun cs h => ?_⟩
    rw [h] at fs
    simpa only [List.all_eq_true, shapedTy_iff] using fs
  · intro w
    refine ⟨w.params, ?_⟩
    cases h : e.cases with
    | plain => rfl
    | payload cs => simpa only [List.all_eq_true, shapedTy_iff] using w.fields cs h

end Types
