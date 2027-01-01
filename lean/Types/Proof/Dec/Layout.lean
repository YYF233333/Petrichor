module

public import Types.Dec.Layout
import all Types.Normal
import all Types.Spec.Cap
import all Types.Dec.Layout

public section

namespace Types
open LayoutCheck

private def genericTy (H : Hier) : Head → Ty
  | .struct_ s => .struct_ s (((H.struct? s).map (·.typeParams)).getD [] |>.map (fun p => .param p.id))
  | .enum_ d => .enum_ (.script d) (((H.enum? d).map (·.typeParams)).getD [] |>.map (fun p => .param p.id))

private def DoneOk (H : Hier) (done : Done) : Prop :=
  ∀ h ∈ done, FiniteLayout H (fun _ => True) (genericTy H h) ∧
    match h with
    | .struct_ s => (H.struct? s).any (·.typeParams.isEmpty) = true
    | .enum_ d => (H.enum? d).any (·.typeParams.isEmpty) = true

private theorem DoneOk.insert_struct {H : Hier} {done : Done} (hd : DoneOk H done)
    {s : DeclId} {e : StructEntry} (hs : H.struct? s = some e) (he : e.typeParams = [])
    (hf : FiniteLayout H (fun _ => True) (.struct_ s [])) :
    DoneOk H (done.insert (.struct_ s)) := by
  intro h hm
  rcases Std.HashSet.mem_insert.mp hm with hbeq | hm'
  · cases eq_of_beq hbeq
    exact ⟨by simpa [genericTy, hs, he] using hf, by simp [hs, he]⟩
  · exact hd h hm'

private theorem DoneOk.insert_enum {H : Hier} {done : Done} (hd : DoneOk H done)
    {d : DeclId} {ps : Env} {cs : EnumCases} (he : H.enum? d = some ⟨ps, cs⟩) (hp : ps = [])
    (hf : FiniteLayout H (fun _ => True) (.enum_ (.script d) [])) :
    DoneOk H (done.insert (.enum_ d)) := by
  intro h hm
  rcases Std.HashSet.mem_insert.mp hm with hbeq | hm'
  · cases eq_of_beq hbeq
    exact ⟨by simpa [genericTy, he, hp] using hf, by simp [he, hp]⟩
  · exact hd h hm'

private inductive FiniteLayoutN (H : Hier) (Φ : TypeParamId → Prop) : Nat → Ty → Prop where
  | leaf {n : Nat} {t : Ty} : t.isValueInline = false → (∀ p, t ≠ .param p) → FiniteLayoutN H Φ n t
  | param {n : Nat} {p : TypeParamId} : Φ p → FiniteLayoutN H Φ n (.param p)
  | option {n : Nat} {t : Ty} : FiniteLayoutN H Φ n t → FiniteLayoutN H Φ (n + 1) (.option t)
  | result {n : Nat} {a b : Ty} :
      FiniteLayoutN H Φ n a → FiniteLayoutN H Φ n b → FiniteLayoutN H Φ (n + 1) (.result a b)
  | settled {n : Nat} {t : Ty} : FiniteLayoutN H Φ n t → FiniteLayoutN H Φ (n + 1) (.settled t)
  | record {n : Nat} {ns : List NameId} {ts : List Ty} :
      (∀ t ∈ ts, FiniteLayoutN H Φ n t) → FiniteLayoutN H Φ (n + 1) (.record ns ts)
  | struct_ {n : Nat} {s : DeclId} {args : List Ty} {e : StructEntry} :
      H.struct? s = some e →
      (∀ f ∈ e.fields, FiniteLayoutN H Φ n ((H.fieldTy s f.name).subst (.of e.typeParams args))) →
      FiniteLayoutN H Φ (n + 1) (.struct_ s args)
  | plain {n : Nat} {d : DeclId} {args : List Ty} :
      H.isPlainEnum (.script d) = true → FiniteLayoutN H Φ n (.enum_ (.script d) args)
  | payload {n : Nat} {d : DeclId} {args : List Ty} {ps : List TypeParam}
      {cs : List (NameId × List (NameId × Ty))} :
      H.enum? d = some ⟨ps, .payload cs⟩ →
      (∀ c ∈ cs, ∀ f ∈ c.2, FiniteLayoutN H Φ n (f.2.subst (.of ps args))) →
      FiniteLayoutN H Φ (n + 1) (.enum_ (.script d) args)

private theorem FiniteLayoutN.mono {H : Hier} {Φ : TypeParamId → Prop} {m n : Nat} (h : m ≤ n)
    {t : Ty} (d : FiniteLayoutN H Φ m t) : FiniteLayoutN H Φ n t := by
  induction d generalizing n with
  | leaf l np => exact .leaf l np
  | param p => exact .param p
  | option _ ih => cases n with | zero => omega | succ n => exact .option (ih (by omega))
  | result _ _ iha ihb => cases n with | zero => omega | succ n => exact .result (iha (by omega)) (ihb (by omega))
  | settled _ ih => cases n with | zero => omega | succ n => exact .settled (ih (by omega))
  | record _ ih => cases n with | zero => omega | succ n => exact .record fun u hu => ih u hu (by omega)
  | struct_ e _ ih => cases n with | zero => omega | succ n => exact .struct_ e fun f hf => ih f hf (by omega)
  | plain e => exact .plain e
  | payload e _ ih => cases n with | zero => omega | succ n => exact .payload e fun c hc f hf => ih c hc f hf (by omega)

private theorem FiniteLayoutN.of_list {α : Type} {H : Hier} {Φ : TypeParamId → Prop} {f : α → Ty}
    {xs : List α} (h : ∀ x ∈ xs, ∃ n, FiniteLayoutN H Φ n (f x)) :
    ∃ n, ∀ x ∈ xs, FiniteLayoutN H Φ n (f x) := by
  induction xs with
  | nil => exact ⟨0, fun _ m => nomatch m⟩
  | cons x xs ih =>
    obtain ⟨n₁, h₁⟩ := h x (.head _)
    obtain ⟨n₂, h₂⟩ := ih fun y hy => h y (.tail _ hy)
    exact ⟨max n₁ n₂, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h₁.mono (Nat.le_max_left ..)
      · exact (h₂ y hy).mono (Nat.le_max_right ..)⟩

private theorem FiniteLayoutN.of_cases {H : Hier} {Φ : TypeParamId → Prop} {ps : Env} {args : List Ty}
    {cs : List (NameId × List (NameId × Ty))}
    (hc : ∀ c ∈ cs, ∃ n, ∀ f ∈ c.2, FiniteLayoutN H Φ n (f.2.subst (.of ps args))) :
    ∃ n, ∀ c ∈ cs, ∀ f ∈ c.2, FiniteLayoutN H Φ n (f.2.subst (.of ps args)) := by
  induction cs with
  | nil => exact ⟨0, fun _ m => nomatch m⟩
  | cons c cs ih =>
    obtain ⟨n₁, h₁⟩ := hc c (.head _)
    obtain ⟨n₂, h₂⟩ := ih fun c' hc' => hc c' (.tail _ hc')
    exact ⟨max n₁ n₂, fun c' hc' f hf => by
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact (h₁ f hf).mono (Nat.le_max_left ..)
      · exact (h₂ c' hc' f hf).mono (Nat.le_max_right ..)⟩

private theorem finiteLayout_to_N {H : Hier} {Φ : TypeParamId → Prop} {t : Ty}
    (h : FiniteLayout H Φ t) : ∃ n, FiniteLayoutN H Φ n t := by
  induction h with
  | leaf l np => exact ⟨0, .leaf l np⟩
  | param p => exact ⟨0, .param p⟩
  | option _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .option hn⟩
  | result _ _ iha ihb =>
    obtain ⟨na, ha⟩ := iha; obtain ⟨nb, hb⟩ := ihb
    exact ⟨max na nb + 1, .result (ha.mono (Nat.le_max_left ..)) (hb.mono (Nat.le_max_right ..))⟩
  | settled _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .settled hn⟩
  | record _ ih =>
    obtain ⟨n, hn⟩ := FiniteLayoutN.of_list ih
    exact ⟨n + 1, .record hn⟩
  | struct_ e _ ih =>
    obtain ⟨n, hn⟩ := FiniteLayoutN.of_list ih
    exact ⟨n + 1, .struct_ e hn⟩
  | plain e => exact ⟨0, .plain e⟩
  | @payload d args ps cs e _ ih =>
    obtain ⟨n, hn⟩ := FiniteLayoutN.of_cases (fun c hc => FiniteLayoutN.of_list (ih c hc))
    exact ⟨n + 1, .payload e hn⟩

private theorem finiteLayout_of_N {H : Hier} {Φ : TypeParamId → Prop} {n : Nat} {t : Ty}
    (h : FiniteLayoutN H Φ n t) : FiniteLayout H Φ t := by
  induction h with
  | leaf l np => exact .leaf l np
  | param p => exact .param p
  | option _ ih => exact .option ih
  | result _ _ iha ihb => exact .result iha ihb
  | settled _ ih => exact .settled ih
  | record _ ih => exact .record ih
  | struct_ e _ ih => exact .struct_ e ih
  | plain e => exact .plain e
  | payload e _ ih => exact .payload e ih

private theorem isValueInline_mkFunc (a : Bool) (ps qs : List Ty) (r : Option Ty) (t : Ty) :
    (Ty.mkFunc a ps qs r t).isValueInline = false := by
  unfold Ty.mkFunc
  cases r with
  | none => rfl
  | some u =>
    cases qs.reverse with
    | nil => rfl
    | cons _ _ => split <;> rfl

private theorem mkFunc_ne {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty} :
    ∃ a' ps' qs' r' t', Ty.mkFunc a ps qs r t = .func a' ps' qs' r' t' := by
  unfold Ty.mkFunc
  cases r with
  | none => exact ⟨_, _, _, _, _, rfl⟩
  | some u =>
    cases qs.reverse with
    | nil => exact ⟨_, _, _, _, _, rfl⟩
    | cons _ _ => split <;> exact ⟨_, _, _, _, _, rfl⟩

private theorem subst_isValueInline (σ : Subst Unit) {t : Ty} (np : ∀ p, t ≠ .param p) :
    (t.subst σ).isValueInline = t.isValueInline := by
  cases t with
  | param p => exact absurd rfl (np p)
  | func a ps qs r t => rw [subst_func]; exact isValueInline_mkFunc ..
  | enum_ e args => rw [subst_enum]; cases e <;> rfl
  | _ => simp [Ty.subst, TyN.replace, Ty.isValueInline]

private theorem finiteLayoutN_of_subst {H : Hier} (wf : Shaped H) {Φ : TypeParamId → Prop}
    {σ : Subst Unit} {n : Nat} {s : Ty} (f : FiniteLayoutN H Φ n s) :
    ∀ {Δ : Env} {t : Ty}, ShapedTy H Δ t → s = t.subst σ →
      FiniteLayoutN H (fun _ => True) n t := by
  have noFunc {a : Bool} {ps qs : List Ty} {r : Option Ty} {t u : Ty}
      (e : u = Ty.subst σ (.func a ps qs r t)) (h : ∀ a' ps' qs' r' t', u ≠ .func a' ps' qs' r' t') : False := by
    rw [subst_func] at e
    obtain ⟨a', ps', qs', r', t', hm⟩ := mkFunc_ne (a := a) (ps := ps.map (Ty.subst σ))
      (qs := qs.map (Ty.subst σ)) (r := r.map (Ty.subst σ)) (t := t.subst σ)
    exact h a' ps' qs' r' t' (e.trans hm)
  induction f with
  | @leaf n s l np =>
    intro Δ t _ e
    by_cases hp : ∃ p, t = .param p
    · obtain ⟨p, rfl⟩ := hp; exact .param trivial
    · have np' : ∀ p, t ≠ .param p := fun p h => hp ⟨p, h⟩
      exact .leaf (by rw [← subst_isValueInline σ np', ← e]; exact l) np'
  | param _ =>
    intro Δ t _ e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | _ => simp [Ty.subst, TyN.replace] at e
  | option _ ih =>
    intro Δ t w e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | option u =>
      simp [Ty.subst, TyN.replace] at e
      cases w with | option wu => exact .option (ih wu e)
    | _ => simp [Ty.subst, TyN.replace] at e
  | result _ _ iha ihb =>
    intro Δ t w e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | result a b =>
      simp [Ty.subst, TyN.replace] at e
      cases w with | result wa wb => exact .result (iha wa e.1) (ihb wb e.2)
    | _ => simp [Ty.subst, TyN.replace] at e
  | settled _ ih =>
    intro Δ t w e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | settled u =>
      simp [Ty.subst, TyN.replace] at e
      cases w with | settled wu =>
        by_cases hv : u = .void
        · subst hv; exact .settled (.leaf rfl (fun _ h => by cases h))
        · exact .settled (ih (wu hv) e)
    | _ => simp [Ty.subst, TyN.replace] at e
  | record _ ih =>
    intro Δ t w e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | record ns ts =>
      rw [subst_record] at e
      obtain ⟨rfl, rfl⟩ := TyN.record.inj e
      cases w with | record _ _ _ wt =>
        exact .record fun u hu => ih _ (List.mem_map.mpr ⟨u, hu, rfl⟩) (wt u hu) rfl
    | _ => simp [Ty.subst, TyN.replace] at e
  | struct_ hs _ ih =>
    intro Δ t w e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | struct_ s args =>
      rw [subst_struct] at e
      obtain ⟨rfl, rfl⟩ := TyN.struct_.inj e
      cases w with | struct_ hs' len ws =>
        cases hs'.symm.trans hs
        refine .struct_ hs fun f mf => ?_
        obtain ⟨u, eu, wu⟩ := (wf.structs _ _ hs).fields f mf
        have hf := fieldTy_eq eu
        exact ih f mf (by rw [hf]; exact wu.subst (of_shaped len ws)) (by rw [hf]; exact (subst_subst wu _ len σ).symm)
    | _ => simp [Ty.subst, TyN.replace] at e
  | plain hd =>
    intro Δ t _ e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | enum_ er args =>
      rw [subst_enum] at e
      obtain ⟨rfl, rfl⟩ := TyN.enum_.inj e
      exact .plain hd
    | _ => simp [Ty.subst, TyN.replace] at e
  | payload hd _ ih =>
    intro Δ t w e
    cases t with
    | param p => exact .param trivial
    | func _ _ _ _ _ => exact False.elim (noFunc e (by intro _ _ _ _ _ h; cases h))
    | enum_ er args =>
      rw [subst_enum] at e
      obtain ⟨rfl, rfl⟩ := TyN.enum_.inj e
      cases w with | enum_ hd' len ws =>
        cases hd'.symm.trans hd
        refine .payload hd fun c hc f mf => ?_
        have wu := (wf.enums _ _ hd).fields _ rfl _ hc _ mf
        exact ih c hc f mf (wu.subst (of_shaped len ws)) (subst_subst wu _ len σ).symm
    | _ => simp [Ty.subst, TyN.replace] at e

private theorem map_id_of {α : Type} {f : α → α} {xs : List α} (h : ∀ x ∈ xs, f x = x) :
    xs.map f = xs :=
  (List.map_congr_left h).trans (List.map_id _)

private theorem bound?_of_mem {ps : Env} (nd : (ps.map (·.id)).Nodup) {p : TypeParam} (hp : p ∈ ps) :
    (Env.bound? ps p.id).isSome = true := by
  rw [Env.bound?, Option.isSome_map, Option.isSome_iff_exists]
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    obtain ⟨hq, hnd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨p, by simp⟩
    · have ne : q.id ≠ p.id := fun eq => hq (by simpa [eq] using List.mem_map.mpr ⟨p, hp', rfl⟩)
      obtain ⟨r, hr⟩ := ih hnd hp'
      exact ⟨r, by simpa [List.find?_cons, beq_false_of_ne ne] using hr⟩

private theorem get_self_params {ps : Env} (nd : (ps.map (·.id)).Nodup) {p : TypeParamId}
    (hp : (Env.bound? ps p).isSome = true) :
    (Subst.of ps (ps.map (fun q => (.param q.id : Ty)))).get p = .param p := by
  induction ps with
  | nil => simp [Env.bound?] at hp
  | cons q qs ih =>
    obtain ⟨hq, hnd⟩ := List.nodup_cons.mp nd
    by_cases e : p = q.id
    · subst e; simp [Subst.of, Subst.get]
    · have ne : (p == q.id) = false := by simpa using e
      have hp' : (Env.bound? qs p).isSome = true := by simpa [Env.bound?, List.find?_cons, Ne.symm e] using hp
      simpa [Subst.of, Subst.get, List.lookup_cons, ne] using ih hnd hp'

private theorem subst_nil_id {H : Hier} {Δ : Env} {t : Ty} (w : ShapedTy H Δ t) : t.subst [] = t := by
  induction w with
  | param | variant | builtin | engineEnum => rfl
  | cls _ _ _ ih => simp [subst_cls, map_id_of ih]
  | iface _ _ _ ih => simp [subst_iface, map_id_of ih]
  | struct_ _ _ _ ih => simp [subst_struct, map_id_of ih]
  | enum_ _ _ _ ih => simp [subst_enum, map_id_of ih]
  | packedScene _ ih | option _ ih | array _ ih => simp [ih]
  | dict _ _ iha ihb | result _ _ iha ihb => simp [iha, ihb]
  | @task u _ ih =>
    by_cases hv : u = .void
    · subst hv; rfl
    · simp [ih hv]
  | @settled u _ ih =>
    by_cases hv : u = .void
    · subst hv; rfl
    · simp [ih hv]
  | @func a ps qs r ret _ _ _ _ norm ihp ihq ihr iht =>
    rw [subst_func]
    have hp : ps.map (Ty.subst []) = ps := map_id_of ihp
    have hq : qs.map (Ty.subst []) = qs := map_id_of ihq
    have hr : r.map (Ty.subst []) = r := by cases r with | none => rfl | some u => simp [ihr u rfl]
    have ht : ret.subst [] = ret := by
      by_cases hv : ret = .void
      · subst hv; rfl
      · exact iht hv
    rw [hp, hq, hr, ht]
    cases r with
    | none => rfl
    | some u =>
      simp only [Ty.mkFunc]
      rw [dropTail_of_getLast u _ (norm rfl)]
  | signal _ ih => simp [map_id_of ih]
  | record _ _ _ _ ih => simp [subst_record, map_id_of ih]

private theorem subst_self_params {H : Hier} {ps : Env} (nd : (ps.map (·.id)).Nodup) {t : Ty}
    (w : ShapedTy H ps t) : t.subst (.of ps (ps.map (fun p => (.param p.id : Ty)))) = t := by
  induction w with
  | param hp => exact get_self_params nd hp
  | variant | builtin | engineEnum => rfl
  | cls _ _ _ ih => simp [subst_cls, map_id_of ih]
  | iface _ _ _ ih => simp [subst_iface, map_id_of ih]
  | struct_ _ _ _ ih => simp [subst_struct, map_id_of ih]
  | enum_ _ _ _ ih => simp [subst_enum, map_id_of ih]
  | packedScene _ ih | option _ ih | array _ ih => simp [ih]
  | dict _ _ iha ihb | result _ _ iha ihb => simp [iha, ihb]
  | @task u _ ih =>
    by_cases hv : u = .void
    · subst hv; rfl
    · simp [ih hv]
  | @settled u _ ih =>
    by_cases hv : u = .void
    · subst hv; rfl
    · simp [ih hv]
  | @func a ps' qs' r ret _ _ _ _ norm ihp ihq ihr iht =>
    rw [subst_func]
    let σ := Subst.of ps (ps.map (fun p => (.param p.id : Ty)))
    have hp : ps'.map (Ty.subst σ) = ps' := map_id_of ihp
    have hq : qs'.map (Ty.subst σ) = qs' := map_id_of ihq
    have hr : r.map (Ty.subst σ) = r := by cases r with | none => rfl | some u => exact congrArg some (ihr u rfl)
    have ht : ret.subst σ = ret := by
      by_cases hv : ret = .void
      · subst hv; rfl
      · exact iht hv
    rw [hp, hq, hr, ht]
    cases r with
    | none => rfl
    | some u =>
      simp only [Ty.mkFunc]
      rw [dropTail_of_getLast u _ (norm rfl)]
  | signal _ ih => simp [map_id_of ih]
  | record _ _ _ _ ih => simp [subst_record, map_id_of ih]

private theorem map_subst_self_params {ps : Env} {args : List Ty}
    (nd : (ps.map (·.id)).Nodup) (len : args.length = ps.length) :
    (ps.map (fun p => (.param p.id : Ty))).map (Ty.subst (.of ps args)) = args := by
  induction ps generalizing args with
  | nil => cases args with | nil => rfl | cons _ _ => cases len
  | cons q qs ih =>
    cases args with
    | nil => cases len
    | cons a as =>
      obtain ⟨hq, hnd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons, subst_param, Subst.of, Subst.get, List.zip_cons_cons,
        List.lookup_cons_self, List.cons.injEq, true_and]
      have tail := ih hnd (by simpa using len)
      refine (List.map_congr_left fun t ht => ?_).trans tail
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      have ne : (p.id == q.id) = false := beq_false_of_ne fun eq => hq (by simpa [← eq] using List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [Subst.get, Subst.of, List.lookup_cons, ne]

private theorem generic_of_struct {H : Hier} (wf : Shaped H) {s : DeclId} {e : StructEntry}
    {args : List Ty} {n : Nat} (hs : H.struct? s = some e) (len : args.length = e.typeParams.length)
    (h : FiniteLayoutN H (fun _ => True) n (.struct_ s args)) :
    FiniteLayoutN H (fun _ => True) n (genericTy H (.struct_ s)) := by
  have nd := (wf.structs _ _ hs).params.ids
  have w : ShapedTy H e.typeParams (.struct_ s (e.typeParams.map (fun p => (.param p.id : Ty)))) := by
    refine .struct_ hs (by simp) fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact .param (bound?_of_mem nd hp)
  have sub : (.struct_ s args : Ty) = Ty.subst (.of e.typeParams args) (.struct_ s (e.typeParams.map (fun p => (.param p.id : Ty)))) := by
    rw [subst_struct, map_subst_self_params nd len]
  simpa [genericTy, hs] using finiteLayoutN_of_subst wf h w sub

private theorem generic_of_enum {H : Hier} (wf : Shaped H) {d : DeclId} {e : EnumEntry}
    {args : List Ty} {n : Nat} (hd : H.enum? d = some e) (len : args.length = e.typeParams.length)
    (h : FiniteLayoutN H (fun _ => True) n (.enum_ (.script d) args)) :
    FiniteLayoutN H (fun _ => True) n (genericTy H (.enum_ d)) := by
  have nd := (wf.enums _ _ hd).params.ids
  have w : ShapedTy H e.typeParams (.enum_ (.script d) (e.typeParams.map (fun p => (.param p.id : Ty)))) := by
    refine .enum_ hd (by simp) fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact .param (bound?_of_mem nd hp)
  have sub : (.enum_ (.script d) args : Ty) = Ty.subst (.of e.typeParams args) (.enum_ (.script d) (e.typeParams.map (fun p => (.param p.id : Ty)))) := by
    rw [subst_enum, map_subst_self_params nd len]
  simpa [genericTy, hd] using finiteLayoutN_of_subst wf h w sub

private theorem lookup_zip_attach {H : Hier} {path : List Head} {unique : path.Nodup}
    {params : List (TypeParamId × (Done → Bool × Done))}
    (ps : Env) (args : List Ty) (len : args.length = ps.length) (p : TypeParamId)
    (hp : (Env.bound? ps p).isSome = true) :
    ∃ f, ((ps.map (·.id)).zip (args.attach.map fun ⟨a, _⟩ => fun d => check H path unique params a d)).lookup p = some f ∧
      ∀ d, f d = check H path unique params ((Subst.of ps args).get p) d := by
  induction ps generalizing args with
  | nil => simp [Env.bound?] at hp
  | cons q qs ih =>
    cases args with
    | nil => cases len
    | cons a as =>
      by_cases e : p = q.id
      · subst e
        refine ⟨fun d => check H path unique params a d, by simp [List.attach_cons], fun d => by simp [Subst.of, Subst.get]⟩
      · have ne : (p == q.id) = false := by simpa using e
        have hp' : (Env.bound? qs p).isSome = true := by simpa [Env.bound?, List.find?_cons, Ne.symm e] using hp
        obtain ⟨f, hl, hf⟩ := ih as (by simpa using len) hp'
        refine ⟨f, ?_, ?_⟩
        · simpa [List.attach_cons, List.map_map, List.lookup_cons, ne] using hl
        · intro d; simpa [Subst.of, Subst.get, List.lookup_cons, ne] using hf d

private theorem subst_of_get {ps : Env} {args : List Ty} {σ : Subst Unit} (len : args.length = ps.length)
    {p : TypeParamId} (mb : (Env.bound? ps p).isSome = true) :
    Ty.subst σ ((Subst.of ps args).get p) = (Subst.of ps (args.map (Ty.subst σ))).get p := by
  induction ps generalizing args with
  | nil => simp [Env.bound?] at mb
  | cons q qs ih =>
    cases args with
    | nil => cases len
    | cons a as =>
      by_cases eq : p = q.id
      · subst eq; simp [Subst.of, Subst.get]
      · have ne : (p == q.id) = false := by simpa using eq
        have mb' : (Env.bound? qs p).isSome = true := by simpa [Env.bound?, List.find?_cons, Ne.symm eq] using mb
        simpa [Subst.of, Subst.get, List.lookup_cons, ne] using ih (by simpa using len) mb'

private theorem of_get_mem {ps : Env} {args : List Ty} (len : args.length = ps.length)
    {p : TypeParamId} (mb : (Env.bound? ps p).isSome = true) :
    (Subst.of ps args).get p ∈ args := by
  induction ps generalizing args with
  | nil => simp [Env.bound?] at mb
  | cons q qs ih =>
    cases args with
    | nil => cases len
    | cons a as =>
      by_cases eq : p = q.id
      · subst eq; simp [Subst.of, Subst.get]
      · have ne : (p == q.id) = false := by simpa using eq
        have mb' : (Env.bound? qs p).isSome = true := by simpa [Env.bound?, List.find?_cons, Ne.symm eq] using mb
        simpa [Subst.of, Subst.get, List.lookup_cons, ne] using List.mem_cons_of_mem a (ih (by simpa using len) mb')

private theorem checkAll_sound {α : Type} {H : Hier} {P : α → Prop} {f : α → Done → Bool × Done}
    {xs : List α} {done : Done}
    (hdone : DoneOk H done)
    (hf : ∀ x ∈ xs, ∀ d, DoneOk H d → DoneOk H (f x d).2 ∧ ((f x d).1 = true → P x)) :
    DoneOk H (checkAll f xs done).2 ∧ ((checkAll f xs done).1 = true → ∀ x ∈ xs, P x) := by
  induction xs generalizing done with
  | nil => exact ⟨hdone, fun _ _ m => nomatch m⟩
  | cons x xs ih =>
    rw [checkAll]
    obtain ⟨hd₁, hp₁⟩ := hf x (.head _) done hdone
    cases e : (f x done).1 with
    | false =>
      simp only [e, Bool.false_eq_true, ↓reduceIte, false_implies, and_true]
      exact hd₁
    | true =>
      simp only [e, ↓reduceIte]
      obtain ⟨hd₂, hp₂⟩ := ih hd₁ (fun y hy => hf y (.tail _ hy))
      refine ⟨hd₂, fun h y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hp₁ e
      · exact hp₂ h y hy

private theorem checkAll_false {α : Type} {f : α → Done → Bool × Done} {xs : List α} {done : Done}
    (h : (checkAll f xs done).1 = false) :
    ∃ x ∈ xs, ∃ d, (f x d).1 = false := by
  induction xs generalizing done with
  | nil => simp [checkAll] at h
  | cons x xs ih =>
    rw [checkAll] at h
    cases e : (f x done).1 with
    | false => exact ⟨x, .head _, done, e⟩
    | true =>
      simp only [e, ↓reduceIte] at h
      obtain ⟨y, hy, d, hfy⟩ := ih h
      exact ⟨y, .tail _ hy, d, hfy⟩

private theorem check_sound {H : Hier} (wf : Shaped H) (path : List Head) (unique : path.Nodup)
    (params : List (TypeParamId × (Done → Bool × Done))) (t : Ty) (done : Done)
    {Δ : Env} {σ : Subst Unit} (w : ShapedTy H Δ t) (hdone : DoneOk H done)
    (hp : ∀ p, (Env.bound? Δ p).isSome = true →
      match params.lookup p with
      | some f => ∀ d, DoneOk H d → DoneOk H (f d).2 ∧ ((f d).1 = true → FiniteLayout H (fun _ => True) (σ.get p))
      | none => FiniteLayout H (fun _ => True) (σ.get p)) :
    DoneOk H (check H path unique params t done).2 ∧
    ((check H path unique params t done).1 = true → FiniteLayout H (fun _ => True) (t.subst σ)) := by
  match t with
  | .param p =>
    cases w with | param mb =>
      have := hp p mb
      cases hl : params.lookup p with
      | some f =>
        rw [hl] at this
        simpa [check, hl] using this done hdone
      | none =>
        rw [hl] at this
        exact ⟨by simpa [check, hl] using hdone, fun _ => this⟩
  | .option u =>
    cases w with | option wu =>
      obtain ⟨hd, hf⟩ := check_sound wf path unique params u done wu hdone hp
      exact ⟨by simpa [check] using hd, fun h => .option (hf (by simpa [check] using h))⟩
  | .settled u =>
    cases w with | settled wu =>
      by_cases hv : u = .void
      · subst hv
        simp only [check, Ty.subst, TyN.replace]
        exact ⟨hdone, fun _ => .settled (.leaf rfl (fun _ h => by cases h))⟩
      · obtain ⟨hd, hf⟩ := check_sound wf path unique params u done (wu hv) hdone hp
        exact ⟨by simpa [check] using hd, fun h => .settled (hf (by simpa [check] using h))⟩
  | .result a b =>
    cases w with | result wa wb =>
      rw [check]
      obtain ⟨hda, hfa⟩ := check_sound wf path unique params a done wa hdone hp
      cases e : (check H path unique params a done).1 with
      | false =>
        simp only [e, Bool.false_eq_true, ↓reduceIte, false_implies, and_true]
        exact hda
      | true =>
        simp only [e, ↓reduceIte]
        obtain ⟨hdb, hfb⟩ := check_sound wf path unique params b (check H path unique params a done).2 wb hda hp
        exact ⟨hdb, fun hb => .result (hfa e) (hfb hb)⟩
  | .record ns ts =>
    cases w with | record _ _ _ wt =>
      rw [check, subst_record]
      obtain ⟨hd, hf⟩ := checkAll_sound hdone
        (f := fun ⟨u, _⟩ d => check H path unique params u d) (xs := ts.attach)
        (P := fun (x : {u // u ∈ ts}) => FiniteLayout H (fun _ => True) (Ty.subst σ x.val))
        fun ⟨u, mu⟩ _ d hdd => check_sound wf path unique params u d (wt u mu) hdd hp
      refine ⟨hd, fun h => .record fun u hu => ?_⟩
      obtain ⟨v, mv, rfl⟩ := List.mem_map.mp hu
      exact hf h ⟨v, mv⟩ (List.mem_attach ..)
  | .struct_ s args =>
    cases w with | struct_ hs len ws =>
      rw [check, subst_struct]
      dsimp only
      by_cases hmem : (args.isEmpty && Head.struct_ s ∈ done) = true
      · rw [ite_eq_left hmem]
        obtain ⟨hempty, hin⟩ := Bool.and_eq_true_iff.mp hmem
        have hargs : args = [] := List.isEmpty_iff.mp hempty
        subst hargs
        have hlen : _ = [] := List.eq_nil_of_length_eq_zero len.symm
        obtain ⟨hf, _⟩ := hdone (.struct_ s) (by simpa using hin)
        exact ⟨hdone, fun _ => by simpa [genericTy, hs, hlen] using hf⟩
      · rw [ite_eq_right hmem]
        by_cases hd : Head.struct_ s ∈ path
        · rw [dite_eq_left hd]; exact ⟨hdone, fun h => by cases h⟩
        · rw [dite_eq_right hd, hs]
          rename_i e
          have hparams : ∀ p, (Env.bound? e.typeParams p).isSome = true →
              match ((e.typeParams.map (·.id)).zip (args.attach.map fun ⟨a, _⟩ => fun d => check H path unique params a d)).lookup p with
              | some f => ∀ d, DoneOk H d → DoneOk H (f d).2 ∧ ((f d).1 = true → FiniteLayout H (fun _ => True) ((Subst.of e.typeParams (args.map (Ty.subst σ))).get p))
              | none => FiniteLayout H (fun _ => True) ((Subst.of e.typeParams (args.map (Ty.subst σ))).get p) := by
            intro p mb
            obtain ⟨fn, hfn, heq⟩ := lookup_zip_attach (H := H) (path := path) (unique := unique) (params := params) e.typeParams args len p mb
            rw [hfn]
            intro d hdd
            have mem := of_get_mem len mb
            obtain ⟨hd', hf'⟩ := check_sound wf path unique params ((Subst.of e.typeParams args).get p) d (ws _ mem) hdd hp
            rw [heq, ← subst_of_get len mb]
            exact ⟨hd', hf'⟩
          obtain ⟨hd', hf'⟩ := checkAll_sound hdone
            (P := fun (f : Field) => FiniteLayout H (fun _ => True) ((H.fieldTy s f.name).subst (Subst.of e.typeParams (args.map (Ty.subst σ)))))
            fun f mf d hdd => by
              obtain ⟨u, eu, wu⟩ := (wf.structs _ _ hs).fields f mf
              exact check_sound wf (Head.struct_ s :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) _
                (H.fieldTy s f.name) d (by rw [fieldTy_eq eu]; exact wu) hdd hparams
          constructor
          · dsimp only
            split
            · rename_i hc
              obtain ⟨h1, he⟩ := Bool.and_eq_true_iff.mp hc
              obtain ⟨hok, ha⟩ := Bool.and_eq_true_iff.mp h1
              replace ha : args = [] := List.isEmpty_iff.mp ha
              replace he : e.typeParams = [] := List.isEmpty_iff.mp he
              have hfin : FiniteLayout H (fun _ => True) (.struct_ s []) :=
                .struct_ hs fun f mf => by simpa [ha] using hf' hok f mf
              exact hd'.insert_struct hs he hfin
            · exact hd'
          · intro hok
            exact .struct_ hs fun f mf => hf' hok f mf
  | .enum_ (.script d) args =>
    cases w with | enum_ hd' len ws =>
      rename_i e
      rcases e with ⟨ps, ecases⟩
      cases ecases with
      | plain cs =>
        rw [check, hd', subst_enum]
        exact ⟨hdone, fun _ => .plain (by simp [Hier.isPlainEnum, hd', EnumCases.isPlain])⟩
      | payload cs =>
        rw [check, hd', subst_enum]
        dsimp only
        by_cases hmem : (args.isEmpty && Head.enum_ d ∈ done) = true
        · rw [ite_eq_left hmem]
          obtain ⟨hempty, hin⟩ := Bool.and_eq_true_iff.mp hmem
          have hargs : args = [] := List.isEmpty_iff.mp hempty
          subst hargs
          have hlen : ps = [] := List.eq_nil_of_length_eq_zero len.symm
          obtain ⟨hf, _⟩ := hdone (.enum_ d) (by simpa using hin)
          exact ⟨hdone, fun _ => by simpa [genericTy, hd', hlen] using hf⟩
        · rw [ite_eq_right hmem]
          by_cases hd : Head.enum_ d ∈ path
          · rw [dite_eq_left hd]; exact ⟨hdone, fun h => by cases h⟩
          · rw [dite_eq_right hd]
            have hparams : ∀ p, (Env.bound? ps p).isSome = true →
                match ((ps.map (·.id)).zip (args.attach.map fun ⟨a, _⟩ => fun d => check H path unique params a d)).lookup p with
                | some f => ∀ d, DoneOk H d → DoneOk H (f d).2 ∧ ((f d).1 = true → FiniteLayout H (fun _ => True) ((Subst.of ps (args.map (Ty.subst σ))).get p))
                | none => FiniteLayout H (fun _ => True) ((Subst.of ps (args.map (Ty.subst σ))).get p) := by
              intro p mb
              obtain ⟨fn, hfn, heq⟩ := lookup_zip_attach (H := H) (path := path) (unique := unique) (params := params) ps args len p mb
              rw [hfn]
              intro d hdd
              have mem := of_get_mem len mb
              obtain ⟨hd', hf'⟩ := check_sound wf path unique params ((Subst.of ps args).get p) d (ws _ mem) hdd hp
              rw [heq, ← subst_of_get len mb]
              exact ⟨hd', hf'⟩
            obtain ⟨hd'', hf'⟩ := checkAll_sound hdone
              (P := fun (c : NameId × List (NameId × Ty)) => ∀ f ∈ c.2, FiniteLayout H (fun _ => True) (f.2.subst (Subst.of ps (args.map (Ty.subst σ)))))
              fun c hc d' hdd =>
                checkAll_sound hdd
                  (P := fun (f : NameId × Ty) => FiniteLayout H (fun _ => True) (f.2.subst (Subst.of ps (args.map (Ty.subst σ)))))
                  fun f mf d'' hdd' =>
                    check_sound wf (Head.enum_ d :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) _
                      f.2 d'' ((wf.enums _ _ hd').fields _ rfl _ hc _ mf) hdd' hparams
            constructor
            · dsimp only
              split
              · rename_i hc
                obtain ⟨h1, he⟩ := Bool.and_eq_true_iff.mp hc
                obtain ⟨hok, ha⟩ := Bool.and_eq_true_iff.mp h1
                replace ha : args = [] := List.isEmpty_iff.mp ha
                replace he : ps = [] := List.isEmpty_iff.mp he
                have hfin : FiniteLayout H (fun _ => True) (.enum_ (.script d) []) :=
                  .payload hd' fun c hc f mf => by simpa [ha] using hf' hok c hc f mf
                exact hd''.insert_enum hd' he hfin
              · exact hd''
            · intro hok
              exact .payload hd' fun c hc f mf => hf' hok c hc f mf
  | .void | .variant | .builtin _ | .cls _ _ | .iface _ _ | .enum_ (.engine _ _) _
  | .packedScene _ | .task _ | .array _ | .dict _ _ | .func _ _ _ _ _ | .signal _ _ =>
    simp only [check]
    refine ⟨hdone, fun _ => .leaf (by rw [subst_isValueInline σ (fun _ h => by cases h)]; rfl) fun p eq => ?_⟩
    first
    | (rw [subst_func] at eq
       obtain ⟨_, _, _, _, _, hm⟩ := mkFunc_ne
       rw [hm] at eq; cases eq)
    | simp [Ty.subst, TyN.replace] at eq
termination_by (headBound.choose - path.length, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_trivial)
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem (by assumption); simp; omega)
    | (apply Prod.Lex.left
       have h := headBound.choose_spec (_ :: path) (List.nodup_cons.mpr ⟨hd, unique⟩)
       simp only [List.length_cons] at *; omega)

private def LtDom (H : Hier) (t u : Ty) : Prop :=
  ∀ n, FiniteLayoutN H (fun _ => True) n t → ∃ m < n, FiniteLayoutN H (fun _ => True) m u

private theorem LtDom.trans {H : Hier} {a b c : Ty} (h₁ : LtDom H a b) (h₂ : LtDom H b c) :
    LtDom H a c := fun n hn => by
  obtain ⟨m, hm, hb⟩ := h₁ n hn
  obtain ⟨k, hk, hc⟩ := h₂ m hb
  exact ⟨k, Nat.lt_trans hk hm, hc⟩

private theorem no_finite_of_cycle {H : Hier} {t : Ty} (h : LtDom H t t) :
    ¬ FiniteLayout H (fun _ => True) t := fun hf => by
  obtain ⟨n, hn⟩ := finiteLayout_to_N hf
  exact Nat.strongRecOn (motive := fun n => ¬ FiniteLayoutN H (fun _ => True) n t) n
    (fun k ih hk => by obtain ⟨m, hm, hfm⟩ := h k hk; exact ih m hm hfm) hn

private theorem ltDom_struct_field {H : Hier} {s : DeclId} {e : StructEntry} {args : List Ty}
    {f : Field} (hs : H.struct? s = some e) (mf : f ∈ e.fields) :
    LtDom H (.struct_ s args) ((H.fieldTy s f.name).subst (.of e.typeParams args)) := by
  intro n hn
  cases hn with
  | leaf l => cases l
  | struct_ hs' hfields =>
    cases hs'.symm.trans hs
    exact ⟨_, Nat.lt_succ_self _, hfields f mf⟩

private theorem ltDom_enum_field {H : Hier} {d : DeclId} {ps : Env}
    {cs : List (NameId × List (NameId × Ty))} {args : List Ty}
    {c : NameId × List (NameId × Ty)} {f : NameId × Ty}
    (hd : H.enum? d = some ⟨ps, .payload cs⟩) (hc : c ∈ cs) (mf : f ∈ c.2) :
    LtDom H (.enum_ (.script d) args) (f.2.subst (.of ps args)) := by
  intro n hn
  cases hn with
  | leaf l => cases l
  | plain hp => simp [Hier.isPlainEnum, hd, EnumCases.isPlain] at hp
  | payload hd' hfields =>
    cases hd'.symm.trans hd
    exact ⟨_, Nat.lt_succ_self _, hfields c hc f mf⟩

private theorem check_false {H : Hier} (wf : Shaped H) (path : List Head) (unique : path.Nodup)
    (params : List (TypeParamId × (Done → Bool × Done))) (t : Ty) (done : Done)
    {Δ : Env} {σ : Subst Unit} {τs : Head → Subst Unit} (w : ShapedTy H Δ t)
    (hpath : ∀ h ∈ path, LtDom H (genericTy H h) (t.subst (τs h)))
    (hp : ∀ p, (Env.bound? Δ p).isSome = true →
      ∀ f, params.lookup p = some f →
        (∀ h ∈ path, LtDom H (genericTy H h) ((τs h).get p)) →
        ∀ d, (f d).1 = false → ¬ FiniteLayout H (fun _ => True) (σ.get p))
    (hfalse : (check H path unique params t done).1 = false) :
    ¬ FiniteLayout H (fun _ => True) (t.subst σ) := by
  match t with
  | .param p =>
    cases w with | param mb =>
      cases hl : params.lookup p with
      | some f => exact hp p mb f hl hpath done (by simpa [check, hl] using hfalse)
      | none => simp [check, hl] at hfalse
  | .option u =>
    intro hf
    cases w with | option wu =>
      cases hf with
      | leaf l => cases l
      | option hfu =>
        refine check_false wf path unique params u done wu (fun h hm => (hpath h hm).trans fun n hn => ?_) hp (by simpa [check] using hfalse) hfu
        cases hn with | leaf l => cases l | option hn' => exact ⟨_, Nat.lt_succ_self _, hn'⟩
  | .settled u =>
    intro hf
    cases w with | settled wu =>
      by_cases hv : u = .void
      · subst hv; simp [check] at hfalse
      · cases hf with
        | leaf l => cases l
        | settled hfu =>
          refine check_false wf path unique params u done (wu hv) (fun h hm => (hpath h hm).trans fun n hn => ?_) hp (by simpa [check] using hfalse) hfu
          cases hn with | leaf l => cases l | settled hn' => exact ⟨_, Nat.lt_succ_self _, hn'⟩
  | .result a b =>
    intro hf
    cases w with | result wa wb =>
      cases hf with
      | leaf l => cases l
      | result hfa hfb =>
        rw [check] at hfalse
        cases e : (check H path unique params a done).1 with
        | false =>
          refine check_false wf path unique params a done wa (fun h hm => (hpath h hm).trans fun n hn => ?_) hp e hfa
          cases hn with | leaf l => cases l | result hna _ => exact ⟨_, Nat.lt_succ_self _, hna⟩
        | true =>
          simp only [e, ↓reduceIte] at hfalse
          refine check_false wf path unique params b (check H path unique params a done).2 wb
            (fun h hm => (hpath h hm).trans fun n hn => ?_) hp hfalse hfb
          cases hn with | leaf l => cases l | result _ hnb => exact ⟨_, Nat.lt_succ_self _, hnb⟩
  | .record ns ts =>
    intro hf
    cases w with | record _ _ _ wt =>
      rw [subst_record] at hf
      cases hf with
      | leaf l => cases l
      | record hfts =>
        rw [check] at hfalse
        obtain ⟨⟨u, mu⟩, _, d, hu⟩ := checkAll_false hfalse
        refine check_false wf path unique params u d (wt u mu) (fun h hm => (hpath h hm).trans fun n hn => ?_) hp hu
          (hfts _ (List.mem_map.mpr ⟨u, mu, rfl⟩))
        rw [subst_record] at hn
        cases hn with | leaf l => cases l | record hns => exact ⟨_, Nat.lt_succ_self _, hns _ (List.mem_map.mpr ⟨u, mu, rfl⟩)⟩
  | .struct_ s args =>
    intro hf
    cases w with | struct_ hs len ws =>
      rw [check] at hfalse
      dsimp only at hfalse
      by_cases hmem : (args.isEmpty && Head.struct_ s ∈ done) = true
      · rw [ite_eq_left hmem] at hfalse; cases hfalse
      · rw [ite_eq_right hmem] at hfalse
        by_cases hd : Head.struct_ s ∈ path
        · have hdom : LtDom H (genericTy H (.struct_ s)) (genericTy H (.struct_ s)) := fun n hn => by
            obtain ⟨m, hm, hfm⟩ := hpath (.struct_ s) hd n hn
            rw [subst_struct] at hfm
            exact ⟨m, hm, generic_of_struct wf hs (by simpa using len) hfm⟩
          obtain ⟨n, hn⟩ := finiteLayout_to_N hf
          rw [subst_struct] at hn
          exact no_finite_of_cycle hdom (finiteLayout_of_N (generic_of_struct wf hs (by simpa using len) hn))
        · rw [dite_eq_right hd, hs] at hfalse
          rename_i e
          rw [subst_struct] at hf
          cases hf with
          | leaf l => cases l
          | struct_ hs'' hfields =>
            cases hs''.symm.trans hs
            obtain ⟨f, mf, d, hff⟩ := checkAll_false hfalse
            obtain ⟨u, eu, wu⟩ := (wf.structs _ _ hs).fields f mf
            let σ' := Subst.of e.typeParams (args.map (Ty.subst σ))
            let τs' : Head → Subst Unit := fun h =>
              if h = .struct_ s then [] else Subst.of e.typeParams (args.map (Ty.subst (τs h)))
            refine check_false wf (Head.struct_ s :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) _
              (H.fieldTy s f.name) d (by rw [fieldTy_eq eu]; exact wu) (σ := σ') (τs := τs') ?_ ?_ hff ?_
            · intro h hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · simp only [τs', ↓reduceIte, fieldTy_eq eu, subst_nil_id wu]
                have hstep := ltDom_struct_field (args := e.typeParams.map (fun p => .param p.id)) hs mf
                rw [fieldTy_eq eu, subst_self_params (wf.structs _ _ hs).params.ids wu] at hstep
                simpa [genericTy, hs] using hstep
              · have ne : h ≠ .struct_ s := fun eq => hd (eq ▸ hm')
                simp only [τs', ite_eq_right ne]
                have hstep := ltDom_struct_field (args := args.map (Ty.subst (τs h))) hs mf
                have houter := hpath h hm'
                rw [subst_struct] at houter
                exact houter.trans hstep
            · intro p mb fn hfn hdom d' hfn_false
              obtain ⟨fn', hfn', heq⟩ := lookup_zip_attach (H := H) (path := path) (unique := unique) (params := params) e.typeParams args len p mb
              rw [hfn'] at hfn
              cases Option.some.inj hfn
              have mem := of_get_mem len mb
              have hdom' : ∀ h ∈ path, LtDom H (genericTy H h) (Ty.subst (τs h) ((Subst.of e.typeParams args).get p)) := by
                intro h hm
                have ne : h ≠ .struct_ s := fun eq => hd (eq ▸ hm)
                have := hdom h (.tail _ hm)
                simp only [τs', ite_eq_right ne] at this
                rwa [subst_of_get len mb]
              have hres := check_false wf path unique params ((Subst.of e.typeParams args).get p) d' (ws _ mem) hdom' hp (heq d' ▸ hfn_false)
              rwa [subst_of_get len mb] at hres
            · exact hfields f mf
  | .enum_ (.script d) args =>
    intro hf
    cases w with | enum_ hd' len ws =>
      rename_i e
      rcases e with ⟨ps, ecases⟩
      cases ecases with
      | plain cs =>
        rw [check, hd'] at hfalse; cases hfalse
      | payload cs =>
        rw [check, hd'] at hfalse
        dsimp only at hfalse
        by_cases hmem : (args.isEmpty && Head.enum_ d ∈ done) = true
        · rw [ite_eq_left hmem] at hfalse; cases hfalse
        · rw [ite_eq_right hmem] at hfalse
          by_cases hd : Head.enum_ d ∈ path
          · have hdom : LtDom H (genericTy H (.enum_ d)) (genericTy H (.enum_ d)) := fun n hn => by
              obtain ⟨m, hm, hfm⟩ := hpath (.enum_ d) hd n hn
              rw [subst_enum] at hfm
              exact ⟨m, hm, generic_of_enum wf hd' (by simpa using len) hfm⟩
            obtain ⟨n, hn⟩ := finiteLayout_to_N hf
            rw [subst_enum] at hn
            exact no_finite_of_cycle hdom (finiteLayout_of_N (generic_of_enum wf hd' (by simpa using len) hn))
          · rw [dite_eq_right hd] at hfalse
            rw [subst_enum] at hf
            cases hf with
            | leaf l => cases l
            | plain hp' => simp [Hier.isPlainEnum, hd', EnumCases.isPlain] at hp'
            | payload hd'' hfields =>
              cases hd''.symm.trans hd'
              obtain ⟨c, hc, dc, hcf⟩ := checkAll_false hfalse
              obtain ⟨f, mf, df, hff⟩ := checkAll_false hcf
              have wu := (wf.enums _ _ hd').fields _ rfl _ hc _ mf
              let σ' := Subst.of ps (args.map (Ty.subst σ))
              let τs' : Head → Subst Unit := fun h =>
                if h = .enum_ d then [] else Subst.of ps (args.map (Ty.subst (τs h)))
              refine check_false wf (Head.enum_ d :: path) (List.nodup_cons.mpr ⟨hd, unique⟩) _
                f.2 df wu (σ := σ') (τs := τs') ?_ ?_ hff ?_
              · intro h hm
                rcases List.mem_cons.mp hm with rfl | hm'
                · simp only [τs', ↓reduceIte, subst_nil_id wu]
                  have hstep := ltDom_enum_field (args := ps.map (fun p => .param p.id)) hd' hc mf
                  rw [subst_self_params (wf.enums _ _ hd').params.ids wu] at hstep
                  simpa [genericTy, hd'] using hstep
                · have ne : h ≠ .enum_ d := fun eq => hd (eq ▸ hm')
                  simp only [τs', ite_eq_right ne]
                  have hstep := ltDom_enum_field (args := args.map (Ty.subst (τs h))) hd' hc mf
                  have houter := hpath h hm'
                  rw [subst_enum] at houter
                  exact houter.trans hstep
              · intro p mb fn hfn hdom d' hfn_false
                obtain ⟨fn', hfn', heq⟩ := lookup_zip_attach (H := H) (path := path) (unique := unique) (params := params) ps args len p mb
                rw [hfn'] at hfn
                cases Option.some.inj hfn
                have mem := of_get_mem len mb
                have hdom' : ∀ h ∈ path, LtDom H (genericTy H h) (Ty.subst (τs h) ((Subst.of ps args).get p)) := by
                  intro h hm
                  have ne : h ≠ .enum_ d := fun eq => hd (eq ▸ hm)
                  have := hdom h (.tail _ hm)
                  simp only [τs', ite_eq_right ne] at this
                  rwa [subst_of_get len mb]
                have hres := check_false wf path unique params ((Subst.of ps args).get p) d' (ws _ mem) hdom' hp (heq d' ▸ hfn_false)
                rwa [subst_of_get len mb] at hres
              · exact hfields c hc f mf
  | .void | .variant | .builtin _ | .cls _ _ | .iface _ _ | .enum_ (.engine _ _) _
  | .packedScene _ | .task _ | .array _ | .dict _ _ | .func _ _ _ _ _ | .signal _ _ =>
    simp [check] at hfalse
termination_by (headBound.choose - path.length, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_trivial)
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem (by assumption); simp; omega)
    | (apply Prod.Lex.left
       have h := headBound.choose_spec (_ :: path) (List.nodup_cons.mpr ⟨hd, unique⟩)
       simp only [List.length_cons] at *; omega)

theorem finiteLayout_iff (H : Hier) (wf : Shaped H) (Δ : Env) (t : Ty) (w : ShapedTy H Δ t) :
    finiteLayout H t = true ↔ FiniteLayout H (fun _ => True) t := by
  unfold finiteLayout
  constructor
  · intro h
    have := (check_sound wf [] .nil [] t {} (σ := []) w (by simp [DoneOk]) (fun p _ => .param trivial)).2 h
    rwa [subst_nil_id w] at this
  · intro h
    cases e : (check H [] .nil [] t {}).1 with
    | true => rfl
    | false =>
      have := check_false wf [] .nil [] t {} (σ := []) (τs := fun _ => []) w (by simp) (by simp) e
      rw [subst_nil_id w] at this
      exact absurd h this

end Types
