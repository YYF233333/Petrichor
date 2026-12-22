import Migrate.Solve
import Types.Proof.Bounds

/-! Correctness of one migration round. -/

namespace Migrate
open Types

/-- A class and another class type have a least class type above both, found by
going up from the first. For two scenes see `Solve.nominal_between`. -/
theorem least_class {H : Hier} (wf : Shaped H) {b : Ty} (wb : ShapedTy H [] b) (cb : b.isClass = true) :
    ∀ a : Ty, ShapedTy H [] a → a.isClass = true → (∃ c as, a = .cls c as) →
      ∃ m, m.isClass = true ∧ Sub H [] a m ∧ Sub H [] b m ∧
        ∀ u, u.isClass = true → Sub H [] a u → Sub H [] b u → Sub H [] m u := by
  have env : ShapedEnv H [] := ⟨by simp, by simp⟩
  have top {s : Ty} (w : ShapedTy H [] s) (c : s.isClass = true) : Sub H [] s H.object := by
    cases s <;> simp [TyN.isClass] at c
    · exact cls_below_object wf env _ w ⟨_, _, rfl⟩
    · exact (Sub.bareScene _).trans (wf.scene.trans (wf.resource.trans wf.refCounted))
  intro a
  induction a using (Lower.wf H).induction with
  | _ a ih =>
    rintro w ca ⟨c, as, rfl⟩
    by_cases h : Sub H [] b (.cls c as)
    · exact ⟨_, rfl, .refl _, h, fun u _ k _ => k⟩
    cases w with
    | @cls _ e _ hc l ws =>
      cases hb : e.base with
      | none =>
        have := (wf.classes _ _ hc).root.mp hb
        subst this
        have : as = [] := by
          rw [((wf.classes _ _ hc).engine _ rfl).1] at l
          exact List.eq_nil_of_length_eq_zero l
        subst this
        exact absurd (top wb cb) h
      | some d =>
        have up : Up H [] (.cls c as) _ := .base hc l hb
        obtain ⟨m, cm, k, k', least⟩ := ih _ (up.lower wf) (up.shaped wf env (.cls hc l ws))
          (by rw [subst_class_app]; rfl) ⟨_, _, subst_class_app _ _⟩
        refine ⟨m, cm, up.sub.trans k, k', fun u cu ku ku' => ?_⟩
        rcases ku.first with e' | ⟨t, u', k₂⟩ | ⟨_, _, e', _⟩
        · subst e'; exact absurd ku' h
        · cases u' with
          | base e' _ b' => cases hc.symm.trans e'; cases hb.symm.trans b'; exact least u cu k₂ ku'
          | implements =>
            cases u <;> simp [TyN.isClass] at cu
            · rw [above_iface wf _ ⟨_, _, subst_iface_app _ _⟩ k₂]
              exact top (k'.shaped wf env wb) cm
            · obtain ⟨_, e, _⟩ := below_scene k₂ _ rfl
              rw [subst_iface_app] at e; cases e
        · cases e'

/-! ## The least type of several values, one at a time -/

theorem hasFunc_object {t : Ty} (o : IsObject [] t) : hasFunc t = false := by
  cases t <;> first | rfl | exact o.elim

theorem keeps_func_flag {H : Hier} {a b : Ty} (k : Keeps H [] a b) : hasFunc a = hasFunc b := by
  induction k with
  | sub l =>
    rcases l.head with rfl | o
    · rfl
    · rw [hasFunc_object o,hasFunc_object (l.tail.elim (fun e => e ▸ o) id)]
  | result _ _ i j => simp only [hasFunc,i,j]
  | func => rfl
  | _ => assumption

theorem Takes.trans {H : Hier} {a b c : Ty} (h : Takes H b a) (h' : Takes H c b) : Takes H c a := by
  cases h with
  | keeps k f =>
    cases h' with
    | keeps k' f' =>
      refine .keeps (k.trans k') fun x => ?_
      have e := f x
      subst e
      exact f' x
    | nullable o l =>
      have k := k.sub_of_object o
      exact .nullable (k.head.elim (fun e => e ▸ o) id) (k.trans l)
    | @bare l _ h n =>
      have : a = b := by
        cases l <;> cases b <;> simp [Kind.holds] at h <;>
          cases k with | sub k => exact k.tail.resolve_right (by simp [IsObject])
      subst this
      exact .bare h n
    | callable n =>
      have := f ((keeps_func_flag k).trans rfl)
      subst this
      exact .callable n
    | signal n => cases fixed_right rfl k; exact .signal n
  | @nullable _ t o l =>
    have ot : IsObject [] t := l.tail.elim (fun e => e ▸ o) id
    cases h' with
    | keeps k' _ =>
      obtain ⟨u, rfl, k⟩ := option_left k'
      exact .nullable o (l.trans (k.sub_of_object' ot))
    | nullable o' => exact o'.elim
    | @bare l _ h => cases l <;> cases h
  | bare h n => rw [bare_takes h']; exact .bare h n
  | callable n => rw [builtin_takes h']; exact .callable n
  | signal n => rw [builtin_takes h']; exact .signal n

/-- `t` may be written at `p` and takes every type of `S`. -/
def Over (H : Hier) (p : Part) (S : Ty → Prop) (t : Ty) : Prop :=
  Fits H p t ∧ ∀ s, S s → Takes H t s

/-- What takes all of `S` and `a` is what takes `a` and the least type for `S`. So
the least type of a list of values is found one value at a time, and there is
none as soon as there is none for two. -/
theorem over_step {H : Hier} {p : Part} {S : Ty → Prop} {t a u : Ty} (h : Over H p S t)
    (least : ∀ u, Over H p S u → Takes H u t) :
    Over H p (fun s => S s ∨ s = a) u ↔ Over H p (fun s => s = t ∨ s = a) u := by
  constructor
  · rintro ⟨f, k⟩
    refine ⟨f, ?_⟩
    rintro s (rfl | rfl)
    · exact least u ⟨f, fun s m => k s (.inl m)⟩
    · exact k _ (.inr rfl)
  · rintro ⟨f, k⟩
    refine ⟨f, ?_⟩
    rintro s (m | rfl)
    · exact (h.2 s m).trans (k t (.inl rfl))
    · exact k _ (.inr rfl)

/-- With a `null` beside objects, the least type becomes nullable. -/
theorem null_beside {H : Hier} {t o : Ty} (ot : IsObject [] t) (h : Takes H (.option o) t) :
    Takes H (.option o) (.option t) := by
  generalize e : (.option o : Ty) = u at h
  cases h with
  | keeps k =>
    subst e
    exact ((k.sub_of_object' ot).tail.elim (fun e => e ▸ ot) id).elim
  | nullable _ l => cases e; exact .keeps (.option (.sub l)) (by simp [hasFunc, hasFunc_object ot])
  | @bare k => cases k <;> cases e
  | callable | signal => cases e

namespace Solve

structure Correct (H : Hier) : Prop where
  wf : Shaped H
  sub : ∀ a b, Types.sub H [] a b = true ↔ Sub H [] a b
  keeps : ∀ a b, Types.keeps H [] a b = true ↔ Keeps H [] a b
  has : ∀ f t, ShapedTy H [] t → (Types.has H [] f t = true ↔ Has H [] f t)

variable {H : Hier} {s t a b u : Ty} {p : Part}

theorem obj_iff (t : Ty) : obj t = true ↔ IsObject [] t := by
  cases t <;> simp [obj, IsObject, Env.bound?]

theorem optional_iff (t : Ty) : optional t = true ↔ ∃ u, t = .option u := by
  cases t <;> simp [optional]

theorem opt_sub (C : Correct H) (s t : Ty) :
    optSub H s t = true ↔
    ∃ u, t = .option u ∧ IsObject [] s ∧ Sub H [] s u := by
  cases t <;> simp [optSub, obj_iff, C.sub]

theorem accepts_iff (C : Correct H) (t : Ty) {s : Ty} (w : ShapedTy H [] s) :
    accepts H t s = true ↔ Takes H t s := by
  have hk : (if hasFunc s then s == t else keeps H [] s t) = true ↔
      Keeps H [] s t ∧ (hasFunc s = true → s = t) := by
    split
    · rename_i e
      simp only [beq_iff_eq, e, true_implies]
      exact ⟨fun h => ⟨h ▸ Keeps.refl _, h⟩, And.right⟩
    · rename_i e; simp [e, C.keeps]
  have hc : crosses H s = true ↔ (∀ n ps, s = .signal n ps → ∀ p ∈ ps, Has H [] .native p) ∧
      ((∀ n ps, s ≠ .signal n ps) → Has H [] .native s) := by
    unfold crosses
    split
    · cases w with | signal w =>
      rw [List.all_eq_true]
      exact ⟨fun h => ⟨by rintro _ _ ⟨⟩ p m; exact (C.has _ _ (w p m)).mp (h p m),
        fun n => absurd rfl (n _ _)⟩, fun h p m => (C.has _ _ (w p m)).mpr (h.1 _ _ rfl p m)⟩
    · rename_i n
      rw [C.has _ _ w]
      exact ⟨fun h => ⟨fun _ _ e => absurd e (n _ _), fun _ => h⟩, fun h => h.2 n⟩
  simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, hk, beq_iff_eq, opt_sub C, hc]
  constructor
  · rintro ((⟨k,f⟩ | ⟨_,rfl,o,l⟩) | ⟨(⟨rfl,h⟩ | ⟨rfl,h⟩) | h,m,n⟩)
    · exact .keeps k f
    · exact .nullable o l
    · exact .bare h (n (by rintro _ _ rfl; cases h))
    · exact .bare h (n (by rintro _ _ rfl; cases h))
    · unfold wide at h
      split at h <;> cases h
      · exact .callable (n (by simp))
      · exact .signal (m _ _ rfl)
  · intro h
    cases h with
    | keeps k f => exact .inl (.inl ⟨k,f⟩)
    | nullable o l => exact .inl (.inr ⟨_,rfl,o,l⟩)
    | @bare k _ h n =>
      have ns : ∀ m ps, s ≠ .signal m ps := by rintro _ _ rfl; cases k <;> cases h
      cases k
      · exact .inr ⟨.inl (.inl ⟨rfl,h⟩),fun _ _ e => absurd e (ns _ _),fun _ => n⟩
      · exact .inr ⟨.inl (.inr ⟨rfl,h⟩),fun _ _ e => absurd e (ns _ _),fun _ => n⟩
    | callable n => exact .inr ⟨.inr rfl,by simp,fun _ => n⟩
    | signal n => exact .inr ⟨.inr rfl,by rintro _ _ ⟨⟩; exact n,fun h => absurd rfl (h _ _)⟩

theorem acceptsValue_iff (C : Correct H) (t : Ty) (v : Value)
    (w : ∀ s, v = .of s → ShapedTy H [] s) : acceptsValue H t v = true ↔ TakesValue H t v := by
  cases v with
  | of s => exact accepts_iff C t (w s rfl)
  | _ => simp [acceptsValue, TakesValue, optional_iff]

theorem all_attach {α : Type} (xs : List α) (f : α → Bool) :
    xs.attach.all (fun x => f x.val) = true ↔ ∀ x ∈ xs, f x = true := by
  simp

theorem clean_iff (p : Part) (t : Ty) : clean p t = true ↔ ∀ u, Occurs u t → allowed p u = true := by
  rw [clean, Bool.and_eq_true, all_attach]
  constructor
  · rintro ⟨a,h⟩ u o
    cases o with
    | self => exact a
    | child m k => exact (clean_iff p _).mp (h _ m) u k
  · intro h
    exact ⟨h _ .self, fun c m => (clean_iff p c).mpr fun u o => h _ (.child m o)⟩
termination_by sizeOf t
decreasing_by all_goals subst_vars; exact smaller_child m

theorem clean_parts (p : Part) (t : Ty) :
    clean p t = true ↔ (∀ i ts, ¬ Occurs (.iface i ts) t) ∧ (p = .whole → Spelled t) := by
  rw [clean_iff]
  constructor
  · intro h
    refine ⟨fun i ts o => Bool.false_ne_true (h _ o), ?_⟩
    rintro rfl u o
    have g := h u o
    constructor <;> rintro _ _ rfl <;> cases g
  · rintro ⟨h,l⟩ u o
    cases u with
    | iface => exact absurd o (h _ _)
    | signal => exact bne_iff_ne.mpr fun e => (l e _ o).1 _ _ rfl
    | record => exact bne_iff_ne.mpr fun e => (l e _ o).2 _ _ rfl
    | _ => rfl

theorem fits_iff (C : Correct H) (w : ShapedTy H [] t) : fits H p t = true ↔ Fits H p t := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    clean_parts, C.has _ _ w]
  constructor
  · rintro ⟨⟨⟨n, i, l⟩, e⟩, k⟩
    exact ⟨⟨w,i⟩,n,l,fun h => e.resolve_left h,fun h => k.resolve_left (fun f => f h)⟩
  · intro f
    exact ⟨⟨⟨f.says,f.plain.noIface,f.whole⟩, Classical.or_iff_not_imp_left.mpr f.elem⟩,
      Classical.or_iff_not_imp_left.mpr fun e => f.key (Classical.byContradiction e)⟩

theorem clean_of_fit (f : Fits H p t) : clean p t = true :=
  (clean_parts p t).mpr ⟨f.plain.noIface,f.whole⟩


theorem all_zip (H : Hier) (xs ys : List Ty) :
    (xs.zip ys).attach.all (fun x => grows H x.val.1 x.val.2) = true ↔
      ∀ x ∈ xs.zip ys, grows H x.1 x.2 = true :=
  all_attach (xs.zip ys) (fun x => grows H x.1 x.2)

theorem grows_sound (C : Correct H) (s t : Ty) (h : grows H s t = true) : Grows H s t := by
  rw [grows.eq_def] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, C.sub, opt_sub C, beq_iff_eq] at h
  rcases h with (((l | ⟨_,rfl,o,l⟩) | ⟨rfl,k⟩) | ⟨rfl,k⟩) | h
  · exact .sub l
  · exact .nullable o l
  · exact .bare k
  · exact .bare k
  split at h <;> try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, obj_iff, beq_iff_eq, all_zip] at h
  · exact .option (grows_sound C _ _ h.2) fun o => h.1.resolve_left (fun e => e o)
  · exact .array (grows_sound C _ _ h)
  · exact .task (grows_sound C _ _ h)
  · exact .settled (grows_sound C _ _ h)
  · exact .dict (grows_sound C _ _ h.1) (grows_sound C _ _ h.2)
  · exact .result (grows_sound C _ _ h.1) (grows_sound C _ _ h.2)
  · exact .callable
  · rcases h with ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,l⟩,l'⟩,f⟩,g⟩,r⟩
    exact .func l (fun x m => grows_sound C _ _ (f x m)) l'
      (fun x m => grows_sound C _ _ (g x m)) (grows_sound C _ _ r)
  · cases h
termination_by sizeOf s
decreasing_by
  all_goals subst_vars; simp
  all_goals first | omega | (have := List.sizeOf_lt_of_mem (List.of_mem_zip m).1; omega)

theorem grows_iff (C : Correct H) : grows H s t = true ↔ Grows H s t := by
  refine ⟨grows_sound C s t, ?_⟩
  intro h
  induction h with
  | sub h => rw [grows.eq_def]; simp only [Bool.or_eq_true]; exact .inl (.inl (.inl (.inl ((C.sub ..).mpr h))))
  | nullable o l =>
    rw [grows.eq_def]; simp only [Bool.or_eq_true, opt_sub C]
    exact .inl (.inl (.inl (.inr ⟨_,rfl,o,l⟩)))
  | @bare k s h => rw [grows.eq_def]; cases k <;> simp [h]
  | option _ o ih =>
    rw [grows.eq_def]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, obj_iff]
    exact .inr ⟨Classical.or_iff_not_imp_left.mpr (fun e => o (Classical.byContradiction e)),ih⟩
  | func l _ l' _ _ ih ih' r =>
    rw [grows.eq_def]; simp only [Bool.or_eq_true]
    apply Or.inr
    simp only [Bool.and_eq_true, beq_iff_eq, all_zip]
    exact ⟨⟨⟨⟨⟨⟨trivial,trivial⟩,l⟩,l'⟩,ih⟩,ih'⟩,r⟩
  | callable => rw [grows.eq_def]; simp
  | _ => rw [grows.eq_def]; simp only [Bool.or_eq_true]; right; simp_all

theorem sub_obj (o : IsObject [] a) (l : Sub H [] a b) : IsObject [] b :=
  l.tail.elim (fun e => e ▸ o) id

theorem noVoid (w : ShapedTy H [] a) : a ≠ .void := by intro e; cases e; cases w

theorem shapedKeeps (C : Correct H) (k : Keeps H [] a b) (f : hasFunc a = false)
    (w : a ≠ .void → ShapedTy H [] a) : b ≠ .void → ShapedTy H [] b := by
  induction k with
  | sub l =>
    intro n
    exact l.shaped C.wf ⟨by simp,by simp⟩ (w fun e => by subst e; exact n (l.head.resolve_right id).symm)
  | option l i =>
    cases w (by simp) with
    | option w => exact fun _ => .option (i f (fun _ => w) (by
        rintro rfl; exact noVoid w (fixed_right rfl l)))
  | result l r i j =>
    cases w (by simp) with
    | result w v =>
      simp only [hasFunc, Bool.or_eq_false_iff] at f
      exact fun _ => .result (i f.1 (fun _ => w) (by
        rintro rfl; exact noVoid w (fixed_right rfl l)))
        (j f.2 (fun _ => v) (by rintro rfl; exact noVoid v (fixed_right rfl r)))
  | task _ i => cases w (by simp) with | task w => exact fun _ => .task (i f w)
  | settled _ i => cases w (by simp) with | settled w => exact fun _ => .settled (i f w)
  | func => cases f

theorem shapedTakes (C : Correct H) (w : ShapedTy H [] a) (l : Takes H b a) : ShapedTy H [] b := by
  cases l with
  | bare => exact (plain_bare _ _).shaped
  | callable | signal => exact .builtin _
  | nullable _ h => exact .option (h.shaped C.wf ⟨by simp,by simp⟩ w)
  | keeps k e =>
    cases h : hasFunc a with
    | true => exact e h ▸ w
    | false => exact shapedKeeps C k h (fun _ => w) (by rintro rfl; exact noVoid w (fixed_right rfl k))


/-! ## Common bounds. We need completeness only in the presence of an
admissible upper bound. The final two acceptance tests give soundness. -/

structure Between (p : Part) (R : Ty → Ty → Prop) (a b u m : Ty) : Prop where
  left : R a m
  right : R b m
  le : R m u
  good : clean p m = true

theorem clean_child (h : clean p t = true) (m : s ∈ t.children) : clean p s = true :=
  (clean_iff ..).mpr fun _ o => (clean_iff ..).mp h _ (.child m o)

theorem clean_wrap (h : clean p t = true) :
    clean p (.packedScene t) = true ∧ clean p (.option t) = true ∧
    clean p (.task t) = true ∧ clean p (.settled t) = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [clean, Bool.and_eq_true, all_attach] <;>
    exact ⟨rfl, fun _ m => List.mem_singleton.mp m ▸ h⟩

theorem clean_result (x : clean p s = true) (y : clean p t = true) :
    clean p (.result s t) = true := by
  rw [clean, Bool.and_eq_true, all_attach]
  refine ⟨rfl, ?_⟩
  simp [TyN.children, x,y]

theorem clean_class (o : IsObject [] u) (c : clean p u = true) (n : ∀ x, u ≠ .packedScene x) :
    ∃ d ts, u = .cls d ts := by
  cases u with
  | cls => exact ⟨_,_,rfl⟩
  | iface => exact absurd Occurs.self (((clean_parts ..).mp c).1 _ _)
  | packedScene => exact absurd rfl (n _)
  | _ => simp [IsObject,Env.bound?] at o

theorem climb_between (C : Correct H) (g : clean p u = true) (y : Sub H [] b u)
    (n : Nat) {d : ClassRef} {ts : List Ty} (w : ShapedTy H [] (.cls d ts))
    (x : Sub H [] (.cls d ts) u) (ht : H.height (.cls d ts) ≤ n) :
    Between p (Sub H []) (.cls d ts) b u (climb H p b n (.cls d ts)) := by
  have env : ShapedEnv H [] := ⟨by simp,by simp⟩
  obtain ⟨e,us,rfl⟩ := clean_class (sub_obj (by trivial) x) g (fun r h => by
    obtain ⟨_,z,_⟩ := below_scene x r h
    cases z)
  induction n generalizing d ts with
  | zero =>
    rcases x.lower C.wf with eq | l
    · cases eq; exact ⟨.refl _,y,.refl _,g⟩
    · simp only [Hier.Lower, Ty.wraps] at l; omega
  | succ n ih =>
    rw [climb]
    split
    · rename_i h
      simp only [Bool.and_eq_true,C.sub] at h
      exact ⟨.refl _,h.2,x,h.1⟩
    rename_i bad
    have ne : TyN.cls d ts ≠ TyN.cls e us := by
      intro eq; cases eq; exact bad (by simp [g,C.sub,y])
    cases w with
    | @cls _ ent _ hc l ws =>
      cases hb : ent.base with
      | none =>
        have eq := (C.wf.classes _ _ hc).root.mp hb
        subst d
        rw [((C.wf.classes _ _ hc).engine _ rfl).1] at l
        cases List.eq_nil_of_length_eq_zero l
        exact absurd (object_top C.wf x).symm ne
      | some base =>
        have up : Up H [] (.cls d ts) _ := .base hc l hb
        have sh := up.shaped C.wf env (.cls hc l ws)
        have step := up.sub
        have lo := up.lower C.wf
        have k : Sub H [] (base.ty.subst (.of ent.typeParams ts)) (.cls e us) := by
          rcases x.first with eq | ⟨_,z,k⟩ | ⟨_,_,eq,_⟩
          · exact absurd eq ne
          · cases z with
            | base hc' _ hb' => cases hc.symm.trans hc'; cases hb.symm.trans hb'; exact k
            | implements =>
              rw [above_iface C.wf _ ⟨_,_,subst_iface_app _ _⟩ k]
              exact cls_below_object C.wf env _ sh ⟨_,_,subst_class_app _ _⟩
          · cases eq
        simp only [hc,hb,subst_class_app] at sh step lo k ⊢
        simp only [Hier.Lower, Ty.wraps] at lo
        have r := ih sh (by omega) k
        exact ⟨step.trans r.left,r.right,r.le,r.good⟩


theorem scene_up {x : Ty} (l : Sub H [] (.packedScene x) u) (n : ∀ z, u ≠ .packedScene z) :
    Sub H [] H.scene u := by
  rcases l.first with rfl | ⟨_,z,k⟩ | ⟨_,_,_,e,_⟩
  · exact absurd rfl (n _)
  · cases z; exact k
  · exact absurd e (n _)

theorem nominal_between {a b u : Ty} (C : Correct H) (w : a ≠ .void → ShapedTy H [] a)
    (i : clean .elem a = true) (g : clean p u = true) (x : Sub H [] a u) (y : Sub H [] b u) :
    Between p (Sub H []) a b u (nominal H p a b) := by
  rw [nominal.eq_def]
  split
  · rename_i h
    simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,obj_iff,
      Bool.and_eq_true,beq_iff_eq] at h
    rcases h with n | ⟨rfl,c⟩
    · have eq := y.head.resolve_right n
      subst u
      cases x.tail.resolve_right n
      exact ⟨.refl _,.refl _,.refl _,g⟩
    · exact ⟨.refl _,.refl _,x,c⟩
  rename_i skip
  clear skip
  split
  · rename_i s t
    have sh := w (by simp)
    cases sh with
    | packedScene sh =>
      have aux {r : Ty} (e : u = .packedScene r) :
          Between p (Sub H []) s t r (nominal H p s t) := by
        subst u
        obtain ⟨_,eq,l⟩ := below_scene x _ rfl
        cases eq
        obtain ⟨_,eq,k⟩ := below_scene y _ rfl
        cases eq
        exact nominal_between C (fun _ => sh) (clean_child i (.head _)) (clean_child g (.head _)) l k
      dsimp only
      split
      · rename_i h
        simp only [Bool.and_eq_true,C.sub] at h
        refine ⟨.scene h.1.2,.scene h.2,?_,(clean_wrap h.1.1).1⟩
        by_cases z : ∃ r, u = .packedScene r
        · obtain ⟨r,rfl⟩ := z; exact .scene (aux rfl).le
        · exact (Sub.bareScene _).trans (scene_up x fun r e => z ⟨r,e⟩)
      · rename_i h
        refine ⟨.bareScene _,.bareScene _,scene_up x ?_,?_⟩
        · intro r e
          have r' := aux e
          exact h (by simp [C.sub,r'.good,r'.left,r'.right])
        · rw [clean, Bool.and_eq_true, all_attach]
          exact ⟨rfl,by simp [Hier.scene,TyN.children]⟩
  · rename_i n
    have l := scene_up x fun r e => by
      obtain ⟨_,z,_⟩ := below_scene y r e
      exact n _ z
    have sh := (Sub.bareScene (H := H) (Δ := []) _).shaped C.wf ⟨by simp,by simp⟩ (w (by simp))
    have h := climb_between C g y _ sh l (Nat.le_refl _)
    exact ⟨(Sub.bareScene _).trans h.left,h.right,h.le,h.good⟩
  · exact climb_between C g y _ (w (by simp)) x (Nat.le_refl _)
  · rename_i ns nc _
    have eq := x.head.resolve_right (by
      intro o
      obtain ⟨_,_,e⟩ := clean_class o i (fun _ e => ns _ e)
      exact nc _ _ e)
    subst u
    exact ⟨.refl _,y,.refl _,g⟩
termination_by sizeOf a
decreasing_by subst_vars; simp

theorem cov_between {a b u : Ty} (C : Correct H) (w : a ≠ .void → ShapedTy H [] a)
    (i : clean .elem a = true) (g : clean p u = true) (f : hasFunc a = false)
    (x : Keeps H [] a u) (y : Keeps H [] b u) :
    Between p (Keeps H []) a b u (covariant H p a b) := by
  have plain (l : Sub H [] a u) (k : Sub H [] b u) (e : covariant H p a b = nominal H p a b) :
      Between p (Keeps H []) a b u (covariant H p a b) := by
    have r := nominal_between C w i g l k
    rw [e]
    exact ⟨.sub r.left,.sub r.right,.sub r.le,r.good⟩
  by_cases o : IsObject [] a
  · have l := x.sub_of_object' o
    apply plain l (y.sub_of_object (sub_obj o l))
    rw [covariant.eq_def]; split <;> first | rfl | cases o
  by_cases fx : a.isFixed = true
  · cases fixed_left fx x
    cases fixed_right fx y
    have e : covariant H p a a = a := by
      cases a <;> simp [Ty.isFixed] at fx <;> rfl
    rw [e]
    exact ⟨.refl _,.refl _,.refl _,g⟩
  have sh := w fun e => by subst a; exact fx rfl
  cases a with
  | option a =>
    obtain ⟨u,rfl,l⟩ := option_left x
    obtain ⟨b,rfl,k⟩ := option_right y
    cases sh with | option sh =>
      have r := cov_between C (fun _ => sh) (clean_child i (.head _)) (clean_child g (.head _)) f l k
      rw [covariant]
      exact ⟨.option r.left,.option r.right,.option r.le,(clean_wrap r.good).2.1⟩
  | task a =>
    obtain ⟨u,rfl,l⟩ := task_left x
    obtain ⟨b,rfl,k⟩ := task_right y
    cases sh with | task sh =>
      have r := cov_between C sh (clean_child i (.head _)) (clean_child g (.head _)) f l k
      rw [covariant]
      exact ⟨.task r.left,.task r.right,.task r.le,(clean_wrap r.good).2.2.1⟩
  | settled a =>
    obtain ⟨u,rfl,l⟩ := settled_left x
    obtain ⟨b,rfl,k⟩ := settled_right y
    cases sh with | settled sh =>
      have r := cov_between C sh (clean_child i (.head _)) (clean_child g (.head _)) f l k
      rw [covariant]
      exact ⟨.settled r.left,.settled r.right,.settled r.le,(clean_wrap r.good).2.2.2⟩
  | result a b =>
    obtain ⟨⟨c,d⟩,rfl,l,k⟩ := result_left x
    obtain ⟨⟨e,j⟩,rfl,l',k'⟩ := result_right y
    cases sh with | result wa wb =>
      simp only [hasFunc,Bool.or_eq_false_iff] at f
      have r := cov_between C (fun _ => wa) (clean_child i (.head _)) (clean_child g (.head _)) f.1 l l'
      have z := cov_between C (fun _ => wb) (clean_child i (.tail _ (.head _)))
        (clean_child g (.tail _ (.head _))) f.2 k k'
      rw [covariant]
      dsimp only
      rw [ite_eq_left (by simp [C.keeps,r.good,r.left,r.right])]
      exact ⟨.result r.left z.left,.result r.right z.right,.result r.le z.le,clean_result r.good z.good⟩
  | param => cases sh with | param h => cases h
  | _ => first | exact absurd rfl fx | exact absurd True.intro o | cases f
termination_by sizeOf a
decreasing_by all_goals subst_vars; simp; try omega


theorem fits_object (w : ShapedTy H [] a) (g : clean p a = true) (o : IsObject [] a) : Fits H p a :=
  ⟨⟨w,((clean_parts ..).mp g).1⟩, (by rintro rfl; cases o), ((clean_parts ..).mp g).2,
    fun _ => o.has (by simp), fun _ => o.has (by simp)⟩

theorem fits_option (w : ShapedTy H [] a) (g : clean p a = true) (o : IsObject [] a) :
    Fits H p (.option a) :=
  ⟨⟨.option w,((clean_parts ..).mp (clean_wrap g).2.1).1⟩, by simp,
    ((clean_parts ..).mp (clean_wrap g).2.1).2,
    fun _ => has_one (Q := .object) (u := a) (by simp) rfl (o.has (by simp)),
    fun _ => has_one (Q := .object) (u := a) (by simp) rfl (o.has (by simp))⟩

theorem fits_keeps (w : ShapedTy H [] a) (g : clean p a = true) (x : Keeps H [] a u)
    (nf : hasFunc a = false) (f : Fits H p u) : Fits H p a := by
  by_cases eq : a = u
  · exact eq ▸ f
  by_cases whole : p = .whole
  · exact ⟨⟨w,((clean_parts ..).mp g).1⟩, fun h => by subst a; exact eq (fixed_left rfl x).symm,
      ((clean_parts ..).mp g).2,fun n => absurd whole n,by simp [whole]⟩
  have h := f.elem whole
  cases x with
  | sub k => exact fits_object w g (k.head.resolve_left eq)
  | @option s t k =>
    have o : IsObject [] t :=
      (has_part (Q := .object) (u := t) (ps := [(.object,t)]) h rfl (.head _)).object
    cases w with | option w =>
      exact fits_option w (clean_child g (.head _)) ((k.sub_of_object o).object_of o)
  | func => cases nf
  | _ => exact absurd h (not_has_no rfl)

def Both (H : Hier) (p : Part) (a b u m : Ty) : Prop :=
  Takes H m a ∧ Takes H m b ∧ Fits H p m ∧ Takes H u m

theorem keep_take (x : Keeps H [] a b) (f : hasFunc a = false) : Takes H b a :=
  .keeps x (by simp [f])

theorem cov_both (C : Correct H) (w : Plain H a) (f : Fits H p u) (nf : hasFunc a = false)
    (x : Keeps H [] a u) (y : Keeps H [] b u) : Both H p a b u (covariant H p a b) := by
  have i : clean .elem a = true := (clean_parts ..).mpr ⟨w.noIface, by simp⟩
  have r := cov_between C (fun _ => w.shaped) i (clean_of_fit f) nf x y
  have l := keep_take r.left nf
  have nf' := (keeps_func_flag r.left).symm.trans nf
  exact ⟨l, keep_take r.right ((keeps_func_flag r.right).trans nf'),
    fits_keeps (shapedTakes C w.shaped l) r.good r.le nf' f,keep_take r.le nf'⟩

theorem lift_keep (x : Keeps H [] a u) (y : Keeps H [] b u) : liftObject a b = a := by
  unfold liftObject
  split
  · rename_i h
    simp only [Bool.and_eq_true, obj_iff, optional_iff] at h
    obtain ⟨o,_,rfl⟩ := h
    have z := sub_obj o (x.sub_of_object' o)
    exact ((y.sub_of_object z).object_of z).elim
  · rfl

theorem nullable_keep (o : IsObject [] a) (x : Sub H [] a u) (y : Keeps H [] b (.option u)) :
    liftObject a b = .option a ∧ liftObject b a = b ∧ Keeps H [] (.option a) (.option u) := by
  obtain ⟨_,rfl,_⟩ := option_right y
  simp [liftObject,optional,(obj_iff a).mpr o,show ∀ t : Ty, obj (.option t) = false from fun _ => rfl]
  exact .option (.sub x)

theorem plain_option (w : Plain H a) : Plain H (.option a) :=
  ⟨.option w.shaped,((clean_parts .elem _).mp
    (clean_wrap ((clean_parts .elem a).mpr ⟨w.noIface, by simp⟩)).2.1).1⟩

theorem neither (C : Correct H) (w : Plain H a) (f : Fits H p u) (nf : hasFunc a = false)
    (x : Takes H u a) (y : Takes H u b)
    (na : ∀ k : Kind, k.holds a ≠ true) (nb : ∀ k : Kind, k.holds b ≠ true)
    (wa : wide a = none) (wb : wide b = none) :
    Both H p a b u (covariant H p (liftObject a b) (liftObject b a)) := by
  cases x with
  | bare l => exact absurd l (na _)
  | callable | signal => cases wa
  | keeps x =>
    cases y with
    | bare l => exact absurd l (nb _)
    | callable | signal => cases wb
    | keeps y =>
      rw [lift_keep x y,lift_keep y x]
      exact cov_both C w f nf x y
    | nullable o y =>
      obtain ⟨e,d,k⟩ := nullable_keep o y x
      rw [e,d]
      obtain ⟨l,r,z,q⟩ := cov_both C w f nf x k
      exact ⟨l,(Takes.nullable o (.refl _)).trans r,z,q⟩
  | @nullable _ t o x =>
    generalize eq : TyN.option t = v at y
    cases y with
    | @bare k _ l => exact absurd l (nb _)
    | callable | signal => cases wb
    | keeps y =>
      subst v
      obtain ⟨e,d,k⟩ := nullable_keep o x y
      rw [e,d]
      obtain ⟨l,r,z,q⟩ := cov_both C (plain_option w) f nf k y
      exact ⟨(Takes.nullable o (.refl _)).trans l,r,z,q⟩
    | nullable o' y =>
      cases eq
      have i : clean .elem a = true := (clean_parts ..).mpr ⟨w.noIface, by simp⟩
      have r := cov_between C (fun _ => w.shaped) i (clean_child (clean_of_fit f) (.head _))
        nf (.sub x) (.sub y)
      rw [lift_keep (.sub x) (.sub y),lift_keep (.sub y) (.sub x)]
      have l := keep_take r.left nf
      have om := sub_obj o (r.left.sub_of_object' o)
      exact ⟨l,keep_take r.right (hasFunc_object o'),fits_object (shapedTakes C w.shaped l) r.good om,
        .nullable om (r.le.sub_of_object' om)⟩


theorem takes_held {k : Kind} (h : k.holds u = true) (x : Takes H u a) : a = u := by
  cases x with
  | keeps l => exact fixed_right (by cases k <;> cases u <;> first | rfl | cases h) l
  | nullable => cases k <;> cases h
  | bare => rw [Kind.not_holds_bare] at h; cases h
  | callable | signal => cases k <;> cases h

/-- Above a function or a signal is only its type in GDScript, and below it
nothing. -/
theorem wide_takes (h : wide a = some b) (x : Takes H u a) : u = a ∨ u = b := by
  unfold wide at h
  split at h <;> cases h
  · cases x with
    | keeps _ f => exact .inl (f rfl).symm
    | nullable o => exact o.elim
    | @bare k _ h => cases k <;> cases h
    | callable => exact .inr rfl
  · cases x with
    | keeps l => exact .inl (fixed_left rfl l)
    | nullable o => exact o.elim
    | @bare k _ h => cases k <;> cases h
    | signal => exact .inr rfl

theorem takes_wide (h : wide u = some b) (x : Takes H u a) : a = u := by
  cases x with
  | keeps l f =>
    unfold wide at h
    split at h <;> cases h
    · exact f ((keeps_func_flag l).trans rfl)
    · exact fixed_right rfl l
  | nullable | callable | signal => cases h
  | @bare k => cases k <;> cases h

theorem when_wide (C : Correct H) (f : Fits H p u) (x : Takes H u a) (y : Takes H u b)
    (ne : ¬ (a = b ∧ fits H p a = true)) (h : (wide a).or (wide b) = some t) : Both H p a b u t := by
  have fu := (fits_iff C f.plain.shaped).mpr f
  have e : u = t := by
    cases ha : wide a with
    | some m =>
      rw [ha] at h; cases h
      rcases wide_takes ha x with rfl | e
      · exact absurd ⟨(takes_wide ha y).symm,fu⟩ ne
      · exact e
    | none =>
      rw [ha] at h
      rcases wide_takes h y with rfl | e
      · cases takes_wide h x; exact absurd ⟨rfl,fu⟩ ne
      · exact e
  subst u
  exact ⟨x,y,f,.refl _⟩

theorem when_container (C : Correct H) (f : Fits H p u) (x : Takes H u a) (y : Takes H u b)
    (ne : ¬ (a = b ∧ fits H p a = true)) {k : Kind} (h : k.holds a = true ∨ k.holds b = true) :
    Both H p a b u k.bare := by
  have e : u = k.bare := by
    have n : k.holds u ≠ true := by
      intro hu
      exact ne ⟨(takes_held hu x).trans (takes_held hu y).symm,
        (takes_held hu x).symm ▸ (fits_iff C f.plain.shaped).mpr f⟩
    rcases h with h | h
    · exact (holds_takes h x).resolve_left fun e => n (e ▸ h)
    · exact (holds_takes h y).resolve_left fun e => n (e ▸ h)
  subst u
  exact ⟨x,y,f,.refl _⟩

theorem candidate_between (C : Correct H) (w : Plain H a) (f : Fits H p u)
    (x : Takes H u a) (y : Takes H u b) (ne : ¬ (a = b ∧ fits H p a = true)) :
    Both H p a b u (candidate H p a b) := by
  unfold candidate
  simp only [Bool.or_eq_true]
  split
  · exact when_container C f x y ne (by assumption)
  rename_i ar
  split
  · exact when_container C f x y ne (by assumption)
  rename_i di
  split
  · exact when_wide C f x y ne (by assumption)
  rename_i no
  have wa : wide a = none := by cases h : wide a <;> simp_all
  have wb : wide b = none := by cases h : wide b <;> simp_all
  split
  · rename_i hf
    have e : a = u := by
      cases x with
      | keeps _ k => exact k hf
      | nullable o => rw [hasFunc_object o] at hf; cases hf
      | @bare k _ h => cases k; exact absurd (.inl h) ar; exact absurd (.inl h) di
      | callable | signal => cases wa
    subst a
    exact ⟨.refl _,y,f,.refl _⟩
  · rename_i nf
    exact neither C w f (Bool.eq_false_iff.mpr nf) x y
      (fun k h => by cases k; exact ar (.inl h); exact di (.inl h))
      (fun k h => by cases k; exact ar (.inr h); exact di (.inr h)) wa wb

theorem pair_some (C : Correct H) (w : Plain H a) (w' : Plain H b) (h : pair H p a b = some t) :
    Fits H p t ∧ Takes H t a ∧ Takes H t b ∧
    ∀ u, Fits H p u → Takes H u a → Takes H u b → Takes H u t := by
  unfold pair at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  split at h
  · rename_i e
    cases h
    obtain ⟨rfl,hf⟩ := e
    exact ⟨(fits_iff C w.shaped).mp hf,.refl _,.refl _,fun _ _ l _ => l⟩
  rename_i ne
  split at h <;> cases h
  rename_i h
  simp only [accepts_iff C _ w.shaped, accepts_iff C _ w'.shaped] at h
  exact ⟨(fits_iff C (shapedTakes C w.shaped h.1.1)).mp h.2,h.1.1,h.1.2,
    fun _ f x y => (candidate_between C w f x y ne).2.2.2⟩

theorem pair_none (C : Correct H) (w : Plain H a) (w' : Plain H b) (h : pair H p a b = none)
    (f : Fits H p u) (x : Takes H u a) (y : Takes H u b) : False := by
  unfold pair at h
  split at h
  · contradiction
  rename_i ne
  simp only [Bool.and_eq_true,beq_iff_eq] at ne
  obtain ⟨l,r,z,_⟩ := candidate_between C w f x y ne
  simp [accepts_iff C _ w.shaped,accepts_iff C _ w'.shaped,l,r,(fits_iff C z.plain.shaped).mpr z] at h


/-! ## Folding a group's evidence -/

def Summary (H : Hier) (p : Part) (S : Ty → Prop) : Answer → Prop
  | .wait => ¬ ∃ t, S t
  | .none => (∃ t, S t) ∧ ∀ u, ¬ Over H p S u
  | .type t => (∃ t, S t) ∧ Over H p S t ∧ ∀ u, Over H p S u → Takes H u t

theorem add_type (C : Correct H) {S : Ty → Prop} {d : Answer} {last n : Bool}
    (h : Summary H p S d) (w : Plain H a) :
    Summary H p (fun s => S s ∨ s = a) (add H p last (d,n) (.of a)).1 := by
  have step (b : Ty) (wb : Plain H b)
      (eq : ∀ u, Over H p (fun s => S s ∨ s = a) u ↔
        Over H p (fun s => s = b ∨ s = a) u) :
      Summary H p (fun s => S s ∨ s = a) ((pair H p b a).elim Answer.none Answer.type) := by
    cases e : pair H p b a with
    | none =>
      refine ⟨⟨a,.inr rfl⟩, fun u k => ?_⟩
      have r := (eq u).mp k
      exact pair_none C wb w e r.1 (r.2 b (.inl rfl)) (r.2 a (.inr rfl))
    | some t =>
      obtain ⟨f,l,r,m⟩ := pair_some C wb w e
      refine ⟨⟨a,.inr rfl⟩,(eq _).mpr ⟨f,?_⟩,fun u k => ?_⟩
      · rintro _ (rfl|rfl) <;> assumption
      · have q := (eq u).mp k
        exact m u q.1 (q.2 b (.inl rfl)) (q.2 a (.inr rfl))
  cases d with
  | wait =>
    have e : ∀ s, ¬ S s := fun s m => h ⟨s,m⟩
    exact step a w (by simp [e])
  | type t => exact step t h.2.1.1.plain (fun _ => over_step h.2.1 h.2.2)
  | none =>
    exact ⟨⟨a,.inr rfl⟩,fun u k => h.2 u ⟨k.1,fun s m => k.2 s (.inl m)⟩⟩

def blocked (last : Bool) (xs : List Value) : Prop :=
  Value.unknown ∈ xs ∨ (Value.open_ ∈ xs ∧ last = true)

theorem snoc {α : Type} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ xs x, motive xs → motive (xs ++ [x])) (xs : List α) : motive xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact nil
  | cons x ys ih => rw [List.reverse_cons]; exact append_singleton _ x ih

theorem folded (C : Correct H) (p : Part) (last : Bool) (xs : List Value)
    (w : ∀ t, .of t ∈ xs → Plain H t) :
    let r := xs.foldl (add H p last) (.wait, false)
    (r.2 = true ↔ Value.null ∈ xs) ∧
    (blocked last xs → r.1 = .none) ∧
    (¬ blocked last xs → Summary H p (fun t => .of t ∈ xs) r.1) := by
  induction xs using snoc with
  | nil => exact ⟨by simp,by simp [blocked],fun _ => by simp [Summary]⟩
  | append_singleton xs v ih =>
    specialize ih (fun t m => w t (List.mem_append_left _ m))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    generalize xs.foldl (add H p last) (.wait,false) = r at ih ⊢
    obtain ⟨d,n⟩ := r
    obtain ⟨en,b,s⟩ := ih
    cases v with
    | of t =>
      have wt := w t (by simp)
      simp only [List.mem_append,List.mem_singleton,Value.of.injEq]
      refine ⟨by simpa [add] using en,?_,?_⟩
      · intro h
        have eq : d = .none := b (by simpa [blocked] using h)
        subst d; rfl
      · intro h
        exact add_type C (s (by simpa [blocked] using h)) wt
    | unknown => simp [add,blocked,en]
    | null => simpa [add,blocked] using And.intro b s
    | open_ =>
      cases last
      · simpa [add,blocked,en] using And.intro b s
      · simp [add,blocked,en]

theorem join_iff {S : Value → Prop} (n : ¬ S .unknown) :
    Joins H p S t ↔ (∃ a, S (.of a)) ∧ Over H p (fun s => S (.of s)) t ∧
      (S .null → ∃ u, t = .option u) ∧
      ∀ u, Over H p (fun s => S (.of s)) u → (S .null → ∃ z, u = .option z) → Takes H u t := by
  have all (u : Ty) : (∀ v, S v → v ≠ .open_ → TakesValue H u v) ↔
      (∀ s, S (.of s) → Takes H u s) ∧ (S .null → ∃ z, u = .option z) := by
    constructor
    · exact fun h => ⟨fun s m => h _ m (by simp),fun m => h _ m (by simp)⟩
    · rintro ⟨h,k⟩ v m e
      cases v with
      | of => exact h _ m
      | null => exact k m
      | unknown => exact absurd m n
      | open_ => exact absurd rfl e
  simp only [Joins, Over, all]
  grind

theorem needs_null {t u : Ty} (n : optional t ≠ true) (h : Takes H (.option u) t) :
    IsObject [] t := by
  generalize eq : TyN.option u = v at h
  cases h with
  | keeps k => subst v; obtain ⟨_,rfl,_⟩ := option_right k; exact absurd rfl n
  | nullable o => exact o
  | @bare k => cases k <;> cases eq
  | callable | signal => cases eq

theorem say_correct (C : Correct H) {L : Prop} {last : Bool} (hl : last = true ↔ L)
    {xs : List Value} {S : Value → Prop} (mem : ∀ v, v ∈ xs ↔ S v)
    (w : ∀ t, S (.of t) → Plain H t) :
    Says H L p S (say H p last xs) := by
  have h := folded C p last xs (fun t m => w _ ((mem _).mp m))
  unfold say
  generalize xs.foldl (add H p last) (.wait,false) = r at h ⊢
  obtain ⟨d,n⟩ := r
  simp only [blocked,mem,hl] at h
  obtain ⟨en,b,s⟩ := h
  by_cases o : S .open_ ∧ L
  · cases b (.inr o); exact .open_ o.1 o.2
  by_cases k : S .unknown
  · cases b (.inl k)
    exact .none (.inl k) fun ⟨_,_,_,a,_⟩ => a _ k (by simp)
  specialize s (by simp [o,k])
  cases d with
  | wait => exact .wait o k s
  | none =>
    refine .none (.inr s.1) ?_
    rintro ⟨t,h⟩
    exact s.2 _ ((join_iff k).mp h).2.1
  | type t =>
    obtain ⟨v,f,l⟩ := s
    cases n with
    | false =>
      have h : ¬ S .null := by simpa using en.symm
      exact .type o ((join_iff k).mpr ⟨v,f,fun m => absurd m h,fun u g _ => l u g⟩)
    | true =>
      have m := en.mp rfl
      change Says _ _ _ _ (nullable H p t)
      unfold nullable
      split
      · rename_i e
        exact .type o ((join_iff k).mpr ⟨v,f,fun _ => (optional_iff _).mp e,fun u g _ => l u g⟩)
      rename_i e
      by_cases ot : IsObject [] t
      · have ft := fits_option f.1.plain.shaped (clean_of_fit f.1) ot
        rw [ite_eq_left (by simp [(obj_iff _).mpr ot,(fits_iff C ft.plain.shaped).mpr ft])]
        refine .type o ((join_iff k).mpr ⟨v,⟨ft,fun a ma => (f.2 a ma).trans
          (.nullable ot (.refl _))⟩,fun _ => ⟨_,rfl⟩,fun u g z => ?_⟩)
        obtain ⟨_,rfl⟩ := z m
        exact null_beside ot (l _ g)
      · rw [ite_eq_right (by simp [obj_iff,ot])]
        refine .none (.inr v) ?_
        rintro ⟨u,h⟩
        obtain ⟨_,g,z,_⟩ := (join_iff k).mp h
        obtain ⟨_,rfl⟩ := z m
        exact ot (needs_null e (l _ g))


/-! ## Reachability and connected components -/

open Std.TreeMap

theorem mem_bucket {α : Type} (key : α → Slot) (xs : List α) (s : Slot) (x : α) :
    x ∈ bucket (index key xs) s ↔ x ∈ xs ∧ key x = s := by
  induction xs using snoc with
  | nil => simp [bucket,index]
  | append_singleton xs y ih =>
    unfold index
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    change x ∈ bucket ((index key xs).insert (key y) (y :: bucket (index key xs) (key y))) s ↔ _
    by_cases eq : key y = s
    · subst s
      simp only [bucket,getElem?_insert_self,Option.getD_some,List.mem_cons,
        List.mem_append]
      unfold bucket at ih; rw [ih]; grind
    · simp only [bucket,getElem?_insert,Std.LawfulEqOrd.compare_eq_iff_eq,eq,
        ↓reduceIte,List.mem_append,List.mem_singleton]
      unfold bucket at ih; rw [ih]; grind

theorem mem_next {es : List (Slot × Slot)} {s t : Slot} :
    t ∈ neighbors (index Prod.fst es) s ↔ (s,t) ∈ es := by
  simp [neighbors, mem_bucket]

variable {n : Nat} {next : Graph} {R : Slot → Slot → Prop} {m z : Marks} {r : Slot}

def Bounded (n : Nat) (m : Marks) : Prop := ∀ s ∈ m, s < n

def Extends (m z : Marks) : Prop := ∀ s ∈ m, z[s]? = m[s]?

theorem Extends.mem (h : Extends m z) {s : Slot} (e : s ∈ m) : s ∈ z := by
  rw [mem_iff_isSome_getElem?,h s e]
  exact mem_iff_isSome_getElem?.mp e

structure Flooded (n : Nat) (next : Graph) (R : Slot → Slot → Prop) (r : Slot)
    (m : Marks) (todo : List Slot) (z : Marks) : Prop where
  grows : Extends m z
  bound : Bounded n z
  covers : ∀ s ∈ todo, s ∈ z
  new : ∀ s ∈ z, s ∉ m → z[s]? = some r ∧ R r s ∧ ∀ t ∈ next s, t ∈ z

theorem flood_spec (step : ∀ s, R r s → ∀ t ∈ next s, R r t)
    (bound : ∀ s, R r s → s < n) (fuel : Nat) (m : Marks) (todo : List Slot)
    (h : Bounded n m) (l : n ≤ m.size + fuel) (ok : ∀ s ∈ todo, R r s) :
    Flooded n next R r m todo (flood next r fuel m todo) := by
  induction fuel, m, todo using flood.induct next r with
  | case1 =>
    rw [flood.eq_def]
    exact ⟨fun _ _ => rfl,h,by simp,fun _ k e => absurd k e⟩
  | case2 fuel m s ts seen ih =>
    rw [flood.eq_def]; simp only [seen,↓reduceIte]
    have q := ih h l (fun t e => ok t (.tail _ e))
    refine ⟨q.grows,q.bound,?_,q.new⟩
    intro t e
    rcases List.mem_cons.mp e with rfl | e
    · exact q.grows.mem seen
    · exact q.covers _ e
  | case3 m s ts fresh =>
    have k := (nodup_keys (t := m.insert s r)).length_le_of_subset (l₂ := List.range n) (by
      intro t e
      simp only [mem_keys,mem_insert,Std.LawfulEqOrd.compare_eq_iff_eq] at e
      apply List.mem_range.mpr
      rcases e with rfl | e
      · exact bound _ (ok _ (.head _))
      · exact h _ e)
    simp [size_insert,contains_iff_mem,fresh] at k
    omega
  | case4 m s ts fresh fuel ih =>
    rw [flood.eq_def]; simp only [fresh,↓reduceIte]
    have rs := ok s (.head _)
    have q := ih (by
      intro t e
      simp only [mem_insert,Std.LawfulEqOrd.compare_eq_iff_eq] at e
      rcases e with rfl | e
      · exact bound _ rs
      · exact h _ e) (by simp [size_insert,contains_iff_mem,fresh]; omega) (by
        intro t e
        rcases List.mem_append.mp e with e | e
        · exact step _ rs t e
        · exact ok _ (.tail _ e))
    have here : s ∈ m.insert s r := by simp
    refine ⟨?_,q.bound,?_,?_⟩
    · intro t e
      have ne : s ≠ t := fun eq => fresh (eq ▸ e)
      exact (q.grows t (by simp [e])).trans (by simp [getElem?_insert,ne])
    · intro t e
      rcases List.mem_cons.mp e with rfl | e
      · exact q.grows.mem here
      · exact q.covers _ (List.mem_append_right _ e)
    · intro t e old
      by_cases eq : s = t
      · subst t
        exact ⟨(q.grows _ here).trans getElem?_insert_self,rs,
          fun u a => q.covers _ (List.mem_append_left _ a)⟩
      · exact q.new t e (by simp [mem_insert,eq,old])


structure Marked (n : Nat) (next : Graph) (R : Slot → Slot → Prop)
    (roots : List Slot) (m : Marks) : Prop where
  bound : Bounded n m
  covers : ∀ s ∈ roots, s ∈ m
  sound : ∀ s ∈ m, R (leader m s) s
  closed : ∀ s ∈ m, ∀ t ∈ next s, t ∈ m
  same : ∀ s ∈ m, ∀ t ∈ next s, s ∈ next t → leader m s = leader m t

theorem mark_spec (step : ∀ r s, R r s → ∀ t ∈ next s, R r t)
    (bound : ∀ r s, R r s → s < n) (roots : List Slot) (start : ∀ r ∈ roots, R r r) :
    Marked n next R roots (mark n next roots) := by
  induction roots using snoc with
  | nil => simp [mark]; constructor <;> simp [Bounded]
  | append_singleton roots r ih =>
    have old := ih fun s e => start _ (List.mem_append_left _ e)
    let m := mark n next roots
    let z := flood next r n m [r]
    have q := flood_spec (step r) (bound r) n m [r] old.bound (by omega)
      (by simpa using start r (by simp))
    have keep (s : Slot) (h : s ∈ m) : leader z s = leader m s := by
      unfold leader z; rw [q.grows _ h]
    have fresh (s : Slot) (h : s ∈ z) (e : s ∉ m) : leader z s = r := by
      unfold leader z; rw [(q.new _ h e).1]; rfl
    unfold mark
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨q.bound,?_,?_,?_,?_⟩
    · intro s h
      rcases List.mem_append.mp h with h | h
      · exact q.grows.mem (old.covers s h)
      · exact q.covers s h
    · intro s h
      change R (leader z s) s
      by_cases e : s ∈ m
      · rw [keep _ e]; exact old.sound s e
      · rw [fresh _ h e]; exact (q.new _ h e).2.1
    · intro s h t a
      by_cases e : s ∈ m
      · exact q.grows.mem (old.closed s e t a)
      · exact (q.new _ h e).2.2 _ a
    · intro s h t a b
      change leader z s = leader z t
      by_cases e : s ∈ m
      · rw [keep _ e,keep _ (old.closed s e t a)]
        exact old.same s e t a b
      · rw [fresh _ h e,fresh _ ((q.new _ h e).2.2 _ a) (fun x => e (old.closed _ x _ b))]

variable {P : Type} {F : Facts P} {B : Boxes} {σ : Choices} {k : Kind}

theorem mem_flows {s t : Slot} : (s,t) ∈ flows F ↔ Own F t (.flow s) := by
  unfold flows Own
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v,m,h⟩
    split at h
    · rename_i e
      cases h
      exact ⟨v,by simpa using m,e,rfl⟩
    · contradiction
  · rintro ⟨v,m,h,rfl⟩
    exact ⟨v,by simpa using m,by simp [h]⟩

theorem mem_seeds {s : Slot} : s ∈ seeds F k ↔ Own F s (.fresh k) := by
  simp [seeds,Own,and_assoc]

theorem boxed_lt (w : WfFacts H F) {s : Slot} (h : Boxed F s k) : s < F.size := by
  cases h with
  | fresh m _ | flow m _ _ => exact (w _ m).1

theorem boxes_iff (w : WfFacts H F) (s : Slot) (k : Kind) :
    hasBox (boxes F) s k = true ↔ Boxed F s k := by
  let next := neighbors (index Prod.fst (flows F))
  let m := mark F.size next (seeds F k)
  have h : Marked F.size next (fun _ t => Boxed F t k) (seeds F k) m := by
    apply mark_spec _ (fun _ _ e => boxed_lt w e)
    · intro r e
      obtain ⟨v,l,f,rfl⟩ := mem_seeds.mp e
      exact .fresh l f
    · intro _ x e y a
      obtain ⟨v,l,f,rfl⟩ := mem_flows.mp (mem_next.mp a)
      exact .flow l f e
  have eq : hasBox (boxes F) s k = m.contains s := by cases k <;> rfl
  rw [eq,contains_iff_mem]
  refine ⟨h.sound s,?_⟩
  clear eq
  intro b
  induction b with
  | fresh l f => exact h.covers _ (mem_seeds.mpr ⟨_,l,f,rfl⟩)
  | flow l f _ ih => exact h.closed _ (ih h) _ (mem_next.mpr (mem_flows.mpr ⟨_,l,f,rfl⟩))

def Reflects (F : Facts P) (B : Boxes) : Prop :=
  ∀ s k, B s k = true ↔ Boxed F s k

theorem boxed_iff (h : Reflects F B) (s : Slot) : boxed B s = true ↔ ∃ k, Boxed F s k := by
  simp only [boxed,Bool.or_eq_true,h s]
  constructor
  · rintro (a|a) <;> exact ⟨_,a⟩
  · rintro ⟨k,a⟩; cases k; exact .inl a; exact .inr a

theorem edge (h : Reflects F B) (s t : Slot) :
    (s,t) ∈ edges F B ↔
      (Own F t (.flow s) ∧ ∃ k, Boxed F s k) ∨ (Own F s (.flow t) ∧ ∃ k, Boxed F t k) := by
  simp [edges,mem_flows,boxed_iff h]
  grind

theorem linked_bounds (w : WfFacts H F) {s t : Slot} (l : Linked F s t) :
    s = t ∨ s < F.size ∧ t < F.size := by
  induction l with
  | refl => exact .inl rfl
  | flow m _ h => exact .inr ⟨boxed_lt w h,(w _ m).1⟩
  | symm _ ih => grind
  | trans _ _ ih ih' => grind

theorem group_labels (w : WfFacts H F) (h : Reflects F B) :
    let rep := leader (groups F B)
    (∀ s < F.size, rep s < F.size) ∧ (∀ s t, rep s = rep t ↔ Linked F s t) := by
  let next := neighbors (index Prod.fst (edges F B))
  let m := groups F B
  have link {s t : Slot} (e : t ∈ next s) : Linked F s t := by
    rcases (edge h _ _).mp (mem_next.mp e) with ⟨⟨_,v,f,rfl⟩,_,b⟩ | ⟨⟨_,v,f,rfl⟩,_,b⟩
    · exact .flow v f b
    · exact (Linked.flow v f b).symm
  have q : Marked F.size next (fun r s => r < F.size ∧ s < F.size ∧ Linked F r s)
      (List.range F.size) m := by
    apply mark_spec _ (fun _ _ e => e.2.1)
    · exact fun r e => ⟨List.mem_range.mp e,List.mem_range.mp e,.refl _⟩
    · intro r s rs t e
      have l := link e
      exact ⟨rs.1,(linked_bounds w l).elim (fun e => e ▸ rs.2.1) And.right,rs.2.2.trans l⟩
  have sound (s : Slot) : Linked F (leader m s) s := by
    by_cases e : s ∈ m
    · exact (q.sound s e).2.2
    · have a : m[s]? = none := by rw [mem_iff_isSome_getElem?] at e; simpa using e
      simp [leader,a,Linked.refl]
  refine ⟨fun s l => (q.sound s (q.covers s (List.mem_range.mpr l))).1,fun s t => ⟨?_,?_⟩⟩
  · intro eq
    have k := sound s
    change leader m s = leader m t at eq
    rw [eq] at k
    exact k.symm.trans (sound t)
  · intro l
    induction l with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | flow v f b =>
      exact q.same _ (q.covers _ (List.mem_range.mpr (boxed_lt w b))) _
        (mem_next.mpr ((edge h _ _).mpr (.inl ⟨⟨_,v,f,rfl⟩,_,b⟩)))
        (mem_next.mpr ((edge h _ _).mpr (.inr ⟨⟨_,v,f,rfl⟩,_,b⟩)))


/-! ## Evidence for the shared container -/

variable {fs : Evidence} {slots : List Slot} {last : Bool}

theorem fact_plain (wf : WfFacts H F) {s : Slot} {f : Fact Slot} (h : About F s f) :
    WfFact H F.size f := by
  obtain ⟨v,m,rfl,_⟩ := h
  exact (wf _ m).2

theorem plain_part (w : Plain H t) (e : partOf t p = some u) : Plain H u := by
  have child {a : Ty} (m : a ∈ t.children) (h : ShapedTy H [] a) : Plain H a :=
    ⟨h,fun _ _ o => w.noIface _ _ (.child m o)⟩
  cases p with
  | whole => cases e; exact w
  | elem =>
    cases t <;> try cases e
    cases w.shaped with | array h => exact child (.head _) h
  | key =>
    cases t <;> try cases e
    cases w.shaped with | dict h _ => exact child (.head _) h
  | val =>
    cases t <;> try cases e
    cases w.shaped with | dict _ h => exact child (.tail _ (.head _)) h

theorem content_plain (wf : WfFacts H F) (sn : Sane H σ) {s : Slot}
    (h : Content F σ s p (.of t)) : Plain H t := by
  cases h with
  | put m => exact fact_plain wf m
  | held m e => exact plain_part (fact_plain wf m) e
  | beside m e =>
    apply plain_part _ e
    cases m with
    | put l => exact fact_plain wf l
    | flow _ _ v => exact sn _ _ v

theorem unboxed_iff (h : Reflects F B) (s : Slot) :
    boxed B s = false ↔ ∀ k, ¬ Boxed F s k := by
  rw [Bool.eq_false_iff,ne_eq,boxed_iff h]
  simp

def item (B : Boxes) (σ : Choices) (p : Part) : Fact Slot → Option Value
  | .put .whole (.of t) | .held t => (partOf t p).map Value.of
  | .put q v => if q = p then some v else none
  | .flow s =>
    if boxed B s then none else
    match σ s with
    | .typed t => (partOf t p).map Value.of
    | _ => none
  | _ => none

theorem beside_escaped (g : Shared) (t : Ty) : (g.beside t).escaped = g.escaped := by
  cases t <;> rfl

theorem beside_held (g : Shared) (t : Ty) : (g.beside t).held = g.held := by
  cases t <;> rfl

theorem beside_items (g : Shared) (t : Ty) (v : Value) (n : p ≠ .whole) :
    v ∈ (g.beside t).items p ↔ v ∈ g.items p ∨ (partOf t p).map Value.of = some v := by
  cases p <;> try contradiction
  all_goals cases t <;> simp [Shared.beside, Shared.items, partOf, or_comm, eq_comm]

theorem mismatch_hold (h : Option (Ty × Bool)) (u t : Ty) :
    mismatch (hold h u) t = true ↔ mismatch h t = true ∨ u ≠ t := by
  cases h with
  | none => simp [hold,mismatch]
  | some x =>
    obtain ⟨a,b⟩ := x
    simp [hold,mismatch]
    grind

theorem record_flags (B : Boxes) (σ : Choices) (g : Shared) (f : Fact Slot) :
    ((record B σ g f).escaped = true ↔ g.escaped = true ∨ f = .escapes) ∧
    ∀ t, mismatch (record B σ g f).held t = true ↔
      mismatch g.held t = true ∨ ∃ u, f = .held u ∧ u ≠ t := by
  cases f with
  | put q v => cases q <;> cases v <;> simp [record,beside_held,beside_escaped]
  | flow s => cases e : boxed B s <;> cases d : σ s <;> simp [record,e,d,beside_held,beside_escaped]
  | _ => simp [record,beside_escaped,mismatch_hold]

theorem record_items (B : Boxes) (σ : Choices) (g : Shared) (f : Fact Slot) (n : p ≠ .whole)
    (v : Value) :
    v ∈ (record B σ g f).items p ↔ v ∈ g.items p ∨ item B σ p f = some v := by
  cases f with
  | put q w =>
    cases q with
    | whole =>
      cases w with
      | of => exact beside_items _ _ _ n
      | _ => simp [record,item,Ne.symm n]
    | _ => cases p <;> simp [record,item,Shared.items,or_comm,eq_comm] at n ⊢
  | flow s =>
    cases e : boxed B s <;> cases d : σ s <;> simp [record,item,e,d,beside_items _ _ _ n]
  | held t =>
    have e : ({g.beside t with held := hold g.held t} : Shared).items p = (g.beside t).items p := by
      cases p <;> rfl
    rw [record,e]
    exact beside_items _ _ _ n
  | fresh => simp [record,item]
  | escapes => cases p <;> simp [record,item,Shared.items]

structure Collected (B : Boxes) (σ : Choices) (fs : Evidence) (g : Shared) : Prop where
  escaped : g.escaped = true ↔ Fact.escapes ∈ fs
  held : ∀ t, mismatch g.held t = true ↔ ∃ u, Fact.held u ∈ fs ∧ u ≠ t
  items : ∀ p, p ≠ .whole → ∀ v, v ∈ g.items p ↔ v ∈ fs.filterMap (item B σ p)

theorem collected (B : Boxes) (σ : Choices) (us : List (Use Slot P)) :
    Collected B σ (us.map Use.fact) (collect B σ us) := by
  induction us using snoc with
  | nil =>
    constructor
    · simp [collect]
    · simp [collect,mismatch]
    · intro p _ v; cases p <;> simp [collect,Shared.items]
  | append_singleton us u ih =>
    rw [List.map_append,List.map_singleton]
    unfold collect
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    have e := record_flags B σ (collect B σ us) u.fact
    refine ⟨e.1.trans ?_,fun t => (e.2 t).trans ?_,
      fun p n v => (record_items B σ (collect B σ us) u.fact n v).trans ?_⟩
    · simp [ih.escaped,eq_comm]
    · simp [ih.held]
      grind
    · simp [ih.items _ n,List.filterMap_append]

theorem item_put {p : Part} (n : p ≠ .whole) (v : Value) :
    item B σ p (.put p v) = some v := by
  cases p <;> cases v <;> first | rfl | contradiction

theorem item_mem (h : Reflects F B) {s : Slot} (mem : ∀ f, f ∈ fs ↔ About F s f)
    (n : p ≠ .whole) (v : Value) :
    v ∈ fs.filterMap (item B σ p) ↔ Content F σ s p v := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨f,m,e⟩
    replace m := (mem _).mp m
    unfold item at e
    split at e
    · obtain ⟨_,z,rfl⟩ := Option.map_eq_some_iff.mp e
      exact .beside (.put m) z
    · obtain ⟨_,z,rfl⟩ := Option.map_eq_some_iff.mp e
      exact .held m z
    · split at e
      · rename_i eq; subst eq; cases e; exact .put m
      · contradiction
    · split at e
      · contradiction
      · rename_i l
        split at e
        · rename_i q
          obtain ⟨_,z,rfl⟩ := Option.map_eq_some_iff.mp e
          exact .beside (.flow m ((unboxed_iff h _).mp (Bool.eq_false_iff.mpr l)) q) z
        · contradiction
    · contradiction
  · intro c
    cases c with
    | put m => exact ⟨_,(mem _).mpr m,item_put n _⟩
    | held m e => exact ⟨_,(mem _).mpr m,by simp [item,e]⟩
    | beside m e =>
      cases m with
      | put m => exact ⟨_,(mem _).mpr m,by simp [item,e]⟩
      | flow m l q => exact ⟨_,(mem _).mpr m,by simp [item,(unboxed_iff h _).mpr l,q,e]⟩

theorem parts_nonwhole (m : p ∈ k.parts) : p ≠ .whole := by
  cases k <;> cases p <;> simp [Kind.parts] at m ⊢

theorem assemble_ok (C : Correct H) {s : Slot} (hl : last = true ↔ Last F σ)
    (ans : Part → Answer) (ok : ∀ p ∈ k.parts, Says H (Last F σ) p (Content F σ s p) (ans p))
    (esc : ¬ About F s .escapes)
    (sl : ∀ t, Linked F t s →
      ¬ (σ t = .variant ∨ ∃ u, σ t = .typed u ∧ k.holds u = false)) :
    BoxValue H F σ s k (assemble last k ans) := by
  unfold assemble
  split
  · rename_i h
    obtain ⟨p,m,a⟩ := List.any_eq_true.mp h
    have q := ok p m
    apply BoxValue.bare
    cases e : ans p <;> rw [e] at q a
    · exact .empty m (hl.mp a) q
    · contradiction
    · exact .content m q
  rename_i h
  have good (p : Part) (m : p ∈ k.parts) : unusable last (ans p) ≠ true :=
    fun e => h (List.any_eq_true.mpr ⟨p,m,e⟩)
  have tight : ¬ Loose H F σ s k := by
    intro l
    cases l with
    | escapes e => exact esc e
    | slot l e => exact sl _ l e
    | content m q =>
      apply good _ m
      rw [(ok _ m).unique C.wf q]; rfl
    | empty m d q =>
      apply good _ m
      rw [(ok _ m).unique C.wf q]; exact hl.mpr d
  have yes (p : Part) (m : p ∈ k.parts) : ans p ≠ .none := fun e => good p m (by rw [e]; rfl)
  cases k with
  | array =>
    have m : Part.elem ∈ Kind.array.parts := .head _
    have a := ok _ m
    cases e : ans .elem <;> rw [e] at a
    · exact .open_ tight m a
    · refine .typed tight rfl ?_
      intro p mp; cases List.mem_singleton.mp mp
      exact ⟨_,rfl,a⟩
    · exact absurd e (yes _ m)
  | dict =>
    have m : Part.key ∈ Kind.dict.parts := .head _
    have m' : Part.val ∈ Kind.dict.parts := .tail _ (.head _)
    have a := ok _ m
    have b := ok _ m'
    cases e : ans .key <;> rw [e] at a
    · exact .open_ tight m a
    · cases z : ans .val <;> rw [z] at b
      · exact .open_ tight m' b
      · refine .typed tight rfl ?_
        intro p mp
        simp [Kind.parts] at mp
        rcases mp with rfl | rfl
        · exact ⟨_,rfl,a⟩
        · exact ⟨_,rfl,b⟩
      · exact absurd z (yes _ m')
    · exact absurd e (yes _ m)


theorem badSlot_iff (k : Kind) (c : Choice) :
    badSlot k c = true ↔ c = .variant ∨ ∃ t, c = .typed t ∧ k.holds t = false := by
  cases c <;> simp [badSlot]

theorem box_ok {g : Shared} (col : Collected B σ fs g) (C : Correct H) (wf : WfFacts H F) (sn : Sane H σ) (h : Reflects F B)
    (hl : last = true ↔ Last F σ) {s : Slot}
    (mem : ∀ f, f ∈ fs ↔ About F s f) (links : ∀ t, t ∈ slots ↔ Linked F t s) :
    BoxValue H F σ s k (box H σ last slots g k) := by
  unfold box
  have bad : (g.escaped || slots.any (fun t => badSlot k (σ t))) = true ↔
      About F s .escapes ∨ ∃ t, Linked F t s ∧
        (σ t = .variant ∨ ∃ u, σ t = .typed u ∧ k.holds u = false) := by
    simp [List.any_eq_true,col.escaped,mem,links,badSlot_iff]
  split
  · rename_i b
    apply BoxValue.bare
    rcases bad.mp b with e | ⟨_,l,x⟩
    · exact .escapes e
    · exact .slot l x
  rename_i b
  have nb := mt bad.mpr b
  let ans p := say H p last (g.items p)
  have z : BoxValue H F σ s k (assemble last k ans) :=
    assemble_ok C hl ans (fun _ m => say_correct C hl (fun v =>
      (col.items _ (parts_nonwhole m) v).trans (item_mem h mem (parts_nonwhole m) v))
      (fun _ => content_plain wf sn)) (fun e => nb (.inl e))
        fun _ l x => nb (.inr ⟨_,l,x⟩)
  refine Eq.mp (congrArg (BoxValue H F σ s k) ?_) z
  cases k with
  | array => simp [assemble,Kind.parts,ans]
  | dict =>
    by_cases e : unusable last (ans .key) = true
    · simp [assemble,Kind.parts,ans] at e ⊢
      simp [e]
    · simp [assemble,Kind.parts,ans] at e ⊢
      simp [e]

structure GroupOK (H : Hier) (F : Facts P) (σ : Choices) (s : Slot) (g : Group) : Prop where
  value : ∀ k, Boxed F s k → BoxValue H F σ s k (g.value k)
  wrong : ∀ t, g.wrong t = true ↔ ∃ u, About F s (.held u) ∧ u ≠ t

theorem group_ok {g : Shared} (col : Collected B σ fs g) (C : Correct H) (wf : WfFacts H F) (sn : Sane H σ) (h : Reflects F B)
    (hl : last = true ↔ Last F σ) {s : Slot} (mem : ∀ f, f ∈ fs ↔ About F s f)
    (links : ∀ t, t ∈ slots ↔ Linked F t s) :
    GroupOK H F σ s (group H B σ last slots g) := by
  constructor
  · intro k b
    have yes : slots.any (fun t => B t k) = true :=
      List.any_eq_true.mpr ⟨s,(links _).mpr (.refl _),(h _ _).mpr b⟩
    have q := box_ok (k := k) col C wf sn h hl mem links
    cases k <;> simpa only [group,yes,↓reduceIte] using q
  · intro t
    simp only [group,col.held,mem]

structure DataOK (H : Hier) (F : Facts P) (σ : Choices) (D : Data) : Prop where
  boxes : Reflects F D.B
  own : ∀ s f, f ∈ D.own s ↔ Own F s f
  info : ∀ s < F.size, GroupOK H F σ s (D.info s)
  last : D.last = true ↔ Last F σ

variable {a₀ : Array Choice} {D : Data}

theorem last_iff (size : a₀.size = F.size) :
    a₀.all (· != .undecided) = true ↔ Last F (choices a₀) := by
  unfold Last
  rw [← size,Array.all_eq_true]
  simp only [bne_iff_ne]
  constructor
  · intro h s l
    simpa [choices,Array.getElem?_eq_getElem l] using h s l
  · intro h s l
    simpa [choices,Array.getElem?_eq_getElem l] using h s l

theorem data_ok (C : Correct H) (wf : WfFacts H F) (size : a₀.size = F.size)
    (sn : Sane H (choices a₀)) : DataOK H F (choices a₀) (data H F a₀) := by
  let B := hasBox (boxes F)
  have h : Reflects F B := boxes_iff wf
  refine ⟨h,?_,?_,last_iff size⟩
  · intro s f
    simp [data,mem_bucket,Own]
    grind
  · intro s l
    let rep := leader (groups F B)
    have gl := group_labels wf h
    have lr : rep s < F.size := gl.1 s l
    let slots := bucket (index rep (List.range F.size)) (rep s)
    let fs := (bucket (index (fun u => rep u.slot) F.uses.toList) (rep s)).map Use.fact
    have links (t : Slot) : t ∈ slots ↔ Linked F t s := by
      rw [mem_bucket,List.mem_range,gl.2]
      exact ⟨And.right,fun e => ⟨(linked_bounds wf e).elim (fun eq => eq ▸ l) And.left,e⟩⟩
    have mem (f : Fact Slot) : f ∈ fs ↔ About F s f := by
      simp only [fs,List.mem_map,mem_bucket,rep,gl.2,About]
      simp
      grind
    have g := group_ok (collected B (choices a₀) _) C wf sn h (last_iff size) mem links
    simp only [data,Array.getElem?_ofFn]
    split
    · exact g
    · contradiction


/-! ## What goes into each slot -/

theorem type_plain {S : Value → Prop} {L : Prop} (q : Says H L p S (.type t)) : Plain H t := by
  cases q with | type _ h => exact h.2.1.plain

theorem box_plain {s : Slot} (q : BoxValue H F σ s k (.of t)) : Plain H t := by
  cases q with
  | bare => exact plain_bare _ _
  | typed _ holds parts =>
    have w {p : Part} (m : p ∈ k.parts) {u : Ty} (e : partOf t p = some u) : Plain H u := by
      obtain ⟨a,f,l⟩ := parts p m
      cases e.symm.trans f
      exact type_plain l
    cases k <;> cases t <;> simp [Kind.holds] at holds
    · rename_i a
      have g : Plain H a := w (p := .elem) (.head _) rfl
      refine ⟨.array g.shaped,?_⟩
      intro i as o
      cases o with
      | child m k => cases List.mem_singleton.mp m; exact g.noIface i as k
    · rename_i a b
      have g : Plain H a := w (p := .key) (.head _) rfl
      have f : Plain H b := w (p := .val) (.tail _ (.head _)) rfl
      refine ⟨.dict g.shaped f.shaped,?_⟩
      intro i as o
      cases o with
      | child m k =>
        simp [TyN.children] at m
        rcases m with rfl | rfl
        · exact g.noIface i as k
        · exact f.noIface i as k

theorem gets_plain (wf : WfFacts H F) (sn : Sane H σ) {s : Slot}
    (q : Gets F σ (BoxValue H F σ s) s (.of t)) : Plain H t := by
  generalize e : Value.of t = v at q
  cases q with
  | put m => subst v; exact fact_plain wf m.about
  | box _ h => subst v; exact box_plain h
  | @flow r _ _ =>
    cases h : σ r <;> rw [h] at e <;> cases e
    exact sn _ _ h

theorem inputs_iff (d : DataOK H F σ D) {s : Slot} (val : Kind → Value) {V : Kind → Value → Prop}
    (eq : ∀ k, Boxed F s k → ∀ v, v = val k ↔ V k v) (v : Value) :
    v ∈ inputs D σ s val ↔ Gets F σ V s v := by
  simp only [inputs,List.mem_append,List.mem_filterMap,List.mem_map,List.mem_filter,d.own,d.boxes s]
  constructor
  · rintro (⟨f,m,e⟩ | ⟨k,⟨_,b⟩,rfl⟩)
    · unfold direct at e
      split at e
      · cases e; exact .put m
      · split at e
        · rename_i h
          cases e
          simp only [Bool.or_eq_true,Bool.not_eq_true',unboxed_iff d.boxes,beq_iff_eq] at h
          exact .flow m h
        · contradiction
      · contradiction
    · exact .box b ((eq k b _).mp rfl)
  · intro g
    cases g with
    | put m => exact .inl ⟨_,m,rfl⟩
    | flow m h =>
      exact .inl ⟨_,m,by simp only [direct,Bool.or_eq_true,Bool.not_eq_true',
        unboxed_iff d.boxes,beq_iff_eq, h,↓reduceIte]⟩
    | @box k _ b q =>
      exact .inr ⟨k,⟨by cases k <;> simp,b⟩,((eq k b _).mpr q).symm⟩

theorem mayGrow_iff (C : Correct H) (c : Choice) (t : Ty) :
    mayGrow H c t = true ↔ ∀ u, c = .typed u → Grows H u t := by
  cases c <;> simp [mayGrow,grows_iff C]

theorem bare_plain (wf : WfFacts H F) (sn : Sane H σ) {s : Slot}
    (q : Gets F σ (fun k v => v = .of k.bare) s (.of t)) : Plain H t := by
  generalize e : Value.of t = v at q
  cases q with
  | put m => subst v; exact fact_plain wf m.about
  | box _ h => subst v; cases h; exact Migrate.plain_bare _ _
  | @flow r _ _ =>
    cases h : σ r <;> rw [h] at e <;> cases e
    exact sn _ _ h

theorem fall_ok (C : Correct H) (wf : WfFacts H F) (sn : Sane H σ) (d : DataOK H F σ D) (s : Slot) :
    Falls H F σ s (fall H D σ s) := by
  let vs := inputs D σ s fun k => .of k.bare
  have m : ∀ v, v ∈ vs ↔ Gets F σ (fun k v => v = .of k.bare) s v :=
    inputs_iff d _ (fun _ _ _ => Iff.rfl)
  have ok (k : Kind) :
      (!vs.isEmpty && vs.all (acceptsValue H k.bare) && mayGrow H (σ s) k.bare) = true ↔
      OnlyBox H F σ s k ∧ ∀ u, σ s = .typed u → Grows H u k.bare := by
    have ne : (!vs.isEmpty) = true ↔ ∃ v, v ∈ vs := by cases vs <;> simp
    have all : vs.all (acceptsValue H k.bare) = true ↔ ∀ v, v ∈ vs → TakesValue H k.bare v := by
      rw [List.all_eq_true]
      exact forall_congr' fun v => forall_congr' fun h => acceptsValue_iff C _ v fun s e =>
        (bare_plain wf sn (e ▸ (m v).mp h)).shaped
    simp only [Bool.and_eq_true,ne,all,m,mayGrow_iff C,OnlyBox]
  unfold fall
  dsimp only
  split
  · rename_i h; exact .bare ((ok _).mp h).1 ((ok _).mp h).2
  · rename_i na
    split
    · rename_i h; exact .bare ((ok _).mp h).1 ((ok _).mp h).2
    · rename_i nd
      apply Falls.variant
      rintro ⟨k,h⟩
      cases k
      · exact na ((ok _).mpr h)
      · exact nd ((ok _).mpr h)

theorem raise_ok (C : Correct H) (wf : WfFacts H F) (sn : Sane H σ)
    (d : DataOK H F σ D) {s : Slot} (l : s < F.size) :
    Raised H F σ s (raiseSlot H D σ s) := by
  have g := d.info s l
  have mem := inputs_iff (V := BoxValue H F σ s) d (s := s) (D.info s).value
    (fun k b v => ⟨fun e => e.symm ▸ g.value k b,
      fun q => q.unique C.wf (.refl _) (g.value k b)⟩)
  have say := say_correct (p := .whole) C d.last mem (fun _ => gets_plain wf sn)
  unfold raiseSlot
  split
  · exact .stays (by assumption)
  rename_i n
  split
  · rename_i e; rw [e] at say; exact .none n say
  · rename_i t e
    rw [e] at say
    split
    · exact .typed n say ((mayGrow_iff C _ _).mp (by assumption))
    · rename_i h
      cases e' : σ s with
      | undecided | variant => rw [e'] at h; exact absurd rfl h
      | typed u =>
        exact .turned e' say (.inr ⟨t,rfl,fun z => h ((mayGrow_iff C _ _).mpr (by simp [e',z]))⟩)
          (fall_ok C wf sn d s)
  · rename_i e
    rw [e] at say
    split
    · exact .undecided (by assumption) say
    · rename_i h
      cases e' : σ s with
      | undecided => contradiction
      | variant => contradiction
      | typed => exact .turned e' say (.inl rfl) (fall_ok C wf sn d s)


theorem clash_iff (C : Correct H) (wf : WfFacts H F) (d : DataOK H F σ D) {s : Slot} (l : s < F.size) :
    clash H D σ s = true ↔ Clash H F σ s := by
  have shape {p : Part} {v : Value} (m : Own F s (.put p v)) (s : Ty) (e : v = .of s) :
      ShapedTy H [] s := by subst e; exact (fact_plain wf m.about).shaped
  have g := d.info s l
  unfold clash
  constructor
  · intro h
    split at h
    · rename_i t e
      simp only [Bool.or_eq_true,Bool.and_eq_true,d.boxes s,g.wrong,List.any_eq_true,d.own] at h
      rcases h with ⟨(⟨b,k⟩|⟨b,k⟩),_,m,n⟩ | ⟨f,m,x⟩
      · exact .held e b k m n
      · exact .held e b k m n
      · unfold badPut at x
        split at x
        · simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,d.last,Option.any_eq_true,
            Bool.not_eq_true',Bool.eq_false_iff,ne_eq,acceptsValue_iff C _ _ (shape m)] at x
          obtain ⟨⟨n,a⟩,_,p,k⟩ := x
          exact .put e m n p k (fun z => a.resolve_left (fun h => h z))
        · contradiction
    · contradiction
  · intro h
    cases h with
    | @held k t u e b a m n =>
      rw [e]
      simp only [Bool.or_eq_true,Bool.and_eq_true,d.boxes s,g.wrong]
      exact .inl ⟨by cases k; exact .inl ⟨b,a⟩; exact .inr ⟨b,a⟩,u,m,n⟩
    | @put t w p v e m n z a b =>
      rw [e]
      simp only [Bool.or_eq_true,List.any_eq_true,d.own]
      refine .inr ⟨_,m,?_⟩
      simp only [badPut,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,d.last,z,Option.any_some,
        Bool.not_eq_true',Bool.eq_false_iff,ne_eq,acceptsValue_iff C _ _ (shape m)]
      exact ⟨⟨n,by by_cases q : v = .open_; exact .inr (b q); exact .inl q⟩,a⟩

/-! ## Arrays represent choices with an undecided suffix -/

theorem fill_in {f : Choices} {s : Slot} (l : s < n) : choices (fill n f) s = f s := by
  simp [choices,fill,l]

theorem outside {s : Slot} (l : ¬ s < a₀.size) : choices a₀ s = .undecided := by
  simp [choices,Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt l)]

theorem ext_choices {b : Array Choice} (size : b.size = a₀.size) (e : choices b = choices a₀) :
    b = a₀ := by
  apply Array.ext size
  intro s l r
  have x := congrFun e s
  simpa [choices,Array.getElem?_eq_getElem l,Array.getElem?_eq_getElem r] using x

theorem raising (C : Correct H) (wf : WfFacts H F) (size : a₀.size = F.size)
    (sn : Sane H (choices a₀)) (d : DataOK H F (choices a₀) D) :
    Raise H F (choices a₀) (choices (fill F.size (raiseSlot H D (choices a₀)))) := by
  intro s
  constructor
  · intro l
    rw [fill_in l]
    exact raise_ok C wf sn d l
  · intro l
    rw [outside (by simpa [fill] using l),outside (by simpa [size] using l)]

theorem dropping (C : Correct H) (wf : WfFacts H F) (sn : Sane H (choices a₀)) (size : a₀.size = F.size)
    (d : DataOK H F (choices a₀) D) {Q : Slot → Prop} {q : Slot → Bool}
    (eq : ∀ s < F.size, q s = true ↔ Q s) :
    let b := dropSlots H D (choices a₀) F.size q
    ∀ s, (s < F.size ∧ Q s → Falls H F (choices a₀) s (choices b s)) ∧
      (¬ (s < F.size ∧ Q s) → choices b s = choices a₀ s) := by
  intro b s
  constructor
  · rintro ⟨l,h⟩
    unfold b dropSlots
    rw [fill_in l,ite_eq_left ((eq s l).mpr h)]
    exact fall_ok C wf sn d _
  · intro h
    by_cases l : s < F.size
    · unfold b dropSlots
      rw [fill_in l,ite_eq_right (fun z => h ⟨l,(eq s l).mp z⟩)]
    · rw [outside (by simpa [b,dropSlots,fill] using l),outside (by simpa [size] using l)]

end Solve

open Solve in
theorem round_iff {H : Hier} (C : Correct H) {P : Type} {F : Facts P} (wf : WfFacts H F)
    {a : Array Choice} (size : a.size = F.size) (sn : Sane H (choices a)) :
    match round H F a with
    | some b => b.size = F.size ∧ Round H F (choices a) (choices b)
    | none => Done H F (choices a) := by
  have d := data_ok C wf size sn
  have up := raising C wf size sn d
  have eq := fun (s : Slot) (l : s < F.size) => clash_iff C wf d l
  have hits : (List.range F.size).any (clash H (data H F a) (choices a)) = true ↔
      ∃ s, s < F.size ∧ Clash H F (choices a) s := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨s,m,h⟩ => ⟨s,List.mem_range.mp m,(eq s (List.mem_range.mp m)).mp h⟩,
      fun ⟨s,l,h⟩ => ⟨s,List.mem_range.mpr l,(eq s l).mpr h⟩⟩
  unfold round
  dsimp only
  by_cases same : fill F.size (raiseSlot H (data H F a) (choices a)) = a
  · rw [ite_eq_right (fun ne => ne same)]
    rw [same] at up
    by_cases h : (List.range F.size).any (clash H (data H F a) (choices a)) = true
    · rw [ite_eq_left h]
      exact ⟨by simp [dropSlots,fill],.clash up (hits.mp h) (dropping C wf sn size d eq)⟩
    rw [ite_eq_right h]
    have clean := mt hits.mpr h
    by_cases l : (data H F a).last = true
    · rw [ite_eq_left l]
      exact ⟨up,fun s m x => clean ⟨s,m,x⟩,d.last.mp l⟩
    · rw [ite_eq_right l]
      exact ⟨by simp [dropSlots,fill],.settle up clean (mt d.last.mpr l)
        (dropping C wf sn size d (fun _ _ => beq_iff_eq ..))⟩
  · rw [ite_eq_left same]
    exact ⟨by simp [fill],.raise up (fun e => same (ext_choices (by simp [fill,size]) e))⟩

end Migrate
