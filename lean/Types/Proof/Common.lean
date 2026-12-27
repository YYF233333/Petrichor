module

public import Types.Spec.Common
public import Types.Proof.Bounds
import all Types.Spec.Sub
import all Types.Spec.Cap
import all Types.Spec.Assign
import all Types.Spec.Meet
import all Types.Spec.Conv
import all Types.Spec.Wf
import all Types.Spec.Common
import all Types.Normal

public section

/-
A group of sources has at most one common type (03:94-105), so the steps can
be tried in any order.
-/

namespace Types

/-- What the steps of 03:98-105 look at in a source. -/
inductive SrcCat where
  | arr | arrT | dct | dctT | res | num | vec (i : Builtin) | txt | cls | nom | tsk | stl | fn | var
  | other
  deriving DecidableEq

def Ty.cat (H : Hier) (Δ : Env) : Ty → SrcCat
  | .array _ | .builtin .bareArray => .arrT
  | .dict _ _ | .builtin .bareDict => .dctT
  | .result _ _ => .res
  | .builtin .int | .builtin .float => .num
  | .enum_ e _ => if H.isPlainEnum e then .num else .other
  | .builtin .vector2i | .builtin .vector2 => .vec .vector2i
  | .builtin .vector3i | .builtin .vector3 => .vec .vector3i
  | .builtin .vector4i | .builtin .vector4 => .vec .vector4i
  | .builtin .rect2i | .builtin .rect2 => .vec .rect2i
  | .builtin .string | .builtin .stringName | .builtin .nodePath => .txt
  | .builtin b => if b.elem?.isSome then .arrT else .other
  | .cls _ _ => .cls
  | .packedScene t => if Ty.classLike Δ t then .cls else .nom
  | .param p => if Ty.classLike Δ (.param p) then .cls else .nom
  | .iface _ _ => .nom
  | .task _ => .tsk
  | .settled _ => .stl
  | .func .. => .fn
  | .variant => .var
  | _ => .other

def Src.cat (H : Hier) (Δ : Env) : Src → SrcCat
  | .val _ t => t.cat H Δ
  | .array _ => .arr
  | .dict _ _ => .dct
  | .ok _ | .err _ => .res
  | _ => .other

theorem cat_arrayLike {H Δ t} (h : Ty.isArrayLike t = true) : t.cat H Δ = .arrT := by
  cases t <;> simp [Ty.isArrayLike] at h <;> try rfl
  rename_i b; cases b <;> simp_all [Builtin.elem?, Ty.cat]
theorem cat_dictLike {H Δ t} (h : Ty.isDictLike t = true) : t.cat H Δ = .dctT := by
  cases t <;> simp [Ty.isDictLike] at h <;> try rfl
  rename_i b; cases b <;> simp_all [Ty.cat]
theorem cat_num {H Δ t} (h : Hier.isNumeric H t = true) : t.cat H Δ = .num := by
  cases t <;> simp [Hier.isNumeric, Ty.isNumber] at h
  · rename_i b; cases b <;> simp_all [Ty.cat]
  · simp [Ty.cat, h]
theorem cat_vec {H : Hier} {Δ : Env} {t : Ty} {i f : Builtin} (p : (i, f) ∈ vectorPairs) (h : t = .builtin i
    ∨ t = .builtin f) : t.cat H Δ = .vec i := by
  simp only [vectorPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at p
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h with rfl | rfl <;> rfl
theorem cat_txt {H Δ t} (h : Ty.isTextOrPath t = true) : t.cat H Δ = .txt := by
  cases t <;> simp [Ty.isTextOrPath] at h
  rename_i b; cases b <;> simp_all [Ty.cat]
theorem cat_cls {H Δ} {t : Ty} (h : t.classLike Δ = true) : t.cat H Δ = .cls := by
  cases t <;> simp only [Ty.classLike, Bool.false_eq_true] at h <;> simp [Ty.cat, Ty.classLike, h]
theorem cat_nom {H Δ} {t : Ty} (h : IsObject Δ t) (n : t.classLike Δ = false) : t.cat H Δ = .nom := by
  cases t <;> simp only [IsObject, Ty.classLike, Bool.true_eq_false] at h n <;> simp [Ty.cat, Ty.classLike, n]
theorem cat_fn {H Δ t} (h : Ty.isFunc t = true) : t.cat H Δ = .fn := by
  cases t <;> simp [Ty.isFunc] at h; rfl

/-- Which step, told by the categories. -/
inductive GroupStep where
  | arrays | arrayLike | dicts | dictLike | results | numbers | vectors | texts | classes | nominal
  | tasks | settled | funcs | variant

def GroupStep.sees (cs : List SrcCat) : GroupStep → Prop
  | .arrays => ∀ c ∈ cs, c = .arr
  | .arrayLike => .arrT ∈ cs ∧ .arr ∈ cs
  | .dicts => ∀ c ∈ cs, c = .dct
  | .dictLike => .dctT ∈ cs ∧ .dct ∈ cs
  | .results => ∀ c ∈ cs, c = .res
  | .numbers => ∀ c ∈ cs, c = .num
  | .vectors => ∃ i, ∀ c ∈ cs, c = .vec i
  | .texts => ∀ c ∈ cs, c = .txt
  | .classes => ∀ c ∈ cs, c = .cls
  | .nominal => (∀ c ∈ cs, c = .cls ∨ c = .nom) ∧ .nom ∈ cs
  | .tasks => ∀ c ∈ cs, c = .tsk
  | .settled => ∀ c ∈ cs, c = .stl
  | .funcs => ∀ c ∈ cs, c = .fn
  | .variant => .var ∈ cs

/-- No two steps see the same sources. `Variant` and a dictionary literal next
to what `arrayLike` and `dictLike` see are ruled out by the premises. -/
theorem GroupStep.one {cs : List SrcCat} (n : cs ≠ []) {a b : GroupStep} (ha : a.sees cs) (hb :
    b.sees cs)
    (nv : ∀ c, c = a ∨ c = b → c = GroupStep.arrayLike ∨ c = GroupStep.dictLike → .var ∈ cs → False)
    (nd : ∀ c, c = a ∨ c = b → c = GroupStep.arrayLike → SrcCat.dct ∈ cs → False) : a = b := by
  obtain ⟨c, m⟩ := List.exists_mem_of_ne_nil _ n
  cases a <;> cases b <;> first
    | rfl
    | (exfalso
       simp only [GroupStep.sees] at ha hb
       first
         | (have := ha _ m; have := hb _ m; simp_all; done)
         | (obtain ⟨i, ha⟩ := ha; have := ha _ m; have := hb _ m; simp_all; done)
         | (obtain ⟨i, hb⟩ := hb; have := ha _ m; have := hb _ m; simp_all; done)
         | (have := ha _ hb.1; simp_all; done)
         | (have := hb _ ha.1; simp_all; done)
         | (have := ha _ hb.2; simp_all; done)
         | (have := hb _ ha.2; simp_all; done)
         | (obtain ⟨i, ha⟩ := ha; have := ha _ hb.1; simp_all; done)
         | (obtain ⟨i, hb⟩ := hb; have := hb _ ha.1; simp_all; done)
         | (obtain ⟨i, ha⟩ := ha; have := ha _ hb.2; simp_all; done)
         | (obtain ⟨i, hb⟩ := hb; have := hb _ ha.2; simp_all; done)
         | (have := ha _ hb; simp_all; done)
         | (have := hb _ ha; simp_all; done)
         | (obtain ⟨i, ha⟩ := ha; have := ha _ hb; simp_all; done)
         | (obtain ⟨i, hb⟩ := hb; have := hb _ ha; simp_all; done)
         | (have := ha.1 _ hb.1; simp_all; done)
         | (have := hb.1 _ ha.1; simp_all; done)
         | (have := ha.1 _ hb; simp_all; done)
         | (have := hb.1 _ ha; simp_all; done)
         | exact nd _ (.inl rfl) rfl hb.2
         | exact nd _ (.inr rfl) rfl ha.2
         | exact nv _ (.inl rfl) (.inl rfl) hb
         | exact nv _ (.inr rfl) (.inl rfl) ha
         | exact nv _ (.inl rfl) (.inr rfl) hb
         | exact nv _ (.inr rfl) (.inr rfl) ha)

/-! ## Each step -/

/-- What a step other than `same` says, with `C` for the common type of a
smaller group. -/
def GroupIs (H : Hier) (Δ : Env) (C : List Src → Ty → Prop) (gs : List Src) (t : Ty) : GroupStep →
    Prop
  | .arrays => ∃ ess u, ess ≠ [] ∧ gs = ess.map .array ∧ C ess.flatten u ∧ t = .array u
  | .arrayLike => t.isArrayLike = true ∧ (∃ o, .val o t ∈ gs) ∧ (∃ es, .array es ∈ gs) ∧
      (∀ g ∈ gs, (∃ o, g = .val o t) ∨ ∃ es, g = .array es)
  | .dicts => ∃ (es : List (List Src × List Src)) (k v : Ty), es ≠ [] ∧ gs = es.map (fun e => .dict
      e.1 e.2) ∧
      C (es.map (·.1)).flatten k ∧ C (es.map (·.2)).flatten v ∧ t = .dict k v
  | .dictLike => t.isDictLike = true ∧ (∃ o, .val o t ∈ gs) ∧ (∃ ks vs, .dict ks vs ∈ gs) ∧
      (∀ g ∈ gs, (∃ o, g = .val o t) ∨ ∃ ks vs, g = .dict ks vs)
  | .results => ∃ a b, gs ≠ [] ∧ (∀ g ∈ gs, (∃ o a e, g = .val o (.result a e)) ∨ (∃ x, g = .ok x)
      ∨ ∃ x, g = .err x) ∧
      C (gs.filterMap (fun
        | .val _ (.result a _) => Option.some (.val {} a) | .ok x => Option.some x
        | _ => Option.none)) a ∧
      C (gs.filterMap (fun
        | .val _ (.result _ e) => Option.some (.val {} e) | .err x => Option.some x
        | _ => Option.none)) b ∧ t = .result a b
  | .numbers => ∃ ts, Src.types gs ts ∧ (∀ t ∈ ts, H.isNumeric t = true) ∧
      t = if .builtin .float ∈ ts then .builtin .float else .builtin .int
  | .vectors => ∃ ts i f, Src.types gs ts ∧ (i, f) ∈ vectorPairs ∧
      (∀ t ∈ ts, t = .builtin i ∨ t = .builtin f) ∧ t = .builtin f
  | .texts => ∃ ts, Src.types gs ts ∧ (∀ t ∈ ts, t.isTextOrPath = true) ∧ t = .builtin .string
  | .classes => ∃ ts, Src.types gs ts ∧ (∀ s ∈ ts, s.classLike Δ = true) ∧
      IsLeast (Sub H Δ) (fun u => u.isClass = true ∧ ∀ s ∈ ts, Sub H Δ s u) t
  | .nominal => ∃ ts, Src.types gs ts ∧ (∀ s ∈ ts, IsObject Δ s) ∧ (∃ s ∈ ts, s.classLike Δ = false) ∧
      IsLeast (Sub H Δ) (fun u => ∀ s ∈ ts, Sub H Δ s u) t
  | .tasks => ∃ (rs : List Ty) (u : Ty), Src.types gs (rs.map .task) ∧ C (rs.map (.val {})) u ∧ t =
      .task u
  | .settled => ∃ (rs : List Ty) (u : Ty), Src.types gs (rs.map .settled) ∧ C (rs.map (.val {})) u
      ∧ t = .settled u
  | .funcs => ∃ ts, Src.types gs ts ∧ (∀ s ∈ ts, s.isFunc = true) ∧ t ∈ ts ∧ ∀ s ∈ ts, Keeps H Δ s t
  | .variant => (∃ o, .val o .variant ∈ gs) ∧ t = .variant

theorem types_inj {gs : List Src} {ts us : List Ty} (h : Src.types gs ts) (h' : Src.types gs us) :
    ts = us := by
  have : ts.map Option.some = us.map Option.some := h.symm.trans h'
  exact List.map_inj_right (fun _ _ => Option.some.inj) |>.mp this

theorem typed_mem {gs : List Src} {ts : List Ty} (h : Src.types gs ts) {g : Src} (m : g ∈ gs) :
    ∃ o t, g = .val o t ∧ t ∈ ts := by
  have : g.ty? ∈ gs.map Src.ty? := List.mem_map.mpr ⟨g, m, rfl⟩
  rw [h] at this
  obtain ⟨t, mt, e⟩ := List.mem_map.mp this
  cases g <;> simp [Src.ty?] at e
  subst e; exact ⟨_, _, rfl, mt⟩

theorem mem_typed {gs : List Src} {ts : List Ty} (h : Src.types gs ts) {t : Ty} (m : t ∈ ts) :
    ∃ o, .val o t ∈ gs := by
  have : some t ∈ ts.map Option.some := List.mem_map.mpr ⟨t, m, rfl⟩
  rw [← h] at this
  obtain ⟨g, mg, e⟩ := List.mem_map.mp this
  cases g <;> simp [Src.ty?] at e
  subst e; exact ⟨_, mg⟩

theorem GroupIs.sees {H : Hier} {Δ : Env} {C : List Src → Ty → Prop} {gs : List Src} {t : Ty} {s :
    GroupStep}
    (h : GroupIs H Δ C gs t s) : s.sees (gs.map (Src.cat H Δ)) := by
  have typed {ts : List Ty} {c : SrcCat} (h : Src.types gs ts) (a : ∀ t ∈ ts, t.cat H Δ = c) :
      ∀ x ∈ gs.map (Src.cat H Δ), x = c := by
    simp only [List.mem_map]
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨o, t, rfl, mt⟩ := typed_mem h m
    exact a t mt
  cases s <;> simp only [GroupIs] at h
  case arrays => obtain ⟨ess, u, _, rfl, _⟩ := h; simp [GroupStep.sees, Src.cat]
  case arrayLike =>
    obtain ⟨c, ⟨o, m⟩, ⟨es, m'⟩, _⟩ := h
    exact ⟨List.mem_map.mpr ⟨_, m, cat_arrayLike c⟩, List.mem_map.mpr ⟨_, m', rfl⟩⟩
  case dicts =>
    obtain ⟨ess, u, v, _, rfl, _⟩ := h
    simp only [GroupStep.sees, List.map_map, List.mem_map]
    rintro _ ⟨e, _, rfl⟩; rfl
  case dictLike =>
    obtain ⟨c, ⟨o, m⟩, ⟨ks, vs, m'⟩, _⟩ := h
    exact ⟨List.mem_map.mpr ⟨_, m, cat_dictLike c⟩, List.mem_map.mpr ⟨_, m', rfl⟩⟩
  case results =>
    obtain ⟨a, b, _, k, _⟩ := h
    simp only [GroupStep.sees, List.mem_map]
    rintro _ ⟨g, m, rfl⟩
    rcases k g m with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  case numbers => obtain ⟨ts, h, a, _⟩ := h; exact typed h fun t m => cat_num (a t m)
  case vectors => obtain ⟨ts, i, f, h, p, a, _⟩ := h; exact ⟨i, typed h fun t m => cat_vec p (a t
      m)⟩
  case texts => obtain ⟨ts, h, a, _⟩ := h; exact typed h fun t m => cat_txt (a t m)
  case classes => obtain ⟨ts, h, a, _⟩ := h; exact typed h fun t m => cat_cls (a t m)
  case nominal =>
    obtain ⟨ts, h, a, ⟨s, m, n⟩, _⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨g, mg, rfl⟩
      obtain ⟨o, t, rfl, mt⟩ := typed_mem h mg
      cases c : t.classLike Δ
      · exact .inr (cat_nom (a t mt) c)
      · exact .inl (cat_cls c)
    · obtain ⟨o, mo⟩ := mem_typed h m
      exact List.mem_map.mpr ⟨_, mo, cat_nom (a s m) n⟩
  case tasks => obtain ⟨rs, u, h, _⟩ := h; exact typed h (by simp [Ty.cat])
  case settled => obtain ⟨rs, u, h, _⟩ := h; exact typed h (by simp [Ty.cat])
  case funcs => obtain ⟨ts, h, a, _⟩ := h; exact typed h fun t m => cat_fn (a t m)
  case variant => obtain ⟨⟨o, m⟩, _⟩ := h; exact List.mem_map.mpr ⟨_, m, rfl⟩

theorem GroupIs.one {H : Hier} {Δ : Env} {C C' : List Src → Ty → Prop} {gs : List Src} (n : gs ≠
    []) {t t' : Ty} {s s' : GroupStep}
    (h : GroupIs H Δ C gs t s) (h' : GroupIs H Δ C' gs t' s') : s = s' := by
  have nv {C t c} (h : GroupIs H Δ C gs t c) (l : c = .arrayLike ∨ c = .dictLike) : .var ∈ gs.map
      (Src.cat H Δ) → False := by
    intro m
    obtain ⟨g, m, e⟩ := List.mem_map.mp m
    rcases l with rfl | rfl
    · rcases h.2.2.2 g m with ⟨o, rfl⟩ | ⟨_, rfl⟩
      · have := cat_arrayLike (H := H) (Δ := Δ) h.1; cases this.symm.trans e
      · cases e
    · rcases h.2.2.2 g m with ⟨o, rfl⟩ | ⟨_, _, rfl⟩
      · have := cat_dictLike (H := H) (Δ := Δ) h.1; cases this.symm.trans e
      · cases e
  have nd {C t c} (h : GroupIs H Δ C gs t c) (l : c = .arrayLike) : .dct ∈ gs.map (Src.cat H Δ) →
      False := by
    intro m
    obtain ⟨g, m, e⟩ := List.mem_map.mp m
    subst l
    rcases h.2.2.2 g m with ⟨o, rfl⟩ | ⟨_, rfl⟩
    · have := cat_arrayLike (H := H) (Δ := Δ) h.1; cases this.symm.trans e
    · cases e
  refine GroupStep.one (by simpa using n) h.sees h'.sees ?_ ?_
  · rintro c (rfl | rfl) l
    · exact nv h l
    · exact nv h' l
  · rintro c (rfl | rfl) l
    · exact nd h l
    · exact nd h' l

/-- `same`, or one of the steps. Only `same` applies to sources of one type. -/
theorem inside_is {H : Hier} {Δ : Env} {gs : List Src} {t : Ty} (h : Inside H Δ gs t) :
    gs ≠ [] ∧ ((∀ g ∈ gs, g.ty? = some t) ∨ (¬ ∃ u, ∀ g ∈ gs, g.ty? = some u) ∧ ∃ s, GroupIs H Δ
        (Common H Δ) gs t s) := by
  have ne {ts : List Ty} (h : Src.types gs ts) (n : ¬ SameType ts) : gs ≠ [] := by
    rintro rfl
    cases ts with
    | nil => exact n ⟨.void, by simp⟩
    | cons => simp [Src.types] at h
  have ns {ts : List Ty} (h : Src.types gs ts) (n : ¬ SameType ts) : ¬ ∃ u, ∀ g ∈ gs, g.ty? = some
      u := by
    rintro ⟨u, a⟩
    refine n ⟨u, fun x mx => ?_⟩
    obtain ⟨o, m⟩ := mem_typed h mx
    have := a _ m; simp only [Src.ty?, Option.some.injEq] at this; exact this
  have inj {f : Ty → Ty} (hf : ∀ a b, f a = f b → a = b) {rs : List Ty} (n : ¬ SameType rs) : ¬
      SameType (rs.map f) := by
    rintro ⟨u, a⟩
    cases rs with
    | nil => exact n ⟨.void, by simp⟩
    | cons r rs =>
      refine n ⟨r, fun x mx => hf _ _ ?_⟩
      rw [a _ (List.mem_map.mpr ⟨x, mx, rfl⟩), a _ (List.mem_map.mpr ⟨r, .head _, rfl⟩)]
  cases h with
  | same n a => exact ⟨n, .inl a⟩
  | @arrays ess _ n c =>
    refine ⟨by simpa using n, .inr ⟨?_, .arrays, ess, _, n, rfl, c, rfl⟩⟩
    rintro ⟨u, a⟩
    obtain ⟨es, m⟩ := List.exists_mem_of_ne_nil _ n
    have := a (.array es) (List.mem_map.mpr ⟨es, m, rfl⟩); cases this
  | arrayLike c v l a =>
    refine ⟨List.ne_nil_of_mem v.choose_spec, .inr ⟨?_, .arrayLike, c, v, l, a⟩⟩
    rintro ⟨u, a⟩; have := a _ l.choose_spec; cases this
  | @dicts es _ _ n c d =>
    refine ⟨by simpa using n, .inr ⟨?_, .dicts, es, _, _, n, rfl, c, d, rfl⟩⟩
    rintro ⟨u, a⟩
    obtain ⟨e, m⟩ := List.exists_mem_of_ne_nil _ n
    have := a (.dict e.1 e.2) (List.mem_map.mpr ⟨e, m, rfl⟩); cases this
  | dictLike c v l a =>
    refine ⟨List.ne_nil_of_mem v.choose_spec, .inr ⟨?_, .dictLike, c, v, l, a⟩⟩
    rintro ⟨u, a⟩; have := a _ l.choose_spec.choose_spec; cases this
  | results n a e f c d =>
    subst e; subst f
    have m : gs ≠ [] := by rintro rfl; exact n ⟨[], rfl, .void, by simp⟩
    refine ⟨m, .inr ⟨?_, .results, _, _, m, a, c, d, rfl⟩⟩
    rintro ⟨t, a⟩
    refine n ⟨List.replicate gs.length t, ?_, t, by simp⟩
    simp only [Src.types, List.map_replicate]
    exact List.eq_replicate_iff.mpr ⟨by simp, by simpa using a⟩
  | numbers h n a => exact ⟨ne h n, .inr ⟨ns h n, .numbers, _, h, a, rfl⟩⟩
  | vectors h n p a => exact ⟨ne h n, .inr ⟨ns h n, .vectors, _, _, _, h, p, a, rfl⟩⟩
  | texts h n a => exact ⟨ne h n, .inr ⟨ns h n, .texts, _, h, a, rfl⟩⟩
  | classes h n a l => exact ⟨ne h n, .inr ⟨ns h n, .classes, _, h, a, l⟩⟩
  | nominal h n a b l => exact ⟨ne h n, .inr ⟨ns h n, .nominal, _, h, a, b, l⟩⟩
  | tasks h n c _ => exact ⟨ne h (inj (by simp) n), .inr ⟨ns h (inj (by simp) n), .tasks, _, _, h,
      c, rfl⟩⟩
  | settled h n c _ => exact ⟨ne h (inj (by simp) n), .inr ⟨ns h (inj (by simp) n), .settled, _, _,
      h, c, rfl⟩⟩
  | funcs h n a m k => exact ⟨ne h n, .inr ⟨ns h n, .funcs, _, h, a, m, k⟩⟩
  | variant v w =>
    refine ⟨List.ne_nil_of_mem v.choose_spec, .inr ⟨?_, .variant, v, rfl⟩⟩
    rintro ⟨u, a⟩
    obtain ⟨o, m⟩ := v
    obtain ⟨g, mg, n⟩ := w
    have e := a _ m
    have e' := a _ mg
    cases g <;> simp [Src.ty?] at e e'
    subst e; subst e'; exact n _ rfl

/-! ## All steps together -/

theorem shaped_peel {H : Hier} {Δ : Env} {g : Src} (w : ShapedSrc H Δ g) : ∀ u, g.peel.2 = some u →
    ShapedSrc H Δ u := by
  have ty : ∀ t : Ty, (t ≠ .void → ShapedTy H Δ t) → t.peel.2 ≠ .void → ShapedTy H Δ t.peel.2 := by
    intro t
    induction t using TyN.peel.induct with
    | case1 t ih =>
      intro w n
      simp only [TyN.peel] at n ⊢
      have := w (by simp)
      cases this with | option w => exact ih (fun _ => w) n
    | case2 t h => intro w n; rw [TyN.peel] at n ⊢ <;> first | exact h | exact w n
  induction w with
  | val w => rintro u ⟨⟩; exact .val (ty _ w)
  | none => rintro u ⟨⟩
  | some _ ih => exact ih
  | array w => rintro u ⟨⟩; exact .array w
  | dict w w' => rintro u ⟨⟩; exact .dict w w'
  | ok w => rintro u ⟨⟩; exact .ok w
  | err w => rintro u ⟨⟩; exact .err w

theorem options_inj {n : Nat} {s t : Ty} (h : Ty.options n s = Ty.options n t) : s = t := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [Ty.options, TyN.option.injEq] at h; exact ih h

/-- One step gives one type, when smaller groups have one. -/
theorem GroupIs.unique {H : Hier} (wf : Shaped H) {Δ : Env} {C : List Src → Ty → Prop} {gs : List
    Src} {t t' : Ty} {s : GroupStep}
    (ne : gs ≠ []) (w : ∀ g ∈ gs, ShapedSrc H Δ g)
    (hC : ∀ {gs t t'}, (∀ g ∈ gs, ShapedSrc H Δ g) → C gs t → Common H Δ gs t' → t = t')
    (h : GroupIs H Δ C gs t s) (h' : GroupIs H Δ (Common H Δ) gs t' s) : t = t' := by
  have tyw {ts : List Ty} (h : Src.types gs ts) {t} (m : t ∈ ts) (n : t ≠ .void) : ShapedTy H Δ t
      := by
    obtain ⟨o, m⟩ := mem_typed h m
    cases w _ m with | val w => exact w n
  cases s <;> simp only [GroupIs] at h h'
  case arrays =>
    obtain ⟨ess, u, _, rfl, c, rfl⟩ := h
    obtain ⟨ess', u', _, e, c', rfl⟩ := h'
    have : ess = ess' := (List.map_inj_right (by simp)).mp e
    subst this
    rw [hC (fun g m => ?_) c c']
    obtain ⟨es, me, mg⟩ := List.mem_flatten.mp m
    cases w _ (List.mem_map.mpr ⟨es, me, rfl⟩) with | array w => exact w g mg
  case arrayLike =>
    obtain ⟨_, ⟨o, m⟩, _⟩ := h
    rcases h'.2.2.2 _ m with ⟨_, e⟩ | ⟨_, e⟩
    · cases e; rfl
    · cases e
  case dicts =>
    obtain ⟨ess, u, v, _, rfl, c, d, rfl⟩ := h
    obtain ⟨ess', u', v', _, e, c', d', rfl⟩ := h'
    have : ess = ess' := (List.map_inj_right (by simp [Prod.ext_iff])).mp e
    subst this
    rw [hC (fun g m => ?_) c c', hC (fun g m => ?_) d d']
    all_goals
      simp only [List.mem_flatten, List.mem_map] at m
      obtain ⟨_, ⟨e, me, rfl⟩, mg⟩ := m
      cases w _ (List.mem_map.mpr ⟨e, me, rfl⟩) with
      | dict w₁ w₂ => first | exact w₁ g mg | exact w₂ g mg
  case dictLike =>
    obtain ⟨_, ⟨o, m⟩, _⟩ := h
    rcases h'.2.2.2 _ m with ⟨_, e⟩ | ⟨_, _, e⟩
    · cases e; rfl
    · cases e
  case results =>
    obtain ⟨a, b, _, k, c, d, rfl⟩ := h
    obtain ⟨a', b', _, _, c', d', rfl⟩ := h'
    rw [hC (fun g m => ?_) c c', hC (fun g m => ?_) d d']
    all_goals
      obtain ⟨g', m', e⟩ := List.mem_filterMap.mp m
      have w := w _ m'
      rcases k g' m' with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp only [Option.some.injEq, reduceCtorEq] at e <;> subst e
      · cases w with
        | val w =>
          cases w (by simp)
          exact .val fun _ => by assumption
      · cases w; assumption
  case numbers => obtain ⟨ts, h, _, rfl⟩ := h; obtain ⟨us, h', _, rfl⟩ := h'; rw [types_inj h h']
  case vectors =>
    obtain ⟨ts, i, f, h, p, a, rfl⟩ := h
    obtain ⟨us, i', f', h', p', a', rfl⟩ := h'
    cases types_inj h h'
    obtain ⟨g, m⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨o, t, rfl, mt⟩ := typed_mem h m
    have e := (cat_vec (H := H) (Δ := Δ) p (a t mt)).symm.trans (cat_vec p' (a' t mt))
    simp only [SrcCat.vec.injEq] at e
    subst e
    simp only [vectorPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at p p'
    rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  case texts => obtain ⟨ts, h, _, rfl⟩ := h; obtain ⟨us, h', _, rfl⟩ := h'; rfl
  case classes =>
    obtain ⟨ts, h, _, l⟩ := h; obtain ⟨us, h', _, l'⟩ := h'
    cases types_inj h h'
    exact IsLeast.unique (fun a b => a.antisymm wf b) l l'
  case nominal =>
    obtain ⟨ts, h, _, _, l⟩ := h; obtain ⟨us, h', _, _, l'⟩ := h'
    cases types_inj h h'
    exact IsLeast.unique (fun a b => a.antisymm wf b) l l'
  case tasks =>
    obtain ⟨rs, u, h, c, rfl⟩ := h; obtain ⟨rs', u', h', c', rfl⟩ := h'
    have : rs = rs' := (List.map_inj_right (by simp)).mp (types_inj h h')
    subst this
    rw [hC (fun g m => ?_) c c']
    obtain ⟨r, mr, rfl⟩ := List.mem_map.mp m
    cases tyw h (List.mem_map.mpr ⟨r, mr, rfl⟩) (by simp) with | task w => exact .val w
  case settled =>
    obtain ⟨rs, u, h, c, rfl⟩ := h; obtain ⟨rs', u', h', c', rfl⟩ := h'
    have : rs = rs' := (List.map_inj_right (by simp)).mp (types_inj h h')
    subst this
    rw [hC (fun g m => ?_) c c']
    obtain ⟨r, mr, rfl⟩ := List.mem_map.mp m
    cases tyw h (List.mem_map.mpr ⟨r, mr, rfl⟩) (by simp) with | settled w => exact .val w
  case funcs =>
    obtain ⟨ts, h, a, m, k⟩ := h; obtain ⟨us, h', _, m', k'⟩ := h'
    cases types_inj h h'
    have nv {t} (m : t ∈ ts) : t ≠ .void := by rintro rfl; have := a _ m; simp [Ty.isFunc] at this
    exact (k' _ m).antisymm wf (tyw h m (nv m)) (tyw h m' (nv m')) (k _ m')
  case variant => rw [h.2, h'.2]

/-- Antisymmetry of `≤` and `⊑` decides steps 4 and 5. The other steps follow
from the sources alone. -/
theorem Common.unique {H : Hier} (wf : Shaped H) {Δ : Env} {gs : List Src} {t : Ty} (h : Common H Δ
    gs t) :
    (∀ g ∈ gs, ShapedSrc H Δ g) → ∀ t', Common H Δ gs t' → t = t' := by
  let U : List Src → Ty → Prop := fun gs t => (∀ g ∈ gs, ShapedSrc H Δ g) → ∀ t', Common H Δ gs t'
      → t = t'
  let C : List Src → Ty → Prop := fun gs t => Common H Δ gs t ∧ U gs t
  let J : List Src → Ty → Prop := fun gs t =>
    (∀ g ∈ gs, ShapedSrc H Δ g) → ∀ t', Inside H Δ gs t' → t = t'
  have go {gs t} (h : Inside H Δ gs t) (k : (¬ ∃ u, ∀ g ∈ gs, g.ty? = some u) → ∃ s, GroupIs H Δ C
      gs t s) : J gs t := by
    intro w t' h'
    obtain ⟨n, a⟩ := inside_is h
    obtain ⟨_, a'⟩ := inside_is h'
    obtain ⟨g, m⟩ := List.exists_mem_of_ne_nil _ n
    rcases a with a | ⟨a, _⟩ <;> rcases a' with a' | ⟨a', s', i'⟩
    · exact Option.some.inj ((a g m).symm.trans (a' g m))
    · exact absurd ⟨_, a⟩ a'
    · exact absurd ⟨_, a'⟩ a
    · obtain ⟨s, i⟩ := k a
      cases i.one n i'
      exact i.unique wf n w (fun w c c' => c.2 w _ c') i'
  have key : U gs t := by
    refine Common.rec (motive_1 := fun _ _ _ => True) (motive_2 := fun gs t _ => U gs t)
      (motive_3 := fun gs t _ => J gs t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals try (intros; trivial)
    · intro gs u n le ex i _ ih _ w t' h'
      cases h' with
      | @mk _ u' n' le' ex' i' _ =>
        obtain ⟨g, m, e⟩ := ex
        obtain ⟨g', m', e'⟩ := ex'
        have : n = n' := Nat.le_antisymm (e ▸ le' g m) (e' ▸ le g' m')
        subst this
        rw [ih (fun x mx => ?_) _ i']
        obtain ⟨y, my, ey⟩ := List.mem_filterMap.mp mx
        exact shaped_peel (w y my) x ey
    · intro gs t n a; exact go (.same n a) fun k => absurd ⟨_, a⟩ k
    · intro ess t n c ih; exact go (.arrays n c) fun _ => ⟨.arrays, _, _, n, rfl, ⟨c, ih⟩, rfl⟩
    · intro gs t c v l a; exact go (.arrayLike c v l a) fun _ => ⟨.arrayLike, c, v, l, a⟩
    · intro es k v n c d ih ih'
      exact go (.dicts n c d) fun _ => ⟨.dicts, _, _, _, n, rfl, ⟨c, ih⟩, ⟨d, ih'⟩, rfl⟩
    · intro gs t c v l a; exact go (.dictLike c v l a) fun _ => ⟨.dictLike, c, v, l, a⟩
    · intro gs oks errs a b n k e f c d ih ih'
      have i := Inside.results n k e f c d
      subst e; subst f
      exact go i fun _ => ⟨.results, _, _, (inside_is i).1, k, ⟨c, ih⟩, ⟨d, ih'⟩, rfl⟩
    · intro gs ts h n a; exact go (.numbers h n a) fun _ => ⟨.numbers, _, h, a, rfl⟩
    · intro gs ts i f h n p a; exact go (.vectors h n p a) fun _ => ⟨.vectors, _, _, _, h, p, a, rfl⟩
    · intro gs ts h n a; exact go (.texts h n a) fun _ => ⟨.texts, _, h, a, rfl⟩
    · intro gs ts t h n a l; exact go (.classes h n a l) fun _ => ⟨.classes, _, h, a, l⟩
    · intro gs ts t h n a b l; exact go (.nominal h n a b l) fun _ => ⟨.nominal, _, h, a, b, l⟩
    · intro gs rs t h n c k ih; exact go (.tasks h n c k) fun _ => ⟨.tasks, _, _, h, ⟨c, ih⟩, rfl⟩
    · intro gs rs t h n c k ih; exact go (.settled h n c k) fun _ => ⟨.settled, _, _, h, ⟨c, ih⟩, rfl⟩
    · intro gs ts t h n a m k; exact go (.funcs h n a m k) fun _ => ⟨.funcs, _, h, a, m, k⟩
    · intro gs v w; exact go (.variant v w) fun _ => ⟨.variant, v, rfl⟩
  exact key

/-! ## The root of a common scene (02:170) -/

/-- What is below `Node` counts as a class: no interface is, and no scene. -/
theorem below_node {H : Hier} (wf : Shaped H) {Δ : Env} (node : H.nodeId ≠ H.objectId)
    (apart : ¬ Sub H Δ H.scene H.node) {s : Ty} (h : Sub H Δ s H.node) : s.classLike Δ = true := by
  have no {i as} : ¬ Sub H Δ (.iface i as) H.node := fun h => by
    have := above_iface wf _ ⟨_, _, rfl⟩ h
    simp only [Hier.object, TyN.cls.injEq, ClassRef.engine.injEq, and_true] at this
    exact node this
  cases s with
  | cls => rfl
  | iface => exact absurd h no
  | packedScene t =>
    rcases h.first with e | ⟨_, u, h⟩ | ⟨_, _, _, e, _⟩
    · cases e
    · cases u; exact absurd h apart
    · cases e
  | param p =>
    rcases h.first with e | ⟨_, u, h⟩ | ⟨_, _, e, _⟩
    · cases e
    · cases u with
      | @param _ b u e m =>
        cases u with
        | cls a => simp only [Ty.classLike, e, Option.any_some, List.any_eq_true]; exact ⟨_, m, rfl⟩
        | iface a => exact absurd h no
    · cases e
  | _ => rcases h.head with e | e <;> first | cases e | exact e.elim

/-- The common type of legal scenes is a legal scene, so no step has to look at
its root. In an interface's step there is no scene at all: a source with a legal
root counts as a class. -/
theorem Inside.root {H : Hier} (wf : Shaped H) {Δ : Env} (node : H.nodeId ≠ H.objectId)
    (apart : ¬ Sub H Δ H.scene H.node) {gs : List Src} {t : Ty} (h : Inside H Δ gs t)
    (legal : ∀ o s, .val o s ∈ gs → RootOk H Δ s) : RootOk H Δ t := by
  cases t with
  | packedScene r =>
    have roots {ts : List Ty} (ty : Src.types gs ts) (up : ∀ s ∈ ts, Sub H Δ s (.packedScene r)) :
        ∀ s ∈ ts, ∃ q, s = .packedScene q ∧ Sub H Δ q H.node := fun s m => by
      obtain ⟨q, rfl, _⟩ := below_scene (up s m) r rfl
      obtain ⟨o, mo⟩ := mem_typed ty m
      exact ⟨q, rfl, legal o _ mo⟩
    generalize hr : (TyN.packedScene r : Ty) = t at h
    cases h with
    | same n a =>
      obtain ⟨g, m⟩ := List.exists_mem_of_ne_nil _ n
      have e := a g m
      cases g <;> simp [Src.ty?] at e
      subst e; subst hr
      exact legal _ _ m
    | arrayLike c | dictLike c => subst hr; cases c
    | numbers => split at hr <;> cases hr
    | classes ty _ _ l =>
      subst hr
      have := l.2 (.packedScene H.node) ⟨rfl, fun s m => by
        obtain ⟨q, rfl, k⟩ := roots ty l.1.2 s m
        exact .scene k⟩
      obtain ⟨_, e, k⟩ := below_scene this _ rfl
      cases e; exact k
    | nominal ty _ _ n l =>
      subst hr
      obtain ⟨s, m, c⟩ := n
      obtain ⟨q, rfl, k⟩ := roots ty l.1 s m
      have := below_node wf node apart k
      simp [Ty.classLike, this] at c
    | funcs _ _ a m => subst hr; have := a _ m; cases this
    | _ => cases hr
  | _ => trivial

end Types
