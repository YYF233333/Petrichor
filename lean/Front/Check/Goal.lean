import Front.Check.Conv
import Front.Check.Shape
import Front.Proof.Common
import Types.Dec.Common
import Types.Proof.Dec.Common
import Types.Proof.Dec.Shape

/-
How a value that waits becomes one of a type (§3.2.1), and which type it gets where nobody
wants one (§3.2.3).

- `Build s t`: how a `t` is made of an `s`. `fit` finds it and reports each part that does
  not fit, at that part; `Build.run` writes it. Whoever has one can only write it for the
  parts of an `s`, so the code is of the type that was found.
- `together`: the type that the sources have in common, as the type layer decides it.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-! ## How it becomes a value of a type -/

/-- What an array literal becomes, and what that wants of its items. -/
inductive ArrayFor : Ty → Ty → Type where
  | array {t : Ty} : ArrayFor (.array t) t
  | packed {b c : Builtin} (h : b.elem? = some c) : ArrayFor (.builtin b) (.builtin c)
  | bare : ArrayFor (.builtin .bareArray) .variant

inductive DictFor : Ty → Ty → Ty → Type where
  | dict {k v : Ty} : DictFor (.dict k v) k v
  | bare : DictFor (.builtin .bareDict) .variant .variant

mutual

inductive Build : Shape → Ty → Type where
  | val {n : UInt32} {s : View} {o : Origin} {t : Ty} (h : How s.ty t) : Build (.val n s o) t
  | none {n : UInt32} {t : Ty} : Build (.none n) (.option t)
  | nil {n : UInt32} : Build (.none n) .variant
  | some {n : UInt32} {s : Shape} {t : Ty} (b : Build s t) : Build (.some n s) (.option t)
  | ok {n : UInt32} {s : Shape} {a e : Ty} (b : Build s a) : Build (.ok n s) (.result a e)
  | err {n : UInt32} {s : Shape} {a e : Ty} (b : Build s e) : Build (.err n s) (.result a e)
  | array {n : UInt32} {es : List Shape} {t e : Ty} (f : ArrayFor t e) (bs : BuildAll es e) : Build (.array n es) t
  | dict {n : UInt32} {ks vs : List Shape} {t k v : Ty} (f : DictFor t k v) (bs : BuildAll ks k) (cs : BuildAll vs v) :
      Build (.dict n ks vs) t
  /-- Its shape is inside the layers of `Option`, which go around it (§3.2.1). -/
  | wrap {s : Shape} {t : Ty} (b : Build s t) : Build s (.option t)
  /-- First what it is by itself, and that converted: a new array for a `Variant`. -/
  | then_ {s : Shape} {u t : Ty} (b : Build s u) (h : How u t) : Build s t
  /-- What is inside brings its `Some` with it: each arm of `Some(a if c else b)` is a `Some`. -/
  | lifted {n : UInt32} {s : Shape} {t : Ty} (b : Build s t) : Build (.some n s) t
  | cond {n : UInt32} {x y : Shape} {t : Ty} (a : Build x t) (b : Build y t) : Build (.cond n x y) t

inductive BuildAll : List Shape → Ty → Type where
  | nil {t : Ty} : BuildAll [] t
  | cons {s : Shape} {ss : List Shape} {t : Ty} (b : Build s t) (bs : BuildAll ss t) : BuildAll (s :: ss) t

end

/-! ## Finding it -/

/-- Both, each with its own errors. -/
@[inline] def _root_.Out.Judge.both {σ α β : Type} [Info σ] (j : Judge σ α) (k : Judge σ β) : Judge σ (α × β) where
  run v s := match j.run v s, k.run v s with
    | (.ok a, ds), (.ok b, es) => (.ok (a, b), ds ++ es)
    | (.error r, ds), (_, es) | (.ok _, ds), (.error r, es) => (.error r, ds ++ es)
  known {v w s t c} m l h := by
    have hj := @j.known v w s t
    have hk := @k.known v w s t
    rcases e : j.run v s with ⟨a | a, ds⟩ <;> rcases f : k.run v s with ⟨b | b, es⟩ <;> simp only [e, f] at h hj hk
    · cases h
    · cases h
    · cases h
    · rcases e' : j.run w t with ⟨a' | a', ds'⟩ <;> rcases f' : k.run w t with ⟨b' | b', es'⟩ <;> simp only [e', f'] at hj hk ⊢
      · simpa using hj m l rfl
      · simpa using hj m l rfl
      · simpa using hk m l rfl
      · have := hj m l rfl
        have := hk m l rfl
        simp_all
  quiet {v w s t} m l := by
    have q := (j.quiet m l).append (k.quiet m l)
    rcases e : j.run v s with ⟨a | a, ds⟩ <;> rcases f : k.run v s with ⟨b | b, es⟩ <;>
      rcases e' : j.run w t with ⟨a' | a', ds'⟩ <;> rcases f' : k.run w t with ⟨b' | b', es'⟩ <;>
      simpa only [e, f, e', f'] using q

/-- Where the code is, for the places of errors. -/
structure Where where
  piece : Piece
  Δ     : Env := []

def Where.at_ (w : Where) (n : UInt32) : Place := ⟨w.piece, .node n⟩

/-- The source has a form that the type layer decides on. -/
def shapedSrc (H : Hier) (Δ : Env) : Src → Bool
  | .val _ t => t == .void || shapedTy H Δ t
  | .none => true
  | .some g | .ok g | .err g => shapedSrc H Δ g
  | .array es => es.attach.all fun ⟨e, _⟩ => shapedSrc H Δ e
  | .dict ks vs => (ks.attach.all fun ⟨e, _⟩ => shapedSrc H Δ e) && vs.attach.all fun ⟨e, _⟩ => shapedSrc H Δ e

theorem shapedSrc_sound {H : Hier} {Δ : Env} : ∀ {g : Src}, shapedSrc H Δ g = true → ShapedSrc H Δ g
  | .val _ t, h => .val fun n => (shapedTy_iff ..).mp (by simpa [shapedSrc, n] using h)
  | .none, _ => .none
  | .some g, h => .some (shapedSrc_sound (by simpa [shapedSrc] using h))
  | .ok g, h => .ok (shapedSrc_sound (by simpa [shapedSrc] using h))
  | .err g, h => .err (shapedSrc_sound (by simpa [shapedSrc] using h))
  | .array es, h => .array fun e m => shapedSrc_sound (by simp only [shapedSrc, List.all_eq_true] at h; exact h ⟨e, m⟩ (List.mem_attach ..))
  | .dict ks vs, h => by
    simp only [shapedSrc, Bool.and_eq_true, List.all_eq_true] at h
    exact .dict (fun e m => shapedSrc_sound (h.1 ⟨e, m⟩ (List.mem_attach ..))) fun e m => shapedSrc_sound (h.2 ⟨e, m⟩ (List.mem_attach ..))

/-- `common`, where the type layer has decided it: on types that a project can have. Others
come from no checked code. -/
def commonIn (Δ : Env) (gs : List Src) (v : DeclView) : Option Ty :=
  if shapedEnv v.hier Δ && gs.all (shapedSrc v.hier Δ) then common v.hier Δ gs else none

theorem fitReads_header {own : DeclId → Bool} {Δ : Env} : ∀ t : Ty, ∀ i ∈ Front.fitReads own Δ t, Front.IsHeader i
  | .option t, i, m | .array t, i, m | .task t, i, m | .settled t, i, m => fitReads_header t i (by simpa only [Front.fitReads] using m)
  | .dict a b, i, m | .result a b, i, m => by
    simp only [Front.fitReads, List.mem_append] at m
    exact m.elim (fitReads_header a i) (fitReads_header b i)
  | .void, i, m | .variant, i, m | .builtin _, i, m | .cls .., i, m | .iface .., i, m | .struct_ .., i, m | .enum_ .., i, m
  | .packedScene _, i, m | .func .., i, m | .signal .., i, m | .record .., i, m | .param _, i, m => by
    simp only [Front.fitReads, List.mem_append] at m
    exact m.elim (Front.lows_header _ _ _ _ i) (Front.lows_header _ _ _ _ i)

mutual

theorem srcReads_header {own : DeclId → Bool} {Δ : Env} : ∀ g : Src, ∀ i ∈ Front.srcReads own Δ g, Front.IsHeader i
  | .val _ t, i, m => fitReads_header t i (by simpa only [Front.srcReads] using m)
  | .none, _, m => by simp [Front.srcReads] at m
  | .some g, i, m | .ok g, i, m | .err g, i, m => srcReads_header g i (by simpa only [Front.srcReads] using m)
  | .array es, i, m => srcsReads_header es i (by simpa only [Front.srcReads] using m)
  | .dict ks vs, i, m => by
    simp only [Front.srcReads, List.mem_append] at m
    exact m.elim (srcsReads_header ks i) (srcsReads_header vs i)

theorem srcsReads_header {own : DeclId → Bool} {Δ : Env} : ∀ gs : List Src, ∀ i ∈ Front.srcsReads own Δ gs, Front.IsHeader i
  | [], _, m => by simp [Front.srcsReads] at m
  | g :: gs, i, m => by
    simp only [Front.srcsReads, List.mem_append] at m
    exact m.elim (srcReads_header g i) (srcsReads_header gs i)

end

/-- The form of a type rests on facts alone. -/
theorem shapedTy_same {v w : DeclView} (f : v.fact = w.fact) (Δ : Env) (t : Ty) : shapedTy v.hier Δ t = shapedTy w.hier Δ t :=
  Bool.eq_iff_iff.mpr <| by
    rw [shapedTy_iff, shapedTy_iff]
    exact ⟨Front.shape_same f, Front.shape_same f.symm⟩

theorem shapedSrc_same {v w : DeclView} (f : v.fact = w.fact) (Δ : Env) : ∀ g : Src, shapedSrc v.hier Δ g = shapedSrc w.hier Δ g
  | .val _ t => by simp only [shapedSrc, shapedTy_same f]
  | .none => by simp only [shapedSrc]
  | .some g | .ok g | .err g => by simp only [shapedSrc]; exact shapedSrc_same f Δ g
  | .array es => by
    simp only [shapedSrc]
    congr 1
    funext ⟨e, m⟩
    exact shapedSrc_same f Δ e
  | .dict ks vs => by
    simp only [shapedSrc]
    congr 2 <;> (funext ⟨e, m⟩; exact shapedSrc_same f Δ e)

theorem shapedEnv_same {v w : DeclView} (f : v.fact = w.fact) (Δ : Env) : shapedEnv v.hier Δ = shapedEnv w.hier Δ := by
  simp only [shapedEnv, shapedTy_same f]

theorem common_reads (Δ : Env) (gs : List Src) : ReadsOnly (Front.commonReads Δ gs) (commonIn Δ gs) where
  firm v i m := by rcases srcsReads_header gs i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl
  same {v w} h o := by
    have own : (fun d => (v.decl? d).isSome) = fun d => (w.decl? d).isSome := funext fun d => by simp only [Front.decl_same h.facts]
    refine ⟨by simp only [Front.commonReads, own], ?_⟩
    unfold commonIn
    rw [shapedEnv_same h.facts, show gs.all (shapedSrc v.hier Δ) = gs.all (shapedSrc w.hier Δ) from
      congrArg gs.all (funext (shapedSrc_same h.facts Δ))]
    split
    · rename_i c
      simp only [Bool.and_eq_true, List.all_eq_true] at c
      have we := (shapedEnv_iff ..).mp c.1
      have ws := fun g m => shapedSrc_sound (c.2 g m)
      have ve := (shapedEnv_iff ..).mp ((shapedEnv_same h.facts Δ).trans c.1)
      have vs := fun g m => shapedSrc_sound ((shapedSrc_same h.facts Δ g).trans (c.2 g m))
      ext t
      rw [common_iff h.shaped.1 Δ gs t ve vs, common_iff h.shaped.2 Δ gs t we ws]
      exact Front.common_same h o
    · rfl

/-- The type that all sources have in common (§3.2.3); `none` if there is none. It rests on
the headers of the classes in them. Most groups are of one type, and need no question. -/
def commonOf (Δ : Env) (ss : List Shape) : Judge St (Option Ty) :=
  match oneType (Shape.allSrcs ss) with
  | some t => pure (some t)
  | none => .rests (Front.commonReads Δ (Shape.allSrcs ss)) (commonIn Δ (Shape.allSrcs ss)) (common_reads Δ _)
where
  oneType : List Src → Option Ty
    | .val _ t :: gs => if gs.all fun g => match g with | .val _ u => u == t | _ => false then some t else none
    | _ => none

mutual

/-- Every part has a value; a call of a function that gives nothing has none (§3.1.1). -/
def valued (w : Where) : Shape → Judge St Unit
  | .val n t _ => if t = .void then .refuse .noValue (w.at_ n) else pure ()
  | .none _ => pure ()
  | .some _ s | .ok _ s | .err _ s => valued w s
  | .array _ es => valuedAll w es
  | .dict _ ks vs => do let _ ← .both (valuedAll w ks) (valuedAll w vs)
  | .cond _ a b => do let _ ← .both (valued w a) (valued w b)

def valuedAll (w : Where) : List Shape → Judge St Unit
  | [] => pure ()
  | s :: ss => do let _ ← .both (valued w s) (valuedAll w ss)

end

/-- The type of `ss` together, or the error at the node `n`. -/
def together (w : Where) (n : UInt32) (ss : List Shape) : Judge St Ty := do
  valuedAll w ss
  match ← commonOf w.Δ ss with
  | some t => return t
  | none =>
    -- Nothing disagrees, so there is too little to tell: `[]`, `[None]`, `Ok(1)`.
    if (Shape.outlines ss).isSome then .refuse .untyped (w.at_ n)
    else .refuse (.noCommonType (Shape.allTypes ss).eraseDups) (w.at_ n)

/-- `n` layers around a type. -/
def layers : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => .option (layers n t)

def How.layers {t : Ty} : (n : Nat) → How t (Check.layers n t)
  | 0 => .same
  | n + 1 => .wrap (How.layers n)

mutual

/-- How `s` becomes a `t`. Where a part does not, the error stands at that part, and each has
its own. -/
def fit (w : Where) : (s : Shape) → (t : Ty) → Judge St (Build s t)
  | .val n s o, t => do
    if s = .void then .refuse .noValue (w.at_ n)
    match ← convert { origin := o, at_ := w.at_ n, Δ := w.Δ, is := s.ty, wants := t } s.ty t with
    | some h => return .val h
    | none => .refuse (.mismatch s.ty t) (w.at_ n)
  | .none _, .option _ => pure .none
  | .none _, .variant => pure .nil
  -- Alone it has no type that could become this one.
  | .none n, _ => .refuse .untyped (w.at_ n)
  | .cond _ a b, t => do
    let (a, b) ← .both (fit w a t) (fit w b t)
    return .cond a b
  | .some _ s, .option t => return .some (← fit w s t)
  -- It gets its type alone, and that converts.
  | .some n s, t => return .lifted (← lone w n 1 s t)
  | .ok _ s, .result a _ => return .ok (← fit w s a)
  | .err _ s, .result _ e => return .err (← fit w s e)
  | .ok n s, .option t => return .wrap (← fit w (.ok n s) t)
  | .err n s, .option t => return .wrap (← fit w (.err n s) t)
  | .ok n s, t => .refuse (.mismatch (.result (s.types.headD .void) .void) t) (w.at_ n)
  | .err n s, t => .refuse (.mismatch (.result .void (s.types.headD .void)) t) (w.at_ n)
  | .array n es, .option t => return .wrap (← fit w (.array n es) t)
  | .array _ es, .array t => return .array .array (← fitAll w es t)
  | .array _ es, .builtin .bareArray => return .array .bare (← fitAll w es .variant)
  | .array _ es, .variant => return .then_ (.array .bare (← fitAll w es .variant)) (.row (Library.variant_of · _))
  | .array n es, .builtin b =>
    match e : b.elem? with
    | some c => do return .array (.packed e) (← fitAll w es (.builtin c))
    | none => alone n (.array n es) (.builtin b)
  | .array n es, t => alone n (.array n es) t
  | .dict n ks vs, .option t => return .wrap (← fit w (.dict n ks vs) t)
  | .dict _ ks vs, .dict k v => do
    let (ks, vs) ← .both (fitAll w ks k) (fitAll w vs v)
    return .dict .dict ks vs
  | .dict _ ks vs, .builtin .bareDict => do
    let (ks, vs) ← .both (fitAll w ks .variant) (fitAll w vs .variant)
    return .dict .bare ks vs
  | .dict _ ks vs, .variant => do
    let (ks, vs) ← .both (fitAll w ks .variant) (fitAll w vs .variant)
    return .then_ (.dict .bare ks vs) (.row (Library.variant_of · _))
  | .dict n ks vs, t => alone n (.dict n ks vs) t
termination_by s t => (sizeOf s, 0, sizeOf t)
where
  /-- It has no place in a `t`, so it needs a type of its own, which then does not convert:
  an array or a dictionary goes to no other form of type. -/
  alone (n : UInt32) (s : Shape) (t : Ty) : Judge St (Build s t) := do
    let u ← together w n [s]
    .refuse (.mismatch u t) (w.at_ n)

/-- How `s` with `k` calls of `Some` around it, the outermost at the node `n`, becomes a `t`
that has no layer for them. -/
def lone (w : Where) (n : UInt32) (k : Nat) : (s : Shape) → (t : Ty) → Judge St (Build s t)
  | .cond _ a b, t => do
    let (a, b) ← .both (lone w n k a t) (lone w n k b t)
    return .cond a b
  | .some _ s, t => return .lifted (← lone w n (k + 1) s t)
  | s, t => do
    let u ← together w s.at_ [s]
    let b ← fit w s u
    let origin := match s with | .val _ _ o => o | _ => {}
    match ← convert { origin, at_ := w.at_ n, Δ := w.Δ, is := layers k u, wants := t } (layers k u) t with
    | some h => return .then_ b (.seq (.layers k) h)
    | none => .refuse (.mismatch (layers k u) t) (w.at_ n)
termination_by s t => (sizeOf s, 1, sizeOf t)

def fitAll (w : Where) : (ss : List Shape) → (t : Ty) → Judge St (BuildAll ss t)
  | [], _ => pure .nil
  | s :: ss, t => do
    let (b, bs) ← .both (fit w s t) (fitAll w ss t)
    return .cons b bs
termination_by ss t => (sizeOf ss, 0, sizeOf t)

end

/-! ## Writing it -/

/-- A row that gives the same value at another type, at no cost: an `Array[Variant]` as an
`Array` (§6.1.2). -/
def seenAs (s t : Ty) (_ : Names) : Row [s] t := { name := `view, op := fun _ r => pure (.view r), moves := true }

/-- A new array with these items. Nobody has the array yet, so a bare one is filled as an
`Array[Variant]` and becomes an `Array` when it is complete. -/
def ArrayFor.run (N : Names) (loc : Loc) : {t e : Ty} → ArrayFor t e → List (Val e) → W (Val t)
  | _, _, .array, xs => filled xs
  | _, _, .packed (b := b) (c := c) _, xs => do
    let a ← (Library.packed_new N (.builtin b)).run N .nil loc
    xs.forM fun x => do let _ ← (Library.packed_push N (.builtin b) (.builtin c)).run N (.cons a (.cons x .nil)) loc
    return a
  | _, _, .bare, xs => do (seenAs (.array .variant) _ N).run N (.cons (← filled xs) .nil) loc
where
  filled {e : Ty} (xs : List (Val e)) : W (Val (.array e)) := do
    let a ← (Library.array_new N e).run N .nil loc
    xs.forM fun x => do let _ ← (Library.array_push N e).run N (.cons a (.cons x .nil)) loc
    return a

/-- `None` as a `Variant` is that of any `X?`, for which the conversion is there. -/
def nullVariant (N : Names) (loc : Loc) : W (Val .variant) := do
  let none ← (makeNone (t := .builtin .bool) N).run N .nil loc
  (Library.variant_of N (.option (.builtin .bool))).run N (.cons none .nil) loc

def Mark.at_ {α : Type} (spot : Option Mark) (m : W α) : W α :=
  match spot with
  | some s => s.fill m
  | none => m

mutual

/-- The value of the type that was found. Conversions run where the parts stand, one after
the other as in the source, and what is made of them stands here. -/
def Build.run (N : Names) (loc : UInt32 → Loc) : {s : Shape} → {t : Ty} → Build s t → Parts s → W (Val t)
  | .val n .., _, .val h, .val v spot => Mark.at_ spot (h.run N (loc n) v)
  | .none n, _, .none, _ => (makeNone N).run N .nil (loc n)
  | .none n, _, .nil, _ => nullVariant N (loc n)
  | .some n _, _, .some b, .some p => do (makeSome N).run N (.cons (← b.run N loc p) .nil) (loc n)
  | .ok n _, _, .ok b, .ok p => do (makeOk N).run N (.cons (← b.run N loc p) .nil) (loc n)
  | .err n _, _, .err b, .err p => do (makeErr N).run N (.cons (← b.run N loc p) .nil) (loc n)
  | .array n _, _, .array f bs, .array ps => do
    f.run N (loc n) (← bs.run N loc ps)
  | .dict n _ _, _, .dict f bs cs, .dict ps qs => do
    let ks ← bs.run N loc ps
    let vs ← cs.run N loc qs
    dict N (loc n) f ks vs
  | .some _ _, _, .lifted b, .some p => b.run N loc p
  | s, _, .wrap b, p => do (makeSome N).run N (.cons (← b.run N loc p) .nil) (loc s.at_)
  | s, _, .then_ b h, p => do h.run N (loc s.at_) (← b.run N loc p)
  | .cond n _ _, _, .cond b d, .cond c x p y q spot => spot.fill do
    let start := (← get).epoch
    let yes ← x.finish (b.run N loc p) (loc n)
    let after := (← get).epoch
    let no ← y.finish (d.run N loc q) (loc n)
    let later := (← get).epoch
    modify ({ · with epoch := start })
    if after ≠ x.epoch || later ≠ y.epoch || x.epoch ≠ start || y.epoch ≠ start then modify (·.ends)
    c.choose N yes no (loc n)
where
  dict (N : Names) (loc : Loc) : {t k v : Ty} → DictFor t k v → List (Val k) → List (Val v) → W (Val t)
    | _, k, v, .dict, ks, vs => filled N loc k v ks vs
    | _, _, _, .bare, ks, vs => do (seenAs (.dict .variant .variant) _ N).run N (.cons (← filled N loc _ _ ks vs) .nil) loc
  filled (N : Names) (loc : Loc) (k v : Ty) (ks : List (Val k)) (vs : List (Val v)) : W (Val (.dict k v)) := do
    let d ← (Library.dict_new N k v).run N .nil loc
    for (x, y) in ks.zip vs do let _ ← (Library.dict_set N k v).run N (.cons d (.cons x (.cons y .nil))) loc
    return d

def BuildAll.run (N : Names) (loc : UInt32 → Loc) : {ss : List Shape} → {t : Ty} → BuildAll ss t → PartsAll ss → W (List (Val t))
  | _, _, .nil, .nil => pure []
  | _, _, .cons b bs, .cons p ps => do
    let x ← b.run N loc p
    return x :: (← bs.run N loc ps)

end

/-! ## The names of signals

A type that a place wants has its names. One that is found from the sources keeps those that
all sources give (§3.2.4, `Hier.named`). A part that is missing gives no names and takes none
away: in `Ok(left) if c else Err(right)` each arm of the `Result` has one source. -/

mutual

/-- The names of a signal's parameters stand in it; with `inClass`, in an argument of a class
or an interface. -/
def hasNames (inClass : Bool) : View → Bool
  | .void | .variant | .builtin _ | .param _ => false
  | .signal names ts => (!inClass && names.isSome) || hasNamesAny inClass ts
  | .cls _ ts | .iface _ ts => hasNamesAny false ts
  | .struct_ _ ts | .enum_ _ ts | .record _ ts => hasNamesAny inClass ts
  | .packedScene t | .option t | .task t | .settled t | .array t => hasNames inClass t
  | .result a b | .dict a b => hasNames inClass a || hasNames inClass b
  | .func _ ps qs none r => hasNamesAny inClass ps || hasNamesAny inClass qs || hasNames inClass r
  | .func _ ps qs (some t) r => hasNamesAny inClass ps || hasNamesAny inClass qs || hasNames inClass t || hasNames inClass r

def hasNamesAny (inClass : Bool) : List View → Bool
  | [] => false
  | t :: ts => hasNames inClass t || hasNamesAny inClass ts

end

/-- `s` without its conditions. -/
def Shape.arms : Shape → List Shape
  | .cond _ a b => a.arms ++ b.arms
  | s => [s]

/-- A hierarchy with nothing in it. `Hier.named` asks one only for what is above a class. -/
private def flat : Hier where
  objectId := 0
  refCountedId := 0
  resourceId := 0
  packedSceneId := 0
  nodeId := 0
  conversionErrorId := default
  cancelReasonId := default
  positional _ := 0
  cls? _ := none
  iface? _ := none
  struct? _ := none
  enum? _ := none
  engineEnum? _ _ := none
  fieldTy? _ _ := none
  caseNumber? _ _ := none
  memberNames _ := []
  member? _ _ := none
  declCount _ := 0

/-- `t`, with the names that `ss` give together. `none` if they have to be looked for in the
bases of a class, as those of a `Box[Signal[int]]` that becomes a `Base[Signal[int]]`. -/
def viewOf : Ty → List Shape → Option View
  | .option t, ss => do return .option <| ← viewOf t <| (ss.flatMap Shape.arms).flatMap fun
    | .none _ => []
    | .some _ s => [s]
    | .val n (.option u) o => [.val n u o]
    | s => [s]
  | .array t, ss => do return .array <| ← viewOf t <| (ss.flatMap Shape.arms).flatMap fun
    | .array _ es => es
    | .val n (.array u) o => [.val n u o]
    | _ => []
  | .result a b, ss => do
    let arms := ss.flatMap Shape.arms
    return .result (← viewOf a <| arms.flatMap fun | .ok _ s => [s] | .val n (.result u _) o => [.val n u o] | _ => [])
      (← viewOf b <| arms.flatMap fun | .err _ s => [s] | .val n (.result _ u) o => [.val n u o] | _ => [])
  | .dict a b, ss => do
    let arms := ss.flatMap Shape.arms
    return .dict (← viewOf a <| arms.flatMap fun | .dict _ ks _ => ks | .val n (.dict u _) o => [.val n u o] | _ => [])
      (← viewOf b <| arms.flatMap fun | .dict _ _ vs => vs | .val n (.dict _ u) o => [.val n u o] | _ => [])
  | t, ss =>
    let views := (ss.flatMap Shape.arms).filterMap fun | .val _ u _ => some u | _ => none
    if views.any fun u => hasNames true u && u.ty ≠ t then none else some (flat.named views t)

mutual

def Shape.named : Shape → Bool
  | .val _ t _ => hasNames false t
  | .none _ => false
  | .some _ s | .ok _ s | .err _ s => s.named
  | .array _ es => Shape.anyNamed es
  | .dict _ ks vs => Shape.anyNamed ks || Shape.anyNamed vs
  | .cond _ a b => a.named || b.named

def Shape.anyNamed : List Shape → Bool
  | [] => false
  | s :: ss => s.named || Shape.anyNamed ss

end

/-! ## The steps -/

/-- How the node `n` becomes a value: of the type that its place wants, or of its own. -/
def decide (w : Where) : (s : Shape) → Option View → Judge St ((t : View) × Build s t.ty)
  | s, some t => return ⟨t, ← fit w s t.ty⟩
  | s, none => do
    let t ← together w s.at_ [s]
    let t ← if s.named then match viewOf t [s] with
        | some t => pure t
        | none => unwritten "goals" (w.at_ s.at_)
      else pure t.unnamed
    return ⟨t, ← fit w s t.ty⟩

/-- The node `n` has been worked out, and here its value is wanted. If its place wants a type
(`Step.want`), it becomes one of that. -/
def Step.value (w : Where) (N : Names) (loc : UInt32 → Loc) (n : UInt32) : Step :=
  .deliver n (α := fun s t => Build s t.ty) (decide w) fun _ _ b p => b.run N loc p

end Check
