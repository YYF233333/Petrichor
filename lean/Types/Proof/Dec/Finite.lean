module

public import Types.Dec.Finite
import all Types.Normal
import all Types.Spec.Cap
import all Types.Dec.Finite

public section

/- A closed table bounds Finite from above. The search supplies such a table
on a failed pass, and constructs Finite derivations for its positive rows. -/

namespace Types
open FinCheck

/-- Whether a declaration has a finite value, given which of its type arguments
have one. -/
abbrev FiniteTable := Head → List Bool → Bool

mutual
/-- Reads whether `t` is finite off the table. -/
def readFinite (H : Hier) (T : FiniteTable) (Φ : TypeParamId → Bool) : Ty → Bool
  | .param p => Φ p
  | .result a b => readFinite H T Φ a || readFinite H T Φ b
  | .record _ ts => (readAll H T Φ ts).all id
  | .struct_ s as => T (.struct_ s) (readAll H T Φ as)
  | .enum_ (.script d) as => H.isPlainEnum (.script d) || T (.enum_ d) (readAll H T Φ as)
  | .enum_ e _ => H.isPlainEnum e
  | t => t.isLeaf
def readAll (H : Hier) (T : FiniteTable) (Φ : TypeParamId → Bool) : List Ty → List Bool
  | [] => []
  | t :: ts => readFinite H T Φ t :: readAll H T Φ ts
end

theorem readAll_eq (H T Φ) (ts : List Ty) : readAll H T Φ ts = ts.map (readFinite H T Φ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [readAll, ih]

/-- The argFlags a declaration is read with. -/
def argFlags (ps : List TypeParam) (bs : List Bool) (p : TypeParamId) : Bool :=
  (((ps.map (·.id)).zip bs).lookup p).getD false

/-- `T` has every declaration whose fields it makes finite. -/
structure ClosedFinite (H : Hier) (T : FiniteTable) : Prop where
  struct_ : ∀ s e bs, H.struct? s = some e →
    (∀ f ∈ e.fields, readFinite H T (argFlags e.typeParams bs) (H.fieldTy s f.name) = true) → T (.struct_ s) bs = true
  enum_ : ∀ d ps cs c bs, H.enum? d = some ⟨ps, .payload cs⟩ → c ∈ cs →
    (∀ f ∈ c.2, readFinite H T (argFlags ps bs) f.2 = true) → T (.enum_ d) bs = true

theorem readFinite_subst {H : Hier} {T : FiniteTable} {Δ : Env}
    {Φ : TypeParamId → Bool} {σ : Subst Unit} {Ψ : TypeParamId → Bool} :
    ∀ t : Ty, ShapedTy H Δ t → (∀ p, (Δ.bound? p).isSome = true → readFinite H T Φ (σ.get p) = Ψ p) →
      readFinite H T Φ (t.subst σ) = readFinite H T Ψ t := by
  intro t w h
  induction w with
  | param m => exact h _ m
  | cls | iface | engineEnum => simp [readFinite, Ty.isLeaf]
  | struct_ _ _ _ i => simp only [subst_struct, readFinite, readAll_eq, List.map_map]; congr 1; exact List.map_congr_left i
  | enum_ _ _ _ i => simp only [subst_enum, readFinite, readAll_eq, List.map_map]; congr 2; exact List.map_congr_left i
  | record _ _ _ _ i => simp only [subst_record, readFinite, readAll_eq, List.map_map]; congr 1; exact List.map_congr_left i
  | func => rw [subst_func]; unfold Ty.mkFunc; split <;> simp [readFinite, Ty.isLeaf]
  | result _ _ i j => simp [readFinite, i, j]
  | _ => simp [readFinite, Ty.isLeaf]

theorem lookup_argFlags {f : Ty → Bool} : ∀ (ps : List TypeParam) (args : List Ty), args.length = ps.length →
    ∀ p, ((Env.bound? ps p).isSome = true) → f ((Subst.of ps args).get p) = argFlags ps (args.map f) p := by
  intro ps
  induction ps with
  | nil => intro args _ p h; simp [Env.bound?] at h
  | cons q ps ih =>
    intro args l p h
    cases args with
    | nil => cases l
    | cons a args =>
      by_cases e : p = q.id
      · subst e; simp [Subst.get, Subst.of, argFlags]
      · have := ih args (by simpa using l) p (by simpa [Env.bound?, List.find?_cons, Ne.symm e] using h)
        have e' : (p == q.id) = false := by simpa using e
        simpa [Subst.get, Subst.of, argFlags, List.lookup_cons, e'] using this

/-- Every finite type reads as finite from a closed table. -/
theorem Finite.read {H : Hier} (wf : Shaped H) {T : FiniteTable} (c : ClosedFinite H T) {Δ : Env} {Φ : TypeParamId → Bool} {t : Ty}
    (h : Finite H (Φ · = true) t) : ShapedTy H Δ t → readFinite H T Φ t = true := by
  induction h with
  | leaf l => intro _; cases ‹Ty› <;> simp_all [readFinite, Ty.isLeaf]
  | param h => intro _; exact h
  | ok _ ih => intro w; cases w with | result a _ => simp [readFinite, ih a]
  | err _ ih => intro w; cases w with | result _ a => simp [readFinite, ih a]
  | record _ ih => intro w; cases w with | record _ _ _ w => simpa [readFinite, readAll_eq] using fun t m => ih t m (w t m)
  | @plain r as h => intro _; cases r <;> simp_all [readFinite]
  | @struct_ s args e hs _ ih =>
    intro w
    cases w with
    | struct_ hs' l ws =>
      cases hs.symm.trans hs'
      rw [readFinite, readAll_eq]
      refine c.struct_ s e _ hs fun f m => ?_
      obtain ⟨t, ht, wt⟩ := (wf.structs _ _ hs).fields f m
      have e' : H.fieldTy s f.name = t := by simp [Hier.fieldTy, ht]
      have := ih f m (by rw [e']; exact wt.subst (of_shaped l ws))
      rw [e'] at this ⊢
      rwa [readFinite_subst t wt (fun p hp => lookup_argFlags _ _ l p hp)] at this
  | @case d args ps cs k hs m _ ih =>
    intro w
    cases w with
    | enum_ hs' l ws =>
      cases hs.symm.trans hs'
      have : T (.enum_ d) (readAll H T Φ args) = true := by
        rw [readAll_eq]
        refine c.enum_ d _ cs k _ hs m fun f mf => ?_
        have wt := (wf.enums _ _ hs).fields cs rfl k m f mf
        have := ih f mf (wt.subst (of_shaped l ws))
        rwa [readFinite_subst _ wt (fun p hp => lookup_argFlags _ _ l p hp)] at this
      simp [readFinite, this]

namespace FinCheck

variable {H : Hier} {m : Cache H} {v V : Seen H}

/-- One application of the declaration rules, with P tested on the fields. -/
private def Builds (H : Hier) (d : Head) (P : Ty → Prop) : Prop :=
  match d with
  | .struct_ s =>
    ∃ e, H.struct? s = some e ∧ ∀ f ∈ e.fields, P (H.fieldTy s f.name)
  | .enum_ d =>
    ∃ ps cs, H.enum? d = some ⟨ps, .payload cs⟩ ∧ ∃ c ∈ cs, ∀ f ∈ c.2, P f.2

private def Given (k : Key H) (Φ : TypeParamId → Prop) : Prop :=
  ∀ p, (p, true) ∈ k.flags → Φ p

private def Denied (k : Key H) (Ψ : TypeParamId → Bool) : Prop :=
  ∀ p, (p, false) ∈ k.flags → Ψ p ≠ true

private def Request (k : Key H) (p : TypeParamId) : Prop :=
  p ∈ k.head.ids H ∧ p ∉ k.flags.map Prod.fst

private def Proven (k : Key H) : Prop :=
  ∀ Φ, Given k Φ → Builds H k.head (Finite H Φ)

private structure Sound (m : Cache H) (v : Seen H) : Prop where
  yes : ∀ k ∈ m.yes, Proven k
  hint : ∀ (k : Key H) p, m.hints[k]? = some p → Request k p
  ask : ∀ (k : Key H) p, v[k]? = some (some p) → Request k p

/-- For a negative verdict, allow everything except what the visited rows
exclude. A row can exclude all instances that lack its false arguments,
regardless of what the other arguments turn out to be. -/
private noncomputable def upper (V : Seen H) : FiniteTable := by
  classical
  exact fun d bs => decide (∀ k : Key H, V[k]? = some none → k.head = d → ¬ Denied k (argFlags (d.params H) bs))

private theorem upper_iff {d : Head} {bs : List Bool} :
    upper V d bs = true ↔ ∀ k : Key H, V[k]? = some none → k.head = d → ¬ Denied k (argFlags (d.params H) bs) := by
  simp [upper]

private def Blocks (V : Seen H) (k : Key H) : Prop :=
  ∀ Ψ, Denied k Ψ → ¬ Builds H k.head (fun t => readFinite H (upper V) Ψ t = true)

private theorem closed (h : ∀ k : Key H, V[k]? = some none → Blocks V k) : ClosedFinite H (upper V) where
  struct_ s e bs hs fields := by
    apply upper_iff.mpr
    intro k hk he hd
    apply h k hk _ hd
    rw [he]
    exact ⟨e, hs, by simpa [Head.params, hs] using fields⟩
  enum_ d ps cs c bs hs hc fields := by
    apply upper_iff.mpr
    intro k hk he hd
    apply h k hk _ hd
    rw [he]
    exact ⟨ps, cs, hs, c, hc, by simpa [Head.params, hs] using fields⟩

/-- A yes needs only evidence for true flags. A no needs only exclusions
for false flags. Requests must name an argument the caller can supply. -/
private def Cert (q : TypeParamId → Prop) (yes possible : Prop) : Answer m v → Prop
  | .value true => yes
  | .value false => ¬ possible
  | .ask p => q p
  | .need .. => True

variable {q : TypeParamId → Prop}

private theorem Cert.imp {a : Answer m v} {P Q P' Q' : Prop} (c : Cert q P Q a)
    (hp : P → P') (hq : Q' → Q) : Cert q P' Q' a := by
  cases a with
  | value b => cases b; exact fun h => c (hq h); exact hp c
  | ask | need => exact c

private theorem scan_all {α : Type} {f : α → Answer m v} {P Q : α → Prop}
    {xs : List α} (h : ∀ x ∈ xs, Cert q (P x) (Q x) (f x)) :
    Cert q (∀ x ∈ xs, P x) (∀ x ∈ xs, Q x) (scan true f xs) := by
  induction xs with
  | nil => exact fun x hx => nomatch hx
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    rw [scan]
    cases e : f x with
    | value y =>
      cases y
      · rw [e] at a
        exact fun h => a (h x (by simp))
      · rw [e] at a
        exact b.imp (fun r => List.forall_mem_cons.mpr ⟨a, r⟩)
          (fun r => (List.forall_mem_cons.mp r).2)
    | ask | need => rw [e] at a; exact a

private theorem scan_any {α : Type} {f : α → Answer m v} {P Q : α → Prop}
    {xs : List α} (h : ∀ x ∈ xs, Cert q (P x) (Q x) (f x)) :
    Cert q (∃ x ∈ xs, P x) (∃ x ∈ xs, Q x) (scan false f xs) := by
  induction xs with
  | nil => exact fun ⟨_, hx, _⟩ => nomatch hx
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    rw [scan]
    cases e : f x with
    | value y =>
      rw [e] at a
      cases y
      · exact b.imp (fun ⟨y, hy, r⟩ => ⟨y, by simp [hy], r⟩)
          (fun ⟨y, hy, r⟩ => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact False.elim (a r)
            · exact ⟨y, hy, r⟩)
      · exact ⟨x, by simp, a⟩
    | ask | need => rw [e] at a; exact a

private def Extends (v V : Seen H) : Prop := ∀ k : Key H, v[k]? = some none → V[k]? = some none

private theorem follow_cert (hm : Sound m v) (hv : Extends v V)
    {args : List (TypeParamId × (Unit → Answer m v))} {Y : TypeParamId → Prop} {bs : List Bool}
    (k : Key H) (scope : ∀ p a, args.lookup p = some a → p ∈ k.head.ids H)
    (n : Nat) (len : k.flags.length + n = (k.head.ids H).length)
    (nd : (k.flags.map Prod.fst).Nodup)
    (g : Given k Y) (d : Denied k (argFlags (k.head.params H) bs))
    (supply : ∀ p ∈ k.head.ids H, ∃ a, args.lookup p = some a ∧
      Cert q (Y p) (argFlags (k.head.params H) bs p = true) (a ())) :
    Cert q (Builds H k.head (Finite H Y)) (upper V k.head bs = true)
      (follow m v args k scope n len) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rw [follow]
    split
    · rename_i he
      exact hm.yes k he Y g
    split
    · exact True.intro
    · rename_i mem
      exact fun h => upper_iff.mp h k (hv k mem) rfl d
    · rename_i p he
      obtain ⟨hp, fresh⟩ := hm.ask k _ he
      obtain ⟨a, ha, c⟩ := supply p hp
      cases n with
      | zero =>
        have h := (List.nodup_cons.mpr ⟨fresh, nd⟩).length_le_of_subset
          (List.cons_subset.mpr ⟨hp, k.scope⟩)
        simp only [List.length_cons, List.length_map] at h
        omega
      | succ n =>
        dsimp only
        split
        · rename_i miss
          simp [miss] at ha
        · rename_i a' ha'
          cases ha'.symm.trans ha
          cases hb : a () with
          | ask | need => rw [hb] at c; exact c
          | value b =>
            rw [hb] at c
            refine ih n (Nat.lt_succ_self n) (k.add p b hp (by omega)) scope
              (by simp only [Key.add, List.length_cons]; omega)
              (List.nodup_cons.mpr ⟨fresh, nd⟩) ?_ ?_ supply
            · intro p' h
              rcases List.mem_cons.mp h with e | h
              · cases e; exact c
              · exact g _ h
            · intro p' h
              rcases List.mem_cons.mp h with e | h
              · cases e; exact c
              · exact d _ h

private theorem suspend_eq {env : TypeParamId → Answer m v} (ts : List Ty) :
    suspend m v env ts = ts.map (fun t _ => eval m v env t) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [suspend, ih]

private theorem supply {P : Ty → Prop} {r : Ty → Bool} {f : Ty → Answer m v}
    {ps : Env} {ts : List Ty} (len : ts.length = ps.length)
    (h : ∀ t ∈ ts, Cert q (P t) (r t = true) (f t)) (p : TypeParamId)
    (hp : p ∈ ps.map (·.id)) :
    ∃ a : Unit → Answer m v,
      ((ps.map (·.id)).zip (ts.map (fun t _ => f t))).lookup p = some a ∧
      Cert q (P ((Subst.of ps ts).get p)) (argFlags ps (ts.map r) p = true) (a ()) := by
  induction ps generalizing ts with
  | nil => cases hp
  | cons u ps ih =>
    cases ts with
    | nil => cases len
    | cons t ts =>
      by_cases e : p = u.id
      · subst p
        refine ⟨fun _ => f t, by simp, ?_⟩
        simpa [Subst.of, Subst.get, argFlags] using h t (by simp)
      · obtain ⟨a, ha, c⟩ := ih (by simpa using len : ts.length = ps.length)
          (fun s hs => h s (by simp [hs])) (by simpa [e] using hp)
        have ne : (p == u.id) = false := by simpa using e
        refine ⟨a, ?_, ?_⟩
        · simpa [List.lookup_cons, ne] using ha
        · simpa [Subst.of, Subst.get, argFlags, List.lookup_cons, ne] using c

private theorem call_cert (hm : Sound m v) (hv : Extends v V)
    {Φ : TypeParamId → Prop} {Ψ : TypeParamId → Bool}
    {env : TypeParamId → Answer m v} (d : Head) {ts : List Ty}
    (len : ts.length = (d.params H).length)
    (ih : ∀ t ∈ ts, Cert q (Finite H Φ t) (readFinite H (upper V) Ψ t = true) (eval m v env t)) :
    Cert q (Builds H d (Finite H (fun p => Finite H Φ ((Subst.of (d.params H) ts).get p))))
      (upper V d (readAll H (upper V) Ψ ts) = true)
      (call m v d (suspend m v env ts)) := by
  rw [call, readAll_eq, suspend_eq]
  exact follow_cert hm hv _ _ _ _ (by simp) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (supply len ih)

private theorem scan_map {α β : Type} (all : Bool) (f : β → Answer m v)
    (g : α → β) (xs : List α) :
    scan all f (xs.map g) = scan all (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, scan, scan, ih]

private theorem eval_cert (wf : Shaped H) (hm : Sound m v) (hv : Extends v V)
    {Φ : TypeParamId → Prop} {Ψ : TypeParamId → Bool} {Δ : Env}
    {env : TypeParamId → Answer m v}
    (par : ∀ p ∈ Δ.map (·.id), Cert q (Φ p) (Ψ p = true) (env p))
    {t : Ty} (w : ShapedTy H Δ t) :
    Cert q (Finite H Φ t) (readFinite H (upper V) Ψ t = true) (eval m v env t) := by
  induction w with
  | @param p hp =>
    rw [eval, readFinite]
    refine (par p ?_).imp Finite.param id
    simpa [Env.bound?, List.mem_map] using hp
  | @struct_ s e args hs len _ ih =>
    rw [eval, readFinite]
    have c := call_cert hm hv (.struct_ s) (by simpa [Head.params, hs] using len) ih
    refine c.imp ?_ id
    simp only [Builds, Head.params, hs, Option.map_some, Option.getD_some, Option.some.injEq]
    rintro ⟨_, rfl, fields⟩
    refine .struct_ hs fun f hf => finite_subst wf (fields f hf) (Δ := e.typeParams) ?_
    obtain ⟨t, ht, wt⟩ := (wf.structs _ _ hs).fields f hf
    rwa [fieldTy_eq ht]
  | @enum_ d e args hs len _ ih =>
    rw [eval, readFinite]
    split
    · rename_i plain
      exact Finite.plain plain
    · rename_i plain
      have c := call_cert hm hv (.enum_ d) (by simpa [Head.params, hs] using len) ih
      refine c.imp ?_ (by simp [plain])
      simp only [Builds, Head.params, hs, Option.map_some, Option.getD_some, Option.some.injEq]
      rintro ⟨ps, cs, rfl, k, hk, fields⟩
      refine .case hs hk fun f hf =>
        finite_subst wf (fields f hf) ((wf.enums _ _ hs).fields _ rfl _ hk _ hf)
  | @engineEnum o n _ he =>
    have plain : H.isPlainEnum (.engine o n) = true := by simp [Hier.isPlainEnum, he]
    simp only [eval, plain, Cert]
    exact Finite.plain plain
  | record _ _ _ _ ih =>
    rw [eval, suspend_eq, scan_map, readFinite, readAll_eq]
    exact (scan_all ih).imp Finite.record (by simp)
  | result _ _ a b =>
    rw [eval, readFinite, Bool.or_eq_true]
    cases e : eval m v env _ with
    | value x =>
      rw [e] at a
      cases x
      · exact b.imp Finite.err (fun h => h.resolve_left a)
      · exact Finite.ok a
    | ask | need => rw [e] at a; exact a
  | _ => exact Finite.leaf rfl

private theorem param_cert {k : Key H} {Φ : TypeParamId → Prop} {Ψ : TypeParamId → Bool}
    (g : Given k Φ) (d : Denied k Ψ) (p : TypeParamId) (hp : p ∈ k.head.ids H) :
    Cert (Request k) (Φ p) (Ψ p = true) (param (m := m) (v := v) k.flags p) := by
  rw [param]
  split
  · rename_i b he
    have mem := lookup_mem he
    cases b
    · exact d p mem
    · exact g p mem
  · rename_i he
    refine ⟨hp, ?_⟩
    intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    have := List.lookup_eq_none_iff.mp he x hx
    simp at this

private theorem body_cert (wf : Shaped H) (hm : Sound m v) (hv : Extends v V)
    (k : Key H) {Φ : TypeParamId → Prop} {Ψ : TypeParamId → Bool}
    (g : Given k Φ) (d : Denied k Ψ) :
    Cert (Request k) (Builds H k.head (Finite H Φ))
      (Builds H k.head (fun t => readFinite H (upper V) Ψ t = true)) (body m v k) := by
  have read {t : Ty} (w : ShapedTy H (k.head.params H) t) :=
    eval_cert wf hm hv (param_cert g d) w
  unfold body
  cases hd : k.head with
  | struct_ s =>
    cases hs : H.struct? s with
    | none => simp [Cert, Builds, hs]
    | some e =>
      have w (f : Field) (hf : f ∈ e.fields) :
          ShapedTy H (k.head.params H) (H.fieldTy s f.name) := by
        obtain ⟨t, ht, wt⟩ := (wf.structs _ _ hs).fields f hf
        simpa [hd, Head.params, hs, fieldTy_eq ht] using wt
      simp only [Builds, hs, Option.some.injEq, exists_eq_left']
      exact scan_all fun f hf => read (w f hf)
  | enum_ u =>
    cases hu : H.enum? u with
    | none => simp [Cert, Builds, hu]
    | some e =>
      obtain ⟨ps, cases⟩ := e
      cases cases with
      | plain _ => simp [Cert, Builds, hu]
      | payload cs =>
        simp only [Builds, hu, Option.some.injEq, EnumEntry.mk.injEq, EnumCases.payload.injEq]
        simp only [and_assoc, exists_and_left, exists_eq_left']
        refine scan_any fun c hc => scan_all fun f hf => read ?_
        simpa [hd, Head.params, hu] using (wf.enums _ _ hu).fields _ rfl _ hc _ hf

private theorem Sound.write (hm : Sound m v) {k : Key H} {a : Option TypeParamId}
    (ok : ∀ x, a = some x → Request k x) : Sound m (v.insert k a) := by
  refine ⟨hm.yes, hm.hint, ?_⟩
  intro j x h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i e
    cases eq_of_beq e
    exact ok _ (Option.some.inj h)
  · exact hm.ask j x h

private theorem extends_write {k : Key H} {a : Option TypeParamId}
    (keep : v[k]? = some none → a = none) : Extends v (v.insert k a) := by
  intro j h
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i e
    cases eq_of_beq e
    rw [keep h]
  · exact h

/-- The only provisional answers used to exclude instances are the false
ones. A request can change freely, but replacing a false answer requires
invalidating all rows that might have used it. -/
private structure Invariant (m : Cache H) (v : Seen H) (stack retry : List (Key H)) : Prop where
  sound : Sound m v
  active : ∀ k ∈ stack, v[k]? = some m.hints[k]?
  finished : ∀ (k : Key H) a, v[k]? = some a → k ∉ stack →
    k ∈ retry ∧ (a = none → ∀ V, Extends v V → Blocks V k)

variable {stack retry : List (Key H)} {k : Key H}

private theorem Invariant.push (i : Invariant m v stack retry) (fresh : k ∉ v) :
    Invariant m (v.insert k m.hints[k]?) (k :: stack) retry := by
  have ext : Extends v (v.insert k m.hints[k]?) :=
    extends_write fun h => by simp [Std.HashMap.getElem?_eq_none fresh] at h
  refine ⟨i.sound.write (i.sound.hint k), ?_, ?_⟩
  · intro j hj
    by_cases e : k = j
    · simp [e]
    · simpa [Std.HashMap.getElem?_insert, e] using
        i.active j ((List.mem_cons.mp hj).resolve_left (Ne.symm e))
  · intro j a look out
    have h : j ≠ k ∧ j ∉ stack := by simpa using out
    simp [Std.HashMap.getElem?_insert, Ne.symm h.1] at look
    obtain ⟨bad, block⟩ := i.finished j a look h.2
    exact ⟨bad, fun eq W hw => block eq W (fun j hj => hw j (ext j hj))⟩

private theorem Invariant.pop (i : Invariant m v (k :: stack) retry)
    (pending : Pending m v (k :: stack) retry) {a : Option TypeParamId}
    (ok : ∀ x, a = some x → Request k x)
    (keep : v[k]? = some none → a = none)
    (block : a = none → ∀ V, Extends v V → Blocks V k) :
    Invariant m (v.insert k a) stack (k :: retry) := by
  have ext := extends_write keep
  refine ⟨i.sound.write ok, ?_, ?_⟩
  · intro j hj
    have ne : k ≠ j := fun e => (List.nodup_cons.mp pending.nodup).1 (e.symm ▸ hj)
    simpa [Std.HashMap.getElem?_insert, ne] using i.active j (.tail _ hj)
  · intro j b look out
    have push (W : Seen H) (hw : Extends (v.insert k a) W) : Extends v W :=
      fun j hj => hw j (ext j hj)
    by_cases e : k = j
    · subst j
      rw [Std.HashMap.getElem?_insert_self] at look
      cases look
      exact ⟨.head _, fun eq W hw => block eq W (push W hw)⟩
    · simp [Std.HashMap.getElem?_insert, e] at look
      obtain ⟨bad, past⟩ := i.finished j b look (by simp [Ne.symm e, out])
      exact ⟨.tail _ bad, fun eq W hw => past eq W (push W hw)⟩

private def Ready (k : Key H) : Update → Prop
  | .yes => Proven k
  | .hint p => Request k p

private theorem Invariant.save (i : Invariant m v (k :: stack) retry)
    (pending : Pending m v (k :: stack) retry) {a : Update} (ok : Ready k a) :
    Invariant (m.publish k a) (clear v (k :: retry)) stack [] := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j h
    cases a with
    | yes =>
      rcases Std.HashMap.mem_insert.mp h with e | hj
      · cases eq_of_beq e; exact ok
      · exact i.sound.yes j hj
    | hint => exact i.sound.yes j h
  · intro j x h
    cases a with
    | yes => exact i.sound.hint j x h
    | hint p =>
      simp only [Cache.publish, Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i e
        cases eq_of_beq e
        cases h
        exact ok
      · exact i.sound.hint j x h
  · intro j x h
    rw [lookup_clear] at h
    split at h
    · cases h
    · exact i.sound.ask j x h
  · intro j hj
    have ne : k ≠ j := fun e => (List.nodup_cons.mp pending.nodup).1 (e.symm ▸ hj)
    have out := (pending.todo j (.tail _ hj)).2.2
    rw [lookup_clear]
    cases a <;> simp [Ne.symm ne, out, Cache.publish, Std.HashMap.getElem?_insert, ne,
      i.active j (.tail _ hj)]
  · intro j b h out
    rw [lookup_clear] at h
    split at h
    · cases h
    · rename_i fresh
      have ne : j ≠ k := fun e => fresh (by simp [e])
      exact False.elim (fresh (.tail _ (i.finished j b h (by simp [ne, out])).1))

private theorem request_of_body (wf : Shaped H) (hm : Sound m v) {x : TypeParamId}
    (r : body m v k = .ask x) : Request k x := by
  have a := body_cert wf hm (V := v) (fun _ h => h) k
    (Φ := fun _ => True) (Ψ := fun _ => false) (by simp [Given]) (by simp [Denied])
  rw [r] at a
  exact a

private theorem root_cert (wf : Shaped H) (hm : Sound m v)
    {Δ : Env} (Φ : TypeParamId → Bool) {t : Ty} (w : ShapedTy H Δ t) :
    Cert (fun _ => False) (Finite H (Φ · = true) t) (readFinite H (upper v) Φ t = true)
      (current Φ t m v []) := by
  apply eval_cert wf hm (fun _ h => h) _ w
  intro p _
  cases Φ p <;> simp [Cert]

private theorem search_iff (wf : Shaped H) {Δ : Env} (Φ : TypeParamId → Bool)
    {t : Ty} (w : ShapedTy H Δ t) (p : Pending m v stack retry) (i : Invariant m v stack retry) :
    search Φ t m v stack retry p = true ↔ Finite H (Φ · = true) t := by
  induction m, v, stack, retry, p using search.induct Φ t with
  | case1 _ _ _ _ _ _ fresh _ r ih =>
    rw [search.eq_def, r]
    exact ih (i.push fresh)
  | case2 _ _ _ k _ p _ r ih =>
    rw [search, r]
    apply ih
    refine i.pop p (by simp) (fun _ => rfl) ?_
    intro _ W ext Ψ d
    have c := body_cert wf i.sound ext k (Φ := fun _ => True) (fun _ _ => trivial) d
    rw [current] at r
    rw [r] at c
    exact c
  | case3 _ v _ _ _ r =>
    have c := closed (V := v) fun k hk =>
      (i.finished k none hk (by simp)).2 rfl v (fun _ h => h)
    have root := root_cert wf i.sound Φ w
    rw [r] at root
    rw [search, r]
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => root (h.read wf c w)
  | case4 _ v _ k _ p _ r ih =>
    rw [search, r]
    apply ih
    apply i.save p
    intro φ g
    have a := body_cert wf i.sound (V := v) (fun _ h => h) k g
      (Ψ := fun _ => false) (by simp [Denied])
    rw [current] at r
    rw [r] at a
    exact a
  | case5 _ _ _ _ _ r =>
    have a := root_cert wf i.sound Φ w
    rw [r] at a
    rw [search, r]
    exact ⟨fun _ => a, fun _ => rfl⟩
  | case6 _ _ _ x k _ p mem _ r ih =>
    rw [search, r]
    simp only [mem, ↓reduceIte]
    apply ih
    refine i.pop p ?_ ?_ (by simp)
    · intro y e
      cases e
      exact request_of_body wf i.sound r
    · intro h
      rw [i.active k (.head _)] at h
      rw [Std.HashMap.mem_iff_isSome_getElem?, Option.some.inj h] at mem
      cases mem
  | case7 _ _ _ _ _ _ p fresh _ r ih =>
    rw [search, r]
    simp only [fresh, ↓reduceIte]
    exact ih (i.save p (request_of_body wf i.sound r))
  | case8 _ _ _ _ _ _ r =>
    have a := root_cert wf i.sound Φ w
    rw [r] at a
    exact False.elim a

end FinCheck

theorem finite_iff (H : Hier) (wf : Shaped H) (Δ : Env) (Φ : TypeParamId → Bool)
    (t : Ty) (w : ShapedTy H Δ t) : finite H Φ t = true ↔ Finite H (Φ · = true) t := by
  unfold finite
  exact FinCheck.search_iff wf Φ w _ ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩

end Types
