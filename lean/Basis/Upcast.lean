import Types.Proof.Bounds
import Types.Proof.Steps
import SpecAudit.Examples
import Basis.Form

/-
02 §2.6.2 and §2.6.3: one type, `≤` and `⊑`, from what a value of a type is.

A `World` is any collection of values that fits the declarations. It says of each
type what its values can be asked to do, and nothing more: what a world leaves
open, no rule may promise (principle 3), and what holds in every world is allowed
(principle 4.22). So `s ⊑ t` is what holds in every world: each value of `s` is, as
it stands, a value of `t`. `keeps_derived` shows that the text says the same, by a
world of its own in which nothing holds that need not.
-/

namespace Basis
open Types

instance : Nonempty Hier := ⟨SpecAudit.H⟩

/-- A type, or `void` where a result has none. -/
def Good (H : Hier) (Δ : Env) (t : Ty) : Prop := t ≠ .void → ShapedTy H Δ t

/-- The arguments `args` are a call that a function of the signature `s` is promised to take. -/
def Passes {V : Type} (Is : Ty → V → Prop) (s : FuncSig) (args : List V) : Prop :=
  s.Accepts args.length ∧ ∀ i x, args[i]? = some x → ∃ p, s.at i = some p ∧ Is p x

/-- Values that fit the declarations `H`, and what a value of each type is. Classes with type arguments, structs, enums
and records have no law: what one of them is for other arguments stays open here. -/
structure World (H : Hier) (Δ : Env) where
  V : Type
  Is : Ty → V → Prop
  /-- What stands behind `extends`, `implements` or the colon of a type parameter is said of every value. -/
  declared : ∀ s t v, Up H Δ s t → Is s v → Is t v
  /-- `T?` is empty, or a layer around a `T`. -/
  empty : V
  layer : V → V
  option : ∀ t v, Is (.option t) v ↔ v = empty ∨ ∃ u, v = layer u ∧ Is t u
  ok : V → V
  err : V → V
  result : ∀ a e v, Is (.result a e) v ↔ (∃ u, v = ok u ∧ Is a u) ∨ ∃ u, v = err u ∧ Is e u
  finished : V → V
  Cancelled : V → Prop
  settled : ∀ r v, Is (.settled r) v ↔ (∃ u, v = finished u ∧ Is r u) ∨ Cancelled v
  /-- Whoever has a task can only wait for what it ends with. -/
  Task : V → Prop
  ends : V → V → Prop
  task : ∀ r v, Is (.task r) v ↔ Task v ∧ ∀ u, ends v u → Is r u
  /-- Whoever has a function can only call it. -/
  Func : Bool → V → Prop
  takes : V → List V → Prop
  returns : V → V → Prop
  func : ∀ s : FuncSig, ShapedTy H Δ s.raw → ∀ v, Is s.raw v ↔ Func s.async v ∧
    (∀ args, Passes Is s args → takes v args) ∧ ∀ u, returns v u → Is s.ret u
  /-- An array has other names, through which others write what `mayHold` says and rely on nothing else being
  written. -/
  Array : V → Prop
  mayHold : V → V → Prop
  array : ∀ t, ShapedTy H Δ t → ∀ v, Is (.array t) v ↔ Array v ∧ ∀ u, mayHold v u ↔ Is t u
  Dict : V → Prop
  mayKey : V → V → Prop
  dict : ∀ k t, ShapedTy H Δ k → ShapedTy H Δ t → ∀ v, Is (.dict k t) v ↔
    Dict v ∧ (∀ u, mayKey v u ↔ Is k u) ∧ ∀ u, mayHold v u ↔ Is t u
  /-- A signal is sent through one name and received through another. -/
  Signal : V → Nat → Prop
  mayCarry : V → Nat → V → Prop
  signal : ∀ ps, (∀ p ∈ ps, ShapedTy H Δ p) → ∀ v, Is (.signal () ps) v ↔
    Signal v ps.length ∧ ∀ i p, ps[i]? = some p → ∀ u, mayCarry v i u ↔ Is p u
  /-- Whoever has a scene can only make its root. -/
  Scene : V → Prop
  root : V → V → Prop
  scene : ∀ t, IsObject Δ t → ∀ v, Is (.packedScene t) v ↔ Scene v ∧ ∀ u, root v u → Is t u

/-! ## What the text allows holds in every world -/

theorem Sub.holds {H : Hier} {Δ : Env} {s t : Ty} (h : Sub H Δ s t) (W : World H Δ) : ∀ v, W.Is s v → W.Is t v := by
  induction h with
  | refl => exact fun _ => id
  | trans _ _ a b => exact fun v => b v ∘ a v
  | base e l b => exact fun v => W.declared _ _ v (.base e l b)
  | implements e l i => exact fun v => W.declared _ _ v (.implements e l i)
  | parent e l j => exact fun v => W.declared _ _ v (.parent e l j)
  | object e l => exact fun v => W.declared _ _ v (.object e l)
  | bareScene t => exact fun v => W.declared _ _ v (.bareScene t)
  | param e m => exact fun v => W.declared _ _ v (.param e m)
  | @scene s t h ih =>
    intro v is
    rcases h.tail with rfl | o
    · exact is
    · have is := (W.scene s (h.object_of o) v).mp is
      exact (W.scene t o v).mpr ⟨is.1, fun u r => ih u (is.2 u r)⟩

theorem good_at {H : Hier} {Δ : Env} {s : FuncSig} (w : ShapedTy H Δ s.raw) {i : Nat} {p : Ty} (h : s.at i = some p) :
    ShapedTy H Δ p := shaped_at w h

theorem good_ret {H : Hier} {Δ : Env} {s : FuncSig} (w : ShapedTy H Δ s.raw) : Good H Δ s.ret := by
  cases w with | func _ _ _ h _ => exact h

theorem Keeps.holds {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ s t) (gs : Good H Δ s) (gt : Good H Δ t)
    (W : World H Δ) : ∀ v, W.Is s v → W.Is t v := by
  induction h with
  | sub h => exact Sub.holds h W
  | option _ ih =>
    have ih := ih (fun _ => by cases gs (by simp) with | option h => exact h) (fun _ => by cases gt (by simp) with | option h => exact h)
    intro v is
    rcases (W.option _ v).mp is with e | ⟨u, e, i⟩
    · exact (W.option _ v).mpr (.inl e)
    · exact (W.option _ v).mpr (.inr ⟨u, e, ih u i⟩)
  | result _ _ ih ih' =>
    have ih := ih (fun _ => by cases gs (by simp) with | result h _ => exact h) (fun _ => by cases gt (by simp) with | result h _ => exact h)
    have ih' := ih' (fun _ => by cases gs (by simp) with | result _ h => exact h) (fun _ => by cases gt (by simp) with | result _ h => exact h)
    intro v is
    rcases (W.result _ _ v).mp is with ⟨u, e, i⟩ | ⟨u, e, i⟩
    · exact (W.result _ _ v).mpr (.inl ⟨u, e, ih u i⟩)
    · exact (W.result _ _ v).mpr (.inr ⟨u, e, ih' u i⟩)
  | task _ ih =>
    have ih := ih (by cases gs (by simp) with | task h => exact h) (by cases gt (by simp) with | task h => exact h)
    intro v is
    have is := (W.task _ v).mp is
    exact (W.task _ v).mpr ⟨is.1, fun u e => ih u (is.2 u e)⟩
  | settled _ ih =>
    have ih := ih (by cases gs (by simp) with | settled h => exact h) (by cases gt (by simp) with | settled h => exact h)
    intro v is
    rcases (W.settled _ v).mp is with ⟨u, e, i⟩ | c
    · exact (W.settled _ v).mpr (.inl ⟨u, e, ih u i⟩)
    · exact (W.settled _ v).mpr (.inr c)
  | @func a ps qs ps' qs' r r' t t' acc pos _ ihp ihr =>
    have ws : ShapedTy H Δ (FuncSig.mk a ps qs r t).raw := gs (by simp)
    have wt : ShapedTy H Δ (FuncSig.mk a ps' qs' r' t').raw := gt (by simp)
    intro v is
    obtain ⟨f, tk, rt⟩ := (W.func ⟨a, ps, qs, r, t⟩ ws v).mp is
    refine (W.func ⟨a, ps', qs', r', t'⟩ wt v).mpr ⟨f, fun args pass => tk args ⟨acc _ pass.1, fun i x e => ?_⟩,
      fun u e => ihr (good_ret ws) (good_ret wt) u (rt u e)⟩
    obtain ⟨p', e', is'⟩ := pass.2 i x e
    have some_ : ((FuncSig.mk a ps qs r t).at i).isSome = true :=
      (FuncSig.at_isSome_iff _ i).mpr ⟨args.length, (List.getElem?_eq_some_iff.mp e).1, acc _ pass.1⟩
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp some_
    exact ⟨p, ep, ihp i p p' e' ep (fun _ => good_at wt e') (fun _ => good_at ws ep) x is'⟩

/-! ## A world in which nothing else holds -/

/-- Its values: one of each type that is not put together from others, and what is put together. -/
inductive Val where
  | nothing
  | atom (t : Ty)
  | empty
  | layer (v : Val)
  | ok (v : Val)
  | err (v : Val)
  | finished (v : Val)
  | cancelled
  | task (v : Val)

def Atomic : Ty → Prop
  | .void | .option _ | .result _ _ | .settled _ | .task _ => False
  | _ => True

def Val.Is (H : Hier) (Δ : Env) : Val → Ty → Prop
  | .nothing, t => t = .void
  | .atom s, t => Atomic s ∧ ShapedTy H Δ s ∧ Keeps H Δ s t
  | .empty, t => ∃ u, t = .option u
  | .layer v, t => ∃ u, t = .option u ∧ v.Is H Δ u
  | .ok v, t => ∃ a e, t = .result a e ∧ v.Is H Δ a
  | .err v, t => ∃ a e, t = .result a e ∧ v.Is H Δ e
  | .finished v, t => ∃ r, t = .settled r ∧ v.Is H Δ r
  | .cancelled, t => ∃ r, t = .settled r
  | .task v, t => ∃ r, t = .task r ∧ v.Is H Δ r

variable {H : Hier} {Δ : Env}

theorem atom_is {t : Ty} (a : Atomic t) (w : ShapedTy H Δ t) : (Val.atom t).Is H Δ t := ⟨a, w, .refl _⟩

theorem raw_inj {s s' : FuncSig} (h : s.raw = s'.raw) : s = s' := by
  cases s; cases s'; simpa [FuncSig.raw] using h

theorem Val.mono (v : Val) : ∀ {s t : Ty}, Keeps H Δ s t → v.Is H Δ s → v.Is H Δ t := by
  induction v with
  | nothing => rintro s t k rfl; exact fixed_left rfl k
  | atom u => rintro s t k ⟨a, w, h⟩; exact ⟨a, w, h.trans k⟩
  | empty => rintro s t k ⟨u, rfl⟩; obtain ⟨w, e, _⟩ := option_left k; exact ⟨w, e⟩
  | layer v ih => rintro s t k ⟨u, rfl, i⟩; obtain ⟨w, e, k⟩ := option_left k; exact ⟨w, e, ih k i⟩
  | ok v ih => rintro s t k ⟨a, b, rfl, i⟩; obtain ⟨w, e, k, _⟩ := result_left k; exact ⟨_, _, e, ih k i⟩
  | err v ih => rintro s t k ⟨a, b, rfl, i⟩; obtain ⟨w, e, _, k⟩ := result_left k; exact ⟨_, _, e, ih k i⟩
  | finished v ih => rintro s t k ⟨r, rfl, i⟩; obtain ⟨w, e, k⟩ := settled_left k; exact ⟨w, e, ih k i⟩
  | cancelled => rintro s t k ⟨r, rfl⟩; obtain ⟨w, e, _⟩ := settled_left k; exact ⟨w, e⟩
  | task v ih => rintro s t k ⟨r, rfl, i⟩; obtain ⟨w, e, k⟩ := task_left k; exact ⟨w, e, ih k i⟩

/-- Every type has a value here, also one that no program can build. -/
theorem Val.some_value : ∀ t : Ty, Good H Δ t → ∃ v : Val, v.Is H Δ t
  | .void, _ => ⟨.nothing, rfl⟩
  | .option _, _ => ⟨.empty, _, rfl⟩
  | .settled _, _ => ⟨.cancelled, _, rfl⟩
  | .task r, g => by
    obtain ⟨v, i⟩ := Val.some_value r (by cases g (by simp) with | task h => exact h)
    exact ⟨.task v, _, rfl, i⟩
  | .result a e, g => by
    obtain ⟨v, i⟩ := Val.some_value a (fun _ => by cases g (by simp) with | result h _ => exact h)
    exact ⟨.ok v, _, _, rfl, i⟩
  | .variant, g | .builtin _, g | .cls _ _, g | .iface _ _, g | .struct_ _ _, g | .enum_ _ _, g | .packedScene _, g
  | .array _, g | .dict _ _, g | .func _ _ _ _ _, g | .signal _ _, g | .record _ _, g | .param _, g =>
    ⟨_, atom_is (by exact trivial) (g (by simp))⟩

/-- What holds for the values of this world, the text allows. -/
theorem Val.keeps : ∀ s : Ty, Good H Δ s → ∀ t, (∀ v : Val, v.Is H Δ s → v.Is H Δ t) → Keeps H Δ s t
  | .void, _, t, h => by have := h .nothing rfl; cases (show t = .void from this); exact .refl _
  | .option s, g, t, h => by
    obtain ⟨u, rfl⟩ := h .empty ⟨_, rfl⟩
    refine .option (Val.keeps s (fun _ => by cases g (by simp) with | option h => exact h) u fun v i => ?_)
    obtain ⟨_, e, i⟩ := h (.layer v) ⟨_, rfl, i⟩
    cases e; exact i
  | .settled s, g, t, h => by
    obtain ⟨u, rfl⟩ := h .cancelled ⟨_, rfl⟩
    refine .settled (Val.keeps s (by cases g (by simp) with | settled h => exact h) u fun v i => ?_)
    obtain ⟨_, e, i⟩ := h (.finished v) ⟨_, rfl, i⟩
    cases e; exact i
  | .task s, g, t, h => by
    have g' : Good H Δ s := by cases g (by simp) with | task h => exact h
    obtain ⟨v, i⟩ := Val.some_value s g'
    obtain ⟨u, rfl, _⟩ := h (.task v) ⟨_, rfl, i⟩
    refine .task (Val.keeps s g' u fun v i => ?_)
    obtain ⟨_, e, i⟩ := h (.task v) ⟨_, rfl, i⟩
    cases e; exact i
  | .result a e, g, t, h => by
    have ga : Good H Δ a := fun _ => by cases g (by simp) with | result h _ => exact h
    have ge : Good H Δ e := fun _ => by cases g (by simp) with | result _ h => exact h
    obtain ⟨v, i⟩ := Val.some_value a ga
    obtain ⟨b, f, rfl, _⟩ := h (.ok v) ⟨_, _, rfl, i⟩
    refine .result (Val.keeps a ga b fun v i => ?_) (Val.keeps e ge f fun v i => ?_)
    · obtain ⟨_, _, e, i⟩ := h (.ok v) ⟨_, _, rfl, i⟩; cases e; exact i
    · obtain ⟨_, _, e, i⟩ := h (.err v) ⟨_, _, rfl, i⟩; cases e; exact i
  | .variant, g, t, h | .builtin _, g, t, h | .cls _ _, g, t, h | .iface _ _, g, t, h | .struct_ _ _, g, t, h
  | .enum_ _ _, g, t, h | .packedScene _, g, t, h | .array _, g, t, h | .dict _ _, g, t, h | .func _ _ _ _ _, g, t, h
  | .signal _ _, g, t, h | .record _ _, g, t, h | .param _, g, t, h =>
    (h _ (atom_is (by exact trivial) (g (by simp)))).2.2

theorem Val.same (wf : Shaped H) {s t : Ty} (gs : ShapedTy H Δ s) (gt : ShapedTy H Δ t) :
    (∀ v : Val, v.Is H Δ s ↔ v.Is H Δ t) ↔ s = t :=
  ⟨fun h => (Val.keeps s (fun _ => gs) t fun v => (h v).mp).antisymm wf gs gt (Val.keeps t (fun _ => gt) s fun v => (h v).mpr),
    fun e _ => e ▸ .rfl⟩

theorem Val.at_ {G : FuncSig} (w : ShapedTy H Δ G.raw) (j : Nat) : ∃ y : Val, ∀ p, G.at j = some p → y.Is H Δ p := by
  cases e : G.at j with
  | none => exact ⟨.nothing, nofun⟩
  | some p => exact (Val.some_value p fun _ => good_at w e).imp fun y i q e => by cases e; exact i

/-- A call of `n` arguments with `x` at the place `i`. -/
theorem Val.call {G : FuncSig} (w : ShapedTy H Δ G.raw) (n : Nat) (acc : G.Accepts n) (i : Nat) (x : Val)
    (is : ∀ p, G.at i = some p → x.Is H Δ p) : ∃ args : List Val, args.length = n ∧
      Passes (fun t v => v.Is H Δ t) G args ∧ (i < n → args[i]? = some x) := by
  let pick (j : Nat) : Val := if j = i then x else Classical.choose (Val.at_ w j)
  have picked (j : Nat) : ∀ p, G.at j = some p → (pick j).Is H Δ p := by
    by_cases e : j = i
    · subst e; simpa [pick] using is
    · simpa [pick, e] using Classical.choose_spec (Val.at_ w j)
  refine ⟨(List.range n).map pick, by simp, ⟨by simpa using acc, fun j y e => ?_⟩, fun l => by simp [l, pick]⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨k, e, rfl⟩ := e
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp e
  simp only [List.length_range, List.getElem_range] at l ⊢
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.mp ((FuncSig.at_isSome_iff G j).mpr ⟨n, l, acc⟩)
  exact ⟨p, e, picked j p e⟩

/-- The world of these values. -/
def generic (H : Hier) (Δ : Env) (wf : Shaped H) : World H Δ where
  V := Val
  Is t v := v.Is H Δ t
  declared _ _ v u := v.mono (.sub u.sub)
  empty := .empty
  layer := .layer
  option t v := by
    cases v with
    | atom s =>
      refine ⟨fun ⟨a, _, k⟩ => ?_, by simp⟩
      obtain ⟨u, rfl, _⟩ := option_right k
      exact a.elim
    | _ => simp only [Val.Is]; grind
  ok := .ok
  err := .err
  result a e v := by
    cases v with
    | atom s =>
      refine ⟨fun ⟨a, _, k⟩ => ?_, by simp⟩
      obtain ⟨u, rfl, _⟩ := result_right k
      exact a.elim
    | _ => simp only [Val.Is]; grind
  finished := .finished
  Cancelled v := v = .cancelled
  settled r v := by
    cases v with
    | atom s =>
      refine ⟨fun ⟨a, _, k⟩ => ?_, by simp⟩
      obtain ⟨u, rfl, _⟩ := settled_right k
      exact a.elim
    | _ => simp only [Val.Is]; grind
  Task v := ∃ w, v = .task w
  ends v u := v = .task u
  task r v := by
    cases v with
    | atom s =>
      refine ⟨fun ⟨a, _, k⟩ => ?_, by simp⟩
      obtain ⟨u, rfl, _⟩ := task_right k
      exact a.elim
    | _ => simp only [Val.Is]; grind
  Func a v := ∃ s : FuncSig, s.async = a ∧ ShapedTy H Δ s.raw ∧ v = .atom s.raw
  takes v args := ∃ s : FuncSig, v = .atom s.raw ∧ Passes (fun t v => Val.Is H Δ v t) s args
  returns v u := ∃ s : FuncSig, v = .atom s.raw ∧ u.Is H Δ s.ret
  func G w v := by
    constructor
    · intro is
      cases v with
      | atom f =>
        obtain ⟨_, wf, k⟩ := is
        obtain ⟨e, as, acc, pos, ret⟩ := keeps_func_right k
        rw [e] at wf ⊢
        refine ⟨⟨_, as, wf, rfl⟩, fun args pass => ⟨_, rfl, acc _ pass.1, fun i x e => ?_⟩, ?_⟩
        · obtain ⟨p', e', is'⟩ := pass.2 i x e
          obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
            ((FuncSig.at_isSome_iff f.sig i).mpr ⟨args.length, (List.getElem?_eq_some_iff.mp e).1, acc _ pass.1⟩)
          exact ⟨p, ep, x.mono (pos i _ _ e' ep) is'⟩
        · rintro u ⟨s, e, i⟩
          cases raw_inj (Val.atom.inj e)
          exact u.mono ret i
      | _ => simp [Val.Is, FuncSig.raw] at is
    · rintro ⟨⟨s, as, ws, rfl⟩, tk, rt⟩
      have passes {args : List Val} (p : Passes (fun t v => v.Is H Δ t) G args) : Passes (fun t v => v.Is H Δ t) s args := by
        obtain ⟨s', e, h⟩ := tk args p
        cases raw_inj (Val.atom.inj e); exact h
      refine ⟨trivial, ws, ?_⟩
      obtain ⟨a, ps, qs, r, t⟩ := s
      obtain ⟨a', ps', qs', r', t'⟩ := G
      cases as
      refine .func (fun n acc => ?_) (fun i p p' e' e => ?_) ?_
      · obtain ⟨x, is⟩ := Val.at_ w n
        obtain ⟨args, l, p, _⟩ := Val.call w n acc n x is
        exact l ▸ (passes p).1
      · refine Val.keeps _ (fun _ => good_at w e') _ fun x is => ?_
        obtain ⟨n, l, acc⟩ := (FuncSig.at_isSome_iff _ i).mp (by rw [e']; rfl)
        obtain ⟨args, _, ps, at_⟩ := Val.call w n acc i x fun q e => by cases e'.symm.trans e; exact is
        obtain ⟨q, e2, is⟩ := (passes ps).2 i x (at_ l)
        cases e.symm.trans e2; exact is
      · exact Val.keeps _ (good_ret ws) _ fun u i => rt u ⟨_, rfl, i⟩
  Array v := ∃ t, ShapedTy H Δ t ∧ v = .atom (.array t)
  mayHold v u := (∃ t, v = .atom (.array t) ∧ u.Is H Δ t) ∨ ∃ k t, v = .atom (.dict k t) ∧ u.Is H Δ t
  array t w v := by
    constructor
    · intro is
      cases v with
      | atom s =>
        obtain ⟨_, ws, k⟩ := is
        cases fixed_right rfl k
        exact ⟨⟨_, w, rfl⟩, fun u => by simp⟩
      | _ => simp [Val.Is] at is
    · rintro ⟨⟨s, ws, rfl⟩, h⟩
      cases (Val.same wf ws w).mp fun u => by simpa using h u
      exact ⟨trivial, .array w, .refl _⟩
  Dict v := ∃ k t, ShapedTy H Δ k ∧ ShapedTy H Δ t ∧ v = .atom (.dict k t)
  mayKey v u := ∃ k t, v = .atom (.dict k t) ∧ u.Is H Δ k
  dict k t wk wt v := by
    constructor
    · intro is
      cases v with
      | atom s =>
        obtain ⟨_, ws, k⟩ := is
        cases fixed_right rfl k
        exact ⟨⟨_, _, wk, wt, rfl⟩, fun u => by grind, fun u => by grind⟩
      | _ => simp [Val.Is] at is
    · rintro ⟨⟨k', t', wk', wt', rfl⟩, hk, ht⟩
      cases (Val.same wf wk' wk).mp fun u => by have := hk u; grind
      cases (Val.same wf wt' wt).mp fun u => by have := ht u; grind
      exact ⟨trivial, .dict wk wt, .refl _⟩
  Signal v n := ∃ ps : List Ty, ps.length = n ∧ (∀ p ∈ ps, ShapedTy H Δ p) ∧ v = .atom (.signal () ps)
  mayCarry v i u := ∃ ps p, v = .atom (.signal () ps) ∧ ps[i]? = some p ∧ u.Is H Δ p
  signal ps w v := by
    constructor
    · intro is
      cases v with
      | atom s =>
        obtain ⟨_, ws, k⟩ := is
        cases fixed_right rfl k
        exact ⟨⟨_, rfl, w, rfl⟩, fun i p e u => by simp [e]⟩
      | _ => simp [Val.Is] at is
    · rintro ⟨⟨qs, l, w', rfl⟩, h⟩
      have : qs = ps := by
        refine List.ext_getElem l fun i a b => ?_
        refine (Val.same wf (w' _ (List.getElem_mem a)) (w _ (List.getElem_mem b))).mp fun u => ?_
        have := h i ps[i] (List.getElem?_eq_getElem b) u
        simpa [List.getElem?_eq_getElem a] using this
      cases this
      exact ⟨trivial, .signal w, .refl _⟩
  Scene v := ∃ t, ShapedTy H Δ (.packedScene t) ∧ v = .atom (.packedScene t)
  root v u := ∃ t, v = .atom (.packedScene t) ∧ u.Is H Δ t
  scene t o v := by
    constructor
    · intro is
      cases v with
      | atom s =>
        obtain ⟨_, ws, k⟩ := is
        obtain ⟨a, rfl, below⟩ := below_scene (k.sub_of_object trivial) t rfl
        refine ⟨⟨_, ws, rfl⟩, ?_⟩
        have k : Keeps H Δ a t := .sub below
        rintro u ⟨_, e, i⟩
        cases e
        exact u.mono k i
      | _ => simp [Val.Is] at is
    · rintro ⟨⟨s, ws, rfl⟩, h⟩
      have k := Val.keeps s (fun _ => by cases ws with | packedScene h => exact h) t fun u i => h u ⟨_, rfl, i⟩
      exact ⟨trivial, ws, .sub (.scene (k.sub_of_object o))⟩

/-- `s ⊑ t` (02 §2.6.2 item 3) is what holds in every world that the declarations allow. -/
theorem keeps_derived (wf : Shaped H) {s t : Ty} (gs : Good H Δ s) (gt : Good H Δ t) :
    Keeps H Δ s t ↔ ∀ (W : World H Δ) v, W.Is s v → W.Is t v :=
  ⟨fun k => Keeps.holds k gs gt, fun h => Val.keeps s gs t (h (generic H Δ wf))⟩

/-- One type is what no world tells apart (02 §2.6.2 item 1), for types in normal form. -/
theorem same_derived (wf : Shaped H) {s t : Ty} (gs : ShapedTy H Δ s) (gt : ShapedTy H Δ t) :
    s = t ↔ ∀ (W : World H Δ) v, W.Is s v ↔ W.Is t v :=
  ⟨fun e _ _ => e ▸ .rfl, fun h => (Val.same wf gs gt).mp (h (generic H Δ wf))⟩

/-- The nominal order (02 §2.6.2 item 2) is the same between references to objects. Two declarations with the same members
are not below each other: `generic` is a world where an instance of the one is none of the other. -/
theorem below_derived (wf : Shaped H) {s t : Ty} (gs : ShapedTy H Δ s) (gt : ShapedTy H Δ t) (o : IsObject Δ s) :
    Sub H Δ s t ↔ ∀ (W : World H Δ) v, W.Is s v → W.Is t v :=
  ⟨fun k => Sub.holds k, fun h => ((keeps_derived wf (fun _ => gs) fun _ => gt).mpr h).sub_of_object' o⟩

/-! ## Each constructor -/

/-- What others may write and read through another name leaves an array one element type (02 §2.6.2 item 3). -/
theorem array_fixed {s t : Ty} : Keeps H Δ (.array s) (.array t) ↔ s = t :=
  ⟨fun k => by cases fixed_left rfl k; rfl, fun e => e ▸ .refl _⟩

theorem dict_fixed {k v k' v' : Ty} : Keeps H Δ (.dict k v) (.dict k' v') ↔ k = k' ∧ v = v' :=
  ⟨fun k => by cases fixed_left rfl k; exact ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => e ▸ e' ▸ .refl _⟩

theorem signal_fixed {ps qs : List Ty} : Keeps H Δ (.signal () ps) (.signal () qs) ↔ ps = qs :=
  ⟨fun k => by cases fixed_left rfl k; rfl, fun e => e ▸ .refl _⟩

theorem void_alone {t : Ty} : (Keeps H Δ .void t ↔ t = .void) ∧ (Keeps H Δ t .void ↔ t = .void) :=
  ⟨⟨fixed_left rfl, fun e => e ▸ .refl _⟩, ⟨fixed_right rfl, fun e => e ▸ .refl _⟩⟩

theorem inside_iff {a b e f : Ty} :
    (Keeps H Δ (.option a) (.option b) ↔ Keeps H Δ a b) ∧ (Keeps H Δ (.task a) (.task b) ↔ Keeps H Δ a b) ∧
    (Keeps H Δ (.settled a) (.settled b) ↔ Keeps H Δ a b) ∧
    (Keeps H Δ (.result a e) (.result b f) ↔ Keeps H Δ a b ∧ Keeps H Δ e f) := by
  refine ⟨⟨fun k => ?_, .option⟩, ⟨fun k => ?_, .task⟩, ⟨fun k => ?_, .settled⟩, ⟨fun k => ?_, fun k => .result k.1 k.2⟩⟩
  · obtain ⟨_, e, k⟩ := option_left k; cases e; exact k
  · obtain ⟨_, e, k⟩ := task_left k; cases e; exact k
  · obtain ⟨_, e, k⟩ := settled_left k; cases e; exact k
  · obtain ⟨w, eq, l, r⟩ := result_left k; clear k; cases eq; exact ⟨l, r⟩

/-- One signature for another (02 §2.6.3 item 1): the same async, every number of arguments, contravariant parameters and a
covariant result. `keeps_derived` says why: a function can only be called. -/
theorem signature_iff {F G : FuncSig} : Keeps H Δ F.raw G.raw ↔
    F.async = G.async ∧ (∀ n, G.Accepts n → F.Accepts n) ∧
    (∀ i p' p, G.at i = some p' → F.at i = some p → Keeps H Δ p' p) ∧ Keeps H Δ F.ret G.ret := by
  constructor
  · intro k
    obtain ⟨e, a, n, p, r⟩ := keeps_func_left k
    cases raw_inj e
    exact ⟨a, n, fun i p' q e e' => p i q p' e e', r⟩
  · rintro ⟨a, n, p, r⟩
    obtain ⟨a', ps, qs, r', t⟩ := F
    obtain ⟨a'', ps', qs', r'', t'⟩ := G
    cases a
    exact .func n (fun i q p' e e' => p i p' q e e') r

/-- A method that takes two numbers of arguments takes every number between them. So one that has to serve several takes all from the least to the
largest, and the smallest set that it can take is that interval (03 §3.1.3 point 1). -/
theorem accepts_between {F : FuncSig} {a b n : Nat} (ha : F.Accepts a) (hb : F.Accepts b) (l : a ≤ n) (u : n ≤ b) : F.Accepts n :=
  ⟨Nat.le_trans ha.1 l, hb.2.imp id fun h => Nat.le_trans u h⟩

theorem between_met : (⟨false, [], [.variant, .variant], none, .void⟩ : FuncSig).Accepts 1 :=
  accepts_between (a := 0) (b := 2) ⟨by simp, .inr (by simp)⟩ ⟨by simp, .inr (by simp)⟩ (by omega) (by omega)
met accepts_between by between_met

/-- A property of an interface is a function that reads and, unless it is `@readonly`, one that writes (02 §2.6.3 item 4). -/
theorem property_derived {u t t' : Ty} {w : Option Ty} (ps : List Ty) :
    (Fulfils H Δ (.prop u w) (.prop t none) ↔ Keeps H Δ (.func false [] [] none u) (.func false [] [] none t)) ∧
    (∀ v, Fulfils H Δ (.prop u (some v)) (.prop t (some t')) ↔ Keeps H Δ (.func false [] [] none u) (.func false [] [] none t) ∧
      Keeps H Δ (.func false [v] [] none .void) (.func false [t'] [] none .void)) ∧
    ¬ Fulfils H Δ (.prop u none) (.prop t (some t')) ∧
    ∀ qs, Fulfils H Δ (.signal ps) (.signal qs) ↔ Keeps H Δ (.signal () ps) (.signal () qs) := by
  have read (a b : Ty) : Keeps H Δ (.func false [] [] none a) (.func false [] [] none b) ↔ Keeps H Δ a b := by
    refine (signature_iff (F := ⟨false, [], [], none, a⟩) (G := ⟨false, [], [], none, b⟩)).trans ⟨fun k => k.2.2.2, fun k => ⟨rfl, fun _ => id, ?_, k⟩⟩
    intro i p' p e; simp [FuncSig.at] at e
  have write (a b : Ty) : Keeps H Δ (.func false [a] [] none .void) (.func false [b] [] none .void) ↔ Keeps H Δ b a := by
    refine (signature_iff (F := ⟨false, [a], [], none, .void⟩) (G := ⟨false, [b], [], none, .void⟩)).trans
      ⟨fun k => k.2.2.1 0 b a rfl rfl, fun k => ⟨rfl, fun _ => id, ?_, .refl _⟩⟩
    intro i p' p e e'
    cases i with
    | zero => cases e; cases e'; exact k
    | succ i => simp [FuncSig.at] at e
  refine ⟨(read u t).symm, fun v => ?_, ?_, fun qs => signal_fixed.symm⟩
  · rw [read, write]
    exact ⟨fun ⟨a, _, e, b⟩ => by cases e; exact ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, v, rfl, b⟩⟩
  · rintro ⟨_, _, e, _⟩; cases e

/-- What was proved of a generic method that stands for another holds for all type arguments that the other takes (02 §2.6.3
item 1): the signatures fit, and the bounds that it asks for are met. -/
theorem generic_stands (wf : Shaped H) {Δ' : Env} {σ : Subst Unit} {F G : MethodSig} (r : Replaces H Δ F G)
    (hσ : Meets H (G.typeParams ++ Δ) Δ' σ) :
    Keeps H Δ' ((F.at G.typeParams).ty.subst σ) (G.sig.ty.subst σ) ∧
    ∀ p a, (p, a) ∈ F.typeParams.zip (G.typeParams.map TypeParam.ty) → ∀ u ∈ p.bound.uppers,
      Sub H Δ' (a.subst σ) ((u.ty.subst (.of F.typeParams (G.typeParams.map TypeParam.ty))).subst σ) :=
  ⟨r.2.subst wf hσ, fun p a m u mu => ((r.1.2 p a m).1 u mu).subst wf hσ⟩

def plainMethod : MethodSig := ⟨[], ⟨false, [], [], none, .void⟩⟩

theorem generic_met : Keeps SpecAudit.H [] ((plainMethod.at []).ty.subst []) (plainMethod.sig.ty.subst []) :=
  (generic_stands (Δ := []) (F := plainMethod) (G := plainMethod) SpecAudit.shaped ⟨⟨rfl, nofun⟩, .refl _⟩ nofun).1
met generic_stands by generic_met

/-! ## What the text refuses without a reason from here

A record is read and never written. With the law that it is its parts, a record of `Node2D`s would be one of `Node`s in every
world, so the text is narrower than principles 3 and 4.22 ask for. -/

theorem record_could (W : World H Δ) (parts : List NameId → W.V → List W.V → Prop)
    (record : ∀ ns ts v, W.Is (.record ns ts) v ↔ ∃ us : List W.V, parts ns v us ∧ us.length = ts.length ∧ ∀ (i : Nat) t u, ts[i]? = some t → us[i]? = some u → W.Is t u)
    {ns : List NameId} {ss ts : List Ty} (l : ss.length = ts.length)
    (k : ∀ (i : Nat) s t, ss[i]? = some s → ts[i]? = some t → ∀ v, W.Is s v → W.Is t v) :
    ∀ v, W.Is (.record ns ss) v → W.Is (.record ns ts) v := by
  intro v is
  obtain ⟨us, p, n, h⟩ := (record _ _ _).mp is
  refine (record _ _ _).mpr ⟨us, p, n.trans l, fun i t u e e' => ?_⟩
  have : i < ss.length := by rw [l]; exact (List.getElem?_eq_some_iff.mp e).1
  exact k i _ t (List.getElem?_eq_getElem this) e u (h i _ u (List.getElem?_eq_getElem this) e')

theorem record_refused : ¬ Keeps SpecAudit.H [] (.record [1, 2] [SpecAudit.Node2D, SpecAudit.Node2D]) (.record [1, 2] [SpecAudit.Node, SpecAudit.Node]) :=
  fun k => by have := fixed_left rfl k; simp [SpecAudit.eng] at this

/-! ## The premises can be met -/

theorem keeps_met : (Keeps SpecAudit.H [] (.option SpecAudit.Node2D) (.option SpecAudit.Node) ↔
    ∀ (W : World SpecAudit.H []) v, W.Is (.option SpecAudit.Node2D) v → W.Is (.option SpecAudit.Node) v) :=
  keeps_derived SpecAudit.shaped (fun _ => .option (SpecAudit.shaped_cls rfl rfl)) fun _ => .option (SpecAudit.shaped_cls rfl rfl)
met keeps_derived by keeps_met

theorem same_met : SpecAudit.Node = SpecAudit.Node ↔ ∀ (W : World SpecAudit.H []) v, W.Is SpecAudit.Node v ↔ W.Is SpecAudit.Node v :=
  same_derived SpecAudit.shaped (SpecAudit.shaped_cls rfl rfl) (SpecAudit.shaped_cls rfl rfl)
met same_derived by same_met

theorem below_met : Sub SpecAudit.H [] SpecAudit.A SpecAudit.I ↔ ∀ (W : World SpecAudit.H []) v, W.Is SpecAudit.A v → W.Is SpecAudit.I v :=
  below_derived SpecAudit.shaped (SpecAudit.shaped_cls rfl rfl) (.iface rfl rfl (by simp)) trivial
met below_derived by below_met

end Basis
