import Front.Check.Names

/-
What a body knows of its place, asked once.

`bare` (Check/Names.lean) says what a name alone stands for, and is what the proofs about
names speak of. For every name it asks for the declarations around the body again, for their
type parameters and for the number of classes: of the questions of a body, about half. Here
the same is worked out once (`here`), and `bareIn` looks a name up with it. That the two give
the same is proved (`bareIn_same`).

`here` rests on facts alone, which no repair changes. So a step that is made with it is the
same step before and after one.
-/

namespace Check
open Types Out
open Front (DeclView Decl)

/-- A declaration around the place. -/
structure Around where
  decl  : DeclId
  entry : Decl
  /-- The type parameters of the scopes from the outermost to it, as arguments. -/
  args  : List View
  deriving Inhabited

structure Here where
  site   : Site
  /-- The nearest first. One that the project does not have is left out. -/
  levels : List Around
  /-- The declarations around the place, as `hidden` wants them. -/
  around : List DeclId
  bound  : Nat
  /-- The place is the number of a case, where the cases before it have names too (§2.1.4). -/
  isCase : Bool
  deriving Inhabited

def levelsOf (v : DeclView) : List DeclId → List Around
  | [] => []
  | d :: ds => match v.decl? d with
    | some entry => { decl := d, entry, args := (v.scopeIds d).map .param } :: levelsOf v ds
    | none => levelsOf v ds

def here (v : DeclView) (p : Site) : Here where
  site := p
  levels := levelsOf v (v.around p.decl)
  around := v.around p.decl
  bound := v.walkBound
  isCase := (v.decl? p.decl).any (·.kind == .case)

section
variable {σ : Type} [Info σ]

/-- `inherited`, for a class that is known to be one of a script. -/
def inheritedIn (h : Here) (a : Around) (n : NameId) : J σ (Option Member) :=
  match h.bound with
  | 0 => .stop (.item (.cls a.decl))
  | k + 1 => do
    match ← ownMember a.decl n with
    | some (m, e) => return some (.script m e a.args)
    | none =>
      match ← .item (.base a.decl) with
      | none => .stop (.item (.base a.decl))
      | some b => inherited n k b.cls (through (← paramsAt a.decl) a.args b.args) [a.decl]

def levelIn (h : Here) (n : NameId) (inner : Bool) (a : Around) : J σ (Option (Member ⊕ TypeParamId) × Bool) := do
  let m ← (match a.entry.kind with
    | .cls => inheritedIn h a n
    | .struct_ => do return (← ownMember a.decl n).map fun (m, x) => .script m x a.args
    | _ => pure none : J σ (Option Member))
  match m with
  | some m => if inner || m.static then return (some (.inl m), false) else return (param, true)
  | none => return (param, false)
where
  param : Option (Member ⊕ TypeParamId) := (a.entry.typeParams.idxOf? n).map fun i => .inr ⟨a.decl, i⟩

/-- `bare`, with what is known of the place. -/
def bareIn (h : Here) (at_ : UInt32) (n : NameId) : J σ Thing :=
  if h.isCase then bare h.site at_ n else go true false h.levels
where
  go (inner instance_ : Bool) : List Around → J σ Thing
    | a :: as => do
      let (m, other) ← levelIn h n inner a
      match m with
      | some (.inr x) => return .type (.type (.param x))
      | some (.inl m) =>
        if !m.static && !h.site.self then .refuse .noSelf ⟨h.site.piece, .node at_⟩
        else m.use h.site at_ n
      | none => go (inner && !(a.entry.kind matches .cls | .struct_)) (instance_ || other) as
    | [] => do
      match ← global ⟨h.site.piece, .node at_⟩ n with
      | some t => return t
      | none =>
        if let some r ← hidden h.around then .stop r
        else if instance_ then .refuse .noSelf ⟨h.site.piece, .node at_⟩
        else .refuse (.undeclared n) ⟨h.site.piece, .name at_⟩

/-! ## The same as `bare` -/

/-- They give the same with the facts of `v`. -/
def SameIn {α : Type} (v : DeclView) (j k : J σ α) : Prop := ∀ s, j.run v s = k.run v s

theorem SameIn.bind {α β : Type} {v : DeclView} {j k : J σ α} {f g : α → J σ β} (h : SameIn v j k)
    (i : ∀ a, SameIn v (f a) (g a)) : SameIn v (j >>= f) (k >>= g) := by
  intro s
  show (Judge.bind j f).run v s = (Judge.bind k g).run v s
  simp only [Judge.bind, h s]
  split
  · simp only [i _ s]
  · rfl

/-- A question that the facts answer can be answered before. -/
theorem SameIn.known {α β : Type} {v : DeclView} (f : DeclView → α) (e : ∀ v w, v.fact = w.fact → f v = f w)
    (k : α → J σ β) : SameIn v (ofFacts f e >>= k) (k (f v)) := by
  intro s
  show (Judge.bind (ofFacts f e) k).run v s = _
  simp [Judge.bind, ofFacts]

theorem SameIn.gives {α β : Type} {v : DeclView} {f : DeclView → α} {e : ∀ v w, v.fact = w.fact → f v = f w}
    {k : α → J σ β} {a : α} (h : f v = a) : SameIn v (ofFacts f e >>= k) (k a) := h ▸ SameIn.known f e k

theorem SameIn.asked {β : Type} {v : DeclView} (f : Front.Fact) (k : f.Ans → J σ β) :
    SameIn v ((Judge.fact f : J σ f.Ans) >>= k) (k (v.fact f)) := by
  intro s
  show (Judge.bind (Judge.fact f) k).run v s = _
  simp [Judge.bind, Judge.fact]

theorem SameIn.trans {α : Type} {v : DeclView} {i j k : J σ α} (h : SameIn v i j) (l : SameIn v j k) : SameIn v i k :=
  fun s => (h s).trans (l s)

theorem SameIn.symm {α : Type} {v : DeclView} {i j : J σ α} (h : SameIn v i j) : SameIn v j i := fun s => (h s).symm

theorem SameIn.rfl {α : Type} {v : DeclView} {i : J σ α} : SameIn v i i := fun _ => Eq.refl _

theorem SameIn.first {α β : Type} {v : DeclView} (a : α) (f : α → J σ β) : SameIn v (pure a >>= f) (f a) := by
  intro s
  show (Judge.bind (Judge.pure a) f).run v s = _
  simp [Judge.bind, Judge.pure]

theorem SameIn.assoc {α β γ : Type} {v : DeclView} (j : J σ α) (f : α → J σ β) (g : β → J σ γ) :
    SameIn v (j >>= f >>= g) (j >>= fun a => f a >>= g) := by
  intro s
  show (Judge.bind (Judge.bind j f) g).run v s = (Judge.bind j fun a => Judge.bind (f a) g).run v s
  simp only [Judge.bind]
  rcases j.run v s with ⟨_ | a, ds⟩
  · rfl
  · rcases h : (f a).run v s with ⟨_ | b, es⟩ <;> simp [show (f a).1 v s = _ from h]

theorem level_same {v : DeclView} {p : Site} (n : NameId) (inner : Bool) {d : DeclId} {e : Decl} (k : v.decl? d = some e) :
    SameIn v (levelIn (σ := σ) (here v p) n inner ⟨d, e, (v.scopeIds d).map .param⟩) (levelOf n inner d e) := by
  have args {β : Type} (f : List View → J σ β) : SameIn v (levelOf.argsAt d >>= f) (f ((v.scopeIds d).map .param)) := by
    intro s
    simp [levelOf.argsAt, paramsAt, bind, Judge.bind, ofFacts, pure, Judge.pure]
  unfold levelIn levelOf
  dsimp only
  refine SameIn.bind ?_ fun m => ?_
  · generalize e.kind = kind
    cases kind with
    | cls =>
      refine SameIn.symm (SameIn.trans (SameIn.known _ _ _) (SameIn.trans (args _) ?_))
      show SameIn v (inherited (σ := σ) n v.walkBound _ _) (inheritedIn (here v p) _ n)
      unfold inheritedIn
      rw [show (here v p).bound = v.walkBound from rfl]
      cases v.walkBound with
      | zero => exact .rfl
      | succ b =>
        show SameIn v (ascend (inherited.look n) baseArgs (fun _ => inherited.hostOf n) (b + 1) _ (.script d) []) _
        rw [ascend]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
        refine SameIn.trans (SameIn.asked _ _) ?_
        rw [show v.fact (.decl d) = some e from k]
        refine SameIn.trans (SameIn.assoc _ _ _) (SameIn.bind .rfl fun m => ?_)
        cases m with
        | some m => exact SameIn.first _ _
        | none =>
          refine SameIn.trans (SameIn.first _ _) (SameIn.bind .rfl fun b => ?_)
          cases b with
          | none => exact .rfl
          | some b => exact SameIn.trans (SameIn.assoc _ _ _) (SameIn.bind .rfl fun _ => SameIn.first _ _)
    | struct_ => exact SameIn.symm (args _)
    | _ => exact .rfl
  · exact .rfl

theorem go_same {v : DeclView} {p : Site} (at_ : UInt32) (n : NameId) : ∀ (ds : List DeclId) (inner instance_ : Bool),
    SameIn v (bareIn.go (here v p) at_ n inner instance_ (levelsOf v ds) : J σ _) (bare.go p at_ n inner instance_ ds)
  | [], inner, instance_ => by
    unfold bareIn.go bare.go levelsOf
    refine SameIn.bind .rfl fun t => ?_
    cases t with
    | some _ => exact .rfl
    | none => exact SameIn.symm (SameIn.known _ _ _)
  | d :: ds, inner, instance_ => by
    unfold bare.go
    refine SameIn.symm (SameIn.trans (SameIn.asked _ _) (SameIn.symm ?_))
    show SameIn v _ (match v.decl? d with | _ => _)
    unfold levelsOf
    cases k : v.decl? d with
    | none =>
      rw [show v.fact (.decl d) = none from k]
      exact go_same at_ n ds inner instance_
    | some e =>
      rw [show v.fact (.decl d) = some e from k]
      unfold bareIn.go
      refine SameIn.bind (level_same n inner k) fun r => ?_
      obtain ⟨m, other⟩ := r
      match m with
      | some (.inr x) => exact .rfl
      | some (.inl m) => exact .rfl
      | none => exact go_same at_ n ds _ _

/-- **With the scopes worked out once, a name stands for the same.** -/
theorem bareIn_same (v : DeclView) (p : Site) (at_ : UInt32) (n : NameId) :
    SameIn v (bareIn (here v p) at_ n : J σ _) (bare p at_ n) := by
  unfold bareIn
  split
  · exact .rfl
  · rename_i c
    unfold bare
    -- It is no case, so none stands before it.
    refine SameIn.symm (SameIn.trans (SameIn.gives (a := none) ?_) ?_)
    · split
      · rename_i e
        simp [here, e] at c
      · rfl
    · exact SameIn.trans (SameIn.known _ _ _) (SameIn.symm (go_same at_ n _ _ _))

end

end Check
