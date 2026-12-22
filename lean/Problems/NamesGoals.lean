import Front.Check.Names
import Front.Proof.Sample

/-
P70: names in expressions (docs/spec 02 §2.3, §2.4). The lookups of
`Front.Check.Names` find what its relations say.
-/

namespace Problems.P70
open Check Out Types
open Front (DeclView FactsOk ItemsOk Item)

/-- A project without an error in a header, all items worked out. -/
structure Sound (v : DeclView) : Prop where
  facts : FactsOk v
  items : ItemsOk v
  fine  : ∀ i : Item, i.failed (v.item i) = false
  /-- `cls` has the base that `base` found (`DeclView.solveCls`). -/
  links : ∀ c b, v.item (.base c) = some b → (v.item (.cls c)).says.base = b
  whole : ∀ d e, v.decl? d = some e → e.skipped = false
  heads : v.fact .headless = none

/-- The judge finds `a` and reports nothing. -/
def Gives {α : Type} (j : Judge St α) (v : DeclView) (s : St) (a : α) : Prop := j.run v s = (.ok a, [])

/-- It reports this one error there. -/
def Refuses {α : Type} (j : Judge St α) (v : DeclView) (s : St) (i : Issue) (at_ : Place) : Prop :=
  ∃ also, j.run v s = (.error (.here at_), [⟨i, .code at_, also⟩])

def InheritedGoal : Prop :=
  ∀ v s n c args, Sound v → v.declared c →
    ∃ x, Gives (inherited n v.walkBound c args) v s x ∧
      match x with
      | some m => Inherits v n c args m
      | none => ∀ m, ¬ Inherits v n c args m

def InheritsOneGoal : Prop :=
  ∀ v n c args m m', Inherits v n c args m → Inherits v n c args m' → m = m'

def MayUseGoal : Prop :=
  ∀ v s p d, Sound v → (v.decl? d).isSome = true → (v.decl? p.decl).isSome = true →
    ∃ b, Gives (mayUse p d) v s b ∧ (b = true ↔ MayUse v p d)

/-- The first scope that has the name decides (§2.3 point 4). -/
def Finds (v : DeclView) (p : Site) (n : NameId) (f : Found) : Prop :=
  ∃ before l after, scopes v p = before ++ l :: after ∧ Has v n l f ∧ ∀ k ∈ before, ∀ g, ¬ Has v n k g

def FindsOneGoal : Prop :=
  ∀ v p n f g, Finds v p n f → Finds v p n g → f = g

/-- In the number of a case: no case before it has the name, but it has itself or a
later one (§2.1.4 point 1). -/
def Later (v : DeclView) (p : Site) (n : NameId) : Prop :=
  ∃ e t before after, v.decl? p.decl = some e ∧ e.kind = .case ∧ e.parent = some t ∧
    v.fact (.members t) = before ++ p.decl :: after ∧
    (∀ m ∈ before, (v.decl? m).any (·.name == some n) = false) ∧
    ∃ m ∈ p.decl :: after, (v.decl? m).any (·.name == some n) = true

/-- What `bare` does with what a scope has. -/
def Answers (v : DeclView) (s : St) (p : Site) (at_ : UInt32) (n : NameId) : Found → Prop
  | .param x => Gives (bare p false at_ n) v s (.type (.type (.param x)))
  | .member m =>
    if m.static || p.self then
      match m with
      | .script d e args =>
        (MayUse v p d → (bare p false at_ n).run v s = (thingOf d e args).run v s) ∧
        (¬ MayUse v p d → Refuses (bare p false at_ n) v s (.notPub n) ⟨p.piece, .name at_⟩)
      | .host .. => (bare p false at_ n).run v s = (m.use p at_ n).run v s
    else Refuses (bare p false at_ n) v s .noSelf ⟨p.piece, .node at_⟩

def BareGoal : Prop :=
  ∀ v s p at_ n, Sound v → (v.decl? p.decl).isSome = true →
    (Later v p n → Refuses (bare p false at_ n) v s (.undeclared n) ⟨p.piece, .name at_⟩) ∧
    (¬ Later v p n → ∀ f, Finds v p n f → Answers v s p at_ n f)

/-- A name that no scope has stands for what lies outside every class. If there is
nothing either, it is `noSelf` where a class around the place has it for its instances,
and else `undeclared`. -/
def OutsideGoal : Prop :=
  ∀ v s p at_ n, Sound v → (v.decl? p.decl).isSome = true → ¬ Later v p n → (∀ f, ¬ Finds v p n f) →
    (∀ t, Gives (global n) v s (some t) → Gives (bare p false at_ n) v s t) ∧
    (Gives (global n) v s none →
      ((∃ d ∈ v.around p.decl, ∃ e m, v.decl? d = some e ∧ MemberOf v n d e m) →
        Refuses (bare p false at_ n) v s .noSelf ⟨p.piece, .node at_⟩) ∧
      ((∀ d ∈ v.around p.decl, ∀ e m, v.decl? d = some e → ¬ MemberOf v n d e m) →
        Refuses (bare p false at_ n) v s (.undeclared n) ⟨p.piece, .name at_⟩))

end Problems.P70
