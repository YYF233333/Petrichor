import Front.Check.Names
import Front.Proof.Sample

/-
P70: names in expressions (docs/spec 02 §2.3, §2.4). The lookups of
`Front.Check.Names` find what its relations say.
-/

namespace Problems.P70
open Check Out Types
open Front (DeclView FactsOk ItemsOk Item)

/-- The headers of the declarations `ds`, and of all that the classes among them derive
from, have no error. The rest of the project may have any: `sound_sample` below is
about a project with a class that has one. -/
structure Sound (v : DeclView) (ds : List DeclId) : Prop where
  facts : FactsOk v
  items : ItemsOk v
  /-- `cls` has the base that `base` found (`DeclView.solveCls`). -/
  bases : ∀ c ∈ ds, ∀ d e, Derives v d c → v.decl? d = some e → e.kind = .cls →
    v.item (.base d) = some (v.item (.cls d)).says.base
  whole : ∀ c ∈ ds, ∀ d e, Derives v d c → v.decl? d = some e → e.skipped = false

/-- The judge finds `a` and reports nothing. -/
def Gives {α : Type} (j : Judge St α) (v : DeclView) (s : St) (a : α) : Prop := j.run v s = (.ok a, [])

/-- It reports this one error there. -/
def Refuses {α : Type} (j : Judge St α) (v : DeclView) (s : St) (i : Issue) (at_ : Place) : Prop :=
  ∃ also, j.run v s = (.error (.here at_), [⟨i, .code at_, also⟩])

def InheritedGoal : Prop :=
  ∀ v s n c args, Sound v (match c with | .script d => [d] | .engine _ => []) → v.declared c →
    ∃ x, Gives (inherited n v.walkBound c args) v s x ∧
      match x with
      | some m => Inherits v n c args m
      | none => ∀ m, ¬ Inherits v n c args m

def InheritsOneGoal : Prop :=
  ∀ v n c args m m', Inherits v n c args m → Inherits v n c args m' → m = m'

def MayUseGoal : Prop :=
  ∀ v s p d, Sound v (v.around p.decl ++ v.around d) → (v.decl? d).isSome = true → (v.decl? p.decl).isSome = true →
    ∃ b, Gives (mayUse p d) v s b ∧ (b = true ↔ MayUse v p d)

/-- The first scope that has the name decides (§2.3 point 4). -/
def Finds (v : DeclView) (p : Site) (n : NameId) (f : Found) : Prop :=
  ∃ before l after, scopes v p = before ++ l :: after ∧ Has v n l f ∧ ∀ k ∈ before, ∀ g, ¬ Has v n k g

def FindsOneGoal : Prop :=
  ∀ v p n f g, Finds v p n f → Finds v p n g → f = g

/-- In the number of a case: no case before it has the name, but it has itself or a
later one (§2.1.4 point 1). -/
def Later (v : DeclView) (p : Site) (n : NameId) : Prop :=
  ∃ e t, v.decl? p.decl = some e ∧ e.kind = .case ∧ e.parent = some t ∧
    (∀ m ∈ v.casesBefore p.decl, isNamed v n m = false) ∧ ∃ m ∈ v.fact (.members t), isNamed v n m = true

/-- What `bare` does with what a scope has. -/
def Answers (v : DeclView) (s : St) (p : Site) (at_ : UInt32) (n : NameId) : Found → Prop
  | .param x => Gives (bare p at_ n) v s (.type (.type (.param x)))
  | .member m =>
    if m.static || p.self then
      match m with
      | .script d e args =>
        (MayUse v p d → (bare p at_ n).run v s = (thingOf d e args).run v s) ∧
        (¬ MayUse v p d → Refuses (bare p at_ n) v s (.notPub n) ⟨p.piece, .name at_⟩)
      | .host .. => (bare p at_ n).run v s = (m.use p at_ n).run v s
    else Refuses (bare p at_ n) v s .noSelf ⟨p.piece, .node at_⟩

def BareGoal : Prop :=
  ∀ v s p at_ n, Sound v (v.around p.decl) → (v.decl? p.decl).isSome = true →
    (Later v p n → Refuses (bare p at_ n) v s (.laterCase n) ⟨p.piece, .name at_⟩) ∧
    (¬ Later v p n → ∀ f, Finds v p n f → Answers v s p at_ n f)

/-- A name that no scope has stands for what lies outside every class. If there is
nothing either, and no file whose `class_name` could not be read, it is `noSelf` where a class around the place has it for its instances,
and else `undeclared`. -/
def OutsideGoal : Prop :=
  ∀ v s p at_ n, Sound v (v.around p.decl) → (v.decl? p.decl).isSome = true → ¬ Later v p n →
    (∀ f, ¬ Finds v p n f) →
    (∀ t, Gives (global n) v s (some t) → Gives (bare p at_ n) v s t) ∧
    (Gives (global n) v s none → v.fact .headless = none →
      ((∃ d ∈ v.around p.decl, ∃ e m, v.decl? d = some e ∧ MemberOf v n d e m) →
        Refuses (bare p at_ n) v s .noSelf ⟨p.piece, .node at_⟩) ∧
      ((∀ d ∈ v.around p.decl, ∀ e m, v.decl? d = some e → ¬ MemberOf v n d e m) →
        Refuses (bare p at_ n) v s (.undeclared n) ⟨p.piece, .name at_⟩))

/-! ## The premise can hold

`Front.Sample.legal` is a project with the class `Broken`, whose base is none. In the
method `get` of `D`, which extends the script `Base` and stands in `Main`, the premise
holds all the same; in `Broken` it does not. -/

open Front.Sample in
theorem sound_sample : Sound legal (legal.around dGet) := by
  -- These are all that `get` stands in, and all above them.
  have closed : ∀ c ∈ [dGet, d, main, base], ∀ b ∈ legal.item (.base c),
      (match b.cls with | .script x => [dGet, d, main, base].contains x | .engine _ => true) = true := by
    decide +kernel
  have up {x c : DeclId} (h : Derives legal x c) : c ∈ [dGet, d, main, base] → x ∈ [dGet, d, main, base] := by
    induction h with
    | refl => exact id
    | up e _ ih => exact fun m => ih (List.contains_iff_mem.mp (closed _ m _ e))
  have start : ∀ c ∈ legal.around dGet, c ∈ [dGet, d, main, base] := by decide +kernel
  have good : ∀ x ∈ [dGet, d, main, base], ∀ e ∈ legal.decl? x,
      (e.kind = .cls → legal.item (.base x) = some (legal.item (.cls x)).says.base) ∧ e.skipped = false := by
    decide +kernel
  exact ⟨facts_ok, items_ok, fun c m x e h he k => (good x (up h (start c m)) e he).1 k,
    fun c m x e h he => (good x (up h (start c m)) e he).2⟩

open Front.Sample in
theorem not_sound_broken : ¬ Sound legal (legal.around broken) := fun h => by
  have := h.bases broken (by decide +kernel) broken _ .refl (decl_of_mem (by decide +kernel :
    (broken, Front.Sample.decl .cls main "Broken") ∈ shared)) rfl
  revert this; decide +kernel

end Problems.P70
