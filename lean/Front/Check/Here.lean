module

public import Front.Check.Names

public section

/-
What a name alone stands for in the code of a body (§2.3), once it is known to be no local.

The declarations around a body, their type parameters and the number of classes are the same for every name in it. So
they are worked out once (`here`), and `bare` looks each name up with them. `Front.Check.Proof.Names` proves that it finds
what the first scope with the name says (`bare_iff`).

`here` rests on facts alone, so nothing that is worked out later changes it.
-/

namespace Check
open Types Out
open Front (DeclView Decl)

/-! ## What a body knows of its place -/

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

/-! ## A name alone -/

section
variable {σ : Type}

/-- What a declaration around the place has under `n`: its own type parameters, and a
class or struct its members. `inner`: it is the one that the code belongs to; of the
others only what is static counts (§2.3 point 3). The second answer: there is one that
belongs to instances. -/
def levelOf (h : Here) (n : NameId) (inner : Bool) (a : Around) : J σ (Option (Member ⊕ TypeParamId) × Bool) := do
  let m ← (match a.entry.kind with
    | .cls => inherited n h.bound (.script a.decl) a.args
    | .struct_ => do return (← ownMember a.decl n).map fun (m, x) => .script m x a.args
    | _ => pure none : J σ (Option Member))
  match m with
  | some m => if inner || m.static then return (some (.inl m), false) else return (param, true)
  | none => return (param, false)
where
  param : Option (Member ⊕ TypeParamId) := (a.entry.typeParams.idxOf? n).map fun i => .inr ⟨a.decl, i⟩

/-- A name alone, once it is known to be no local and, before `(...)`, no function that
`calledByName` finds. It fails with `undeclared`, `laterCase`, `notPub`, `noSelf` or the
reason of an item. -/
def bare (h : Here) (at_ : UInt32) (n : NameId) : J σ Thing := do
  match ← (if h.isCase then caseBefore h.site.decl n else pure none) with
  | some (.ok m) => return .decl m ((← paramsAt m).map .param)
  | some (.error m) => .refuse (.laterCase n) ⟨h.site.piece, .name at_⟩ [.code ⟨.decl m, .name 0⟩]
  | none => go true false h.levels
where
  go (inner instance_ : Bool) : List Around → J σ Thing
    | a :: as => do
      let (m, other) ← levelOf h n inner a
      match m with
      | some (.inr x) => return .type (.type (.param x))
      | some (.inl m) =>
        -- The innermost class: its instance members need `self`.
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

end

end Check
