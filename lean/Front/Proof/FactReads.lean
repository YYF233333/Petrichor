module

public import Front.Resolve
import all Front.Decls
import all Front.Place
import all Front.Resolve

public section

namespace Front
open Types
variable {v w : DeclView}

/-! ## What the facts alone decide -/

section Facts
variable (f : v.fact = w.fact)
include f

theorem decl_same (d : DeclId) : v.decl? d = w.decl? d := by simp [DeclView.decl?, f]

theorem arity_same (d : DeclId) : v.arity d = w.arity d := by simp [DeclView.arity, decl_same f]

theorem around_same (d : DeclId) : v.around d = w.around d := by
  induction n : d.path.toNat using Nat.strongRecOn generalizing d with
  | _ n ih =>
    conv => lhs; rw [DeclView.around]
    conv => rhs; rw [DeclView.around]
    rw [← decl_same f]
    rcases v.decl? d with _ | ⟨_, _ | p, _⟩ <;> try rfl
    simp only
    split
    · rename_i lt
      rw [ih p.path.toNat (n ▸ UInt32.lt_iff_toNat_lt.mp lt) p rfl]
    · rfl

theorem classNamed_same (c : ClassRef) : v.classNamed c = w.classNamed c := by
  simp [DeclView.classNamed, decl_same f]

theorem membersOf_same (d : DeclId) (k : DeclKind) : v.membersOf d k = w.membersOf d k := by
  simp only [DeclView.membersOf, decl_same f, f]

theorem casesBefore_same (c : DeclId) : v.casesBefore c = w.casesBefore c := by
  simp only [DeclView.casesBefore, decl_same f, f]

theorem declPlace_same (d : DeclId) : Out.declPlace v d = Out.declPlace w d := by simp only [Out.declPlace, decl_same f]

theorem walkBound_same : v.walkBound = w.walkBound := by simp [DeclView.walkBound, f]

end Facts

end Front
