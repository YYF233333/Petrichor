import Front.Resolve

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

theorem scopeArgs_same (d : DeclId) : v.scopeArgs d = w.scopeArgs d := by
  simp [DeclView.scopeArgs, around_same f, arity_same f]

theorem substAt_same (d : DeclId) (args : List Ty) : v.substAt d args = w.substAt d args := by
  simp [DeclView.substAt, around_same f, arity_same f]

theorem classNamed_same (c : ClassRef) : v.classNamed c = w.classNamed c := by
  simp [DeclView.classNamed, decl_same f]

theorem name_same (s : String) : v.name s = w.name s := by simp [DeclView.name, f]

theorem hostMeaning_same (find : Find) (h : HostRef) (n : NameId) :
    v.hostMeaning find h n = w.hostMeaning find h n := by
  simp only [DeclView.hostMeaning, f]

theorem globalMeaning_same (find : Find) (n : NameId) : v.globalMeaning find n = w.globalMeaning find n := by
  simp only [DeclView.globalMeaning, f, classNamed_same f]

theorem walkBound_same : v.walkBound = w.walkBound := by simp [DeclView.walkBound, f]

omit f in
theorem scene_same : v.hier.scene = w.hier.scene := rfl

theorem put_same (at_ : UInt32) (x : Named) (args : List Ty) : v.put at_ x args = w.put at_ x args := by
  unfold DeclView.put
  simp only [arity_same f, decl_same f]
  rfl

theorem whole_same (void : Bool) (at_ : UInt32) (x : Named) : v.whole void at_ x = w.whole void at_ x := by
  simp [DeclView.whole, put_same f]

theorem takesArgs_same (x : Named) : v.takesArgs x = w.takesArgs x := by
  cases x <;> simp [DeclView.takesArgs, arity_same f]

end Facts

end Front
