module

public import Front.Check.Decl.Accessor
import all Front.Check.Decl.Accessor
import all Front.Check.Choice
import all Front.Check.Goal
import all Front.Check.Shape
import all Front.Check.Names
import all Types.Spec.Names
import all Types.Dec.Construct
import all Types.Dec.Common

public section

/- What `Front.Check.Decl.Accessor` asks of a method that a property names. -/

namespace Check
open Out Types
open Front (DeclView)

theorem someOf_fits {v : DeclView} {Δ : Env} {s : Ty} (t : Ty) (e : shapedEnv v.hier Δ = true)
    (w : s ≠ .void → shapedTy v.hier Δ s = true) :
    Choice.fitsIn Δ (someOf s) t v = (conv v.hier Δ {} s t).isSome := by
  have ty : (plain s).ty = s := by
    by_cases n : s = .void
    · subst n; rfl
    · exact unnamed_ty _ _ ((shapedTy_iff ..).mp (w n))
  have g : shapedSrc v.hier Δ (.val {} s) = true := by
    by_cases n : s = .void
    · subst n; simp [shapedSrc]
    · simp [shapedSrc, w n]
  simp [Choice.fitsIn, someOf, Shape.srcs, ty, e, g, Types.fits, Common.check]

/-- **The check asks what the specification does**, on types that a project can have.
`Basis.Select` goes on from here to `SetterFits` and `GetterFits`. -/
theorem accessorPass_fits {v : DeclView} {Δ : Env} {set : Bool} {t : Ty} {s : FuncSig}
    (e : shapedEnv v.hier Δ = true) (wt : t ≠ .void → shapedTy v.hier Δ t = true)
    (wr : s.ret ≠ .void → shapedTy v.hier Δ s.ret = true) :
    ((accessorPass set t s).any fun p => Choice.fitsIn Δ (someOf p.1) p.2 v) =
      if set then setterFits v.hier Δ t s else getterFits v.hier Δ t s := by
  rcases s with ⟨a, req, opt, rest, ret⟩
  cases a <;> cases opt <;> cases rest <;> cases set <;> rcases req with _ | ⟨p, _ | ⟨q, ps⟩⟩ <;>
    simp [accessorPass, setterFits, getterFits, someOf_fits _ e wt, someOf_fits _ e wr]

end Check
