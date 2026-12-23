import Basis.Whole
import Types.Spec.Conv
import SpecAudit.Examples

/- What the rules for `==` and `<` have to do with each other (03 §3.5.1). -/

namespace Basis
open Types

variable {H : Hier} {Δ : Env}

theorem inner_symm {o o' : Origin} {s t : Ty} (h : EqInner H Δ o o' s t) : EqInner H Δ o' o t s := by
  cases h with
  | same n => exact .same n
  | numbers a b c => exact .numbers b a c.symm
  | texts a b => exact .texts b a
  | objects a b => exact .objects b a
  | variantLeft h => exact .variantRight h
  | variantRight h => exact .variantLeft h
  | bareLeft h => exact .bareRight h
  | bareRight h => exact .bareLeft h

/-- What can be written as `a == b` can be written as `b == a`. -/
theorem eq_symm {o o' : Origin} {s t : Ty} (h : Eqable H Δ o o' s t) : Eqable H Δ o' o t s := inner_symm h

theorem ord_inner : ∀ s : Ty, Has H Δ .ord s → s.peel.2 ≠ .void
  | .option u, w => ord_inner u (has_part w rfl (.head _))
  | .void, w => absurd w (not_has_no rfl)
  | .variant, _ | .builtin _, _ | .cls _ _, _ | .iface _ _, _ | .struct_ _ _, _ | .enum_ _ _, _ | .packedScene _, _ | .result _ _, _ | .task _, _
  | .settled _, _ | .array _, _ | .dict _ _, _ | .func .., _ | .signal _ _, _ | .record _ _, _ | .param _, _ => by simp [TyN.peel]
termination_by s => sizeOf s

/-- What has an order can be asked whether it is equal: whoever sorts can look for what it has sorted. -/
theorem order_has_eq {o o' : Origin} {s t : Ty} (h : Orderable H Δ s t) : Eqable H Δ o o' s t := by
  have number {t : Ty} (n : H.isNumeric t = true) : t.peel.2 = t := by cases t <;> first | rfl | simp [Hier.isNumeric, Ty.isNumber] at n
  have text {t : Ty} (n : t.isText = true) : t.peel.2 = t := by cases t <;> first | rfl | simp [Ty.isText] at n
  cases h with
  | same w => exact .same (ord_inner _ w)
  | numbers a b c => unfold Eqable; rw [number a, number b]; exact .numbers a b c
  | texts a b => unfold Eqable; rw [text a, text b]; exact .texts a b

theorem order_met : Eqable SpecAudit.H [] {} {} (.builtin .int) (.builtin .float) := order_has_eq (.numbers rfl rfl (.inl rfl))
met order_has_eq by order_met
theorem symm_met : Eqable SpecAudit.H [] {} {} (.builtin .float) (.builtin .int) := eq_symm order_met
met eq_symm by symm_met

end Basis
