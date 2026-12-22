import SpecAudit.Types
import Types.Proof.Common

/-
Programs on which the relations at eb1a0c9c differed from docs/spec, found by
an independent reading. Generic methods are in SpecAudit/Methods.lean, the
names of signal parameters in SpecAudit/Examples.lean.
-/

namespace SpecAudit
open Types

/-! ## The common type of two scenes (02:170, 03:103)

`func pick[X: A](x: PackedScene[X], y: PackedScene[B]): var items := [x, y]`.
`X` and `B` are both a `Node` and both an `I`, but no scene has the root `I`, so
`items` is an `Array[PackedScene[Node]]`. -/

abbrev BelowA : Env := [⟨X, { uppers := [.cls ⟨.script (did 12), []⟩] }⟩]
abbrev TX : Ty := .param X

theorem x_a : Sub H BelowA TX A := .param (u := .cls ⟨.script (did 12), []⟩) rfl (.head _)
theorem x_node : Sub H BelowA TX Node := x_a.trans (up rfl rfl rfl)
theorem b_node {Δ : Env} : Sub H Δ B Node := up rfl rfl rfl

theorem iface_not_node {Δ : Env} : ¬ Sub H Δ I Node := by
  intro h
  rcases h.first with e | ⟨_, l, h⟩ | ⟨_, _, e, _⟩
  · cases e
  · cases l with
    | parent c _ m => cases c; cases m
    | object => cases object_top shaped h
  · cases e

/-- What is above `A`, and above `B`. -/
theorem above_ab {Δ : Env} {n : UInt32} (hn : n = 12 ∨ n = 13) {t : Ty} (h : Sub H Δ (scr n) t) :
    t = scr n ∨ t = I ∨ t = Obj ∨ Sub H Δ Node t := by
  rcases h.first with rfl | ⟨v, s, h⟩ | ⟨_, _, e, _⟩
  · exact .inl rfl
  · cases s with
    | base hc _ hb => rcases hn with rfl | rfl <;> cases hc <;> cases hb <;> exact .inr (.inr (.inr h))
    | implements hc _ hi =>
      have i : Sub H Δ I t := by
        rcases hn with rfl | rfl <;> cases hc <;> cases List.mem_singleton.mp hi <;> exact h
      rcases i.first with rfl | ⟨v, s, h⟩ | ⟨_, _, e, _⟩
      · exact .inr (.inl rfl)
      · cases s with
        | parent hi _ hj => cases hi; cases hj
        | object => exact .inr (.inr (.inl (object_top shaped h)))
      · cases e
  · cases e

theorem not_b : ¬ Sub H BelowA TX B := by
  intro h
  rcases h.first with e | ⟨_, s, h⟩ | ⟨_, _, e, _⟩
  · cases e
  · cases s with
    | param e m =>
      cases e
      cases List.mem_singleton.mp m
      rcases above_ab (.inl rfl) h with e | e | e | h
      · simp [scr, did] at e
      · cases e
      · simp [scr, eng] at e
      · have := closed (L := [Node, Obj]) (fun t m => ?_) h (.head _)
        · simp [scr, eng] at this
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl <;> refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩ <;> intro b hb <;>
            first | (cases hb; done) | (cases hb; exact ⟨by simp [ClassApp.ty, eng], rfl⟩)
  · cases e

theorem scenes_with_roots :
    IsLeast (Sub H BelowA)
      (fun u => RootOk H BelowA u ∧ ∀ s ∈ [.packedScene TX, .packedScene B], Sub H BelowA s u)
      (.packedScene Node) := by
  refine ⟨⟨.refl _, by simpa using ⟨.scene x_node, .scene b_node⟩⟩, ?_⟩
  rintro u ⟨w, h⟩
  have ht := h _ (.head _)
  have hb := h _ (.tail _ (.head _))
  rcases hb.first with rfl | ⟨_, s, k⟩ | ⟨_, r, e, rfl, k⟩
  · obtain ⟨_, e, l⟩ := below_scene ht _ rfl
    cases e
    exact absurd l not_b
  · cases s
    exact (Sub.bareScene Node).trans k
  · cases e
    rcases above_ab (.inr rfl) k with rfl | rfl | rfl | n
    · obtain ⟨_, e, l⟩ := below_scene ht _ rfl
      cases e
      exact absurd l not_b
    · exact absurd w iface_not_node
    · cases object_top shaped w
    · exact .scene n

theorem scenes_common :
    Common H BelowA [.val {} (.packedScene TX), .val {} (.packedScene B)] (.packedScene Node) := by
  refine .mk (n := 0) (by simp [Src.peel, TyN.peel]) (by simp [Src.peel, TyN.peel])
    (.nominal (ts := [.packedScene TX, .packedScene B]) rfl ?_ ?_ ?_ scenes_with_roots) ?_
  · rintro ⟨t, h⟩
    have := (h _ (.head _)).trans (h _ (.tail _ (.head _))).symm
    cases this
  · simp [IsObject]
  · exact ⟨_, .head _, rfl⟩
  · simp only [Ty.options, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact .val (.upcast (by simp) (by simp [eng]) (.sub (.scene x_node)))
    · exact .val (.upcast (by simp) (by simp [scr, eng]) (.sub (.scene b_node)))

/-! ## A signal inside `Some` (06:17, 06:20, 03:245) -/

/-- `@reflect signal ping(x: int)`: `return Some(ping)` in a function that gives
a `Variant`, and `Some(ping) == v` for a `Variant` `v`. -/
theorem some_signal : Fits H [] (.some (.val ⟨.host⟩ Sig)) .variant ∧
    Eqable H [] ⟨.host⟩ {} (.option Sig) .variant := by
  have n : ∀ p ∈ [int], Has H [] .native p := by simpa using int_native
  refine ⟨.someAlone (s := .option Sig) (by simp) ?_ (.toVariant (by simp) (.nullable rfl n)),
    .variantRight (.signal rfl n)⟩
  refine .mk (n := 1) (u := Sig) (by simp [Src.peel, TyN.peel]) (by simp [Src.peel, TyN.peel])
    (.same (by simp [Src.peel]) (by simp [Src.peel, TyN.peel, Src.ty?])) ?_
  simpa [Ty.options] using Fits.some (.val (.same (by simp)))

/-! ## The view of a function that the host holds (03:58) -/

/-- `raw is func(func(Result[int, int] = ...) -> void) -> void` for a
`raw: Callable`. The signature could not cross itself, but the function was
handed over with another one, which can stand for it. -/
theorem callable_view :
    let t := Ty.mkFunc false [Ty.mkFunc false [] [.result int int] none .void] [] none .void
    ¬ Has H [] .native t ∧ CastsTo H [] (.builtin .bareCallable) t (.option t) := by
  refine ⟨fun h => ?_, .tested trivial (.inr fun h => ?_) (.func (.inr rfl))⟩
  · have := has_part (Q := .native) (u := .func false [] [.result int int] none .void) h rfl (.head _)
    exact not_has_no rfl (has_part (Q := .native) (u := .result int int) this rfl (.head _))
  · cases h with
    | sub h => exact h.head.elim (by simp [Ty.mkFunc]) id

/-! ## A type argument for `Default` (03:315) -/

/-- `func init[X: Default]() -> X: var x: X; return x` makes a value, so `init[Loop]`
is refused, although `Loop` has a default value for every field. -/
theorem default_builds : Has H [] .default Loop ∧
    ¬ Satisfies H [] [⟨X, { caps := [.default] }⟩] [Loop] ∧
    Satisfies H [] [⟨X, { caps := [.default] }⟩] [int] ∧
    Satisfies H [⟨Y, { caps := [.default] }⟩] [⟨X, { caps := [.default] }⟩] [.param Y] := by
  refine ⟨loop_default, fun h => loop_not_finite _ ((h.2 _ _ (.head _)).2.2 (.head _)),
    ⟨rfl, fun p a m => ?_⟩, rfl, fun p a m => ?_⟩ <;>
    cases List.mem_singleton.mp m <;> refine ⟨by simp, fun c hc => ?_, fun _ => ?_⟩
  · cases List.mem_singleton.mp hc; exact has_yes (by simp) rfl
  · exact .leaf rfl
  · cases List.mem_singleton.mp hc; exact has_param.mpr ⟨_, rfl, .head _⟩
  · exact .param ⟨_, rfl, .inr (.head _)⟩

end SpecAudit
