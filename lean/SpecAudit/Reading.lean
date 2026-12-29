import SpecAudit.Types
import Types.Proof.Common

/-
Programs on which the relations at eb1a0c9c and at 81857755 differed from
docs/spec, found by two independent readings. Generic methods are in
SpecAudit/Methods.lean, the names of signal parameters in
SpecAudit/Examples.lean.
-/

namespace SpecAudit
open Types

/-! ## A type parameter below a class counts as one (03:103)

`func pick[X: A](x: X, b: B): var items := [x, b]`. `X` and `B` are both a `Node`
and both an `I`. Only classes count between them, so `items` is an
`Array[Node]`. The same holds of `PackedScene[X]` and `PackedScene[B]`. -/

abbrev BelowA : Env := [⟨X, { uppers := [.cls ⟨.script (did 12), []⟩] }⟩]
abbrev TX : Ty := .param X

theorem x_a : Sub H BelowA TX A := .param (u := .cls ⟨.script (did 12), []⟩) rfl (.head _)
theorem x_node : Sub H BelowA TX Node := x_a.trans (up rfl rfl rfl)
theorem b_node {Δ : Env} : Sub H Δ B Node := up rfl rfl rfl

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

theorem nearest : IsLeast (Sub H BelowA)
    (fun u => u.isClass = true ∧ ∀ s ∈ [TX, B], Sub H BelowA s u) Node := by
  refine ⟨⟨rfl, by simpa using ⟨x_node, b_node⟩⟩, ?_⟩
  rintro u ⟨c, h⟩
  rcases above_ab (.inr rfl) (h _ (.tail _ (.head _))) with rfl | rfl | rfl | n
  · exact absurd (h _ (.head _)) not_b
  · cases c
  · exact up rfl rfl rfl
  · exact n

theorem nearest_scene : IsLeast (Sub H BelowA)
    (fun u => u.isClass = true ∧ ∀ s ∈ [.packedScene TX, .packedScene B], Sub H BelowA s u)
    (.packedScene Node) := by
  refine ⟨⟨rfl, by simpa using ⟨.scene x_node, .scene b_node⟩⟩, ?_⟩
  rintro u ⟨c, h⟩
  have ht := h _ (.head _)
  rcases (h _ (.tail _ (.head _))).first with rfl | ⟨_, s, k⟩ | ⟨_, r, e, rfl, k⟩
  · obtain ⟨_, e, l⟩ := below_scene ht _ rfl
    cases e
    exact absurd l not_b
  · cases s
    exact (Sub.bareScene Node).trans k
  · cases e
    obtain ⟨_, e, l⟩ := below_scene ht _ rfl
    cases e
    exact .scene (nearest.2 r ⟨c, by simpa using ⟨l, k⟩⟩)

theorem two {s t u : Ty} (hs : s.peel = (0, s)) (ht : t.peel = (0, t)) (ne : s ≠ t)
    (c : s.classLike BelowA = true ∧ t.classLike BelowA = true) (n : s ≠ .void ∧ t ≠ .void ∧ s ≠ u ∧ t ≠ u)
    (l : IsLeast (Sub H BelowA) (fun v => v.isClass = true ∧ ∀ x ∈ [s, t], Sub H BelowA x v) u) :
    Common H BelowA [.val {} s, .val {} t] u := by
  have plain {x : Ty} (h : x.classLike BelowA = true) : x.ownLayer = 0 := by
    cases x <;> first | rfl | cases h
  have z : Ty.atDepth 0 u = u := by simp [Ty.atDepth, Ty.options]
  rw [← z]
  refine .mk (n := 0) (u := u) (by simp [Src.peel, TyN.layerCount, hs, ht, plain c.1, plain c.2])
    (by simp [Src.peel, TyN.layerCount, hs, plain c.1]) ?_ ?_
  · simp only [List.filterMap_cons, List.filterMap_nil, Src.peel, hs, ht]
    refine .classes (ts := [s, t]) rfl ?_ (by simpa using c) l
    rintro ⟨x, h⟩
    exact ne ((h _ (.head _)).trans (h _ (.tail _ (.head _))).symm)
  · simp only [z, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact .val (.upcast n.1 n.2.2.1 (.sub (l.1.2 _ (.head _))))
    · exact .val (.upcast n.2.1 n.2.2.2 (.sub (l.1.2 _ (.tail _ (.head _)))))

theorem objects_common : Common H BelowA [.val {} TX, .val {} B] Node :=
  two rfl rfl (by simp [scr]) ⟨rfl, rfl⟩ (by simp [scr, eng]) nearest

theorem scenes_common :
    Common H BelowA [.val {} (.packedScene TX), .val {} (.packedScene B)] (.packedScene Node) :=
  two rfl rfl (by simp [scr]) ⟨rfl, rfl⟩ (by simp [scr, eng]) nearest_scene

/-! ## A signal inside `Some` (06:17, 06:20, 03:245) -/

/-- `@reflect signal ping(x: int)`: `return Some(ping)` in a function that gives
a `Variant`, and `Some(ping) == v` for a `Variant` `v`. -/
theorem some_signal : Fits H [] (.some (.val { signal := .host } Sig)) .variant ∧
    Eqable H [] { signal := .host } {} (.option Sig) .variant := by
  have n : ∀ p ∈ [int], Has H [] .native p := by simpa using int_native
  refine ⟨.someAlone (s := .option Sig) (by simp) ?_ (.toVariant (by simp) (.nullable rfl n)),
    .variantRight (.signal rfl n)⟩
  refine .mk (n := 1) (u := Sig) (by simp [Src.peel, TyN.layerCount, TyN.ownLayer, TyN.peel]) (by simp [Src.peel, TyN.layerCount, TyN.ownLayer, TyN.peel])
    (.same (by simp [Src.peel]) (by simp [Src.peel, TyN.peel, Src.ty?])) ?_
  simpa [Ty.atDepth, TyN.ownLayer, Ty.options] using Fits.some (.val (.same (by simp)))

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
  · exact .param ⟨_, rfl, .inr (.inl (.head _))⟩

/-- `X: Native` is enough for a value of `X`, so `need[Box[X]]()` is legal in its body
if the fields of `Box` have defaults (`Satisfies.builds`). -/
theorem native_builds : Env.builds [⟨X, { caps := [.native] }⟩] X := ⟨_, rfl, by simp⟩

/-- `X: Ord` is not: `Loop` compares by its one field, which is a `Loop`, so nothing
speaks against its order, but it has no value. -/
theorem ord_builds_nothing : Has H [] .ord Loop ∧ (∀ Φ, ¬ Finite H Φ Loop) ∧
    ¬ Env.builds [⟨X, { caps := [.ord] }⟩] X := by
  refine ⟨fun r n => ?_, loop_not_finite, ?_⟩
  · generalize hP : Facet.ord = P at n
    generalize e : (Loop : Ty) = t at n
    have a : H.asks .ord Loop = .fields [] [] [fun _ => H.fieldTy (did 30) 61] := rfl
    have f : H.fieldTy (did 30) 61 = Loop := rfl
    induction n with
    | never h | part h => subst hP; subst e; rw [a] at h; cases h
    | param => cases e
    | field h m _ ih =>
      subst hP; subst e; rw [a] at h; cases h
      cases List.mem_singleton.mp m
      exact ih rfl f.symm
    | arg h m _ _ ih _ =>
      subst hP; subst e; rw [a] at h; cases h
      cases List.mem_singleton.mp m
      obtain ⟨_, e, _⟩ := ih rfl f.symm
      cases e
  · rintro ⟨b, e, h⟩
    cases e
    simp at h

end SpecAudit
