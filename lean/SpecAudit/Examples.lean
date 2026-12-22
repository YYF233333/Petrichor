import SpecAudit.Types
import Types.Proof.Order

/-
Examples that docs/spec gives for conversion, common types and signal names,
and the reviews' counterexamples about them.
-/

namespace SpecAudit
open Types

/-! ## Conversion -/

theorem int_only {Δ : Env} {t : Ty} (h : Keeps H Δ int t) : t = int := by
  cases h with | sub h => exact (h.head.resolve_right id).symm

/-- The rule for `X: Native` (03:21): it converts to `Variant` and to
`Variant?`, but `X?` does not convert to `Variant?`, because `X` may itself be
`int?` (03:19). -/
abbrev Nat' : Env := [⟨X, { caps := [.native] }⟩]

theorem x_native : Has H Nat' .native (.param X) := has_param.mpr ⟨_, rfl, .inl (.head _)⟩

theorem x_alone {t : Ty} (h : Sub H Nat' (.param X) t) : t = .param X := by
  have : IsObject Nat' (.param X) → False := by rintro ⟨b, e, n⟩; cases e; exact n rfl
  exact (h.head.resolve_right this).symm

theorem x_to_variant : Conv H Nat' {} (.param X) .variant .toVariant ∧
    Conv H Nat' {} (.param X) (.option .variant) .option := by
  have v : Conv H Nat' {} (.param X) .variant .toVariant := .toVariant (by simp) (.native x_native)
  refine ⟨v, ?_⟩
  refine .option (n := 0) (m := 1) (s := .param X) (t := .variant) (by simp) (by simp)
    (Nat.le_refl _) (Nat.zero_le _) (fun _ _ => .inr rfl) (fun h => ?_) v
  cases h with
  | sub h => have := x_alone h; cases this

theorem options_inj {s t : Ty} {n m : Nat} (hs : ∀ u, s ≠ .option u) (ht : ∀ u, t ≠ .option u)
    (h : Ty.options n s = Ty.options m t) : n = m ∧ s = t := by
  induction n generalizing m with
  | zero => cases m with
    | zero => exact ⟨rfl, h⟩
    | succ m => exact absurd h (hs _)
  | succ n ih => cases m with
    | zero => exact absurd h.symm (ht _)
    | succ m =>
      simp only [Ty.options, TyN.option.injEq] at h
      obtain ⟨rfl, e⟩ := ih h
      exact ⟨rfl, e⟩

/-- `Conv` between two types under layers of `Option`, by its rule. -/
theorem conv_option {Δ : Env} {o : Origin} {s t a b : Ty} {n m : Nat} {k : ConvKind}
    (h : Conv H Δ o a b k) (ea : a = Ty.options n s) (eb : b = Ty.options m t) (hm : 1 ≤ m)
    (hs : ∀ u, s ≠ .option u) (ht : ∀ u, t ≠ .option u) :
    a = b ∨ Keeps H Δ a b ∨
      (n ≤ m ∧ (t = .variant → s ≠ .variant → Has H Δ .notNil s ∨ n = 0) ∧ ∃ o k, Conv H Δ o s t k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  cases h with
  | same => exact .inl rfl
  | upcast _ _ h => exact .inr (.inl h)
  | @option _ s' t' n' m' _ hs' ht' _ l room _ c =>
    obtain ⟨rfl, rfl⟩ := options_inj hs' hs ea
    obtain ⟨rfl, rfl⟩ := options_inj ht' ht eb
    exact .inr (.inr ⟨l, room, _, _, c⟩)
  | widen w => cases w <;> simp [Ty.options] at eb
  | _ => simp [Ty.options] at eb

/-- `int?? ⇏ Variant?` (03:19), and so `X? ⇏ Variant?` for an open `X`. -/
theorem no_layer_lost : (¬ ∃ k, Conv H [] {} (.option (.option int)) (.option .variant) k) ∧
    ¬ ∃ k, Conv H Nat' {} (.option (.param X)) (.option .variant) k := by
  constructor
  · rintro ⟨k, h⟩
    rcases conv_option h (s := int) (t := .variant) (n := 2) (m := 1) rfl rfl (Nat.le_refl _)
      (by simp) (by simp) with e | h | ⟨l, _⟩
    · cases e
    · cases h with
      | sub h => cases h.head.resolve_right id
      | option h => cases h with | sub h => cases h.head.resolve_right id
    · omega
  · rintro ⟨k, h⟩
    rcases conv_option h (s := .param X) (t := .variant) (n := 1) (m := 1) rfl rfl (Nat.le_refl _)
      (by simp) (by simp) with e | h | ⟨_, room, _⟩
    · cases e
    · cases h with
      | sub h => cases h.head.resolve_right id
      | option h => cases h with | sub h => cases x_alone h
    · rcases room rfl (by simp) with h | h
      · obtain ⟨b, e, n⟩ := has_param.mp h
        cases e; exact n rfl
      · omega

/-- `func f[X: Native](a: X?) -> Variant??: return a` is an error (03:21): for
`X = int` the value gets a layer, so that `f(None)` would be `Some(None)`, and
for `X = int?` both layers stay, so that it would be `None`. -/
theorem layer_unknown : (¬ ∃ k, Conv H Nat' {} (.option (.param X)) (.option (.option .variant)) k) ∧
    Conv H [] {} (.option int) (.option (.option .variant)) .option ∧
    Conv H [] {} (.option (.option int)) (.option (.option .variant)) .option := by
  have v : Conv H [] {} int .variant .toVariant := .toVariant (by simp) (.native (has_yes (by simp) rfl))
  have flat {n m : Nat} : ¬ Keeps H [] (Ty.options n int) (Ty.options m .variant) := by
    induction n generalizing m with
    | zero =>
      intro h
      cases h with | sub h => cases m <;> cases h.head.resolve_right id
    | succ n ih =>
      intro h
      obtain ⟨u, e, h⟩ := option_left h
      cases m with
      | zero => cases e
      | succ m => cases e; exact ih h
  refine ⟨?_, .option (n := 1) (m := 2) (s := int) (t := .variant) (by simp) (by simp) (by omega)
      (by omega) (fun _ _ => .inl (has_yes (by simp) rfl)) flat v,
    .option (n := 2) (m := 2) (s := int) (t := .variant) (by simp) (by simp) (by omega)
      (by omega) (fun _ _ => .inl (has_yes (by simp) rfl)) flat v⟩
  rintro ⟨k, h⟩
  rcases conv_option h (s := .param X) (t := .variant) (n := 1) (m := 2) rfl rfl (by omega)
    (by simp) (by simp) with e | h | ⟨_, room, _⟩
  · cases e
  · cases h with
    | sub h => cases h.head.resolve_right id
    | option h => cases h with | sub h => cases x_alone h
  · rcases room rfl (by simp) with h | h
    · obtain ⟨b, e, n⟩ := has_param.mp h
      cases e; exact n rfl
    · omega

/-! ## Common types (03:94-105) -/

abbrev lit (t : Ty) : Src := .val {} t

theorem fits_same {Δ : Env} {t : Ty} (n : t ≠ .void) : Fits H Δ (lit t) t := .val (.same n)

theorem int_group {Δ : Env} : Common H Δ [lit int] int := by
  refine .mk (n := 0) (u := int) (by simp [Src.peel, TyN.peel]) (by simp [Src.peel, TyN.peel])
    (.same (by simp [Src.peel]) (by simp [Src.peel, TyN.peel, Src.ty?])) ?_
  simpa [Ty.options] using fits_same (by simp)

/-- `[[], [1]]` is an `Array[Array[int]]` (03:98). -/
theorem empty_and_one : Common H [] [.array [], .array [lit int]] (.array int) := by
  refine .mk (n := 0) (u := .array int) (by simp [Src.peel]) (by simp [Src.peel])
    (.arrays (ess := [[], [lit int]]) (by simp) int_group) ?_
  simp only [Ty.options, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl)
  · exact .array (by simp)
  · exact .array (by simpa using fits_same (by simp))

/-- `[None, Some(None), 1]` is an `Array[int??]` (03:97). -/
theorem nested_none : Common H [] [.none, .some .none, lit int] (.option (.option int)) := by
  refine .mk (n := 2) (u := int) (by simp [Src.peel, TyN.peel]) (by simp [Src.peel])
    (.same (by simp [Src.peel]) (by simp [Src.peel, TyN.peel, Src.ty?])) ?_
  simp only [Ty.options, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl)
  · exact .noneOption _
  · exact .some (.noneOption _)
  · refine .val (k := .option) ?_
    refine .option (n := 0) (m := 2) (s := int) (t := int) (by simp) (by simp) (by omega) (by omega)
      (by simp) (fun h => ?_) (.same (by simp))
    cases int_only h

/-- `[Ok(1), Err("bad")]` is an `Array[Result[int, String]]` (03:98). -/
theorem ok_and_err : Common H [] [.ok (lit int), .err (lit str)] (.result int str) := by
  have s : Common H [] [lit str] str := by
    refine .mk (n := 0) (u := str) (by simp [Src.peel, TyN.peel]) (by simp [Src.peel, TyN.peel])
      (.same (by simp [Src.peel]) (by simp [Src.peel, TyN.peel, Src.ty?])) ?_
    simpa [Ty.options] using fits_same (by simp)
  refine .mk (n := 0) (u := .result int str) (by simp [Src.peel]) (by simp [Src.peel])
    (.results ?_ (by simp [Src.peel]) rfl rfl int_group s) ?_
  · rintro ⟨ts, h, _⟩
    cases ts <;> simp [Src.types, Src.peel, Src.ty?] at h
  · simp only [Ty.options, List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact .ok (fits_same (by simp))
    · exact .err (fits_same (by simp))

/-- `Some([])` says nothing about the elements, so it has no type of its own
(03:97), and it does not take one from a bare array next to it (Codex
TypeCases, 03:78): `bare if c else [Some([])]` has no type. -/
theorem empty_some_alone (t : Ty) : ¬ Common H [] [.some (.array [])] t := by
  intro h
  cases h with
  | mk _ _ i _ =>
    have e : List.filterMap (fun g : Src => g.peel.2) [.some (.array [])] = [.array []] := rfl
    rw [e] at i
    have no {ts : List Ty} (h : Src.types [.array []] ts) : False := by
      cases ts <;> simp [Src.types, Src.ty?] at h
    generalize hg : [Src.array []] = gs at i
    cases i with
    | same _ h => subst hg; have := h _ (.head _); cases this
    | @arrays ess _ _ h =>
      rcases ess with _ | ⟨es, _ | ⟨_, _⟩⟩ <;> simp at hg
      subst hg
      cases h with
      | mk _ h _ _ => obtain ⟨_, m, _⟩ := h; cases m
    | arrayLike _ h | dictLike _ h => subst hg; obtain ⟨o, h⟩ := h; simp at h
    | @dicts es => cases es <;> simp at hg
    | results _ h => subst hg; have := h _ (.head _); simp at this
    | variant h => subst hg; obtain ⟨o, h⟩ := h; simp at h
    | numbers h | vectors h | texts h | classes h | nominal h | tasks h | settled h | funcs h =>
      subst hg; exact no h

theorem empty_some_next_to_bare (t : Ty) :
    ¬ Common H [] [lit (.builtin .bareArray), .array [.some (.array [])]] t := by
  have alone : ¬ Fits H [] (.some (.array [])) .variant := fun h => by
    cases h with
    | someAlone _ h _ => exact empty_some_alone _ h
  have bare {u : Ty} (h : Fits H [] (.array [.some (.array [])]) u)
      (e : u = .builtin .bareArray) : False := by
    cases h with
    | bareArray _ h => exact alone (h _ (.head _))
    | packed e' => cases e; cases e'
    | _ => cases e
  intro h
  cases h with
  | @mk _ u n _ hn i f =>
    have n0 : n = 0 := by simpa [Src.peel, TyN.peel, eq_comm] using hn
    subst n0
    have fb := f (.array [.some (.array [])]) (by simp)
    have fv := f (lit (.builtin .bareArray)) (by simp)
    refine bare fb ?_
    have e : List.filterMap (fun g : Src => g.peel.2) [lit (.builtin .bareArray), .array [.some (.array [])]] =
      [lit (.builtin .bareArray), .array [.some (.array [])]] := rfl
    rw [e] at i
    have no {ts : List Ty}
        (h : Src.types [lit (.builtin .bareArray), .array [.some (.array [])]] ts) : False := by
      rcases ts with _ | ⟨_, _ | _⟩ <;> simp [Src.types, Src.ty?] at h
    generalize hg : [lit (.builtin .bareArray), Src.array [.some (.array [])]] = gs at i
    cases i with
    | same _ h => subst hg; have := h (.array [.some (.array [])]) (by simp); cases this
    | @arrays ess => cases ess <;> simp at hg
    | arrayLike _ h => subst hg; obtain ⟨o, h⟩ := h; simp at h; exact h.2
    | dictLike _ _ h => subst hg; obtain ⟨_, _, h⟩ := h; simp at h
    | @dicts es => cases es <;> simp at hg
    | results _ h => subst hg; have := h _ (.head _); simp at this
    | variant h => subst hg; obtain ⟨o, h⟩ := h; simp at h
    | numbers h | vectors h | texts h | classes h | nominal h | tasks h | settled h | funcs h =>
      subst hg; exact (no h).elim

/-! ## Names of signal parameters (03:206-207) -/

/-- `signal left(x: int, y: int)` and `signal right(x: int, z: int)` in one
array: the element type is one, its parameters have no common names, and
awaiting it gives the fields `_0` and `_1`. -/
def left : View := .signal (some [80, 81]) [.builtin .int, .builtin .int]
def right : View := .signal (some [80, 82]) [.builtin .int, .builtin .int]

theorem names_agree_or_go :
    left.ty = right.ty ∧ H.named [left, left] left.ty = left ∧
    H.named [left, right] left.ty = .signal none [.builtin .int, .builtin .int] ∧
    H.awaited none [.builtin .int, .builtin .int] = .record [1000, 1001] [.builtin .int, .builtin .int] ∧
    H.awaited (some [80, 81]) [.builtin .int, .builtin .int] = .record [80, 81] [.builtin .int, .builtin .int] := by
  decide

/-- The names stay with the place they are declared at, also inside a
container. -/
theorem names_inside :
    H.named [.array left, .array right] (.array left.ty) =
      .array (.signal none [.builtin .int, .builtin .int]) := by decide

/-- `left if c else a` with `var a := Some(left)`: the source without `Some`
gets it, and `await h.unwrap()` still has the field `x` (Codex R1, 7.1). -/
theorem names_through_some :
    H.named [left, .option left] (.option left.ty) = .option left ∧
    H.named [left, .option right] (.option left.ty) =
      .option (.signal none [.builtin .int, .builtin .int]) := by decide

/-- `class Second[L, R] extends Cell[R]`, as classes 51 and 50. -/
def cell : ClassRef := .script (did 50)
def second : ClassRef := .script (did 51)
def C : Hier := { H with
  cls? := fun c =>
    if c = cell then some { typeParams := [par (did 50) 0], base := some ⟨.engine 1, []⟩, depth := 2 }
    else if c = second then some
      { typeParams := [par (did 51) 0, par (did 51) 1], base := some ⟨cell, [pOf (did 51) 1]⟩, depth := 3 }
    else H.cls? c }

/-- `Cell.new(left) if c else Second.new(left, right)`: the base takes the second
type argument, so its item is `left` in one source and `right` in the other
(Codex R1, 7.2). -/
theorem names_up_to_the_base :
    C.named [.cls second [left, right]] (.cls cell [left.ty]) = .cls cell [right] ∧
    C.named [.cls cell [left], .cls second [left, right]] (.cls cell [left.ty]) =
      .cls cell [.signal none [.builtin .int, .builtin .int]] := by decide

/-- A function that takes any `Cell` says nothing of the names in another one's
parameter. -/
theorem names_in_parameters :
    C.named [.func false [.cls second [left, right]] [] none .void,
        .func false [.cls (.engine 0) []] [] none .void]
      (.func false [.cls second [left.ty, right.ty]] [] none .void) =
      .func false [.cls second [left, right]] [] none .void := by decide

/-- `var h := f if c else g` for `f = async func(a = wrap(right, o))` and
`g = async func(a = wrap(left, n))`, whose parameters are a `Result` of a signal
and an `Object`, and of one and a `Node`. The type of `h` is that of `g`, and the
signal in it comes from both (03:207). -/
theorem names_beside_another_part :
    let f : View := .func true [] [.result right (.cls (.engine 0) [])] none .void
    let g : View := .func true [] [.result left (.cls (.engine 4) [])] none .void
    H.named [f, g] g.ty = .func true []
      [.result (.signal none [.builtin .int, .builtin .int]) (.cls (.engine 4) [])] none .void := by
  decide

/-- The same for the result of a function that a parameter takes. -/
theorem names_in_a_callback :
    let p : View := .func false [] [] none right
    let q : View := .func false [] [.builtin .int] none left
    H.named [.func true [] [p] none .void, .func true [] [q] none .void]
        (.func true [] [q.ty] none .void) =
      .func true [] [.func false [] [.builtin .int] none (.signal none [.builtin .int, .builtin .int])]
        none .void := by decide

/-- The type parameters `A` and `B` of `struct Pair[A, B]`. -/
def pairP (i : Nat) : TypeParamId := ⟨did 31, i⟩

/-- `func take(v: A = first, ...rest: Array[B])` of `Pair[A, B]` at `left` and `right`:
`v` and `rest` are one position of the type, so they share one list of names,
which is the positional one, already where `pair.take` is written and not only
once it is in an array (03:207). With one signal for both the names stay. -/
theorem names_of_the_rest :
    let take : View := .func true [] [.param (pairP 0)] (some (.param (pairP 1))) .void
    let pi (l r : View) : Subst SigNames := [(pairP 0, l), (pairP 1, r)]
    let none' : View := .signal none [.builtin .int, .builtin .int]
    take.subst (pi left right) = .func true [] [] (some none') .void ∧
    take.subst (pi left left) = .func true [] [] (some left) .void ∧
    H.named [take.subst (pi left right)] (take.subst (pi left right)).ty = take.subst (pi left right) ∧
    H.named [take.subst (pi left right), .func true [] [left] none .void] (.func true [] [left.ty] none .void) =
      .func true [] [none'] none .void := by decide

/-- A parameter that one source has and the common type counts into its rest
speaks there too. -/
theorem names_of_a_longer_source :
    let f : View := .func true [] [right] (some (.cls (.engine 0) [])) .void
    let g : View := .func true [] [] (some left) .void
    H.named [f, g] g.ty = .func true [] [] (some (.signal none [.builtin .int, .builtin .int])) .void := by
  decide

end SpecAudit
