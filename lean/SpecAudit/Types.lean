import SpecAudit.Shape

/-
The counterexamples that the reviews found against the relations at f66c613d,
as statements of the opposite, and the counterexample the lead found at
c48fda50.
-/

namespace SpecAudit
open Types

abbrev X : TypeParamId := ⟨did 99, 0⟩
abbrev Y : TypeParamId := ⟨did 99, 1⟩

/-! ## One function type in two spellings (Codex TypeCases, Opus T1, T5) -/

/-- `func f[X](n: int = 0, ...xs: Array[X])` at `X = int` is the type
`func(...Array[int])`, so it is well-formed, equal and comparable. -/
theorem subst_normal :
    Ty.subst [(X, int)] (Ty.mkFunc false [] [int] (some (.param X)) .void) =
      Ty.mkFunc false [] [] (some int) .void := by decide

theorem same_position_same_type :
    Ty.mkFunc false [int] [int] (some int) int = Ty.mkFunc false [int] [] (some int) int := by decide

/-! ## A default value does not make a type finite (Codex Recursive, Opus T2, T6) -/

theorem loop_default : Has H [] .default Loop := has_yes (by simp) rfl

theorem loop_not_finite (Φ : TypeParamId → Prop) : ¬ Finite H Φ Loop := by
  intro f
  generalize e : Loop = t at f
  induction f with
  | struct_ h _ ih =>
    cases e
    cases h
    exact ih _ (.head _) rfl
  | leaf l => subst e; cases l
  | _ => cases e

/-- A parameter is finite only where it is assumed to be, whatever its
constraint: `X: Default` proves nothing, since `Loop` meets it. -/
theorem param_finite (Φ : TypeParamId → Prop) (p : TypeParamId) :
    Finite H Φ (.param p) ↔ Φ p := by
  refine ⟨fun f => ?_, .param⟩
  cases f with
  | leaf l => cases l
  | param h => exact h

/-- In the body of `func mk[X, Y](a: X, b: Y)`, `Pair(first = a, second = b)`
can be built (Opus T3, T7). -/
theorem pair_in_body : Finite H (fun _ => True) (Pair (.param X) (.param Y)) := by
  refine .struct_ (e := ⟨[par (did 31) 0, par (did 31) 1], [⟨62, false⟩, ⟨63, false⟩]⟩) rfl
    fun f m => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact .param trivial

/-! ## An enum the engine does not have (Codex GhostEnum) -/

theorem ghost : ¬ ShapedTy H [] Ghost ∧ ¬ Has H [] .default Ghost ∧ ¬ Has H [] .elem Ghost := by
  refine ⟨fun w => ?_, not_has_no rfl, not_has_no rfl⟩
  cases w with | engineEnum e => cases e

/-! ## Signals (Opus m7; 03:245, 06:20, 06:115) -/

abbrev Sig : Ty := .signal () [int]

theorem int_native {Δ : Env} : Has H Δ .native int := has_yes (by simp) rfl

/-- A signal with native parameters can be encoded, unless it is known to be
hidden from the host, also inside `Some`. Of one from a variable the run time
decides (06:115). -/
theorem signal_data : Has H [] .data Sig ∧ Encodes H [] {} Sig ∧ ¬ Encodes H [] { signal := .hidden } Sig ∧
    ¬ Encodes H [] { signal := .hidden } (.option Sig) := by
  have d : Has H [] .data Sig := has_one (by simp) rfl int_native
  exact ⟨d, ⟨d, fun _ _ => by simp⟩, fun h => h.2 _ rfl rfl, fun h => h.2 _ rfl rfl⟩

theorem private_signal : ¬ ToHost H [] {} Sig := by
  intro h
  cases h with
  | native h => exact not_has_no rfl h
  | signal h => cases h

/-- `sig == v` for a `Variant` `v` needs the same knowledge. -/
theorem signal_eq_variant : Eqable H [] { signal := .host } {} Sig .variant ∧ ¬ Eqable H [] {} {} Sig .variant := by
  refine ⟨.variantRight (.signal rfl (by simpa using int_native)), fun h => ?_⟩
  cases h with
  | numbers h => cases h
  | texts h => cases h
  | objects h => exact h
  | variantRight h => exact private_signal h
  | bareLeft h => cases h
  | bareRight h => cases h

/-! ## Capabilities of recursive declarations (03:312) -/

theorem need_of_link {d : DeclId} {tail t : Ty} {P : Facet} (hd : H.enum? d = some (linkOf d tail))
    (hP : P = .ord ∨ P = .data) :
    ∃ tys, H.asks P (.enum_ (.script d) [t]) = .fields [par d 0] [t] tys ∧
      (fun _ => pOf d 0) ∈ tys ∧ (fun _ => tail) ∈ tys ∧
      ∀ f ∈ tys, f = (fun _ => pOf d 0) ∨ f = fun _ => tail := by
  refine ⟨[fun _ => pOf d 0, fun _ => tail], ?_, by simp, by simp, by simp⟩
  rcases hP with rfl | rfl <;>
    simp [Hier.asks, Hier.isPlainEnum, hd, linkOf, EnumCases.isPlain, Hier.askFields]

/-- `Grow[X]` puts `Grow[Task[X]]` in its tail, so it has no order and no
encoding for any `X`. -/
theorem grow_never (t : Ty) (P : Facet) (hP : P = .ord ∨ P = .data) : ¬ Has H [] P (Grow t) := by
  obtain ⟨tys, a, m₁, m₂, _⟩ := need_of_link (d := did 41) (t := t) rfl hP
  obtain ⟨tys', a', m₁', _⟩ := need_of_link (d := did 41) (t := .task (pOf (did 41) 0)) rfl hP
  intro h
  have task : Needs H P (.task (pOf (did 41) 0)) .never := .never (by rcases hP with rfl | rfl <;> rfl)
  have tail : Needs H P (Grow (.task (pOf (did 41) 0))) .never :=
    .arg a' m₁' (.param P ⟨did 41, 0⟩) (by simpa [Subst.get, Subst.of, par] using task)
  exact h _ (.field a m₂ tail)

/-! ## Keys and elements of shared containers (Codex Bounds; 06:18, 06:35-39) -/

theorem option_int : Has H [] .native (.option int) ∧ ¬ Has H [] .elem (.option int) ∧
    ¬ Has H [] .native (.array (.option int)) ∧ Has H [] .native (.array (.option Node)) := by
  have no : ¬ Has H [] .elem (.option int) := fun h =>
    not_has_no rfl (has_part (Q := .object) (u := int) h rfl (.head _))
  refine ⟨has_two (by simp) rfl int_native (has_yes (by simp) rfl), no, fun h => ?_, ?_⟩
  · exact no (has_part h rfl (.head _))
  · exact has_one (by simp) rfl (has_one (by simp [Node]) rfl ((show IsObject [] Node from trivial).has (by simp)))

theorem variant_keys : ¬ Has H [] .native (.dict .variant int) ∧
    ¬ Has H [] .native (.dict (.builtin .bareSignal) int) ∧
    Has H [] .key (.builtin .bareCallable) := by
  refine ⟨fun h => ?_, fun h => ?_, has_yes (by simp) rfl⟩
  · exact not_has_no rfl (has_part (Q := .key) (u := .variant) h rfl (.tail _ (.tail _ (.head _))))
  · exact not_has_no rfl
      (has_part (Q := .key) (u := .builtin .bareSignal) h rfl (.tail _ (.tail _ (.head _))))

/-! ## Two object types on one object (Codex Bounds; the lead at c48fda50) -/

/-- The classes from `c` up to `Object`, whatever parameters are in scope. -/
def chain : ClassRef → List Ty
  | .engine 0 => [Obj]
  | .engine 4 => [Node, Obj]
  | .engine 5 => [Node2D, Node, Obj]
  | .engine 6 => [Control, Node, Obj]
  | .engine 7 => [Button, Control, Node, Obj]
  | .script ⟨1, 10⟩ => [MyCtrl, Control, Node, Obj]
  | .script ⟨1, 11⟩ => [S, Node, Obj]
  | _ => []

/-- Nothing is above a list of types that is closed under the steps up. -/
theorem closed {Δ : Env} {L : List Ty}
    (h : ∀ t ∈ L, ∃ c e, t = .cls c [] ∧ H.cls? c = some e ∧ e.typeParams = [] ∧
      e.implements = [] ∧ ∀ b, e.base = some b → b.ty ∈ L ∧ b.args = [])
    {s t : Ty} (l : Sub H Δ s t) : s ∈ L → t ∈ L := by
  induction l with
  | refl => exact id
  | trans _ _ h₁ h₂ => exact h₂ ∘ h₁
  | @base c e args b hc _ hb =>
    intro m
    obtain ⟨c', e', ec, h', _, _, hs⟩ := h _ m
    cases ec
    cases hc.symm.trans h'
    obtain ⟨m', eb⟩ := hs b hb
    simpa [ClassApp.ty, eb] using m'
  | implements hc _ hi =>
    intro m
    obtain ⟨c', e', ec, h', _, hn, _⟩ := h _ m
    cases ec
    cases hc.symm.trans h'
    rw [hn] at hi; cases hi
  | _ => intro m; obtain ⟨_, _, e, _⟩ := h _ m; cases e

theorem above {Δ : Env} {c : ClassRef} {t : Ty} (hc : c ∈ [.engine 5, .engine 7, .script (did 10), .script (did 11)])
    (h : Sub H Δ (.cls c []) t) : t ∈ chain c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
  · refine closed (fun t m => ?_) h (by simp [chain, did, scr, eng])
    simp only [chain, did, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;>
      refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩ <;> intro b hb <;>
      first | (cases hb; done) | (cases hb; exact ⟨by simp [chain, did, ClassApp.ty, scr, eng], rfl⟩)

/-- Classes whose chains have the same engine classes in one line, and one
script class at most, are compatible, whatever members they have: no interface
asks for one. -/
theorem compatible {Δ : Env} {c d : ClassRef}
    (hc : c ∈ [.engine 5, .engine 7, .script (did 10), .script (did 11)])
    (hd : d ∈ [.engine 5, .engine 7, .script (did 10), .script (did 11)])
    (e : ∀ m n, eng m ∈ chain c → eng n ∈ chain d → OnOneChain H Δ (eng m) (eng n))
    (s : ∀ m n, .cls (.script m) [] ∈ chain c → .cls (.script n) [] ∈ chain d → m = n) :
    Compatible H Δ (.cls c []) (.cls d []) := by
  have bare {c : ClassRef} {c' as} (h : .cls c' as ∈ chain c) : as = [] := by
    unfold chain at h
    split at h <;> simp [eng, scr] at h <;> grind
  have none {c : ClassRef} {i as} : .iface i as ∉ chain c := by
    unfold chain
    split <;> simp [eng, scr]
  refine ⟨⟨⟨fun m as n bs h h' => ?_, fun m as n bs h h' => ?_⟩, by rintro _ _ ⟨⟩⟩, ?_, ?_⟩
  · have h := above hc h
    have h' := above hd h'
    cases bare h; cases bare h'
    exact e m n h h'
  · have h := above hc h
    have h' := above hd h'
    cases bare h; cases bare h'
    cases s m n h h'
    exact .inl (.refl _)
  · intro n u m i as k h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd (above hd h.1.1) none
    · exact absurd (above hc h.1.1) none
  · intro n u m v k h h' i
    rcases i with ⟨i, as, rfl⟩ | ⟨i, as, rfl⟩
    · exact absurd (above hc h.1.1) none
    · exact absurd (above hd h'.1.1) none

/-- Below `Button`, and below `Node2D`, the engine's classes lie on one line. -/
theorem line {Δ : Env} {c : ClassRef} (hc : c = .engine 7 ∨ c = .engine 5) {s t : Ty}
    (hs : s ∈ chain c) (ht : t ∈ chain c) : OnOneChain H Δ s t := by
  have node : Sub H Δ Node Obj := up rfl rfl rfl
  have ctrl : Sub H Δ Control Node := up rfl rfl rfl
  have button : Sub H Δ Button Control := up rfl rfl rfl
  have node2d : Sub H Δ Node2D Node := up rfl rfl rfl
  have r t : Sub H Δ t t := .refl t
  rcases hc with rfl | rfl <;>
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  · rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
      first
      | exact .inl (r _)
      | exact .inl (by first | assumption | exact button.trans ctrl | exact ctrl.trans node | exact (button.trans ctrl).trans node)
      | exact .inr (by first | assumption | exact button.trans ctrl | exact ctrl.trans node | exact (button.trans ctrl).trans node)
  · rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first
      | exact .inl (r _)
      | exact .inl (by first | assumption | exact node2d.trans node)
      | exact .inr (by first | assumption | exact node2d.trans node)

/-- `x as Button` for `x: MyCtrl` is legal (03:43, 03:47), although both classes
declare a constant `MODE`, and `text` with different types. -/
theorem ctrl_as_button : CastsTo H [] MyCtrl Button (.option Button) := by
  have n : ¬ Keeps H [] MyCtrl Button := fun h => by
    have := above (by simp) (h.sub_of_object trivial)
    simp [chain, did, scr, eng] at this
  refine .tested trivial (.inr n) (.objects trivial trivial (.inr (.inr ?_)))
  refine compatible (by simp) (by simp) (fun m n h h' => line (.inl rfl) ?_ h') (fun m n h h' => ?_)
  · simp [chain, eng, scr, did] at h ⊢; grind
  · simp [chain, eng] at h'

/-- `n is X` in `func first[X: Node](ns: Array[Node])`, and not for a parameter
that could stand for `int?` (03:31). -/
theorem param_target : CastsTo H [⟨X, { uppers := [.cls ⟨.engine 4, []⟩] }⟩] Node (.param X)
      (.option (.param X)) ∧
    ∀ s r, ¬ CastsTo H [⟨X, { caps := [.native] }⟩] s (.param X) r := by
  have o : IsObject [⟨X, { uppers := [.cls ⟨.engine 4, []⟩] }⟩] (.param X) := ⟨_, rfl, by simp⟩
  refine ⟨.tested o (.inr fun k => ?_) (.objects trivial o ?_), fun s r h => ?_⟩
  · have k := k.sub_of_object o
    have := closed (L := [Node, Obj]) (fun t m => ?_) k (.head _)
    · simp [eng] at this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩ <;> intro b hb <;>
        first | (cases hb; done) | (cases hb; exact ⟨by simp [ClassApp.ty, eng], rfl⟩)
  · exact .inr (.inl (.param (u := .cls ⟨.engine 4, []⟩) rfl (by simp)))
  · have no : ¬ IsTarget [⟨X, { caps := [.native] }⟩] (.param X) := by
      rintro ⟨b, e, n⟩; cases e; exact n rfl
    cases h with
    | sure t => exact no t
    | tested t => exact no t

/-- A bare `Array` compares with an `Array[int]`, which goes to it, and not
with an `Array[Pair[int, int]]`, which does not (03:245). -/
theorem bare_eq : Eqable H [] {} {} (.array int) (.builtin .bareArray) ∧
    ¬ Eqable H [] {} {} (.array (Pair int int)) (.builtin .bareArray) := by
  refine ⟨.bareRight (.array (has_one (by simp) rfl (has_yes (by simp) rfl))), fun h => ?_⟩
  cases h with
  | numbers h => cases h
  | texts h => cases h
  | objects h => exact h
  | bareLeft h => cases h
  | bareRight h =>
    cases h with
    | array h => exact not_has_no rfl (has_part (Q := .elem) h rfl (.head _))

/-- `X: S & Node2D` with a script class and an engine class that both extend
`Node` is a legal list of parameters (03:42). -/
theorem mixed_uppers : WfEnv H [⟨X, { uppers := [.cls ⟨.script (did 11), []⟩, .cls ⟨.engine 5, []⟩] }⟩] := by
  have s {Δ : Env} : ShapedTy H Δ S := shaped_cls rfl rfl
  have n {Δ : Env} : ShapedTy H Δ Node2D := shaped_cls rfl rfl
  have wf {Δ : Env} {c : ClassRef} {e : ClassEntry} (h : H.cls? c = some e) (p : e.typeParams = []) :
      WfTy H Δ (.cls c []) := by
    refine ⟨shaped_cls h p, fun u o => ?_⟩
    cases o with
    | self => intro e' h'; cases h.symm.trans h'; exact ⟨by simp [p], by simp [p]⟩
    | child m => cases m
  refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
  · simp only [forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl)
    · exact s
    · exact n
  · simp only [forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl)
    · exact wf rfl rfl
    · exact wf rfl rfl
  · simp only [forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v (rfl | rfl)
    · exact .inl (.refl _)
    · refine .inr (.inr (compatible (by simp) (by simp) (fun m n h h' => line (.inr rfl) ?_ h')
        (fun m n h h' => ?_)))
      · simp [chain, eng, scr, did] at h ⊢; grind
      · simp [chain, eng] at h'
    · refine .inr (.inr (compatible (by simp) (by simp) (fun m n h h' => line (.inr rfl) h ?_)
        (fun m n h h' => ?_)))
      · simp [chain, eng, scr, did] at h' ⊢; grind
      · simp [chain, eng] at h
    · exact .inl (.refl _)

/-- Two script classes neither of which extends the other exclude each
other (03:42). -/
theorem scripts_exclude : ¬ CanMeet H [] MyCtrl S := by
  rintro (h | h | h)
  · have := above (by simp) h; simp [chain, did, scr, eng] at this
  · have := above (by simp) h; simp [chain, did, scr, eng] at this
  · rcases h.bases.1.2 _ _ _ _ (.refl _) (.refl _) with h | h <;>
      · have := above (by simp) h; simp [chain, did, scr, eng] at this

end SpecAudit
