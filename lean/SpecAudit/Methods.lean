import SpecAudit.Types
import Types.Proof.Steps

/-
Generic methods that one object would have to serve together (02:207,
03:43-46): the two counterexamples that an independent reading found at
eb1a0c9c.
-/

namespace SpecAudit
open Types

/-! ## What one method for several means -/

theorem oneFor_methods {G : Hier} {Δ : Env} {ks : List MemberKind} (h : OneFor G Δ ks)
    (un : .unknown ∉ ks) {M : MethodSig} {f : Bool} (m : .method M f ∈ ks) :
    ∃ ms n Γ, ks.map MemberKind.method? = ms.map some ∧ (∀ m ∈ ms, m.typeParams.length = n) ∧
      Shares G Δ ms n Γ ∧ OneEntry G (Γ ++ Δ) (ms.map (·.at Γ)) := by
  cases h with
  | unknown h => exact absurd h un
  | signal ps h => cases h _ m
  | writable t _ h => obtain ⟨_, _, e, _⟩ := h _ m; cases e
  | readonly rs e => subst e; simp at m
  | method ms n Γ e l s w => exact ⟨ms, n, Γ, e, l, s, w⟩

/-- Of two methods that one can stand for, results that ask for more than a kind
have a lower bound, and the parameters at each position an upper one, or both
cross to the host. -/
theorem entry_parts {G : Hier} {Δ : Env} {fs : List FuncSig} (h : OneEntry G Δ fs) {f g : FuncSig}
    (hf : f ∈ fs) (hg : g ∈ fs) :
    (f.ret.inside.onlyKind = false → g.ret.inside.onlyKind = false →
      ∃ rs, HasLower G Δ rs ∧ f.ret.inside ∈ rs ∧ g.ret.inside ∈ rs) ∧
    ∀ i p q, f.at i = some p → g.at i = some q →
      (∃ ps, HasUpper G Δ ps ∧ p.inside ∈ ps ∧ q.inside ∈ ps) ∨ Has G Δ .native p ∧ Has G Δ .native q := by
  obtain ⟨_, r, p⟩ := h
  refine ⟨fun a b => ?_, fun i a b ea eb => ?_⟩
  · have ins {f : FuncSig} (h : f ∈ fs) : f.ret.inside ∈ (fs.map (·.ret)).map (·.inside) :=
      List.mem_map_of_mem (List.mem_map_of_mem h)
    rcases r with l | ⟨_, l⟩
    · exact ⟨_, l, ins hf, ins hg⟩
    · exact ⟨_, l, List.mem_filter.mpr ⟨ins hf, by simp [a]⟩, List.mem_filter.mpr ⟨ins hg, by simp [b]⟩⟩
  · have ma : a ∈ fs.filterMap (·.at i) := List.mem_filterMap.mpr ⟨f, hf, ea⟩
    have mb : b ∈ fs.filterMap (·.at i) := List.mem_filterMap.mpr ⟨g, hg, eb⟩
    exact (p i).imp (fun u => ⟨_, u, List.mem_map_of_mem ma, List.mem_map_of_mem mb⟩) fun h => ⟨h _ ma, h _ mb⟩

/-! ## The declarations -/

abbrev Ref := eng 1

theorem above_engine {Δ : Env} {t : Ty} : (Sub H Δ Ref t → t ∈ [Ref, Obj]) ∧
    (Sub H Δ (eng 2) t → t ∈ [eng 2, Ref, Obj]) ∧ (Sub H Δ Node t → t ∈ [Node, Obj]) := by
  refine ⟨fun h => closed (fun t m => ?_) h (by simp), fun h => closed (fun t m => ?_) h (by simp),
    fun h => closed (fun t m => ?_) h (by simp)⟩ <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;>
      refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩ <;> intro b hb <;>
      first | (cases hb; done) | (cases hb; exact ⟨by simp [ClassApp.ty, eng], rfl⟩)

theorem above_cell {Δ : Env} {t u : Ty} (h : Sub H Δ (Cell t) u) : u ∈ [Cell t, Ref, Obj] := by
  rcases h.first with rfl | ⟨v, s, h⟩ | ⟨_, _, e, _⟩
  · simp
  · cases s with
    | base hc _ hb => cases hc; cases hb; exact .tail _ (above_engine.1 h)
    | implements hc _ hi => cases hc; cases hi
  · cases e

theorem above_asked {Δ : Env} {n : UInt32} (hn : n ∈ [21, 22, 23]) {u : Ty}
    (h : Sub H Δ (.iface (did n) []) u) : u ∈ [.iface (did n) [], Obj] := by
  rcases h.first with rfl | ⟨v, s, h⟩ | ⟨_, _, e, _⟩
  · simp
  · cases s with
    | parent hi _ hj =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> cases hi <;> cases hj
    | object => rw [object_top shaped h]; exact .tail _ (.head _)
  · cases e

theorem object_names {Δ : Env} {n : NameId} {s u : Ty} {m : Member} (h : Demands H Δ n s u m) :
    u ≠ Obj ∧ u ≠ Ref := by
  constructor <;> rintro rfl <;> · cases h.2 with | cls _ m _ => cases m

/-- What each of the declarations asks for: its own `f`. -/
theorem asks_f {Δ : Env} {n : NameId} {s u : Ty} {m : Member} (h : Demands H Δ n s u m) :
    (∀ t, s = Cell t → m = { generic1 (did 80) [] [pOf (did 14) 0, Cell (pOf (did 80) 0)] (.builtin .bool) with
      kind := (generic1 (did 80) [] [pOf (did 14) 0, Cell (pOf (did 80) 0)] (.builtin .bool)).kind.subst
        (.of [par (did 14) 0] [t]) }) ∧
    (∀ k ∈ [21, 22, 23], s = .iface (did k) [] → ∃ m', H.member? (.iface (did k)) 52 = some m' ∧
      m = { m' with kind := m'.kind.subst [] }) := by
  obtain ⟨o, r⟩ := object_names h
  refine ⟨?_, ?_⟩
  · rintro t rfl
    have a := above_cell h.1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false, o, r] at a
    subst a
    cases h.2 with
    | cls hc hn hm =>
      cases hc
      cases List.mem_singleton.mp hn
      cases hm
      rfl
  · rintro k hk rfl
    have a := above_asked hk h.1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false, o] at a
    subst a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
    · cases h.2 with
      | iface hi hn hm =>
        cases hi
        cases List.mem_singleton.mp hn
        cases hm
        exact ⟨_, rfl, rfl⟩

theorem open_cell {Δ : Env} (t : Ty) : ∃ m, Demands H Δ 52 (Cell t) (Cell t) m :=
  ⟨_, ⟨.refl _, .inr ⟨_, _, .refl _, .refl _⟩⟩, .cls rfl (.head _) rfl⟩

theorem open_asked {Δ : Env} {k : UInt32} (hk : k ∈ [21, 22, 23]) :
    ∃ m, Demands H Δ 52 (.iface (did k) []) (.iface (did k) []) m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;>
    exact ⟨_, ⟨.refl _, .inl ⟨_, _, rfl⟩⟩, .iface rfl (.head _) rfl⟩

/-- Two free type parameters have no common bound above them. -/
theorem no_upper {Δ : Env} {p q : TypeParamId} (n : p ≠ q) (free : Δ.bound? p = some {})
    {ts : List Ty} (hp : .param p ∈ ts) (hq : .param q ∈ ts) : ¬ HasUpper H Δ ts := by
  intro h
  cases h with
  | same t h => have := (h _ hp).trans (h _ hq).symm; cases this; exact n rfl
  | objects h => obtain ⟨b, e, u⟩ := h _ hp; cases free.symm.trans e; exact u rfl
  | func => simp [FuncSig.raw] at hp
  | _ => simp at hp

/-- Where both sides have one open method `f`, one method has to serve both. -/
theorem served {Δ : Env} {s t : Ty} {F G : MethodSig} (h : Compatible H Δ s t)
    (hs : ∃ m, Demands H Δ 52 s s m) (ht : ∃ m, Demands H Δ 52 t t m) (i : ∃ i as, t = .iface i as)
    (kF : ∀ u m, Demands H Δ 52 s u m → m.kind = .method F false)
    (kG : ∀ u m, Demands H Δ 52 t u m → m.kind = .method G false) :
    ∃ ms n Γ, F ∈ ms ∧ G ∈ ms ∧ (∀ m ∈ ms, m = F ∨ m = G) ∧ (∀ m ∈ ms, m.typeParams.length = n) ∧
      Shares H Δ ms n Γ ∧ OneEntry H (Γ ++ Δ) (ms.map (·.at Γ)) := by
  obtain ⟨m, d⟩ := hs
  obtain ⟨m', d'⟩ := ht
  obtain ⟨ks, one, all⟩ := h.open_ 52 s m t m' d d' (.inr i) (by
    rintro w j (d | d) ⟨_, _, no⟩
    · exact no _ (kF _ _ d)
    · exact no _ (kG _ _ d))
  have hF : .method F false ∈ ks := (all _).mpr ⟨_, _, .inl d, (kF _ _ d).symm⟩
  have hG : .method G false ∈ ks := (all _).mpr ⟨_, _, .inr d', (kG _ _ d').symm⟩
  have un : .unknown ∉ ks := fun h => by
    obtain ⟨w, j, d | d, e⟩ := (all _).mp h
    · rw [kF _ _ d] at e; cases e
    · rw [kG _ _ d] at e; cases e
  obtain ⟨ms, n, Γ, e, l, sh, w⟩ := oneFor_methods one un hF
  have back {M : MethodSig} (h : .method M false ∈ ks) : M ∈ ms := by
    have : some M ∈ ks.map MemberKind.method? := List.mem_map.mpr ⟨_, h, rfl⟩
    rw [e] at this
    simpa using this
  refine ⟨ms, n, Γ, back hF, back hG, fun M hM => ?_, l, sh, w⟩
  have : some M ∈ ks.map MemberKind.method? := by rw [e]; exact List.mem_map_of_mem hM
  obtain ⟨k, hk, ek⟩ := List.mem_map.mp this
  obtain ⟨w, j, d | d, rfl⟩ := (all _).mp hk
  · rw [kF _ _ d] at ek; exact .inl (Option.some.inj ek).symm
  · rw [kG _ _ d] at ek; exact .inr (Option.some.inj ek).symm

theorem one_param {Γ : List TypeParam} (h : Γ.map (·.id) = (List.range 1).map ownParam) :
    ∃ b, Γ = [⟨ownParam 0, b⟩] := by
  match Γ, h with
  | [⟨i, b⟩], h => simp at h; exact ⟨b, by rw [h]⟩
  | [], h | _ :: _ :: _, h => simp [List.range_succ] at h

/-! ## The two programs -/

/-- In `func f[U](x: T, other: Cell[U])` of `class Cell[T]`, `other is AnyCell` is
no legal test: the `f` of `other` takes the caller's `U` first, and the one of
`AnyCell` its own. The arguments of `Cell` and the method's own parameters go
in together, or the two `U`s become one (02:310, 02:318). -/
theorem no_capture : ¬ CanMeet H [par (did 80) 0, par (did 14) 0] (Cell (pOf (did 80) 0)) AnyCell := by
  rintro (h | h | h)
  · have := above_cell h; simp [Cell, eng] at this
  · have := above_asked (n := 21) (by simp) h; simp [Cell, eng] at this
  · obtain ⟨ms, n, Γ, hF, hG, only, l, sh, w⟩ := served h (open_cell _) (open_asked (k := 21) (by simp))
      ⟨_, _, rfl⟩ (fun u m d => by rw [(asks_f d).1 _ rfl]; rfl)
      (fun u m d => by obtain ⟨_, e, rfl⟩ := (asks_f d).2 21 (by simp) rfl; cases e; rfl)
    cases l _ hF
    obtain ⟨b, rfl⟩ := one_param sh.1
    have eb : b = {} := by
      obtain ⟨c, u⟩ := sh.2 0 _ rfl
      have : b.uppers = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
        rcases (u v).mp hv with ⟨_, m, hm, p, hp, n⟩ | h
        · rcases only m hm with rfl | rfl <;> cases hp <;> exact n rfl
        · obtain ⟨p, v, e, m, _⟩ := h _ hF; cases e; cases m
      cases b; simp_all
    subst eb
    rcases (entry_parts w (List.mem_map_of_mem hF) (List.mem_map_of_mem hG)).2 0 _ _ rfl rfl with ⟨ps, up, a, b⟩ | ⟨form, _⟩
    · exact no_upper (by decide) rfl a b up
    · -- Nor does a free one have a form at the host, as a `Variant` would ask for.
      have form : Has H ([⟨ownParam 0, {}⟩] ++ [par (did 80) 0, par (did 14) 0]) .native (pOf (did 80) 0) := form
      obtain ⟨b, e, g⟩ := has_param.mp form
      obtain rfl : b = {} := (Option.some.inj e).symm
      rcases g with g | g | g
      · cases g
      · cases g
      · exact g rfl

/-- `func f[U: Node]() -> U` and `func f[U: Node]() -> Resource` cannot be one
method: what both say of `U` stays known, and no object is a `Node` and a
`Resource` (02:207, 03:42-45). -/
theorem no_common_result (Δ : Env) : ¬ CanMeet H Δ MakesOwn MakesRes := by
  rintro (h | h | h)
  · have := above_asked (n := 22) (by simp) h; simp [eng, did] at this
  · have := above_asked (n := 23) (by simp) h; simp [eng, did] at this
  · obtain ⟨ms, n, Γ, hF, hG, only, l, sh, w⟩ := served h (open_asked (k := 22) (by simp))
      (open_asked (k := 23) (by simp)) ⟨_, _, rfl⟩
      (fun u m d => by obtain ⟨_, e, rfl⟩ := (asks_f d).2 22 (by simp) rfl; cases e; rfl)
      (fun u m d => by obtain ⟨_, e, rfl⟩ := (asks_f d).2 23 (by simp) rfl; cases e; rfl)
    cases l _ hF
    obtain ⟨b, rfl⟩ := one_param sh.1
    have node : .cls ⟨.engine 4, []⟩ ∈ b.uppers := ((sh.2 0 _ rfl).2 _).mpr (.inr fun m hm => by
      rcases only m hm with rfl | rfl <;> exact ⟨_, .cls ⟨.engine 4, []⟩, rfl, .head _, .refl _⟩)
    obtain ⟨rs, low, a, c⟩ := (entry_parts w (List.mem_map_of_mem hF) (List.mem_map_of_mem hG)).1 rfl rfl
    replace a : .param (ownParam 0) ∈ rs := a
    cases low with
    | same t h => have := (h _ a).trans (h _ c).symm; cases this
    | objects _ h =>
      have up : Sub H (⟨ownParam 0, b⟩ :: Δ) (.param (ownParam 0)) Node :=
        .param (u := .cls ⟨.engine 4, []⟩) (b := b) (by simp [Env.bound?]) node
      rcases (h _ a _ c).1.1 4 [] 2 [] up (.refl _) with h | h
      · have := above_engine.2.2 h; simp [eng] at this
      · have := above_engine.2.1 h; simp [eng] at this
    | func => simp [FuncSig.raw] at a
    | _ => simp at a

end SpecAudit
