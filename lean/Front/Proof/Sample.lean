import Front.Sample
import Front.Proof.Hier

/-
The two premises can hold together: `Sample.legal` meets both, with one class
in it that has an error. So no theorem over them is empty.
-/

namespace Front.Sample
open Types

/-! ## Shape, decided -/

mutual
/-- `ShapedTy` as a program. -/
def shapedB (H : Hier) (Δ : Env) : Ty → Bool
  | .void => false
  | .variant | .builtin _ => true
  | .cls c as => (H.cls? c).any (·.typeParams.length == as.length) && shapedBs H Δ as
  | .iface i as => (H.iface? i).any (·.typeParams.length == as.length) && shapedBs H Δ as
  | .struct_ s as => (H.struct? s).any (·.typeParams.length == as.length) && shapedBs H Δ as
  | .enum_ (.script d) as => (H.enum? d).any (·.typeParams.length == as.length) && shapedBs H Δ as
  | .enum_ (.engine o n) as => (H.engineEnum? o n).isSome && as.isEmpty
  | .packedScene t | .option t | .array t => shapedB H Δ t
  | .dict s t | .result s t => shapedB H Δ s && shapedB H Δ t
  | .param p => (Δ.bound? p).isSome
  -- The samples have none of the rest.
  | _ => false

def shapedBs (H : Hier) (Δ : Env) : List Ty → Bool
  | [] => true
  | t :: ts => shapedB H Δ t && shapedBs H Δ ts
end

theorem of_any {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

mutual
theorem shaped_of {H : Hier} {Δ : Env} : (t : Ty) → shapedB H Δ t = true → ShapedTy H Δ t
  | .variant, _ => .variant
  | .builtin b, _ => .builtin b
  | .cls c as, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    obtain ⟨e, he, l⟩ := of_any h.1
    exact .cls he (by simpa using (beq_iff_eq.mp l).symm) (shaped_ofs as h.2)
  | .iface c as, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    obtain ⟨e, he, l⟩ := of_any h.1
    exact .iface he (by simpa using (beq_iff_eq.mp l).symm) (shaped_ofs as h.2)
  | .struct_ c as, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    obtain ⟨e, he, l⟩ := of_any h.1
    exact .struct_ he (by simpa using (beq_iff_eq.mp l).symm) (shaped_ofs as h.2)
  | .enum_ (.script c) as, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    obtain ⟨e, he, l⟩ := of_any h.1
    exact .enum_ he (by simpa using (beq_iff_eq.mp l).symm) (shaped_ofs as h.2)
  | .enum_ (.engine o n) as, h => by
    simp only [shapedB, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h.1
    rw [h.2]; exact .engineEnum he
  | .packedScene t, h => .packedScene (shaped_of t (by simpa [shapedB] using h))
  | .option t, h => .option (shaped_of t (by simpa [shapedB] using h))
  | .array t, h => .array (shaped_of t (by simpa [shapedB] using h))
  | .dict s t, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    exact .dict (shaped_of s h.1) (shaped_of t h.2)
  | .result s t, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    exact .result (shaped_of s h.1) (shaped_of t h.2)
  | .param p, h => .param (by simpa [shapedB] using h)
  | .void, h | .task _, h | .settled _, h | .func .., h | .signal _ _, h | .record _ _, h => by
    simp [shapedB] at h

theorem shaped_ofs {H : Hier} {Δ : Env} : (ts : List Ty) → shapedBs H Δ ts = true → ∀ t ∈ ts, ShapedTy H Δ t
  | [], _, _, m => nomatch m
  | t :: ts, h, u, m => by
    simp only [shapedBs, Bool.and_eq_true] at h
    have a := shaped_of t h.1
    have b := shaped_ofs ts h.2
    rcases List.mem_cons.mp m with e | m
    · exact e ▸ a
    · exact b u m
end

/-! ## Tables -/

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp h
  simp [e]

theorem decl_mem {m : DeclId} {e : Decl} (h : legal.decl? m = some e) : (m, e) ∈ shared := mem_of_lookup h

theorem decl_of_mem {m : DeclId} {e : Decl} (h : (m, e) ∈ shared) : legal.decl? m = some e :=
  (by decide +kernel : ∀ p ∈ shared, shared.lookup p.1 = some p.2) (m, e) h

/-! ## Names -/

theorem positional_ok (i : Nat) (h : i < 65536) : textOf (nameOf s!"_{i}") = s!"_{i}" := by
  have e : (s!"_{i}").toList = '_' :: Nat.toDigits 10 i := by
    simp [toString, String.toList_append, Nat.toList_repr]
  have ne : Nat.toDigits 10 i ≠ [] := by
    intro c
    have := Nat.length_toDigits_pos (b := 10) (n := i)
    simp [c] at this
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil ne
  have dig : (c :: cs).all Char.isDigit = true := by
    rw [← hc, List.all_eq_true]
    exact fun x m => Nat.isDigit_of_mem_toDigits (by omega) (by omega) m
  have num : nameOf s!"_{i}" = UInt32.ofNat (positions + i) := by
    unfold nameOf
    rw [e, hc]
    simp only [dig, ite_true]
    rw [← hc, Nat.ofDigitChars_ten_toDigits]
  have back : (UInt32.ofNat (positions + i)).toNat = positions + i := by
    exact UInt32.toNat_ofNat_of_lt' (by unfold positions; simp only [UInt32.size]; omega)
  rw [num]
  unfold textOf
  rw [back]
  simp [toString]

/-! ## The facts -/

theorem facts_ok : FactsOk legal where
  fixed := by decide +kernel
  positional := positional_ok
  texts := by
    intro d d' e e' n n' h h' hn hn' t
    have := (by decide +kernel : ∀ p ∈ shared, ∀ q ∈ shared, ∀ n ∈ p.2.name, ∀ n' ∈ q.2.name,
      textOf n = textOf n' → n = n')
    exact this _ (decl_mem h) _ (decl_mem h') n hn n' hn' t
  parent := by
    intro d e p h hp
    have := (by decide +kernel : ∀ x ∈ shared, ∀ p ∈ x.2.parent,
      p.file = x.1.file ∧ p.path < x.1.path ∧ (legal.decl? p).any (fun pe => x.2.kind.inside pe.kind) = true)
      (d, e) (decl_mem h) p hp
    obtain ⟨pe, a, b⟩ := of_any this.2.2
    exact ⟨this.1, this.2.1, pe, a, b⟩
  top := by
    intro d e h hp
    exact (by decide +kernel : ∀ x ∈ shared, x.2.parent = none → x.2.kind = .cls) (d, e) (decl_mem h) hp
  generic := by
    intro d e h
    exact (by decide +kernel : ∀ x ∈ shared, x.2.kind.isGeneric = false → x.2.typeParams = [])
      (d, e) (decl_mem h)
  members := by
    intro d m
    show m ∈ (shared.filter fun m => m.2.parent == some d).map (·.1) ↔ _
    constructor
    · intro h
      obtain ⟨⟨m, e⟩, hm, rfl⟩ := List.mem_map.mp h
      obtain ⟨a, b⟩ := List.mem_filter.mp hm
      exact ⟨e, decl_of_mem a, by simpa using b⟩
    · rintro ⟨e, h, hp⟩
      exact List.mem_map.mpr ⟨(m, e), List.mem_filter.mpr ⟨decl_mem h, by simp [hp]⟩, rfl⟩
  named := by
    intro d n m
    show m ∈ (shared.filter fun m => m.2.parent == some d && m.2.name == some n).map (·.1) ↔ _
    constructor
    · intro h
      obtain ⟨⟨m, e⟩, hm, rfl⟩ := List.mem_map.mp h
      obtain ⟨a, b⟩ := List.mem_filter.mp hm
      simp only [Bool.and_eq_true, beq_iff_eq] at b
      exact ⟨e, d, decl_of_mem a, b.2, b.1, .inl rfl⟩
    · rintro ⟨e, p, h, hn, hp, c⟩
      rcases c with rfl | ⟨_, pe, a, k, nn, _⟩
      · exact List.mem_map.mpr ⟨(m, e), List.mem_filter.mpr ⟨decl_mem h, by simp [hp, hn]⟩, rfl⟩
      · exact absurd nn ((by decide +kernel : ∀ x ∈ shared, x.2.kind = .enum_ → x.2.name ≠ none)
          (p, pe) (decl_mem a) k)
  order := by
    intro d n
    have keys : (shared.map (·.1)).Nodup := by decide +kernel
    have look (P Q : DeclId × Decl → Bool) (l : List (DeclId × Decl)) (h : ∀ x ∈ l, x ∈ shared) :
        ((l.filter P).map (·.1)).filter (fun m => (legal.decl? m).any fun e => Q (m, e)) =
          (l.filter fun x => P x && Q x).map (·.1) := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        have hx := decl_of_mem (m := x.1) (e := x.2) (h x (by simp))
        have := ih fun y m => h y (by simp [m])
        by_cases p : P x <;> by_cases q : Q x <;> simp_all
    have a := look (fun m => m.2.parent == some d && m.2.name == some n) (fun m => m.2.parent == some d) shared
      fun _ m => m
    have b := look (fun m => m.2.parent == some d) (fun m => m.2.name == some n) shared fun _ m => m
    refine a.trans (Eq.trans ?_ b.symm)
    congr 2
    funext x
    cases x.2.parent == some d <;> cases x.2.name == some n <;> rfl
  payload := by
    intro d e h k hp c hc
    exact (by decide +kernel : ∀ x ∈ shared, x.2.kind = .enum_ → x.2.payload = false →
      ∀ c ∈ legal.fact (.members x.1), legal.fact (.members c) = []) (d, e) (decl_mem h) k hp c hc
  hostUp := by
    intro c h b e hb
    have := (by decide +kernel : ∀ x ∈ hosts, ∀ b ∈ x.2.base, (hosts.lookup b).any (·.depth < x.2.depth) = true)
      (c, h) (mem_of_lookup e) b hb
    obtain ⟨g, a, b⟩ := of_any this
    exact ⟨g, a, by simpa using b⟩
  hostRoot := by
    intro c h e
    exact (by decide +kernel : ∀ x ∈ hosts, x.2.base = none ↔ x.1 = legal.object.cls) (c, h) (mem_of_lookup e)
  hostEngine := by
    intro n h b e hb
    have := (by decide +kernel : ∀ x ∈ hosts, ∀ b ∈ x.2.base, (match b with | .engine _ => true | _ => false) = true)
      (_, h) (mem_of_lookup e) b hb
    cases b with
    | engine m => exact ⟨m, rfl⟩
    | script d => cases this
  hostScript := by
    intro d h
    obtain ⟨g, e⟩ := Option.isSome_iff_exists.mp h
    have e : hosts.lookup (.script d) = some g := e
    have := (by decide +kernel : ∀ x ∈ hosts, (match x.1 with | .engine _ => true | _ => false) = true)
      (.script d, g) (mem_of_lookup e)
    cases this
  object := ⟨{ base := none, depth := 0, create := none }, by decide +kernel, rfl⟩
  core := by
    intro c b h
    have := (by decide +kernel : ∀ x ∈ [("RefCounted", "Object"), ("Node", "Object"), ("Resource", "RefCounted"),
      ("PackedScene", "Resource")], (hosts.lookup (engine x.1)).any (·.base == some (engine x.2)) = true) (c, b) h
    obtain ⟨g, a, b⟩ := of_any this
    exact ⟨g, a, beq_iff_eq.mp b⟩
  global := by
    intro n g h
    have h : g ∈ (if n = nameOf "Base" then [Global.decl base]
      else if n = nameOf "Main" then [.decl main]
      else if n = nameOf "ConversionError" then [.decl conversionError]
      else if n = nameOf "CancelReason" then [.decl cancelReason]
      else if (hosts.lookup (.engine n)).isSome then [.host (.engine n)]
      else []) := h
    have decl {d : DeclId} (a : (legal.decl? d).any (·.kind.isType) = true)
        (b : ∀ a ∈ legal.around d, a = d ∨ legal.arity a = 0) :
        (∃ e, legal.decl? d = some e ∧ e.kind.isType = true) ∧ legal.free d := ⟨of_any a, b⟩
    repeat' split at h
    all_goals simp only [List.mem_singleton, List.not_mem_nil] at h
    all_goals subst h
    · exact decl (by decide +kernel) (by decide +kernel)
    · exact decl (by decide +kernel) (by decide +kernel)
    · exact decl (by decide +kernel) (by decide +kernel)
    · exact decl (by decide +kernel) (by decide +kernel)
    · refine ⟨?_, by simp⟩
      show ((hosts.lookup (.engine n)).map HostClass.entry).isSome = true
      rw [Option.isSome_map]
      assumption
  hostMember := by
    intro h n o m e
    have e : (if h = .cls (engine "Node") ∧ n = nameOf "ProcessMode" then
      some (some (engine "Node"), HostMember.enum_ false) else none) = some (o, m) := e
    split at e
    · rename_i c
      cases e
      obtain ⟨rfl, rfl⟩ := c
      refine ⟨by simp [HostMember.tys], ?_⟩
      exact ⟨⟨[(nameOf "PROCESS_MODE_INHERIT", 0)], false, true⟩, by decide +kernel, rfl⟩
    · cases e
  resource := by intro w p c h; cases h
  conversionError := ⟨nameOf "message", message, by decide +kernel, by decide +kernel, by decide +kernel⟩
  cancelReason := ⟨nameOf "REQUESTED", nameOf "OWNER_FREED", nameOf "AWAITED_FREED", by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  classes := by
    refine ⟨(shared.filter (·.2.kind == .cls)).map (·.1), by decide +kernel, fun d e h k => ?_⟩
    exact List.mem_map.mpr ⟨(d, e), List.mem_filter.mpr ⟨decl_mem h, by simp [k]⟩, rfl⟩
  datas := by
    refine ⟨(shared.filter fun x => x.2.kind == .struct_ || x.2.kind == .enum_).map (·.1), by decide +kernel,
      fun d e h k => ?_⟩
    exact List.mem_map.mpr ⟨(d, e), List.mem_filter.mpr ⟨decl_mem h, by rcases k with k | k <;> simp [k]⟩, rfl⟩

/-! ## The items -/

theorem links_ok {c : DeclId} (h : Header ClassLinks)
    (b : shapedB legal.hier (legal.env c) h.says.base.ty = true ∧
      (match h.says.base.cls with | .script d => (legal.decl? d).isSome | _ => true) = true ∧
      (legal.cls? h.says.base.cls).any (·.depth < h.says.depth) = true ∧
      ∀ i ∈ h.says.implements, shapedB legal.hier (legal.env c) i.ty = true ∧
        (legal.iface? i.iface).any (·.depth < h.says.depth) = true) :
    (Item.cls c).Ok legal h := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  refine ⟨⟨shaped_of _ b₁, fun d e => ?_⟩, fun i m => ?_, ?_⟩
  · rw [e] at b₂; exact b₂
  · obtain ⟨e, a, l⟩ := of_any (b₄ i m).2
    exact ⟨shaped_of _ (b₄ i m).1, e, a, by simpa using l⟩
  · obtain ⟨e, a, l⟩ := of_any b₃
    exact ⟨e, a, by simpa using l⟩

theorem items_ok : ItemsOk legal where
  names := by
    intro i h
    cases i with
    | alias k u =>
      show (Item.alias k u).Ok legal (if k = ints then _ else _)
      split
      · rename_i e; subst e
        exact shaped_of _ (by decide +kernel : shapedB legal.hier (legal.env ints) (.cls (.script stack) [int]) = true)
      · trivial
    | base c =>
      show (Item.base c).Ok legal ((bases.lookup c).getD none)
      cases e : bases.lookup c with
      | none => trivial
      | some b =>
        cases b with
        | none => trivial
        | some b =>
          have := (by decide +kernel : ∀ x ∈ bases, ∀ b ∈ x.2,
            shapedB legal.hier (legal.env x.1) b.ty = true ∧
            (match b.cls with | .script d => (legal.decl? d).isSome | _ => true) = true)
            (c, some b) (mem_of_lookup e) b rfl
          refine ⟨shaped_of _ this.1, fun d e => ?_⟩
          have t := this.2
          rw [e] at t; exact t
    | _ => first | trivial | (simp [DeclView.stratum] at h; done) | (simp only [DeclView.stratum] at h; split at h <;> simp at h)
  params := by
    intro d b hb
    have hb : b ∈ (if d = holder then (⟨[{ caps := [.ord] }], false⟩ : Header (List Bound))
      else if d = stack then ⟨[{}], false⟩ else ⟨[], true⟩).says := hb
    repeat' split at hb
    all_goals simp at hb
    all_goals subst hb
    all_goals simp
  cls := by
    intro d e h k
    have := (by decide +kernel : ∀ x ∈ shared, x.2.kind = .cls → (classes.lookup x.1).isSome = true)
      (d, e) (decl_mem h) k
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp this
    have ok := (by decide +kernel : ∀ x ∈ classes, shapedB legal.hier (legal.env x.1) x.2.says.base.ty = true ∧
      (match x.2.says.base.cls with | .script d => (legal.decl? d).isSome | _ => true) = true ∧
      (legal.cls? x.2.says.base.cls).any (·.depth < x.2.says.depth) = true ∧
      ∀ i ∈ x.2.says.implements, shapedB legal.hier (legal.env x.1) i.ty = true ∧
        (legal.iface? i.iface).any (·.depth < x.2.says.depth) = true) (d, c) (mem_of_lookup hc)
    show (Item.cls d).Ok legal ((classes.lookup d).getD _)
    rw [hc]
    exact links_ok c ok
  iface := by intro d e _ _ i m; cases m
  types := by
    intro d p
    show (Item.type d p).Ok legal (types.lookup (d, p))
    cases e : types.lookup (d, p) with
    | none => trivial
    | some t =>
      exact .inr (shaped_of _ ((by decide +kernel : ∀ x ∈ types,
        shapedB legal.hier (legal.env x.1.1) x.2.ty = true) ((d, p), t) (mem_of_lookup e)))

/-- The type relations may be used on this project. -/
theorem shaped : Shaped legal.hier := hier_shaped legal facts_ok items_ok

/-- The class with an error is there, with `Object` in place of its base. -/
example : (legal.hier.cls? (.script broken)).map (·.base) = some (some legal.object) := by decide +kernel
example : (legal.item (.cls broken)).fault = true := by decide +kernel

end Front.Sample
