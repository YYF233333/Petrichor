module

public import Front.Ok
import all Types.Dec.Meet
import all Front.Decls
import all Front.Ok

public section

/-
The view gives the type relations their premise, `Shaped`, whatever errors the
project has.
-/

namespace Front
open Types
variable {v : DeclView}

/-! ## The declarations around one -/

theorem around_cons {d : DeclId} {e : Decl} {p : DeclId} (ok : FactsOk v) (h : v.decl? d = some e)
    (hp : e.parent = some p) : v.around d = d :: v.around p := by
  have lt := (ok.parent d e p h hp).2.1
  rw [DeclView.around]
  cases e with
  | mk kind parent name =>
    simp only at hp
    subst hp
    simp [h, lt]

theorem around_top {d : DeclId} (h : ∀ e p, v.decl? d = some e → e.parent ≠ some p) : v.around d = [d] := by
  rw [DeclView.around]
  split
  · rename_i e
    exact absurd rfl (h _ _ e)
  · rfl

/-- Induction along the declarations around one. -/
theorem around_ind (ok : FactsOk v) {P : DeclId → List DeclId → Prop}
    (top : ∀ d, v.around d = [d] → P d [d])
    (step : ∀ d e p, v.decl? d = some e → e.parent = some p → P p (v.around p) → P d (d :: v.around p))
    (d : DeclId) : P d (v.around d) := by
  generalize hn : d.path.toNat = n
  induction n using Nat.strongRecOn generalizing d with
  | _ n ih =>
    by_cases h : ∃ e p, v.decl? d = some e ∧ e.parent = some p
    · obtain ⟨e, p, h, hp⟩ := h
      rw [around_cons ok h hp]
      refine step d e p h hp (ih p.path.toNat ?_ p rfl)
      have := UInt32.lt_iff_toNat_lt.mp (ok.parent d e p h hp).2.1
      omega
    · have t := around_top (v := v) (d := d) (fun e p a b => h ⟨e, p, a, b⟩)
      rw [t]
      exact top d t

theorem around_lt (ok : FactsOk v) (d : DeclId) : ∀ a ∈ v.around d, a = d ∨ a.path < d.path := by
  refine around_ind ok (P := fun d ds => ∀ a ∈ ds, a = d ∨ a.path < d.path) ?_ ?_ d
  · intro d _ a m; simp at m; exact .inl m
  · intro d e p h hp ih a m
    rcases List.mem_cons.mp m with m | m
    · exact .inl m
    · have lt := (ok.parent d e p h hp).2.1
      rcases ih a m with rfl | l
      · exact .inr lt
      · exact .inr (UInt32.lt_trans l lt)

theorem around_nodup (ok : FactsOk v) (d : DeclId) : (v.around d).Nodup := by
  refine around_ind ok (P := fun _ ds => ds.Nodup) ?_ ?_ d
  · intro d _; simp
  · intro d e p h hp ih
    refine List.nodup_cons.mpr ⟨fun m => ?_, ih⟩
    have lt := (ok.parent d e p h hp).2.1
    rcases around_lt ok p d m with rfl | l
    · exact UInt32.lt_irrefl _ lt
    · exact UInt32.lt_irrefl _ (UInt32.lt_trans l lt)

theorem around_suffix (ok : FactsOk v) (d : DeclId) : ∀ a ∈ v.around d, v.around a <:+ v.around d := by
  refine around_ind ok (P := fun _ ds => ∀ a ∈ ds, v.around a <:+ ds) ?_ ?_ d
  · intro d t a m
    simp at m; subst m; rw [t]; exact List.suffix_refl _
  · intro d e p h hp ih a m
    rcases List.mem_cons.mp m with rfl | m
    · rw [around_cons ok h hp]; exact List.suffix_refl _
    · exact (ih a m).trans (List.suffix_cons _ _)

theorem around_self (d : DeclId) : d ∈ v.around d := by
  rw [DeclView.around]; split
  · split <;> simp
  · simp

/-! ## Type parameters -/

theorem ownParams_ids (d : DeclId) : (v.ownParams d).map (·.id) = (List.range (v.arity d)).map (⟨d, ·⟩) := by
  unfold DeclView.ownParams
  split
  · simp [*]
  · simp

theorem ownParams_length (d : DeclId) : (v.ownParams d).length = v.arity d := by
  have := congrArg List.length (ownParams_ids (v := v) d)
  simpa using this

theorem env_ids_nodup (ok : FactsOk v) (d : DeclId) : ((v.env d).map (·.id)).Nodup := by
  have n := around_nodup ok d
  unfold DeclView.env
  rw [List.map_flatMap]
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [ownParams_ids, List.pairwise_map]
    exact List.nodup_range.imp (by intro x y h e; simp at e; exact h e)
  · rw [List.pairwise_reverse]
    refine List.Pairwise.imp ?_ n
    intro a b ab x hx y hy
    rw [ownParams_ids] at hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    intro e
    simp at e
    exact ab e.1.symm

theorem env_bound {d a : DeclId} (ok : FactsOk v) (m : a ∈ v.around d) {p : TypeParamId}
    (h : ((v.env a).bound? p).isSome = true) : ((v.env d).bound? p).isSome = true := by
  simp only [Env.bound?, Option.isSome_map, List.find?_isSome] at h ⊢
  obtain ⟨x, hx, e⟩ := h
  refine ⟨x, ?_, e⟩
  simp only [DeclView.env, List.mem_flatMap, List.mem_reverse] at hx ⊢
  obtain ⟨b, hb, hx⟩ := hx
  exact ⟨b, (around_suffix ok d a m).subset hb, hx⟩

theorem _root_.Types.ShapedTy.weaken {H : Hier} {Δ Δ' : Env} (h : ∀ p, (Δ.bound? p).isSome = true → (Δ'.bound? p).isSome = true)
    {t : Ty} (s : ShapedTy H Δ t) : ShapedTy H Δ' t := by
  induction s with
  | variant => exact .variant
  | builtin b => exact .builtin b
  | cls a b _ ih => exact .cls a b ih
  | iface a b _ ih => exact .iface a b ih
  | struct_ a b _ ih => exact .struct_ a b ih
  | enum_ a b _ ih => exact .enum_ a b ih
  | engineEnum a => exact .engineEnum a
  | packedScene _ ih => exact .packedScene ih
  | option _ ih => exact .option ih
  | array _ ih => exact .array ih
  | dict _ _ a b => exact .dict a b
  | result _ _ a b => exact .result a b
  | task _ ih => exact .task ih
  | settled _ ih => exact .settled ih
  | func _ _ _ _ n a b c d => exact .func a b c d n
  | signal _ ih => exact .signal ih
  | record a b c _ ih => exact .record a b c ih
  | param a => exact .param (h _ a)

theorem env_shaped (ok : FactsOk v) (it : ItemsOk v) (d : DeclId) : ShapedEnv v.hier (v.env d) where
  ids := env_ids_nodup ok d
  uppers := by
    intro p hp u hu
    simp only [DeclView.env, List.mem_flatMap, List.mem_reverse] at hp
    obtain ⟨a, ha, hp⟩ := hp
    unfold DeclView.ownParams at hp
    split at hp
    · simp at hp
    · simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      have := it.params a
      simp only [Item.Ok] at this
      simp only [List.getD_eq_getElem?_getD] at hu
      cases g : (v.item (.params a)).says[i]? with
      | none => simp [g] at hu
      | some b =>
        simp only [g, Option.getD_some] at hu
        exact (this b (List.mem_of_getElem? g) u hu).weaken fun p h => env_bound ok ha h

/-! ## Classes -/

theorem hostClass_cls (ok : FactsOk v) {c : ClassRef} {h : HostClass} (e : v.fact (.hostClass c) = some h) :
    v.cls? c = some h.entry := by
  cases c with
  | engine n => simp [DeclView.cls?, e]
  | script d => simp [DeclView.cls?, ok.hostScript d (by simp [e]), e]

theorem cls_host (ok : FactsOk v) {c : ClassRef} {h : HostClass} (e : v.fact (.hostClass c) = some h) :
    ShapedClass v.hier c h.entry where
  params := ⟨by simp [HostClass.entry], by simp [HostClass.entry]⟩
  root := by simpa [HostClass.entry, DeclView.hier, object] using ok.hostRoot c h e
  base := by
    intro b hb
    simp only [HostClass.entry, Option.map_eq_some_iff] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    obtain ⟨g, hg, lt⟩ := ok.hostUp c h x e hx
    have := hostClass_cls ok hg
    exact ⟨.cls (e := g.entry) this rfl (by simp), g.entry, this, lt⟩
  ifaces := by simp [HostClass.entry]
  engine := by
    rintro n rfl
    refine ⟨rfl, rfl, fun b hb => ?_⟩
    simp only [HostClass.entry, Option.map_eq_some_iff] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    exact ok.hostEngine n h x e hx

theorem cls_ok (ok : FactsOk v) (it : ItemsOk v) (c : ClassRef) (e : ClassEntry) (h : v.cls? c = some e) :
    ShapedClass v.hier c e := by
  cases c with
  | engine n =>
    simp only [DeclView.cls?, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    exact cls_host ok hg
  | script d =>
    simp only [DeclView.cls?] at h
    · split at h
      · rename_i e' hd
        split at h
        · rename_i k
          have k : e'.kind = .cls := by simpa using k
          cases h
          obtain ⟨b, i, x, hx, lt⟩ := it.cls d e' hd k
          exact
            { params := env_shaped ok it d
              root := by simp
              base := by rintro _ ⟨⟩; exact ⟨b.1, x, hx, lt⟩
              ifaces := i
              engine := by simp }
        · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨g, hg, rfl⟩ := h
        exact cls_host ok hg

theorem iface_ok (ok : FactsOk v) (it : ItemsOk v) (i : DeclId) (e : IfaceEntry) (h : v.iface? i = some e) :
    ShapedIface v.hier e := by
  unfold DeclView.iface? at h
  split at h
  · rename_i e' hd
    split at h
    · rename_i k
      cases h
      exact { params := env_shaped ok it i, parents := it.iface i e' hd (by simpa using k) }
    · cases h
  · cases h

/-! ## Structs and enums -/

theorem mem_membersOf {d : DeclId} {k : DeclKind} {n : NameId} {m : DeclId} (h : (n, m) ∈ v.membersOf d k) :
    m ∈ v.fact (.members d) ∧ ∃ e, v.decl? m = some e ∧ e.kind = k ∧ e.name = some n := by
  unfold DeclView.membersOf at h
  generalize v.fact (.members d) = ms at h
  induction ms with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldr_cons] at h
    split at h
    · rename_i kind parent name _ _ _ _ _ _ _ _ _ _ _ _ _ hx
      split at h
      · rename_i hk
        rcases List.mem_cons.mp h with h | h
        · cases h
          exact ⟨by simp, _, hx, by simpa using hk, rfl⟩
        · have := ih (List.mem_filter.mp h).1
          exact ⟨by simp [this.1], this.2⟩
      · have := ih h; exact ⟨by simp [this.1], this.2⟩
    · have := ih h; exact ⟨by simp [this.1], this.2⟩

theorem env_member (ok : FactsOk v) {d m : DeclId} (h : m ∈ v.fact (.members d)) {e : Decl}
    (he : v.decl? m = some e) (g : e.kind.isGeneric = false) : v.env m = v.env d := by
  obtain ⟨e', he', hp⟩ := (ok.members d m).mp h
  rw [he] at he'; cases he'
  unfold DeclView.env
  rw [around_cons ok he hp]
  have : v.arity m = 0 := by simp [DeclView.arity, he, ok.generic m e he g]
  simp [DeclView.ownParams, this]

theorem partTy_ok (it : ItemsOk v) (m : DeclId) : ShapedTy v.hier (v.env m) (v.partTy m .value) := by
  have := it.types m .value
  unfold DeclView.partTy
  cases h : v.item (.type m .value) with
  | none => exact .builtin .int
  | some t => simpa [Item.Ok, h] using this

theorem firstOf_some {k : DeclKind} {ds : List DeclId} {m : DeclId} {e : Decl} (hm : m ∈ ds)
    (he : v.decl? m = some e) (hk : e.kind = k) :
    ∃ f e', v.firstOf k ds = some f ∧ f ∈ ds ∧ v.decl? f = some e' ∧ e'.kind = k := by
  unfold DeclView.firstOf
  cases h : ds.find? fun d => (v.decl? d).any (·.kind == k) with
  | none =>
    have := List.find?_eq_none.mp h m hm
    simp [he, hk] at this
  | some f =>
    have := List.find?_some h
    simp only [Option.any_eq_true, beq_iff_eq] at this
    obtain ⟨e', a, b⟩ := this
    exact ⟨f, e', rfl, List.mem_of_find?_eq_some h, a, b⟩

theorem struct_ok (ok : FactsOk v) (it : ItemsOk v) (s : DeclId) (e : StructEntry) (h : v.struct? s = some e) :
    ShapedStruct v.hier s e := by
  unfold DeclView.struct? at h
  split at h
  · rename_i e' hd
    split at h
    · rename_i k
      have k : e'.kind = .struct_ := by simpa using k
      cases h
      refine ⟨env_shaped ok it s, ?_⟩
      intro f hf
      simp only [List.mem_map] at hf
      obtain ⟨⟨n, m⟩, hm, rfl⟩ := hf
      obtain ⟨m1, e1, h1, k1, n1⟩ := mem_membersOf hm
      obtain ⟨_, h1', p1⟩ := (ok.members s m).mp m1
      rw [h1] at h1'; cases h1'
      have : m ∈ v.fact (.named s n) := (ok.named s n m).mpr ⟨e1, s, h1, n1, p1, .inl rfl⟩
      obtain ⟨f, e2, hf, m2, h2, k2⟩ := firstOf_some (v := v) this h1 k1
      refine ⟨v.partTy f .value, by simp [DeclView.hier, DeclView.fieldTy?, hf], ?_⟩
      obtain ⟨e3, p, h3, _, p3, c⟩ := (ok.named s n f).mp m2
      rw [h2] at h3; cases h3
      have g : e2.kind.isGeneric = false := by rw [k2]; rfl
      have p3 : p = s := by
        rcases c with c | ⟨c, _⟩
        · exact c
        · rw [k2] at c; cases c
      subst p3
      have := env_member ok ((ok.members p f).mpr ⟨e2, h2, ‹_›⟩) h2 g
      rw [← this]
      exact partTy_ok it f
    · cases h
  · cases h

theorem enum_ok (ok : FactsOk v) (it : ItemsOk v) (d : DeclId) (e : EnumEntry) (h : v.enum? d = some e) :
    ShapedEnum v.hier e := by
  unfold DeclView.enum? at h
  split at h
  · split at h
    · cases h
      refine ⟨env_shaped ok it d, ?_⟩
      intro cs hcs c hc f hf
      simp only at hcs
      split at hcs
      · cases hcs
        simp only [List.mem_map] at hc
        obtain ⟨⟨n, m⟩, hm, rfl⟩ := hc
        simp only [List.mem_map] at hf
        obtain ⟨⟨k, g⟩, hg, rfl⟩ := hf
        obtain ⟨a1, e1, h1, k1, _⟩ := mem_membersOf hm
        obtain ⟨a2, e2, h2, k2, _⟩ := mem_membersOf hg
        have x := env_member ok a1 h1 (by rw [k1]; rfl)
        have y := env_member ok a2 h2 (by rw [k2]; rfl)
        simp only
        rw [← x, ← y]
        exact partTy_ok it g
      · cases hcs
    · cases h
  · cases h

theorem core_sub (ok : FactsOk v) {c b : NameId} (h : (c, b) ∈ [(Word.RefCounted, Word.Object),
    (Word.Node, Word.Object), (Word.Resource, Word.RefCounted), (Word.PackedScene, Word.Resource)]) :
    Sub v.hier [] (.cls (.engine c) []) (.cls (.engine b) []) := by
  obtain ⟨g, hg, hb⟩ := ok.core c b h
  have e := hostClass_cls ok hg
  have e : v.hier.cls? (.engine c) = some g.entry := e
  exact Sub.base (H := v.hier) (Δ := []) (args := []) (b := ⟨.engine b, []⟩) e rfl
    (by simp [HostClass.entry, hb])

theorem hier_shaped : HierShapedGoal := by
  intro v ok it
  exact
    { classes := cls_ok ok it
      ifaces := iface_ok ok it
      structs := struct_ok ok it
      enums := enum_ok ok it
      object := by
        obtain ⟨g, hg, _⟩ := ok.object
        have := hostClass_cls ok hg
        simp only [object] at this
        simp [DeclView.hier, this]
      refCounted := core_sub ok (by simp [DeclView.hier])
      resource := core_sub ok (by simp [DeclView.hier])
      scene := core_sub ok (by simp [DeclView.hier])
      node := core_sub ok (by simp [DeclView.hier])
      conversionError := by
        obtain ⟨n, f, h, hf, ht⟩ := ok.conversionError
        refine ⟨n, h, ?_⟩
        simp [DeclView.hier, DeclView.fieldTy?, hf, DeclView.partTy, ht, TyN.ty]
      cancelReason := ok.cancelReason
      count := by
        obtain ⟨ds, l, h⟩ := ok.datas
        refine ⟨ds, l, fun d hd => ?_⟩
        have : ∃ e, v.decl? d = some e ∧ (e.kind = .struct_ ∨ e.kind = .enum_) := by
          simp only [DeclView.hier, DeclView.struct?, DeclView.enum?] at hd
          cases e : v.decl? d with
          | none => simp [e] at hd
          | some x =>
            refine ⟨x, rfl, ?_⟩
            rcases hd with hd | hd
            · left; simp only [e] at hd; split at hd <;> simp_all
            · right; simp only [e] at hd; split at hd <;> simp_all
        obtain ⟨e, a, b⟩ := this
        exact h d e a b }

end Front
