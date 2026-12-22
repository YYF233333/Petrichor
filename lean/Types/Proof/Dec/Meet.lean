import Types.Dec.Meet

/-
Proofs that the functions of Types/Dec/Meet.lean decide their relations are not
written yet: problem P43. What stands here is a step towards them.
-/

namespace Types

/-- `HasUpper`, `HasLower` and `OneFor` speak of the members of a list, so a
decision may list requirements in any order and drop repeated ones. -/
def SameSet {α : Type} (xs ys : List α) : Prop := ∀ a, a ∈ xs ↔ a ∈ ys

theorem SameSet.map {α β : Type} (f : α → β) {xs ys : List α} (h : SameSet xs ys) :
    SameSet (xs.map f) (ys.map f) := fun b => by simp only [List.mem_map, h _]

theorem SameSet.filterMap {α β : Type} (f : α → Option β) {xs ys : List α} (h : SameSet xs ys) :
    SameSet (xs.filterMap f) (ys.filterMap f) := fun b => by simp only [List.mem_filterMap, h _]

/-- A list with the same members as `f` of a list is itself `f` of a list. -/
theorem of_map {α β : Type} {f : α → β} {xs : List α} {ys : List β} (h : SameSet (xs.map f) ys) :
    ∃ zs : List α, ys = zs.map f ∧ (∀ z ∈ zs, z ∈ xs) := by
  have : ∀ y ∈ ys, ∃ a, y = f a ∧ a ∈ xs := fun y m => by
    obtain ⟨a, m, e⟩ := List.mem_map.mp ((h y).mpr m); exact ⟨a, e.symm, m⟩
  clear h
  induction ys with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨a, e, m⟩ := this y (.head _)
    obtain ⟨zs, e', m'⟩ := ih fun y m => this y (.tail _ m)
    exact ⟨a :: zs, by rw [e, e']; rfl, by simpa using ⟨m, m'⟩⟩

theorem of_map_inj {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) {xs : List α}
    {ys : List β} (h : SameSet (xs.map f) ys) : ∃ zs : List α, ys = zs.map f ∧ SameSet xs zs := by
  obtain ⟨zs, rfl, m⟩ := of_map h
  refine ⟨zs, rfl, fun a => ⟨fun ma => ?_, m a⟩⟩
  obtain ⟨b, mb, e⟩ := List.mem_map.mp ((h (f a)).mp (List.mem_map.mpr ⟨a, ma, rfl⟩))
  exact inj _ _ e ▸ mb

theorem raw_inj (F G : FuncSig) (h : F.raw = G.raw) : F = G := by
  cases F; cases G; simpa [FuncSig.raw, and_assoc] using h

theorem HasUpper.set {H : Hier} {Δ : Env} {ts : List Ty} (h : HasUpper H Δ ts) :
    ∀ us, SameSet ts us → HasUpper H Δ us := by
  refine HasUpper.rec (motive_1 := fun ts _ => ∀ us, SameSet ts us → HasUpper H Δ us)
    (motive_2 := fun ts _ => ∀ us, SameSet ts us → HasLower H Δ us) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro ts t h us s; exact .same t fun u m => h u ((s u).mpr m)
  · intro ts h us s; exact .objects fun u m => h u ((s u).mpr m)
  · intro ts _ ih us s; obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp) s; exact .option (ih _ k)
  · intro ts _ ih us s; obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp) s; exact .task (ih _ k)
  · intro ts _ ih us s; obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp) s; exact .settled (ih _ k)
  · intro ts _ _ ih ih' us s
    obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp [Prod.ext_iff]) s
    exact .result (ih _ (k.map _)) (ih' _ (k.map _))
  · intro fs a n acc _ _ ih ih' us s
    obtain ⟨zs, rfl, k⟩ := of_map_inj raw_inj s
    exact .func a n (fun f m => acc f ((k f).mpr m)) (ih _ (k.map _)) fun i l => ih' i l _ (k.filterMap _)
  · intro ts t h us s; exact .same t fun u m => h u ((s u).mpr m)
  · intro ts h h' us s
    exact .objects (fun u m => h u ((s u).mpr m)) fun u m v m' => h' u ((s u).mpr m) v ((s v).mpr m')
  · intro ts _ ih us s; obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp) s; exact .option (ih _ k)
  · intro ts _ ih us s; obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp) s; exact .task (ih _ k)
  · intro ts _ ih us s; obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp) s; exact .settled (ih _ k)
  · intro ts _ _ ih ih' us s
    obtain ⟨zs, rfl, k⟩ := of_map_inj (by simp [Prod.ext_iff]) s
    exact .result (ih _ (k.map _)) (ih' _ (k.map _))
  · intro fs a acc _ _ ih ih' us s
    obtain ⟨zs, rfl, k⟩ := of_map_inj raw_inj s
    exact .func a (fun f m => acc f ((k f).mpr m)) (ih _ (k.map _)) fun i => ih' i _ (k.filterMap _)

end Types
