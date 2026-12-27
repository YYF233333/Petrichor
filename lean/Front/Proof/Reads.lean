module

public import Front.Reads
public import Front.Proof.Hier
import all Types.Dec.Order
import all Types.Dec.Meet
import all Front.Decls
import all Front.Resolve
import all Front.Reads

public section

namespace Front
open Types
variable {v : DeclView}

/-- A host class can only inherit a host class. -/
theorem FactsOk.host_above (ok : FactsOk v) (c : ClassRef) (e : HostClass) (b : ClassRef)
    (hc : v.fact (.hostClass c) = some e) (hb : e.base = some b) : v.classFault b = [] := by
  obtain ⟨g, hg, _⟩ := ok.hostUp c e b hc hb
  cases b with
  | engine n => rfl
  | script d => simp [DeclView.classFault, ok.hostScript d (by simp [hg])]

theorem DeclView.solveCls_upwards (v : DeclView) (c : Types.DeclId) (xs : List Written)
    (f : (v.solveCls c xs).1.fault = false) :
    v.classFault (v.solveCls c xs).1.says.base.cls = [] ∧ v.ifacesFault (v.solveCls c xs).1.says.implements = [] := by
  unfold DeclView.solveCls at f ⊢
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.append_eq_nil_iff] at f
  refine ⟨?_, f.2.2⟩
  have f := f.2.1
  split at f
  · cases f
  · exact f

theorem DeclView.solveIface_upwards (v : DeclView) (i : Types.DeclId) (xs : List Written)
    (f : (v.solveIface i xs).1.fault = false) : v.ifacesFault (v.solveIface i xs).1.says.parents = [] := by
  unfold DeclView.solveIface at f ⊢
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at f
  exact f.2

/-! ## Equal types need no header reads -/

theorem sub_refl (H : Hier) (Δ : Env) : ∀ t : Ty, sub H Δ t t = true
  | .packedScene t => by unfold sub; exact sub_refl H Δ t
  | .cls c as => by
    unfold sub
    by_cases e : (TyN.cls c as : Ty) = H.object
    · simp [e, Sub.toObject, Hier.object]
    · simp [e, Sub.reachable, Sub.visit]
  | .iface i as => by simp [sub, Sub.reachable, Sub.visit]
  | .void | .variant | .builtin _ | .struct_ .. | .enum_ .. | .option _ | .result .. | .task _ | .settled _
  | .array _ | .dict .. | .func .. | .signal .. | .record .. | .param _ => by simp [sub]

theorem keeps_refl_all (H : Hier) (Δ : Env) :
    (∀ s t : Ty, s = t → keeps H Δ s t = true) ∧
    ∀ (ps qs : List Ty) (r r' : Option Ty), ps = qs → r = r' → keepsParams H Δ ps qs r r' = true := by
  apply keeps.mutual_induct
  case case6 =>
    intro s t n1 n2 n3 n4 n5 e
    subst e
    rw [keeps.eq_6 _ _ _ _ n1 n2 n3 n4 n5]
    exact sub_refl H Δ s
  case case5 =>
    intro a ps qs r u a' ps' qs' r' u' i j e
    cases e
    rw [keeps, i rfl rfl, j rfl]
    cases r <;> simp [FuncSig.covers]
  all_goals intros; simp_all [keeps, keepsParams]

/-! ## Dependencies of type ordering -/

def IsHeader (i : Item) : Prop := (∃ d, i = .cls d) ∨ ∃ d, i = .iface d

section
variable (own : DeclId → Bool) (Δ : Env)

theorem clsRead_header {c : ClassRef} : ∀ i ∈ clsRead own c, IsHeader i := by
  intro i m
  cases c with
  | engine n => cases m
  | script d =>
    simp only [clsRead] at m
    split at m <;> cases m
    · exact .inl ⟨d, rfl⟩
    · contradiction

theorem upperRead_header {u : Upper} : ∀ i ∈ upperRead own u, IsHeader i := by
  intro i m
  cases u with
  | cls a => exact clsRead_header own i m
  | iface a => exact .inr ⟨a.iface, List.mem_singleton.mp m⟩

mutual

theorem lows_header (low : Bool) : ∀ t, ∀ i ∈ lows own Δ low t, IsHeader i
  | .cls c as, i, m => by
    simp only [lows] at m
    split at m
    · exact clsRead_header own i m
    · cases m
  | .iface j as, i, m => by
    simp only [lows] at m
    split at m
    · exact .inr ⟨j, List.mem_singleton.mp m⟩
    · cases m
  | .param p, i, m => by
    simp only [lows] at m
    split at m
    · cases b : Δ.bound? p with
      | none => simp [b] at m
      | some b' =>
        simp only [b, Option.elim_some] at m
        obtain ⟨u, _, m⟩ := List.mem_flatMap.mp m
        exact upperRead_header own i m
    · cases m
  | .option t, i, m | .task t, i, m | .settled t, i, m | .packedScene t, i, m => by
    simp only [lows] at m
    exact lows_header low t i m
  | .result t e, i, m => by
    simp only [lows, List.mem_append] at m
    exact m.elim (lows_header low t i) (lows_header low e i)
  | .func _ ps qs r t, i, m => by
    simp only [lows, List.mem_append] at m
    rcases m with ((m | m) | m) | m
    · exact lowsAll_header _ ps i m
    · exact lowsAll_header _ qs i m
    · exact lowsRest_header _ r i m
    · exact lows_header low t i m
  | .void, _, m | .variant, _, m | .builtin _, _, m | .struct_ .., _, m | .enum_ .., _, m | .array _, _, m
  | .dict .., _, m | .signal .., _, m | .record .., _, m => by simp [lows] at m

theorem lowsAll_header (low : Bool) : ∀ ts, ∀ i ∈ lowsAll own Δ low ts, IsHeader i
  | [], _, m => by simp [lowsAll] at m
  | t :: ts, i, m => by
    simp only [lowsAll, List.mem_append] at m
    exact m.elim (lows_header low t i) (lowsAll_header low ts i)

theorem lowsRest_header (low : Bool) : ∀ r, ∀ i ∈ lowsRest own Δ low r, IsHeader i
  | none, _, m => by simp [lowsRest] at m
  | some t, i, m => by
    simp only [lowsRest] at m
    exact lows_header low t i m

end
end

theorem orderReads_header {Δ : Env} {s t : Ty} : ∀ i ∈ orderReads Δ s t v, IsHeader i := by
  intro i m
  unfold orderReads at m
  split at m
  · cases m
  · exact (List.mem_append.mp m).elim (lows_header _ _ _ _ i) (lows_header _ _ _ _ i)

/-- So whoever works for an item of a higher stratum closes no circle with them. -/
theorem orderReads_stratum {Δ : Env} {s t : Ty} : ∀ i ∈ orderReads Δ s t v, v.stratum i = 2 := by
  intro i m
  rcases orderReads_header i m with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rfl

end Front
