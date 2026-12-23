import Front.Judge
import Front.Proof.Meet

/-
Of several members with one name, the one that does what each of the others asks for (§2.6.3). It
is what an interface has where its parents ask for different things (§2.1.3 point 2), and what a
type parameter has from several constraints (§2.7.3 point 1).

Which member is meant follows from the answer, so every type is known first. To say what keeps one
member from doing what another asks for, `shortOf` needs less.
-/

namespace Check
open Out Types
open Front (DeclView Decl Item)

section
variable {σ : Type} [Info σ]

/-! ## Relations between types -/

/-- `s ≤ t` (§2.6.2). -/
def below (Δ : Env) (s t : Ty) : Judge σ Bool :=
  .rests (Front.orderReads Δ s t) (fun v => sub v.hier Δ s t) (Front.sub_reads Δ s t)

/-- `s ⊑ t` (§3.1.1). -/
def standsFor (Δ : Env) (s t : Ty) : Judge σ Bool :=
  if s = t then pure true else .rests (Front.orderReads Δ s t) (fun v => keeps v.hier Δ s t) (Front.keeps_reads Δ s t)

/-- The type parameters in scope in `d`, once no constraint around it has an error. -/
def scopeEnv (d : DeclId) : Judge σ Env :=
  .rests (fun v => ((v.around d).filter (v.arity · != 0)).map Item.params) (·.env d)
    { firm := fun v i m => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp m; rfl
      same := fun {v w} h ok => by
        refine ⟨?_, Front.env_same h fun a m n => ok (.params a) ?_⟩
        · simp only [Front.around_same h.facts, Front.arity_same h.facts]
        · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m, by simpa using n⟩) }

/-! ## Members -/

/-- What the declaration `m` of `d` says of its name, or the first thing that it rests on and that
has an error. -/
def saidBy (d m : DeclId) (e : Decl) : Judge σ MemberKind :=
  let kind (v : DeclView) := (v.scriptMember? d m e).elim MemberKind.unknown (·.kind)
  .walk (fun v => if kind v = .unknown then
      let own := e.parts.map (Item.type m) ++ (v.around m).map Item.params
      let types := e.parts.filterMap fun p => (v.item (.type m p)).map TyN.ty
      let heads := types.flatMap fun t => Front.lows v.own (v.env m) true t ++ Front.lows v.own (v.env m) false t
      .error (((own ++ heads).find? fun i => i.failed (v.item i)).getD (.type m .result))
    else .ok (kind v))
    fun {v w a} h k => by
      have same : kind v = .unknown ∨ kind v = kind w ∧ _ := Front.scriptKind_same h d m e
      dsimp only at k ⊢
      split at k
      · cases k
      · rename_i known
        have same := (same.resolve_left known).1
        rw [ite_eq_right (same ▸ known), ← same]
        exact k

/-- §2.6.3 points 1 and 4, the relation `Fulfils`: `m` does what `r` asks for. -/
def serves (Δ : Env) (m r : MemberKind) : Judge σ Bool := do
  match m, r with
  | .method F _, .method G _ =>
    -- The parameters of both are the same variables, with the constraints of what is asked for.
    if F.typeParams.length != G.typeParams.length then return false
    let Δ : Env := G.typeParams ++ Δ
    let σ' := Subst.of F.typeParams (G.typeParams.map TypeParam.ty)
    for (p, q) in F.typeParams.zip G.typeParams do
      for u in p.bound.uppers do
        if !(← below Δ q.ty (u.ty.subst σ')) then return false
      if !p.bound.caps.all fun c =>
          (Δ.bound? q.id).any (fun b => decide (b.Grants c.facet)) && (c != .default || Δ.canBuild q.id) then return false
    standsFor Δ (F.at G.typeParams).ty G.sig.ty
  | .prop u _, .prop t none => standsFor Δ u t
  | .prop u (some w), .prop t (some x) => do
    if ← standsFor Δ u t then standsFor Δ x w else return false
  | .signal ps, .signal qs => return ps == qs
  | _, _ => return false

/-- The first of `ms` that does what each of them asks for. -/
def oneServing {α : Type} (Δ : Env) (ms : List (α × MemberKind)) : Judge σ (Option α) := do
  for (a, m) in ms do
    let mut all := true
    for (_, r) in ms do
      if all then all := (← serves Δ m r)
    if all then return some a
  return none

end

end Check
