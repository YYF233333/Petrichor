import Front.Check.Names
import Front.Proof.Meet
import Types.Proof.Dec.Order

/-
Whether a member does what another one asks of its name: one that it overrides, or a
requirement of an interface (§2.6.3).
-/

namespace Check
open Out Types
open Front (DeclView Decl HostMember Clean KnownClean)

/-! ## What the type layer still owes

`satisfies` and `canMeet` have no definition before problem P43 (lean/Problems/P43.json) is
solved. Whoever rests on them takes this as an argument. -/

structure Decided : Prop where
  satisfies : ∀ H, Shaped H → ∀ Δ ps args, (∀ a ∈ args, ShapedTy H Δ a) →
    (Types.satisfies H Δ ps args = true ↔ Satisfies H Δ ps args)
  canMeet : ∀ H, Shaped H → ∀ Δ s t, Types.canMeet H Δ s t = true ↔ CanMeet H Δ s t

/-! ## Why a member does not do it -/

section
variable (H : Hier) (Δ : Env)

/-- What keeps the function type `s` from standing for `t`, to tell the reader: the first of
the reasons, in the order of §2.6.3 point 1. -/
def sigReason (s t : Ty) : Mismatch :=
  match s, t with
  | .func a ps qs r u, .func a' ps' qs' r' v =>
    let f : FuncSig := ⟨a, ps, qs, r, u⟩
    let g : FuncSig := ⟨a', ps', qs', r', v⟩
    let bad (i : Nat) : Bool := match g.at i, f.at i with
      | some q, some p => !keeps H Δ q p
      | _, _ => false
    if a != a' then .async
    else if !f.covers g then .count
    else match (List.range (max (ps.length + qs.length) (ps'.length + qs'.length) + 1)).find? bad with
      | some i => .param i
      | none => .result
  | _, _ => .kind

/-- Of two methods, `F` in place of `G`. Without type parameters nothing is asked of any. -/
def methodNot (F G : MethodSig) : Option Mismatch :=
  let own := G.typeParams.map TypeParam.ty
  if !(F.typeParams.isEmpty && G.typeParams.isEmpty) && !satisfies H (G.typeParams ++ Δ) F.typeParams own then
    some .typeParams
  else
    let s := (F.at G.typeParams).ty
    if keeps H (G.typeParams ++ Δ) s G.sig.ty then none else some (sigReason H (G.typeParams ++ Δ) s G.sig.ty)

/-- Why `m` does not do what `r` asks for, `none` if it does. -/
def whyNot (m r : MemberKind) : Option Mismatch :=
  match m, r with
  | .unknown, _ | _, .unknown => none
  | .method F _, .method G _ => methodNot H Δ F G
  | .prop u _, .prop t none => if keeps H Δ u t then none else some .type
  | .prop u w, .prop t (some t') =>
    if !keeps H Δ u t then some .type
    else match w with
      | none => some .write
      | some x => if keeps H Δ t' x then none else some .type
  | .signal ps, .signal qs => if ps = qs then none else some .type
  | _, _ => some .kind

end

theorem methodNot_iff (p43 : Decided) {H : Hier} (wf : Shaped H) {Δ : Env} {F G : MethodSig} :
    methodNot H Δ F G = none ↔ Replaces H Δ F G := by
  have sat : (!(F.typeParams.isEmpty && G.typeParams.isEmpty) &&
      !satisfies H (G.typeParams ++ Δ) F.typeParams (G.typeParams.map TypeParam.ty)) = false ↔
      Satisfies H (G.typeParams ++ Δ) F.typeParams (G.typeParams.map TypeParam.ty) := by
    by_cases e : F.typeParams.isEmpty && G.typeParams.isEmpty
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at e
      simp [e.1, e.2, Satisfies]
    · have := p43.satisfies H wf (G.typeParams ++ Δ) F.typeParams (G.typeParams.map TypeParam.ty) (by
        intro a m
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
        refine .param ?_
        simp only [Env.bound?, Option.isSome_map, List.find?_isSome]
        exact ⟨p, List.mem_append_left _ hp, beq_self_eq_true _⟩)
      simp [e, ← this]
  unfold methodNot Replaces
  rw [← sat, ← keeps_iff wf]
  dsimp only
  generalize (!(F.typeParams.isEmpty && G.typeParams.isEmpty) && _) = b
  cases b
  · simp
  · simp

theorem whyNot_iff (p43 : Decided) {H : Hier} (wf : Shaped H) {Δ : Env} {m r : MemberKind} :
    whyNot H Δ m r = none ↔ Fulfils H Δ m r := by
  cases m with
  | method F _ => cases r with
    | method G _ => exact methodNot_iff p43 wf
    | _ => simp [whyNot, Fulfils]
  | prop u w => cases r with
    | prop t o => cases o with
      | none => simp [whyNot, Fulfils, ← keeps_iff wf]
      | some t' =>
        simp only [whyNot, Fulfils, ← keeps_iff wf]
        by_cases k : keeps H Δ u t = true
        · cases w <;> simp [k]
        · simp [k]
    | _ => simp [whyNot, Fulfils]
  | signal ps => cases r <;> simp [whyNot, Fulfils]
  | other => cases r <;> simp [whyNot, Fulfils]
  | unknown => simp [whyNot, Fulfils]

/-! ## A demand between two members -/

/-- What a declaration says of its name, as each view has it. -/
structure Said where
  kind : DeclView → MemberKind
  same : ∀ {v w}, v.Mends w → kind v = .unknown ∨ kind v = kind w ∧ KnownClean v (kind v)

namespace Said

/-- The declaration `m` of `d`. -/
def script (d m : DeclId) (e : Decl) : Said where
  kind v := (v.scriptMember? d m e).elim .unknown (·.kind)
  same h := Front.scriptKind_same h d m e

/-- A member of the engine, or of a script of another language. -/
def host (m : HostMember) : Said where
  kind v := v.known [] (DeclView.hostMember m).kind
  same h := by
    rcases Front.known_same h [] (DeclView.hostMember m).kind with u | ⟨a, b, c⟩
    · exact .inl u
    · exact .inr ⟨a.trans b.symm, by rw [a]; exact c⟩

end Said

/-- What a declaration says of its name, in a class or interface below that gives the
declaration around it the type arguments `args`. -/
structure SaidAt where
  said : Said
  args : Subst Unit := []

/-- What `mine` in the class or interface `c` lacks to do what `theirs` asks for. `none`: it
does, or an error leaves it open. -/
def shortOf (c : DeclId) (mine theirs : SaidAt) (v : DeclView) : Option Mismatch :=
  let Δ := v.env c
  if v.bounded c && Front.cleanEnv Δ v && (mine.args ++ theirs.args).all (fun x => Front.clean Δ x.2 v) then
    whyNot v.hier Δ ((mine.said.kind v).subst mine.args) ((theirs.said.kind v).subst theirs.args)
  else none

/-- **A shortfall stays one after any repair.** -/
theorem shortOf_no (p43 : Decided) {c : DeclId} {mine theirs : SaidAt} {v w : DeclView} (h : v.Mends w)
    (n : (shortOf c mine theirs v).isSome = true) : (shortOf c mine theirs w).isSome = true := by
  unfold shortOf at n ⊢
  dsimp only at n ⊢
  split at n
  case isFalse => cases n
  rename_i g
  simp only [Bool.and_eq_true, List.all_eq_true] at g
  obtain ⟨⟨b, e⟩, a⟩ := g
  have b' := Front.bounded_iff.mp b
  have env := Front.env_same h b'
  have ec := Front.cleanEnv_sound e
  have ac : ∀ x ∈ mine.args ++ theirs.args, Clean v (v.env c) x.2 := fun x m => Front.clean_iff.mp (a x m)
  have ready : (w.bounded c && Front.cleanEnv (w.env c) w &&
      (mine.args ++ theirs.args).all fun x => Front.clean (w.env c) x.2 w) = true := by
    rw [← env]
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨Front.bounded_same h b, Front.cleanEnv_same h e⟩, fun x m => Front.clean_iff.mpr (Front.clean_same h (ac x m))⟩
  rw [ite_eq_left ready, ← env]
  rw [Option.isSome_iff_ne_none] at n ⊢
  have n : ¬ Fulfils v.hier (v.env c) ((mine.said.kind v).subst mine.args) ((theirs.said.kind v).subst theirs.args) :=
    fun f => n ((whyNot_iff p43 h.shaped.1).mpr f)
  refine fun k => n ?_
  have f := (whyNot_iff p43 h.shaped.2).mp k
  rcases mine.said.same h with u | ⟨m, cm⟩
  · rw [u]; simp [Fulfils, MemberKind.subst]
  rcases theirs.said.same h with u | ⟨t, ct⟩
  · rw [u]; simp only [MemberKind.subst]; unfold Fulfils; split <;> simp_all
  rw [← m, ← t] at f
  exact Front.fulfils_back h ec (Front.known_subst ec (fun x m => ac x (List.mem_append_left _ m)) cm)
    (Front.known_subst ec (fun x m => ac x (List.mem_append_right _ m)) ct) f

/-- **The rule of §2.6.3**, for the name `n` in the class or interface `c`. -/
def does {σ : Type} [Info σ] (p43 : Decided) (c : DeclId) (n : NameId) (mine theirs : SaidAt) (at_ : Place)
    (also : List Stand) : J σ Unit :=
  .refuted (fun v => (shortOf c mine theirs v).map fun why => (.override n why, also))
    (fun h x e => by
      obtain ⟨r, s, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨r', s'⟩ := Option.isSome_iff_exists.mp (shortOf_no p43 h (by rw [s]; rfl))
      exact ⟨(.override n r', also), by rw [s']; rfl, rfl⟩)
    at_

end Check
