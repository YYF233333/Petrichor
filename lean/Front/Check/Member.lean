module

public import Front.Check.Names
public import Types.Proof.Dec.Meet

public section

/-
Whether a member does what another one asks of its name: one that it overrides, or a
requirement of an interface (§2.6.3).
-/

namespace Check
open Out Types
open Front (DeclView Decl HostMember)

/-! ## Why a member does not do it -/

section
variable (H : Hier) (Δ : Env)

/-- The least and the most arguments that a call passes, if there is a most. -/
def _root_.Types.FuncSig.counts (s : FuncSig) : Nat × Option Nat :=
  (s.req.length, if s.rest.isSome then none else some (s.req.length + s.opt.length))

/-- What keeps the function type `s` from standing for `t`, to tell the reader: the first of
the reasons, in the order of §2.6.3 point 1. -/
def sigReason (s t : Ty) : Mismatch :=
  match s, t with
  | .func a ps qs r u, .func a' ps' qs' r' v =>
    let f : FuncSig := ⟨a, ps, qs, r, u⟩
    let g : FuncSig := ⟨a', ps', qs', r', v⟩
    let bad (i : Nat) : Option Mismatch := match g.at i, f.at i with
      | some q, some p => if keeps H Δ q p then none else some (.param i p q)
      | _, _ => none
    if a != a' then .async
    else if !f.covers g then .count f.counts g.counts
    else ((List.range (max (ps.length + qs.length) (ps'.length + qs'.length) + 1)).findSome? bad).getD (.result u v)
  | _, _ => .kind

/-- What keeps `m` from doing what `r` asks for. -/
def reason (m r : MemberKind) : Mismatch :=
  match m, r with
  | .method F _, .method G _ =>
    let Δ := G.typeParams ++ Δ
    if satisfies H Δ F.typeParams (G.typeParams.map TypeParam.ty) then sigReason H Δ (F.at G.typeParams).ty G.sig.ty
    else .typeParams
  | .prop u w, .prop t (some x) =>
    if keeps H Δ u t then match w with | none => .write | some w => .type w x
    else .type u t
  | .prop u _, .prop t none => .type u t
  | .signal ps, .signal qs => .type (.signal () ps) (.signal () qs)
  | _, _ => .kind

/-- Why `m` does not do what `r` asks for, `none` if it does. -/
def whyNot (m r : MemberKind) : Option Mismatch := if fulfils H Δ m r then none else some (reason H Δ m r)

end

theorem whyNot_iff {H : Hier} (wf : Shaped H) {Δ : Env} {m r : MemberKind} :
    whyNot H Δ m r = none ↔ Fulfils H Δ m r := by
  rw [← fulfils_iff wf, whyNot]
  split <;> simp_all

/-! ## A demand between two members -/

/-- What a declaration says of its name, as each view has it. -/
structure Said where
  kind : DeclView → MemberKind

namespace Said

/-- The declaration `m` of `d`. -/
def script (d m : DeclId) (e : Decl) : Said where
  kind v := (v.scriptMember? d m e).elim .unknown (·.kind)

/-- A member of the engine, or of a script of another language. -/
def host (m : HostMember) : Said where
  kind v := v.known [] (DeclView.hostMember m).kind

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

/-- **The rule of §2.6.3**, for the name `n` in the class or interface `c`. -/
def does {σ : Type} (c : DeclId) (n : NameId) (mine theirs : SaidAt) (at_ : Place)
    (also : List Stand) : J σ Unit :=
  .refuted (fun v => (shortOf c mine theirs v).map fun why => (.override n why, also)) at_

end Check
