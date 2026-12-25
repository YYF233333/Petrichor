import Front.Check.Decl.Above
import Front.Check.Choice
import Types.Dec.Construct

/-
Methods that a property names as its accessors (§2.2 point 4).

A write calls the one with the new value, and a read takes what the other returns. So a type only
has to become the other as in an assignment, and the signature has to be the one that
`Types.SetterFits` or `Types.GetterFits` describes. A method that overrides another answers to a
different rule, `Fulfils`: that one converts nothing, and lets a method have optional parameters
of its own.
-/

namespace Check
open Out Types
open Front (DeclView Decl Head HostMember Item)

/-! ## What the property asks of the signature -/

/-- What is passed when a property of the type `t` is set (`set`) or read through the method `s`,
and the type that receives it. `none`: the method cannot be called for that at all. What a setter
returns is not used. -/
def accessorPass (set : Bool) (t : Ty) (s : FuncSig) : Option (Ty × Ty) :=
  if s.async || !s.opt.isEmpty || s.rest.isSome then none
  else match set, s.req with
    | true, [p] => some (t, p)
    | false, [] => some (s.ret, t)
    | _, _ => none

/-- A value of the type `s` that a program does not write out. -/
def someOf (s : Ty) : Shape := .val 0 (plain s) {}

theorem someOf_fits {v : DeclView} {Δ : Env} {s : Ty} (t : Ty) (e : shapedEnv v.hier Δ = true)
    (w : s ≠ .void → shapedTy v.hier Δ s = true) :
    Choice.fitsIn Δ (someOf s) t v = (conv v.hier Δ {} s t).isSome := by
  have ty : (plain s).ty = s := by
    by_cases n : s = .void
    · subst n; rfl
    · exact unnamed_ty _ _ ((shapedTy_iff ..).mp (w n))
  have g : shapedSrc v.hier Δ (.val {} s) = true := by
    by_cases n : s = .void
    · subst n; simp [shapedSrc]
    · simp [shapedSrc, w n]
  simp [Choice.fitsIn, someOf, Shape.srcs, ty, e, g, Types.fits, Common.check]

/-- **The check asks what the specification does**, on types that a project can have.
`Basis.Select` goes on from here to `SetterFits` and `GetterFits`. -/
theorem accessorPass_fits {v : DeclView} {Δ : Env} {set : Bool} {t : Ty} {s : FuncSig}
    (e : shapedEnv v.hier Δ = true) (wt : t ≠ .void → shapedTy v.hier Δ t = true)
    (wr : s.ret ≠ .void → shapedTy v.hier Δ s.ret = true) :
    ((accessorPass set t s).any fun p => Choice.fitsIn Δ (someOf p.1) p.2 v) =
      if set then setterFits v.hier Δ t s else getterFits v.hier Δ t s := by
  rcases s with ⟨a, req, opt, rest, ret⟩
  cases a <;> cases opt <;> cases rest <;> cases set <;> rcases req with _ | ⟨p, _ | ⟨q, ps⟩⟩ <;>
    simp [accessorPass, setterFits, getterFits, someOf_fits _ e wt, someOf_fits _ e wr]

section
variable {σ : Type} [Info σ]

/-- Whether an `s` becomes a `t` in an assignment. -/
def becomes (Δ : Env) (s t : Ty) : J σ Bool :=
  .rests (Choice.fitsReads Δ (someOf s) t) (Choice.fitsIn Δ (someOf s) t) (Choice.fits_reads Δ (someOf s) t)

/-! ## The rule -/

/-- §2.2.4: the method that `get = g` or `set = g` names is there, belongs to the object if the
property does, runs to its end, and can be called for what the property needs. The errors stand at
the name after the `=`, also for a method that is `async`: it is right by itself, and its use here
is not. -/
def accessor_2_2_4 (d : DeclId) (e : Decl) (at_ : UInt32) (set : Bool) (n : NameId) : J σ Unit := do
  let some c := e.parent | return
  if !(← decl? c).any (·.kind == .cls) then return
  let place := nameIn d at_
  let lacking : J σ Unit := do
    if let some r ← hidden [c] then .stop r else .refuse (.undeclared n) place
  let fits (mine : MemberKind) (also : List Stand) : J σ Unit := do
    let .method m _ := mine | lacking
    let some t ← .item (.type d .value) | .stop (.item (.type d .value))
    let t := t.ty
    let Δ ← scopeEnv d
    let ok ← match if m.typeParams.isEmpty then accessorPass set t m.sig else none with
      | some (s, r) => becomes Δ s r
      | none => pure false
    if !ok then
      let is := if set then { m.sig with ret := .void } else m.sig
      let wants : FuncSig :=
        { async := false, req := if set then [t] else [], opt := [], rest := none, ret := if set then .void else t }
      .refuse (.signature is.ty wants.ty) place also
  match ← inherited n (← walkBound) (.script c) ((← paramsAt c).map .param) with
  | some (.script m x args) =>
    if x.kind != .func then lacking
    else if x.static != e.static then .refuse (.modifier .static e.static) place
    else if x.async then .refuse (.modifier .async false) place [.code (← placeOf m)]
    else
      let some o := x.parent | return
      -- A static method is read as one of the object: only its signature counts here.
      let kind ← saidBy o m { x with static := false }
      fits (kind.subst (← argsAt o args)) [.code (← placeOf m)]
  | some (.host _ (.method f)) =>
    if f.static != e.static then .refuse (.modifier .static e.static) place
    else fits (DeclView.hostMember (.method { f with static := false })).kind []
  | _ => lacking

def accessors_2_2_4 (d : DeclId) (e : Decl) (s : Head) : J σ Unit :=
  .each <| s.accessors.filterMap fun
    | .named l set f => some (accessor_2_2_4 d e l.id set f.name)
    | _ => none

end

end Check
