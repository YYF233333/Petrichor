import Front.Check.Decl.Above

/-
Methods that a property names as its accessors (§2.2 point 4).
-/

namespace Check
open Out Types
open Front (DeclView Decl HostMember Item)

section
variable {σ : Type} [Info σ]

/-- What the property `d` asks of a method that reads it, or sets it. -/
def Said.accessor (d : DeclId) (set : Bool) : Said where
  kind v :=
    match (v.item (.type d .value)).map fun t => MemberKind.method
      ⟨[], if set then { async := false, req := [t.ty], opt := [], rest := none, ret := .void }
        else { async := false, req := [], opt := [], rest := none, ret := t.ty }⟩ false with
    | some k => if v.bounded d then v.known (v.env d) k else .unknown
    | none => .unknown
  same h := Front.kind_same h fun k e _ => by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [Front.type_same h ht]; rfl

/-- The type of the function that `k` is, to tell the reader. -/
def _root_.Types.MemberKind.function : MemberKind → Ty
  | .method m _ => m.sig.ty
  | _ => .void

/-- §2.2.4: the method that `get = g` or `set = g` names is there, belongs to the object if the
property does, runs to its end, and does what the property asks for. The errors stand at the name
after the `=`, but for a method of the same class that is `async`: that one has to change. -/
def accessor_2_2_4 (d : DeclId) (e : Decl) (at_ : UInt32) (set : Bool) (n : NameId) : J σ Unit := do
  let some c := e.parent | return
  if !(← decl? c).any (·.kind == .cls) then return
  let place := nameIn d at_
  let lacking : J σ Unit := do
    if let some r ← hidden [c] then .stop r else .refuse (.undeclared n) place
  let fits (mine : SaidAt) (also : List Stand) : J σ Unit :=
    let theirs : SaidAt := ⟨.accessor d set, []⟩
    let report (v : DeclView) : Issue × List Stand :=
      (.signature ((mine.said.kind v).subst mine.args).function (theirs.said.kind v).function, also)
    .refuted (fun v => (shortOf c mine theirs v).map fun _ => report v)
      (fun {_ w} h x k => by
        obtain ⟨r, s, rfl⟩ := Option.map_eq_some_iff.mp k
        obtain ⟨r', s'⟩ := Option.isSome_iff_exists.mp (shortOf_no h (by rw [s]; rfl))
        exact ⟨report w, by rw [s']; rfl, rfl⟩)
      place
  match ← inherited n (← walkBound) (.script c) ((← paramsAt c).map .param) with
  | some (.script m x args) =>
    if x.kind != .func then lacking
    else if x.static != e.static then .refuse (.modifier .static e.static) place
    else if x.async then
      if x.parent == some c then .refuse (.modifier .async false) (← placeOf m) [.code place]
      else .refuse (.modifier .async false) place [.code (← placeOf m)]
    else
      let some o := x.parent | return
      -- A static method is compared as one of the object: only its signature counts here.
      fits ⟨.script o m { x with static := false }, ← argsAt o args⟩ [.code (← placeOf m)]
  | some (.host _ (.method f)) =>
    if f.static != e.static then .refuse (.modifier .static e.static) place
    else fits ⟨.host (.method { f with static := false }), []⟩ []
  | _ => lacking

def accessors_2_2_4 (d : DeclId) (e : Decl) (s : Source) : J σ Unit :=
  .each <| s.accessors.filterMap fun
    | .named l set f => some (accessor_2_2_4 d e l.id set f.name)
    | _ => none

end

end Check
