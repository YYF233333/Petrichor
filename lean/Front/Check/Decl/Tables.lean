module

public import Front.Check.Decl
public import Front.Check.Decl.Arguments

public section

/-
What the check of a declaration gives back beside its reports (`Out.DeclOut`): what the names in
its head stand for, and which members above it keep one name with it.
-/

namespace Check
open Out Types
open Front (DeclView Decl Head Item HostMember)

section
variable {σ : Type}

/-! ## Names -/

/-- What each written type of the head names. The initializer of a constant is a body, and has the
table of that. -/
def typeNames (d : DeclId) (e : Decl) (h : Head) : List (J σ (List Use)) :=
  (written d e h 0 false).map fun (at_, w) => do
    return (← symbolsOf at_ w).map fun (n, s) => { mark := ⟨n, none⟩, symbol := s }

/-- The methods after `get =` and `set =`, with their signatures. -/
def accessorNames (e : Decl) (h : Head) : List (J σ (List Use)) :=
  h.accessors.filterMap fun
    | .named l _ f => some do
      let some c := e.parent | return []
      let use (s : Symbol) (t : View) : List Use := [{ mark := ⟨l.id, none⟩, symbol := s, type := some t }]
      match ← inherited f.name (← walkBound) (.script c) ((← paramsAt c).map .param) with
      | some (.script m x args) =>
        if x.kind != .func then return []
        let some o := x.parent | return []
        return use (.decl m) ((← sigOf m).view.subst ((← paramsAt o).zip args))
      | some (.host o (.method g)) => return use (.hostMember (.cls o) f.name) g.view
      | _ => return []
    | _ => none

/-! ## Members of one name -/

def pairs (n : NameId) (mine : Symbol) (rs : List Asked) : List (Symbol × Symbol) :=
  (rs.filter (·.name == n)).map fun r => (mine, .decl r.member)

/-- A method and the one that it overrides, a member of an interface and those that it restates; and of
a class, each member that serves an interface, also one from above. -/
def sameNames (d : DeclId) (e : Decl) : J σ (List (Symbol × Symbol)) := do
  if e.kind == .cls then
    let args := (← paramsAt d).map .param
    let mut found := []
    for r in ← needsIn (← .item (.cls d)).says.implements (← paramsAt d) args do
      match ← inherited r.name (← walkBound) (.script d) args with
      | some (.script m _ _) => found := found ++ [(.decl m, .decl r.member)]
      | some (.host o _) => found := found ++ [(.hostMember (.cls o) r.name, .decl r.member)]
      | none => pure ()
    return found
  let (some n, some c) := (e.name, e.parent) | return []
  let some o ← decl? c | return []
  match o.kind with
  | .iface => return pairs n (.decl d) (← needsIn (← .item (.iface c)).says.parents (← paramsAt c) ((← paramsAt c).map .param))
  | .cls =>
    if e.kind != .func || (← named n "_init") || (← named n "_static_init") then return []
    match ← aboveOf c n with
    | some (.script m x _) => return if x.kind == .func && x.static == e.static then [(.decl d, .decl m)] else []
    | some (.host o (.method f)) => return if !e.static && f.virtual && !f.static then [(.decl d, .hostMember (.cls o) n)] else []
    | _ => return []
  | _ => return []

end

/-! ## The call -/

/-- The check of a declaration. -/
def declOut (v : DeclView) (d : DeclId) (e : Decl) (h : Head) : DeclOut :=
  let (x, diags) := (declaration d e h).run v ()
  let names := ((typeNames d e h ++ accessorNames e h : List (J Unit (List Use)))).map fun j => (j.run v ()).1
  let same := ((sameNames d e : J Unit _).run v ()).1
  let why {α : Type} : Except Reason α → List Reason
    | .error (.here _) | .ok _ => []
    | .error r => [r]
  { diags
    uses := (names.flatMap fun | .ok us => us | .error _ => []).mergeSort fun a b => !b.mark.lt a.mark
    same := match same with | .ok ps => ps | .error _ => []
    because := if diags.any Diag.isError then [] else (why x ++ names.flatMap why).eraseDups }

end Check
