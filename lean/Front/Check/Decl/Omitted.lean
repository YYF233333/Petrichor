import Front.Check.Decl.Interface

/-
The types that a declaration leaves out (§3.2.2). A method takes them from the declarations
that it stands for: the nearest method above that it overrides, and what interfaces ask for
under its name. This is the call for `type d p` where the source writes no type, and what the
call for a parameter with a default asks first.

A place asks only for the type of the same place in each source, so two methods may each take
a type from the other as long as no place leads back to itself.
-/

namespace Check
open Out Types
open Front (DeclView Decl HostFunc ParamDecl Part)

section
variable {σ : Type} [Info σ]

/-! ## Where a type can come from -/

inductive Origin where
  /-- A method of a script, at the type arguments for its scope. -/
  | script (m : DeclId) (e : Decl) (args : List View)
  | host (f : HostFunc)
  /-- A hook, whose signature the language fixes. -/
  | fixed (s : FuncSig)

/-- What the method `e` of a class or interface `c` stands for. An interface counts if `c` names it, or an
abstract class above that has no method of the name: any other class above has a method that
answers for its interfaces, and that one is the source then. -/
def origins (e : Decl) : J σ (List Origin) := do
  let some n := e.name | return []
  let some c := e.parent | return []
  if !isInstance e then return []
  let some o ← decl? c | return []
  let args := (← paramsAt c).map .param
  let ofNeeds (rs : List Asked) : List Origin :=
    (rs.filter fun r => r.name == n && isInstance r.decl).map fun r => .script r.member r.decl r.args
  match o.kind with
  | .iface => return ofNeeds (← needsIn (← .item (.iface c)).says.parents (← paramsAt c) args)
  | .cls =>
    if (← named n "_init") || (← named n "_static_init") then return []
    let up : List Origin ← (do
      match ← aboveOf c n with
      | some (.script m x as) => return if isInstance x then [.script m x as] else []
      | some (.host _ (.method f)) => return if f.virtual && !f.static then [.host f] else []
      | some _ => return []
      | none => return ((hooks.lookup (← text n)).map .fixed).toList)
    let mut found := up
    let holder := match up with | [.script _ x _] => x.parent | _ => none
    for (b, as) in (← openAbove (← walkBound) c args).takeWhile fun a => some a.1 != holder do
      found := found ++ ofNeeds (← needsIn (← .item (.cls b)).says.implements (← paramsAt b) as)
    return found
  | _ => return []

/-! ## One place of a signature -/

/-- The type of the `i`-th argument that a call passes, or of the elements of the rest. -/
def argAt (own : List View) (i : Nat) : Origin → J σ (Option View)
  | .script m e args => do
    let some (p, j) := (match e.params[i]? with
      | some p => some (p, i)
      | none => (e.params.zipIdx.find? (·.1.rest))) | return none
    match ← .item (.type m (.param j)) with
    | none => .stop (.item (.type m (.param j)))
    | some t => return some ((if p.rest then Front.restElem t else t).subst (← scopeOfOrigin m e args own))
  | .host f => return match f.params[i]? with | some p => some p.type | none => f.rest
  | .fixed s => return (s.at i).map plain
where
  /-- The parameters around the method for `args`, and its own for those of the method that
  takes the type, in their order (§2.6.3 point 1). -/
  scopeOfOrigin (m : DeclId) (e : Decl) (args own : List View) : J σ (List (TypeParamId × View)) := do
    let some c := e.parent | return []
    return (← paramsAt c).zip args ++ ((List.range e.typeParams.length).map (⟨m, ·⟩)).zip own

/-- How many arguments a call can pass before the rest begins. -/
def Origin.fixedCount : Origin → Nat
  | .script _ e _ => (e.params.filter (!·.rest)).length
  | .host f => f.params.length
  | .fixed s => s.req.length + s.opt.length

/-- The one type that they all are, if they are one. The names of a signal's parameters stay only
where all have the same (§3.4.3). -/
def oneOf : List View → Option View
  | [] => none
  | t :: ts => if ts.all (·.ty == t.ty) then some (ts.foldl View.agree t) else none

/-- §3.2.2: the type that the part `p` of the method `d` has because of what the method stands for;
`none` if that gives none, or several. A rest parameter takes every argument from its place on. -/
def given_3_2_2 (d : DeclId) (e : Decl) (p : Part) : J σ (Option View) := do
  let from_ ← origins e
  let own : List View := (List.range e.typeParams.length).map fun i => .param ⟨d, i⟩
  match p with
  | .result =>
    let mut found := []
    for o in from_ do
      match o with
      | .script m x args =>
        match ← .item (.type m .result) with
        | none => .stop (.item (.type m .result))
        | some t => found := found ++ [t.subst (← argAt.scopeOfOrigin m x args own)]
      | .host f => found := found ++ [f.result]
      | .fixed s => found := found ++ [plain s.ret]
    return oneOf found
  | .param i =>
    let some q := e.params[i]? | return none
    let mut found := []
    for o in from_ do
      let places := if q.rest then (List.range (o.fixedCount + 1)).drop i else [i]
      for j in places do
        if let some t ← argAt own j o then found := found ++ [t]
    return (oneOf found).map fun t => if q.rest then .array t else t
  | _ => return none

/-! ## The call -/

/-- §3.2.2: the type of the part `p` of `d` for which the source has neither a type nor a value. A
result is `void` if nothing gives it, and everything else needs a type. `at_` is the node of the
parameter: the call gets it once `Front.Typing.omitted` has it. -/
def omitted_3_2_2 (d : DeclId) (e : Decl) (p : Part) (at_ : UInt32) : J σ View := do
  match ← given_3_2_2 d e p, p with
  | some t, _ => return t
  | none, .result => return .void
  | none, .param i =>
    let some n := (e.params[i]?).bind (·.name) | .stop (.syntax d.file)
    .refuse (.needsType n) (nameIn d at_)
  | none, _ =>
    let some n := e.name | .stop (.syntax d.file)
    .refuse (.needsType n) (← placeOf d)

end

def solveOmitted (v : DeclView) (d : DeclId) (p : Part) (at_ : UInt32) : Answer (.type d p) :=
  match v.decl? d with
  | none => { ans := none, because := [.syntax d.file] }
  | some e =>
    match (omitted_3_2_2 d e p at_).run v () with
    | (.ok t, ds) => { ans := some t, diags := ds }
    | (.error r, ds) => { ans := none, diags := ds, because := if ds.isEmpty then [r] else [] }

end Check
