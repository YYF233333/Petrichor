import Front.Build.Body.Expr

/-
One body: it is checked, and if it has no error, this gives what it does (`Front.Build.Body`).

The checker's steps do the check (`Check.runIn`). The code is then made from the tree and the state that they
leave (`Front.Build.Body.Expr`). A form without code is an `Issue.internal` at its place, and so is a declaration
of a kind that a class of `Contract` cannot have. The arguments of an annotation are none of these bodies.

What nothing reaches is worked out like all else, as the check can lack an answer there too, and is then left out. Which
way a condition can go, the step at the condition has told, and all else follows from the statements.
-/

namespace Front.Build
open Types Out Syntax Check

namespace Selected

/-- The locals by their numbers in the checker, and behind them the values that are kept for a moment. -/
abbrev Making := StateT (Array Var) (Judge St)

section
variable (c : Cx)

/-- The local that the node `n` declares. -/
def localAt (n : UInt32) : Judge St LocalId := do
  let ds ← look .locals
  match ds.findIdx? fun d => d.node == n && (d.kind matches .var | .const) with
  | some x => return x
  | none => lost c n

/-- `e` is evaluated here, and stands for its value from then on. -/
def keep (e : Exp) : Making (List Stm × Exp) := do
  if e matches .const .. | .var .. then return ([], e)
  let x := (← get).size
  modify (·.push { name := "", type := e.type })
  return ([.bind x e], .var x e.type)

/-- `var x = v` at `n`. -/
def declared (n : UInt32) (v : Exp) : Judge St (List Stm) := do
  let x ← localAt c n
  if (← look (.declared x)).ty ≠ v.type then lost c n
  return [.bind x v]

/-- `target op= e` at `n`, where `right` is what the node `e` gives. That is evaluated before the target is read
(§4.3.2). The operation stands at the whole statement (§4.1.3). -/
def assigned (n : UInt32) (op : SyntaxKinds.AssignOp) (target : Expr) (e : UInt32) (right : Worked) : Making (List Stm) := do
  let [{ node := place, on := none, indexed := false }] := Place.segs target
    | noCode "an assignment to a part of a value or of another object" (c.at_ target.id)
  let (kept, v) ← match Place.operator op with
    | none => do pure ([], ← taken c e right)
    | some op => do
      let some left ← named c place none none | lost c place
      let ⟨t, u⟩ ← Operator.binaryOf c n place e op 0 [left.1, right.1]
      let (o, [x, y]) := operation c u (.cons left.2 (.cons right.2 .nil)) | lost c n
      let (kept, y) ← keep y
      let z ← value n t (.op (c.at_ n) o [x, y])
      pure (kept, ← taken c n z)
  let write : Stm ← match ← look (.thing place) with
    | .local x => pure (.set x v)
    | .decl d _ => do
      variable_ c place d
      pure (.store (c.at_ place) d v)
    | _ => noCode "an assignment to something of the engine" (c.at_ place)
  -- What is kept for the statement goes with it (§4.3.1 point 1).
  return if kept.isEmpty then [write] else [.block (kept ++ [write])]

mutual

def stmt : Stmt → Making (List Stm)
  | .expr _ e => do return [.run (← taken c e.id (← expr c e))]
  | .var l (some _) _ _ (some e) => do declared c l.id (← taken c e.id (← expr c e))
  | .var l (some _) _ _ none => do
    let t ← look (.declared (← localAt c l.id))
    if !(← hasDefault c.Δ t) then noCode "a variable that gets its first value later" (c.at_ l.id)
    let some v := defaultOf (c.at_ l.id) t.ty | noCode "a variable without a written value of this type" (c.at_ l.id)
    declared c l.id v
  | .const l (some _) _ _ e => do
    -- Another name for a type has no value (§2.3.7).
    if (← look (.alias (← localAt c l.id))).isSome then return []
    declared c l.id (← taken c e.id (← expr c e))
  | .return_ _ (some e) => do return [.return_ (some (← taken c e.id (← expr c e)))]
  | .return_ _ none => return [.return_ none]
  | .assign l op target e => do assigned c l.id op target e.id (← expr c e)
  | .if_ _ bs last => do
    let last ← match last with
      | some (.mk _ b) => block b
      | none => pure []
    ifs last bs
  | .while_ _ e b => do
    let cond ← condition c (← expr c e)
    let known ← known e.id
    let body ← block b
    return [.while_ cond known (if known == some false then [] else body)]
  | .break_ _ => return [.break_]
  | .continue_ _ => return [.continue_]
  | .pass _ | .annotation _ => return []
  | .for_ l .. => noCode "`for`" (c.at_ l.id)
  | .match_ l .. => noCode "`match`" (c.at_ l.id)
  | .assert l .. => noCode "`assert`" (c.at_ l.id)
  | .breakpoint l => noCode "`breakpoint`" (c.at_ l.id)
  | .var l none .. | .const l none .. | .skipped l | .hole l _ => lost c l.id

/-- Each condition is evaluated only where none before it has held. `last` runs if none does. -/
def ifs (last : List Stm) : List IfBranch → Making (List Stm)
  | [] => return last
  | .mk _ e b :: bs => do
    let cond ← condition c (← expr c e)
    let known ← known e.id
    let yes ← block b
    let no ← ifs last bs
    return [.if_ cond known (if known == some false then [] else yes) (if known == some true then [] else no)]

def block : Syntax.Block → Making (List Stm)
  | .present _ ss => stmts ss
  | .missing l => lost c l.id

def stmts : List Stmt → Making (List Stm)
  | [] => return []
  | s :: ss => do
    let now ← stmt s
    let rest ← stmts ss
    return if leavesIn now then now else now ++ rest

end

end

mutual

def Stm.holds : Stm → Bool
  | .run e | .bind _ e | .set _ e | .store _ _ e | .return_ (some e) => Exp.holds e
  | .block ss => holdsEach ss
  | .if_ e _ a b => e.type == .builtin .bool && Exp.holds e && holdsEach a && holdsEach b
  | .while_ e _ b => e.type == .builtin .bool && Exp.holds e && holdsEach b
  | .break_ | .continue_ | .return_ none => true

def holdsEach : List Stm → Bool
  | [] => true
  | s :: ss => Stm.holds s && holdsEach ss

end

/-- The checker has found the ways through the body from its flow, and here they follow from the statements. Where the
end of a function that gives a value can be reached by these, the two do not agree. -/
def Code.holds : Code → Bool
  | .value e => Exp.holds e
  | .block result ss => holdsEach ss && (result == .void || leavesIn ss)

/-- What the body of `d` does, which is `e` and stands at `at_`. -/
def code (c : Cx) (d : DeclId) (e : Front.Decl) (at_ : Out.Place) : (r : CoreK.Role) → r.Tree → Making Code
  | .annotation _, _ => noCode "an annotation" at_
  -- Whoever reads a constant has its value, and nothing runs for it.
  | .init, t => do
    if e.kind matches .const then return .block .void []
    ofObject
    if e.kind != .var then noCode "a field of a struct or a case of an enum" at_
    return .value (← taken c t.id (← expr c t))
  | .func, t => do
    ofObject
    if e.async then noCode "an async function" at_
    if !e.typeParams.isEmpty then noCode "a function with type parameters" at_
    if e.isInit then noCode "`_init`" at_
    if e.params.any (·.optional) then noCode "a parameter with a default" at_
    if e.params.any (·.rest) then noCode "a parameter that takes any number of values" at_
    return .block (← partType d .result).ty (← block c t)
  | .getter, _ | .setter, _ => noCode "a property with an accessor" at_
  | .default _, _ => noCode "a parameter with a default" at_
where
  ofObject : Judge St Unit := do
    let .cls (.script k) [] := c.view | noCode "code outside the class of a file" at_
    if k.path ≠ 0 || e.parent ≠ some k then noCode "an inner class" at_
    if e.static then noCode "a static member" at_

/-- The locals as the checker numbers them. -/
def locals : Judge St (Array Var) := do
  let mut vars := #[]
  for d in (← look .locals).toList do
    let x := vars.size
    let type ← if (← look (.alias x)).isSome then pure (TyN.void : Ty) else (·.ty) <$> look (.declared x)
    vars := vars.push { name := ← Judge.fact (.text d.name), type }
  return vars

/-- The check has found no error in the body, and yet there is no code, for the reason `r`. What `ds` says then is
about the compiler, or an error in another place is the reason. `said` is what the check has said. -/
def unmade (v : DeclView) (at_ : Out.Place) (r : Reason) (ds said : List Diag) : Refused :=
  let mistake (at_ : Stand) : Refused := { diags := ⟨.internal "the code does not follow from the check", at_, []⟩ :: said }
  match ds.filter (·.issue matches .internal _), ds, r with
  | [], d :: _, _ => mistake d.at_
  | [], [], .item _ => { diags := said, because := some r }
  -- The checks also say so of a gap in the tree, and then give the number of a node.
  | [], [], .syntax file => if (v.decl? ⟨file, 0⟩).any (·.skipped) then { diags := said, because := some r } else mistake (.code at_)
  | [], [], .here p | [], [], .internal p => mistake (.code p)
  | ds, _, _ => { diags := ds ++ said }

end Selected

open Selected in
/-- What the body `b` does, or why there is no code for it: the errors in it, or what the compiler does not
support. Either way it has all that the check has said and that is no error. -/
def body (v : DeclView) (b : BodyId) (t : b.role.Tree) : Except Refused Body :=
  let at_ := declPlace v b.owner
  match v.decl? b.owner, (scopeEnv (σ := Unit) b.owner).run v () with
  | none, _ => .error { diags := [⟨.internal "no declaration has this body", .code at_, []⟩] }
  | _, (.error r, ds) => .error (if ds.any (·.isError) then { diags := ds } else unmade v at_ r [] ds)
  | some e, (.ok Δ, ds) =>
    let c := Cx.ofBody v b Δ
    let (t, s) := runIn c v b e t
    let said := ds ++ bodyReports.once false s.reports.reverse
    if said.any (·.isError) then .error { diags := said } else
    let make : Judge St (Code × Array Var) := do (code c b.owner e at_ b.role t).run (← locals)
    match make.run v s with
    | (.ok (code, vars), []) =>
      if Code.holds code then .ok { id := b, vars := vars.toList, code, said }
      else .error (unmade v at_ (.internal at_) [] said)
    | (.ok _, ds) => .error (unmade v at_ (.internal at_) ds said)
    | (.error r, ds) => .error (unmade v at_ r ds said)

end Front.Build
