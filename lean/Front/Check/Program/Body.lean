import Front.Check.Program.Body.Place
import Front.Check.Program.Project.Statics
import Front.Check.Program.Uses

/-
One body: it is checked, and if it has no error, this gives what it does (`Front.Check.Program.Body`).

The checker's steps do the check (`Check.runIn`). The code is then made from the tree and the state that they
leave (`Front.Check.Program.Body.Expr`). A form without code is an `Issue.internal` at its place, and so is a declaration
of a kind that a class of `Contract` cannot have. The arguments of an annotation are none of these bodies.

What nothing reaches is worked out like all else, as the check can lack an answer there too, and is then left out. Which
way a condition can go, the step at the condition has told, and all else follows from the statements.
-/

namespace Front.Check.Program
open Types Out Syntax _root_.Check

namespace Selected

mutual

/-- The locals that it assigns. -/
def Stm.sets : Stm → List VarId
  | .set x _ => [x]
  | .block ss | .while_ _ _ ss => setsIn ss
  | .if_ _ _ a b => setsIn a ++ setsIn b
  | _ => []

def setsIn : List Stm → List VarId
  | [] => []
  | s :: ss => Stm.sets s ++ setsIn ss

end

/-! ## What `is` finds, on the ways through the code

A condition that asks `x is T` of a local becomes statements: each such test leaves the reference that it has found in a
local of its own (`Found.kept`), and the answer goes into another. What is found holds as long as `x` is not assigned. -/

/-- Behind `ss`, which may have tested or assigned the local. -/
def behindAll (fs : List Found) (ss : List Stm) : List Found :=
  let gone := setsIn ss
  fs.map fun f => if gone.contains f.kept then { f with holds := false } else f

/-- Where two ways meet. -/
def met (a b : List Found) : List Found := a.zipWith (fun f g => { f with holds := f.holds && g.holds }) b

/-- What runs for a condition, and what has been found where it holds and where it does not. -/
structure Ways where
  code : List Stm
  yes  : List Found
  no   : List Found

section
variable (c : At)

/-- `e is t` asks for more than the type of `e` tells, and `e` is a local: that, and the type. -/
def asked (e : Expr) (t : Syntax.TypeExpr) : Judge St (Option (LocalId × Ty)) := do
  let rec name : Expr → Option UInt32
    | .paren _ e => name e
    | .name l _ => some l.id
    | _ => none
  let some n := name e | return none
  let .local x ← look (.thing n) | return none
  let at_ := (Front.Written.ofType t).at_
  let t := (← look (.type at_)).ty
  let (sure, _) ← tested c at_ (← look (.type e.id)).ty t
  return if sure then none else some (x, t)

mutual

/-- What the condition `e` asks so, in parts that decide it. -/
def asksOf : Expr → Judge St (List (LocalId × Ty))
  | .paren _ e | .unary _ .not e => asksOf e
  | .binary _ first rest => match rest with
    | (.and, _) :: _ | (.or, _) :: _ => do return (← asksOf first) ++ (← asksIn rest)
    | _ => return []
  | .typeTest _ _ e t => do return (← asked c e t).toList
  | _ => return []

def asksIn : List (SyntaxKinds.BinaryOp × Expr) → Judge St (List (LocalId × Ty))
  | [] => return []
  | (_, e) :: es => do return (← asksOf e) ++ (← asksIn es)

end

def fresh (t : Ty) : Making VarId := do
  let x := (← get).size
  modify (·.push { name := "found", type := t })
  return x

/-- A local for each of `asks` that has none yet, declared at the node `n`. -/
def findings (n : UInt32) (asks : List (LocalId × Ty)) : Making (List Stm × List Found) := do
  let mut binds := []
  let mut found := []
  for (x, type) in asks do
    if (found ++ c.found).any fun f => f.x == x && f.type == type then continue
    let kept ← fresh (.option type)
    binds := binds ++ [.bind kept (nothing (c.at_ n) type)]
    found := { x, type, kept } :: found
  return (binds, found)

end

mutual

/-- Works the condition `e` out into the local `r`. -/
def decided (r : VarId) (c : At) : Expr → Making Ways
  | .paren _ e => decided r c e
  | .unary _ .not e => do
    let w ← decided r c e
    return { code := w.code ++ [.set r (.pick (.var r (.builtin .bool)) (bool false) (bool true) (.builtin .bool))], yes := w.no, no := w.yes }
  | .binary l first rest => do
    match rest with
    | (.and, _) :: _ => decidedAll r c true (← decided r c first) rest
    | (.or, _) :: _ => decidedAll r c false (← decided r c first) rest
    | _ => plain (.binary l first rest)
  | .typeTest l negated e t => do
    let kept : Option Found := match ← asked c e t with
      | some (x, t) => c.found.find? fun f => f.x == x && f.type == t
      | none => none
    let some f := kept | plain (.typeTest l negated e t)
    let x ← taken c e.id (← expr c e)
    let (sure, ours) ← tested c (Front.Written.ofType t).at_ x.type f.type
    let some v := castOf (c.at_ l.id) sure ours f.type x | lost c l.id
    let told (holds : Bool) : List Found := c.found.map fun g => if g.kept == f.kept then { g with holds } else g
    return { code := [.set f.kept v, .set r (isThere (c.at_ l.id) f.type (!negated) (.var f.kept (.option f.type)))]
             yes := told !negated, no := told negated }
  | e => plain e
where
  plain (e : Expr) : Making Ways := do
    return { code := [.set r (← condition c (← expr c e))], yes := c.found, no := c.found }

/-- The other operands of `and` or `or`, each only where those before it leave the answer open. -/
def decidedAll (r : VarId) (c : At) (and_ : Bool) (w : Ways) : List (SyntaxKinds.BinaryOp × Expr) → Making Ways
  | [] => return w
  | (_, e) :: rest => do
    let x ← decided r { c with found := if and_ then w.yes else w.no } e
    let on : Exp := .var r (.builtin .bool)
    let code := w.code ++ [if and_ then .if_ on none x.code [] else .if_ on none [] x.code]
    decidedAll r c and_ (if and_ then { code, yes := x.yes, no := met w.no x.no } else { code, yes := met w.yes x.yes, no := x.no }) rest

end

/-- The condition `e`, behind what runs for it. `c` has a local for all that it asks. What runs is one condition still: what a
part of it makes is held up to the end of the whole (§4.3.1 point 1). -/
def tried (c : At) (e : Expr) : Making (Ways × Exp) := do
  if (← asksOf c e).isEmpty then return ({ code := [], yes := c.found, no := c.found }, ← condition c (← expr c e))
  let r ← fresh (.builtin .bool)
  let w ← decided r c e
  return ({ w with code := [.bind r (bool false), .block w.code] }, .var r (.builtin .bool))

/-- The value of `e` as its place takes it, behind what runs for it, and what is found behind that. -/
def worked (c : At) (e : Expr) : Making (List Stm × Exp × List Found) := do
  let asks ← asksOf c e
  if asks.isEmpty || (← look (.type e.id)).ty ≠ .builtin .bool then return ([], ← taken c e.id (← expr c e), c.found)
  let (binds, found) ← findings c e.id asks
  let (w, v) ← tried { c with found := found ++ c.found } e
  return (binds ++ w.code, v, met w.yes w.no)

section
variable (c : At)

/-- The local that the node `n` declares. -/
def localAt (n : UInt32) : Judge St LocalId := do
  let ds ← look .locals
  match ds.findIdx? fun d => d.node == n && (d.kind matches .var | .const) with
  | some x => return x
  | none => lost c n

/-- `var x = v` at `n`. -/
def declared (n : UInt32) (v : Exp) : Judge St (List Stm) := do
  let x ← localAt c n
  if (← look (.declared x)).ty ≠ v.type then lost c n
  return [.bind x v]

/-- The local that the node `n` declares without a value, if its type has none for it: an assignment gives it the first one. -/
def laterAt (n : UInt32) : Judge St (Option LocalId) := do
  let x ← localAt c n
  return if ← hasDefault c.Δ (← look (.declared x)) then none else some x

/-- What each condition of an `if` asks. All of it is declared before the first one, as what one of them finds can hold behind
the whole: `if not (x is T): return`. -/
def asksEach : List IfBranch → Judge St (List (LocalId × Ty))
  | [] => return []
  | .mk _ e _ :: bs => do return (← asksOf c e) ++ (← asksEach bs)

end

mutual

/-- The code of a statement, and what `is` has found behind it, first in the locals that it declares. -/
def stmt (c : At) : Stmt → Making (List Stm × List Found)
  | .expr _ e => do return ([.run (← taken c e.id (← expr c e))], c.found)
  | .var l (some _) _ _ (some e) => do
    let (run, v, found) ← worked c e
    return (run ++ (← declared c l.id v), found)
  | .var l (some _) _ _ none => do
    let t ← look (.declared (← localAt c l.id))
    if let some x ← laterAt c l.id then
      modify (·.modify x fun y => { y with type := .option t.ty })
      return ([.bind x (nothing (c.at_ l.id) t.ty)], c.found)
    let some v := defaultOf (c.at_ l.id) t.ty | noCode "a variable without a written value of this type" (c.at_ l.id)
    return (← declared c l.id v, c.found)
  | .const l (some _) _ _ e => do
    -- Another name for a type has no value (§2.3.7).
    if (← look (.alias (← localAt c l.id))).isSome then return ([], c.found)
    return (← declared c l.id (← taken c e.id (← expr c e)), c.found)
  | .return_ _ (some e) => do
    let (run, v, found) ← worked c e
    return (run ++ [.return_ (some v)], found)
  | .return_ _ none => return ([.return_ none], c.found)
  | .assign l op target e => do
    let ss ← assigned c l.id op target e.id (← expr c e)
    return (ss, behindAll c.found ss)
  | .if_ l bs last => do
    let (binds, found) ← findings c l.id (← asksEach c bs)
    let (ss, found) ← ifs (fun c => match last with
      | some (.mk _ b) => block c b
      | none => pure ([], c.found)) { c with found := found ++ c.found } bs
    return (binds ++ ss, found)
  | .while_ _ e b => do
    let known ← known e.id
    -- Each round has locals of its own for what it finds.
    let (binds, found) ← findings c e.id (← asksOf c e)
    let (w, cond) ← tried { c with found := found ++ c.found } e
    let (body, _) ← block { c with found := w.yes } b
    let body := if known == some false then [] else body
    let loop : Stm := if w.code.isEmpty then .while_ cond known body
      else .while_ (bool true) (some true) (binds ++ w.code ++ [.if_ cond known body (if known == some true then [] else [.break_])])
    return ([loop], behindAll c.found [loop])
  | .break_ _ => return ([.break_], c.found)
  | .continue_ _ => return ([.continue_], c.found)
  | .pass _ | .annotation _ => return ([], c.found)
  | .for_ l .. => noCode "`for`" (c.at_ l.id)
  | .match_ l .. => noCode "`match`" (c.at_ l.id)
  | .assert l .. => noCode "`assert`" (c.at_ l.id)
  | .breakpoint l => noCode "`breakpoint`" (c.at_ l.id)
  | .var l none .. | .const l none .. | .skipped l | .hole l _ => lost c l.id

/-- Each condition is evaluated only where none before it has held. `last` runs if none does. -/
def ifs (last : At → Making (List Stm × List Found)) (c : At) : List IfBranch → Making (List Stm × List Found)
  | [] => last c
  | .mk _ e b :: bs => do
    let known ← known e.id
    let (w, cond) ← tried c e
    let (yes, onYes) ← block { c with found := w.yes } b
    let (no, onNo) ← ifs last { c with found := w.no } bs
    let yes := if known == some false then [] else yes
    let no := if known == some true then [] else no
    let found := match known == some false || leavesIn yes, known == some true || leavesIn no with
      | true, false => onNo
      | false, true => onYes
      | _, _ => met onYes onNo
    return (w.code ++ [.if_ cond known yes no], found)

/-- What it declares ends with it. -/
def block (c : At) : Syntax.Block → Making (List Stm × List Found)
  | .present _ ss => do
    let (ss, found) ← stmts c ss
    return (ss, found.drop (found.length - c.found.length))
  | .missing l => lost c l.id

def stmts (c : At) : List Stmt → Making (List Stm × List Found)
  | [] => return ([], c.found)
  | s :: ss => do
    let (now, found) ← stmt c s
    let later ← match s with
      | .var l (some _) _ _ none => laterAt c l.id
      | _ => pure none
    let (rest, last) ← stmts { c with found, late := later.toList ++ c.late } ss
    return if leavesIn now then (now, last) else (now ++ rest, last)

end

mutual

def Stm.holds : Stm → Bool
  | .run e | .bind _ e | .set _ e | .return_ (some e) => Exp.holds e
  | .store _ x e => Cell.holds x && Exp.holds e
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
def code (c : At) (d : DeclId) (e : Front.Decl) (at_ : Out.Place) : (r : CoreK.Role) → r.Tree → Making Code
  | .annotation _, _ => noCode "an annotation" at_
  -- Whoever reads a constant has its value, and nothing runs for it.
  | .init, t => do
    if e.kind matches .const then return .block .void []
    ofClass
    if e.kind != .var then noCode "a field of a struct or a case of an enum" at_
    return .value (← taken c t.id (← expr c t))
  | .func, t => do
    ofClass
    if e.async then noCode "an async function" at_
    return .block (← partType d .result).ty (← block c t).1
  | .getter, t => do
    ofClass
    return .block (← partType d .value).ty (← block c t).1
  -- The new value is its one local at first.
  | .setter, (_, t) => do
    ofClass
    return .block .void (← block c t).1
  -- The parameters before it are its locals (`Check.earlier`).
  | .default _, t => do
    ofClass
    return .value (← taken c t.id (← expr c t))
where
  ofClass : Judge St Unit := do
    let .cls (.script _) _ := c.view | noCode "code outside a class" at_
    if !c.Δ.isEmpty then noCode "code with type parameters" at_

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
def body (v : DeclView) (b : BodyId) (source : b.role.Tree) (classes : Option Classes) : Except Refused Body :=
  let at_ := declPlace v b.owner
  match v.decl? b.owner, (scopeEnv (σ := Unit) b.owner).run v () with
  | none, _ => .error { diags := [⟨.internal "no declaration has this body", .code at_, []⟩] }
  | _, (.error r, ds) => .error (if ds.any (·.isError) then { diags := ds } else unmade v at_ r [] ds)
  | some e, (.ok Δ, ds) =>
    let c := Cx.ofBody v b Δ
    let (t, s) := runIn c v b e source
    -- Only names written in the source can be ambiguous. Named accessors supply their own receiver.
    let shared := classes.elim [] fun cs => ambiguous v cs b source s
    let said := ds ++ bodyReports.once false s.reports.reverse ++ shared
    if said.any (·.isError) then .error { diags := said } else
    let make : Judge St (Code × Array Var) := do (code { toCx := c } b.owner e at_ b.role t).run (← locals)
    let (made, ds) := make.run v s
    -- What a new object lacks is the one error of the source that is only found here (`Selected.created`).
    let (wrong, ds) := (Judge.firsts ds).partition (·.issue matches .missingFields _)
    let said := wrong ++ said
    match made, ds with
    | .ok (code, vars), [] =>
      if !wrong.isEmpty then .error { diags := said }
      else if Code.holds code then .ok { id := b, vars := vars.toList, code, uses := Uses.ofBody v b t s, said }
      else .error (unmade v at_ (.internal at_) [] said)
    | .ok _, ds => .error (unmade v at_ (.internal at_) ds said)
    | .error r, ds => .error (unmade v at_ r ds said)

end Front.Check.Program
