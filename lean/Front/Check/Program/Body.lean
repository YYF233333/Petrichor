module

public import Front.Check.Program.Body.Match
public import Front.Check.Program.Project.Statics
public import Front.Check.Program.Uses

public section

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
def asked (e : Expr) (at_ : UInt32) : Judge St (Option (LocalId × Ty)) := do
  let rec name : Expr → Option UInt32
    | .paren _ e => name e
    | .name l _ => some l.id
    | _ => none
  let some n := name e | return none
  let .local x ← look (.thing n) | return none
  let t := (← look (.type at_)).ty
  let (sure, _) ← tested c at_ (← look (.type e.id)).ty
  return if sure then none else some (x, t)

mutual

/-- What the condition `e` asks so, in parts that decide it. -/
def asksOf : Expr → Judge St (List (LocalId × Ty))
  | .paren _ e | .unary _ .not e => asksOf e
  | .binary _ first rest => match rest with
    | (.and, _) :: _ | (.or, _) :: _ => do return (← asksOf first) ++ (← asksIn rest)
    | _ => return []
  | .typeTest _ _ e t => do return (← asked c e (Front.Written.ofType t).at_).toList
  | .postfix _ (.name _ Front.Word.is_instance_of) [.call _ [.value e, .value t]] => do
    if ← instanceType t.id then return (← asked c e t.id).toList else return []
  | _ => return []

def asksIn : List (SyntaxKinds.BinaryOp × Expr) → Judge St (List (LocalId × Ty))
  | [] => return []
  | (_, e) :: es => do return (← asksOf e) ++ (← asksIn es)

end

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
    let code := if leavesIn w.code then w.code else w.code ++ [.set r (.pick (.var r (.builtin .bool)) (bool false) (bool true) (.builtin .bool))]
    return { code, yes := w.no, no := w.yes }
  | .binary l first rest => do
    match rest with
    | (.and, _) :: _ => decidedAll r c true first.id (← decided r c first) rest
    | (.or, _) :: _ => decidedAll r c false first.id (← decided r c first) rest
    | _ => plain (.binary l first rest)
  | test@(.typeTest l negated e t) => check test l.id negated e (Front.Written.ofType t).at_
  | test@(.postfix l (.name _ Front.Word.is_instance_of) [.call _ [.value e, .value t]]) => do
    if ← instanceType t.id then check test l.id false e t.id else plain test
  | e => plain e
where
  check (test : Expr) (n : UInt32) (negated : Bool) (e : Expr) (at_ : UInt32) : Making Ways := do
    let kept : Option Found := match ← asked c e at_ with
      | some (x, t) => c.found.find? fun f => f.x == x && f.type == t
      | none => none
    let some f := kept | plain test
    let x ← taken c e.id (← expr c e)
    let (sure, ours) ← tested c at_ x.type
    let some v := castOf (c.at_ n) sure ours f.type x | lost c n
    let told (holds : Bool) : List Found := c.found.map fun g => if g.kept == f.kept then { g with holds } else g
    return { code := [.set f.kept v, .set r (isThere (c.at_ n) f.type (!negated) (.var f.kept (.option f.type)))]
             yes := told !negated, no := told negated }
  plain (e : Expr) : Making Ways := do
    return { code := [.set r (← condition c (← expr c e))], yes := c.found, no := c.found }

/-- The other operands of `and` or `or`, each only where those before it, the last one at the node `n`, leave the answer open. -/
def decidedAll (r : VarId) (c : At) (and_ : Bool) (n : UInt32) (w : Ways) : List (SyntaxKinds.BinaryOp × Expr) → Making Ways
  | [] => return w
  | (_, e) :: rest => do
    let known ← known n
    let x ← decided r { c with found := if and_ then w.yes else w.no } e
    let on : Exp := .var r (.builtin .bool)
    let code := if leavesIn w.code || known == some !and_ then w.code
      else if known == some and_ then w.code ++ x.code
      else w.code ++ [if and_ then .if_ on none x.code [] else .if_ on none [] x.code]
    decidedAll r c and_ e.id (if and_ then { code, yes := x.yes, no := if leavesIn x.code then w.no else met w.no x.no }
      else { code, yes := if leavesIn x.code then w.yes else met w.yes x.yes, no := x.no }) rest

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
  match ds.findIdx? fun d => d.node == n && (d.kind matches .var | .const | .loop) with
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
  return if ← look (.late x) then some x else none

/-- What each condition of an `if` asks. All of it is declared before the first one, as what one of them finds can hold behind
the whole: `if not (x is T): return`. -/
def asksEach : List IfBranch → Judge St (List (LocalId × Ty))
  | [] => return []
  | .mk _ e _ :: bs => do return (← asksOf c e) ++ (← asksEach bs)

def assertion (n : UInt32) (e : Expr) (message : Option Expr) : Making (List Stm) := do
  let (binds, views) ← findings { c with found := [] } n (← asksOf c e)
  let r ← fresh (.builtin .bool)
  let w ← decided r { c with found := views ++ c.found } e
  let cond := Exp.var r (.builtin .bool)
  let empty := Exp.const (.builtin .string) (.string "")
  let text ← match message with
    | none => pure empty
    | some m => do
      let no := { c with found := w.no }
      pure (.pick cond empty (← taken no m.id (← expr no m)) (.builtin .string))
  let check : Form [.builtin .bool, .builtin .string] .void :=
    .case (.arg 0) .bool (.raiseWith "AssertFailed" (.arg 1) (.cons .unit .nil))
  if !c.debug then return []
  return [.block (binds ++ [.bind r (bool false)] ++ w.code ++ [.run (.op (c.at_ n) { form := check } [cond, text])])]

end

/-- A guard's slot ends with its branch. Transfer a view of an outer
local only when all fallthrough paths establish it. -/
def matching (c : At) (n : UInt32) (x : VarId) (subject : Exp)
    (bs : List (MatchArm Stm × List Found)) : Making (List Stm × List Found) := do
  let falls (a : MatchArm Stm) := !a.off && !a.guardLeaves && !leavesIn a.body
  let paths := (bs.filter (falls ·.1)).map (·.2) ++ (if bs.any (·.1.full) then [] else [c.found])
  let view (fs : List Found) (f : Found) := fs.find? fun g => g.x == f.x && g.type == f.type && g.holds
  let localNames := bs.flatMap fun (a, _) => a.trials.flatMap candidates
  let common := (paths.headD c.found).filter fun f =>
    f.holds && !localNames.contains f.x && paths.all fun fs => (view fs f).isSome
  let (binds, added) ← findings c n (common.map fun f => (f.x, f.type))
  let found := (added ++ c.found).map fun f => { f with holds := (view common f).isSome }
  let transfer (fs : List Found) : List Stm := found.filterMap fun f => do
    guard f.holds
    let g ← view fs f
    guard (g.kept != f.kept)
    return .set f.kept (.var g.kept (.option g.type))
  let arms := bs.map fun (a, fs) => if falls a then { a with body := a.body ++ transfer fs } else a
  return (binds ++ [.match_ x subject arms], found)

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
    let some v := defaultOf c.classes (c.at_ l.id) t.ty | noCode "a variable without a written value of this type" (c.at_ l.id)
    return (← declared c l.id v, c.found)
  | .const l (some _) _ _ e => do
    -- Another name for a type has no value (§2.3.7).
    let x ← localAt c l.id
    if (← look (.alias x)).isSome then return ([], c.found)
    let t := (← look (.declared x)).ty
    let .is v ← look (.constant x) | lost c l.id
    if let some value := inlineConstant? (c.at_ l.id) t v then return ([.bind x value], c.found)
    let init ← taken c e.id (← expr { c with inConst := true } e)
    return (← declared c l.id (constantInit (c.at_ l.id) v init), c.found)
  | .return_ _ (some e) => do
    let (run, v, found) ← worked c e
    return (run ++ (if v.type == .void then [.run v, .return_ none] else [.return_ (some v)]), found)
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
    if leavesIn w.code then return (binds ++ w.code, c.found)
    let body := if known == some false then [] else body
    let loop : Stm := if w.code.isEmpty then .while_ cond known body
      else .while_ (bool true) (some true) (binds ++ w.code ++ [.if_ cond known body (if known == some true then [] else [.break_])])
    return ([loop], behindAll c.found [loop])
  | .break_ _ => return ([.break_], c.found)
  | .continue_ _ => return ([.continue_], c.found)
  | .pass _ | .annotation _ => return ([], c.found)
  | .for_ l _ _ e b => do
    let x ← localAt c l.id
    let (ss, _) ← block c b
    let loop ← Iterate.loop c l.id x e ss
    return ([loop], behindAll c.found [loop])
  | .match_ l e (.present _ bs) => do
    let (run, v, found) ← worked c e
    let x ← fresh v.type
    let inner := { c with found }
    let (ss, after) ← matching inner l.id x v (← matchArms inner (.var x v.type) bs)
    return (run ++ ss, after)
  | .match_ l _ (.missing _) => lost c l.id
  | .assert l e m => do return (← assertion c l.id e m, c.found)
  | .breakpoint l => noCode "`breakpoint`" (c.at_ l.id)
  | .var l none .. | .const l none .. | .skipped l | .hole l _ => lost c l.id

def matchArms (c : At) (v : Exp) : List MatchBranch → Making (List (MatchArm Stm × List Found))
  | [] => return []
  | .mk l ps guard b :: bs => do
    let trials ← Match.trials c v ps
    let full := (← known l.id) == some true
    let arm : MatchArm Stm := { trials, full, body := [] }
    let (arm, onYes) ← match guard with
      | none => pure (arm, c.found)
      | some e => do
        let (binds, views) ← findings { c with found := [] } l.id (← asksOf c e)
        let (w, cond) ← tried { c with found := views ++ c.found } e
        pure ({ arm with setup := binds ++ w.code, guard := some (cond, ← known e.id), views := views.reverse.map (·.kept) }, w.yes)
    let (body, after) ← block { c with found := onYes } b
    let rest ← matchArms c v bs
    return ({ arm with body := if arm.off || arm.guardLeaves then [] else body }, after) :: (if full then [] else rest)

/-- Each condition is evaluated only where none before it has held. `last` runs if none does. -/
def ifs (last : At → Making (List Stm × List Found)) (c : At) : List IfBranch → Making (List Stm × List Found)
  | [] => last c
  | .mk _ e b :: bs => do
    let known ← known e.id
    let (w, cond) ← tried c e
    let (yes, onYes) ← block { c with found := w.yes } b
    let (no, onNo) ← ifs last { c with found := w.no } bs
    if leavesIn w.code then return (w.code, c.found)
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
  | .scope head body => head.all (Exp.holds ·.2) && holdsEach body
  | .if_ e _ a b => e.type == .builtin .bool && Exp.holds e && holdsEach a && holdsEach b
  | .while_ e _ b => e.type == .builtin .bool && Exp.holds e && holdsEach b
  | .match_ _ e bs => Exp.holds e && holdsArms bs
  | .break_ | .continue_ | .return_ none => true

def holdsArms : List (MatchArm Stm) → Bool
  | [] => true
  | a :: as =>
    a.trials.all Match.holds && a.guard.all (fun (e, _) => e.type == .builtin .bool && Exp.holds e) &&
      holdsEach a.setup && holdsEach a.body && holdsArms as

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
  | .init, t => do
    if e.kind == .case then return .block .void []
    if e.kind == .const then
      let some (owner, .field { first := .loaded, .. } true) := c.classes.bind (·.items.get? d)
        | return .block .void []
      let init ← taken c t.id (← expr { c with inConst := true } t)
      let ownerArgs := match c.view with | .cls _ args => args.map TyN.ty | _ => []
      let .value v ← (Judge.item (.const d) : Judge St ConstAns) | lost c t.id
      return .value (.shared at_ { owner, decl := d, ownerArgs } (constantInit at_ v init))
    if e.kind != .field then ofClass
    return .value (← taken c t.id (← expr c t))
  | .func, t => do
    ofClass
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
    unless c.view matches .cls (.script _) _ | .struct_ .. do noCode "code outside a class or struct" at_

/-- The locals as the checker numbers them. -/
def locals : Judge St (Array Var) := do
  let mut vars := #[]
  for d in (← look .locals).toList do
    let x := vars.size
    let type ← if (← look (.alias x)).isSome then pure (TyN.void : Ty) else (·.ty) <$> look (.declared x)
    vars := vars.push { name := ← Judge.fact (.text d.name), type }
  return vars

def selected (c : At) (b : BodyId) (e : Front.Decl) (at_ : Out.Place) (t : b.role.Tree) :
    Judge St (Code × Array Var × List Closure) := do
  let v ← Judge.walk (fun v => .ok v)
  let run (call : Choice.Candidate) : Option Op :=
    (instantiated c (fun t => Types.has v.hier c.Δ .default t) call).map ({ · with method := true })
  let nested ← Judge.look fun s : St => .ok <| s.slots.toList.zipIdx.filterMap fun (slot, n) =>
    let entry : Option (LambdaScope ⊕ Forward) := match slot.nested, slot.found with
      | some (.lambda scope), _ => some (.inl scope)
      | some (.bind plan), _ => some (.inr (.bind plan))
      | none, .ok (some { type, source := .method which calls, .. }) =>
        some (.inr (.method type which (calls.map fun call =>
          { wants := call.wants, gives := call.gives, form := call.form, method := true })))
      | none, .ok (some { type, source := .operation kept _ calls, .. }) => some (.inr (.operation type kept (calls.filterMap run)))
      | none, .ok (some { type, source := .structMethod on fn, .. }) => some (.inr (.structMethod type on fn))
      | none, .ok (some { type, source := .maker d args sig, .. }) => some (.inr (.maker type d args sig))
      | none, _ => none
    entry.map (UInt32.ofNat n, ·)
  let lambdas := nested.filterMap fun | (n, .inl scope) => some (n, scope) | _ => none
  let forwards := nested.filterMap fun | (n, .inr forward) => some (n, forward) | _ => none
  let (heads, bound) ← if nested.isEmpty then pure ([], []) else do
    let cls ← match c.view with
      | .cls (.script d) _ | .struct_ d _ => pure d
      | _ => noCode "a callback outside a class or struct" at_
    let some x := e.name | noCode "a callback outside a named declaration" at_
    let some name := nameIn (← Judge.fact (.text x)) b.role | noCode "a callback in an annotation" at_
    pure (← lambdaHeads c.toCx cls name lambdas, ← forwardEntries c.toCx cls name forwards)
  let c := { c with closures := heads ++ bound.map fun (n, f) => (n, f.head) }
  let (main, vars) ← (code c b.owner e at_ b.role t).run (← locals)
  let closures ← (heads.zip lambdas).mapM fun ((n, h), (_, scope)) => do
    let inside := { c with toCx := c.ofLambda scope.body (h.type matches .func true ..) }
    let make : Judge St ((List (List Stm) × List Stm) × Array Var) := do
      let go : Making (List (List Stm) × List Stm) := do
        let mut defaults := []
        for (x, d) in h.params.zip scope.defaults do
          if let some e := d then
            let (run, v, _) ← worked inside e
            let init := if run.isEmpty then [.bind x v] else [.bind x (bool false), .block (run ++ [.set x v])]
            defaults := defaults ++ [init]
        let (ss, _) ← block inside scope.body
        return (defaults, ss)
      go.run (← locals)
    let ((defaults, ss), vs) ← (⟨fun v s => make.run v { s with locals := scope.locals }⟩ : Judge St _)
    let opt := h.sig.opt
    let result := h.sig.ret
    unless defaults.length == opt.length do lost c n
    let emptyRest : List Stm := match h.sig.rest, h.params.getLast? with
      | some w, some rx =>
        let rxTy := (vs[rx]?.map (·.type)).getD (.array w)
        if rxTy == .builtin .bareArray then
          let form : Check.Form [] (.builtin .bareArray) :=
            Builtin.of1 (Library.container_bare (.array .variant) (.builtin .bareArray)) (.row (Library.array_new .variant) .nil)
          [.bind rx (.op at_ { form } [])]
        else
          let form : Check.Form [] (.array w) := .row (Library.array_new w) .nil
          [.bind rx (.op at_ { form } [])]
      | _, _ => []
    let bodies := if opt.isEmpty then [ss]
      else (List.range (opt.length + 1)).map fun j =>
        if j < opt.length then (defaults.drop j).flatten ++ emptyRest ++ ss else ss
    unless bodies.all fun body => Code.holds (.block result body) do lost c n
    return ({ head := h, vars := vs.toList, bodies } : Closure)
  return (main, vars, closures ++ bound.map (·.2))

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

def constantDefault (v : DeclView) (c : Cx) (s : St) : (r : CoreK.Role) → r.Tree → Bool
  | .default _, t => (((Constant.worth c t).run v s).1 matches .ok (.is _))
  | _, _ => false

end Selected

open Selected in
/-- What the body `b` does, or why there is no code for it: the errors in it, or what the compiler does not
support. Either way it has all that the check has said and that is no error. -/
def body (v : DeclView) (b : BodyId) (checked : Inspection b) (classes : Option Classes) (debug : Bool) : Except Refused BodyResult :=
  let at_ := declPlace v b.owner
  match checked with
  | .missing => .error { diags := [⟨.internal "no declaration has this body", .code at_, []⟩] }
  | .blocked r ds => .error (if ds.any (·.isError) then { diags := ds } else unmade v at_ r [] ds)
  | .ready e c source t s ds =>
    -- Only names written in the source can be ambiguous. Named accessors supply their own receiver.
    let shared := classes.elim [] fun cs => ambiguous v cs b source s
    let said := ds ++ shared
    if said.any (·.isError) then .error { diags := said } else
    let (made, ds) := (selected { toCx := c, classes, debug } b e at_ t).run v s
    -- What a new object lacks is the one error of the source that is only found here (`Selected.created`).
    let (wrong, ds) := (Judge.firsts ds).partition (·.issue matches .missingFields _)
    let said := wrong ++ said
    match made, ds with
    | .ok (code, vars, closures), [] =>
      if !wrong.isEmpty then .error { diags := said }
      else if Code.holds code then .ok {
        id := b, vars := vars.toList, code, closures, constantDefault := constantDefault v c s b.role t
        uses := Uses.ofBody v b t s, said }
      else .error (unmade v at_ (.internal at_) [] said)
    | .ok _, ds => .error (unmade v at_ (.internal at_) ds said)
    | .error r, ds => .error (unmade v at_ r ds said)

end Front.Check.Program
