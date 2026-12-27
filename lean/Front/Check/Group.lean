module

public import Front.Input

public section

/-
Parentheses in front of links (§1.4.2): they only group, so `(a.m)(x)` is `a.m(x)`, `(Item).new()` is `Item.new()` and
`(v).x = 3` is `v.x = 3` (§3.5.5).

What a name means depends on the links behind it, so whoever looks at a chain would have to look through the
parentheses in it. `grouped` puts each chain together before anybody does. A tree that it gives has none in front of a
link but around `super`, which stands only in `super(...)` and `super.m(...)`: what is written otherwise keeps the form
that is refused. The nodes keep their numbers, so each place stays what it is.

Parentheses around an entire value pattern still distinguish it from a constructor (§1.6).
-/

namespace Syntax

/-- What stands in the parentheses `e`, if it does in any. -/
def Expr.bare : Expr → Expr
  | .paren l e => match e.bare with
    | .super _ => .paren l e
    | e => e
  | e => e

/-- `ls` behind `e`, as the node `l`. `is_instance_of(x, T)` is a form of its own, whose `T` is no value, and the links
behind it are links of what it gives. -/
def Expr.linked (l : Loc) (e : Expr) (ls : List Link) : Expr :=
  match e with
  | .postfix _ (.super _) _ | .postfix _ (.name _ Front.Word.is_instance_of) _ => .postfix l e ls
  | .postfix _ b ms => .postfix l b (ms ++ ls)
  | e => .postfix l e ls

/-! ## A constructor pattern read as a call (§1.6.3)

Only name resolution can distinguish a constructor from an ordinary call.
Reuse the nodes of the path and the argument list for the expression and
its last link. A binding, a wildcard or `..` has no expression reading. -/

mutual
def Pattern.asExpr : Pattern → Option Expr
  | .value _ e => some e
  | .constructor _ _ _ e => e
  | .array l ps none => Expr.array l <$> asElements ps
  | .dict l es none => Expr.dict l <$> asEntries es
  | _ => none

def asElements : List Pattern → Option (List Expr)
  | [] => some []
  | p :: ps => return (← p.asExpr) :: (← asElements ps)

def asEntries : List DictPatternEntry → Option (List DictEntry)
  | [] => some []
  | .entry l k (some p) :: es => return .entry l k (← p.asExpr) :: (← asEntries es)
  | _ => none
end

def asCall (path : TypePath) (args : Loc) (parts : List ConstructorPart) : Option Expr := do
  let .mk l (.mk b x []) ms none := path | none
  let fields ← ms.mapM fun
    | .mk s y [] => some (Link.member s (some ⟨y, s.first⟩))
    | _ => none
  let values ← parts.mapM fun
    | .pattern p => Arg.value <$> p.asExpr
    | .field k y p => Arg.named k y <$> p.asExpr
  return .postfix l (.name b x) (fields ++ [.call args values])

mutual

def Expr.grouped : Expr → Expr
  | .array l es => .array l (groupedAll es)
  | .dict l es => .dict l (groupedEntries es)
  | .paren l e => .paren l e.grouped
  | .lambda l async name ps ret b => .lambda l async name (groupedParams ps) ret (groupedBlock b)
  | .postfix l e ls => .linked l e.grouped.bare (groupedLinks ls)
  | .binary l e es => .binary l e.grouped (groupedOperands es)
  | .unary l op e => .unary l op e.grouped
  | .await l e => .await l e.grouped
  | .cast l e t => .cast l e.grouped t
  | .typeTest l negated e t => .typeTest l negated e.grouped t
  | .ternary l bs e => .ternary l (groupedArms bs) e.grouped
  | .name l x => .name l x
  | .super l => .super l
  | .self l => .self l
  | .literal l v => .literal l v
  | .getNode l p => .getNode l p
  | .type l t => .type l t
  | .hole l why => .hole l why

def groupedAll : List Expr → List Expr
  | [] => []
  | e :: es => e.grouped :: groupedAll es

def groupedEntries : List DictEntry → List DictEntry
  | [] => []
  | .entry l k v :: es => .entry l k.grouped v.grouped :: groupedEntries es
  | .named l k v :: es => .named l k v.grouped :: groupedEntries es
  | .missing l :: es => .missing l :: groupedEntries es

def groupedLinks : List Link → List Link
  | [] => []
  | .call l as :: ls => .call l (groupedArgs as) :: groupedLinks ls
  | .subscript l e :: ls => .subscript l e.grouped :: groupedLinks ls
  | .member l x :: ls => .member l x :: groupedLinks ls
  | .typeArgs l ts :: ls => .typeArgs l ts :: groupedLinks ls
  | .try_ l :: ls => .try_ l :: groupedLinks ls

def groupedArgs : List Arg → List Arg
  | [] => []
  | .value e :: as => .value e.grouped :: groupedArgs as
  | .named l x e :: as => .named l x e.grouped :: groupedArgs as

def groupedOperands : List (SyntaxKinds.BinaryOp × Expr) → List (SyntaxKinds.BinaryOp × Expr)
  | [] => []
  | (op, e) :: es => (op, e.grouped) :: groupedOperands es

def groupedArms : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (v, c) :: bs => (v.grouped, c.grouped) :: groupedArms bs

def groupedParams : Part (List Param) → Part (List Param)
  | .present l ps => .present l (groupedDefaults ps)
  | .missing l => .missing l

def groupedDefaults : List Param → List Param
  | [] => []
  | .mk l rest x t inferred elided (some e) :: ps => .mk l rest x t inferred elided (some e.grouped) :: groupedDefaults ps
  | .mk l rest x t inferred elided none :: ps => .mk l rest x t inferred elided none :: groupedDefaults ps

def Stmt.grouped : Stmt → Stmt
  | .var l x t inferred (some e) => .var l x t inferred (some e.grouped)
  | .var l x t inferred none => .var l x t inferred none
  | .const l x t inferred e => .const l x t inferred e.grouped
  | .expr l e => .expr l e.grouped
  | .assign l op target e => .assign l op target.grouped e.grouped
  | .if_ l bs (some (.mk k b)) => .if_ l (groupedIfs bs) (some (.mk k (groupedBlock b)))
  | .if_ l bs none => .if_ l (groupedIfs bs) none
  | .while_ l e b => .while_ l e.grouped (groupedBlock b)
  | .for_ l x t e b => .for_ l x t e.grouped (groupedBlock b)
  | .match_ l e (.present k bs) => .match_ l e.grouped (.present k (groupedMatches bs))
  | .match_ l e (.missing k) => .match_ l e.grouped (.missing k)
  | .return_ l (some e) => .return_ l (some e.grouped)
  | .return_ l none => .return_ l none
  | .assert l e (some m) => .assert l e.grouped (some m.grouped)
  | .assert l e none => .assert l e.grouped none
  | .pass l => .pass l
  | .break_ l => .break_ l
  | .continue_ l => .continue_ l
  | .breakpoint l => .breakpoint l
  | .annotation a => .annotation a
  | .skipped l => .skipped l
  | .hole l why => .hole l why

def groupedBlock : Part (List Stmt) → Part (List Stmt)
  | .present l ss => .present l (groupedStmts ss)
  | .missing l => .missing l

def groupedStmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.grouped :: groupedStmts ss

def groupedIfs : List IfBranch → List IfBranch
  | [] => []
  | .mk l e b :: bs => .mk l e.grouped (groupedBlock b) :: groupedIfs bs

def Pattern.grouped : Pattern → Pattern
  | .value l e => .value l e.grouped
  | .array l ps r => .array l (groupedPatterns ps) r
  | .dict l es r => .dict l (groupedKeys es) r
  | .constructor l t (.present k (ps, r)) _ =>
    let parts := groupedParts ps
    .constructor l t (.present k (parts, r)) (if r.isSome then none else asCall t k parts)
  | p => p

def groupedPatterns : List Pattern → List Pattern
  | [] => []
  | p :: ps => p.grouped :: groupedPatterns ps

def groupedKeys : List DictPatternEntry → List DictPatternEntry
  | [] => []
  | .entry l k (some p) :: es => .entry l k.grouped (some p.grouped) :: groupedKeys es
  | .entry l k none :: es => .entry l k.grouped none :: groupedKeys es
  | .missing l :: es => .missing l :: groupedKeys es

def groupedParts : List ConstructorPart → List ConstructorPart
  | [] => []
  | .pattern p :: ps => .pattern p.grouped :: groupedParts ps
  | .field l x p :: ps => .field l x p.grouped :: groupedParts ps

def groupedList : Part (List Pattern) → Part (List Pattern)
  | .present l ps => .present l (groupedPatterns ps)
  | .missing l => .missing l

def groupedMatches : List MatchBranch → List MatchBranch
  | [] => []
  | .mk l ps (some g) b :: bs => .mk l (groupedList ps) (some g.grouped) (groupedBlock b) :: groupedMatches bs
  | .mk l ps none b :: bs => .mk l (groupedList ps) none (groupedBlock b) :: groupedMatches bs

end

/-- The code of a body. The arguments of an annotation have rules of their own (`Front.Check.Decl.Arguments`). -/
def _root_.CoreK.Role.grouped : (r : CoreK.Role) → r.Tree → r.Tree
  | .func, b | .getter, b => groupedBlock b
  | .setter, (ps, b) => (groupedParams ps, groupedBlock b)
  | .init, e | .default _, e => e.grouped
  | .annotation _, a => a

end Syntax
