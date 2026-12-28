module

public import Front.Syntax

public section

/- Names used as expressions in a lambda, including its defaults and nested bodies.
The checker looks for references to the lambda's own name. -/

namespace Syntax

namespace Mention

/-! Each function puts what it finds before `k`. -/

mutual

def expr : Expr → List Types.NameId → List Types.NameId
  | .name _ x, k => x :: k
  | .super _, k | .self _, k | .getNode .., k => k
  | .literal .., k | .type .., k | .hole .., k => k
  | .array _ es, k => exprs es k
  | .dict _ es, k => entries es k
  | .paren _ e, k | .unary _ _ e, k | .await _ e, k | .cast _ e _, k | .typeTest _ _ e _, k => expr e k
  | .lambda _ _ _ ps _ b, k => params ps (block b k)
  | .postfix _ e ls, k => expr e (links ls k)
  | .binary _ e es, k => expr e (operands es k)
  | .ternary _ bs e, k => arms bs (expr e k)

def exprs : List Expr → List Types.NameId → List Types.NameId
  | [], k => k
  | e :: es, k => expr e (exprs es k)

def entries : List DictEntry → List Types.NameId → List Types.NameId
  | [], k => k
  | .entry _ a b :: es, k => expr a (expr b (entries es k))
  | .named _ _ b :: es, k => expr b (entries es k)
  | .missing _ :: es, k => entries es k

def links : List Link → List Types.NameId → List Types.NameId
  | [], k => k
  | .member .. :: ls, k => links ls k
  | .call _ as :: ls, k => args as (links ls k)
  | .subscript _ e :: ls, k => expr e (links ls k)
  | .typeArgs .. :: ls, k | .try_ _ :: ls, k => links ls k

def args : List Arg → List Types.NameId → List Types.NameId
  | [], k => k
  | .value e :: as, k | .named _ _ e :: as, k => expr e (args as k)

def operands : List (SyntaxKinds.BinaryOp × Expr) → List Types.NameId → List Types.NameId
  | [], k => k
  | (_, e) :: es, k => expr e (operands es k)

def arms : List (Expr × Expr) → List Types.NameId → List Types.NameId
  | [], k => k
  | (v, c) :: bs, k => expr v (expr c (arms bs k))

def params : Part (List Param) → List Types.NameId → List Types.NameId
  | .present _ ps, k => defaults ps k
  | .missing _, k => k

def defaults : List Param → List Types.NameId → List Types.NameId
  | [], k => k
  | .mk _ _ _ _ _ _ (some e) :: ps, k => expr e (defaults ps k)
  | .mk _ _ _ _ _ _ none :: ps, k => defaults ps k

def pattern : Pattern → List Types.NameId → List Types.NameId
  | .value _ e, k => expr e k
  | .array _ ps _, k => patterns ps k
  | .dict _ es _, k => keys es k
  | .constructor _ _ _ (some e), k => expr e k
  | .constructor _ _ (.present _ (ps, _)) none, k => parts ps k
  | .wildcard _, k | .bind .., k | .constructor _ _ (.missing _) none, k | .hole .., k => k

def patterns : List Pattern → List Types.NameId → List Types.NameId
  | [], k => k
  | p :: ps, k => pattern p (patterns ps k)

def keys : List DictPatternEntry → List Types.NameId → List Types.NameId
  | [], k => k
  | .entry _ e (some p) :: es, k => expr e (pattern p (keys es k))
  | .entry _ e none :: es, k => expr e (keys es k)
  | .missing _ :: es, k => keys es k

def parts : List ConstructorPart → List Types.NameId → List Types.NameId
  | [], k => k
  | .pattern p :: ps, k | .field _ _ p :: ps, k => pattern p (parts ps k)

def stmt : Stmt → List Types.NameId → List Types.NameId
  | .var _ _ _ _ (some e), k | .const _ _ _ _ e, k | .expr _ e, k | .return_ _ (some e), k => expr e k
  | .assign _ _ t e, k => expr t (expr e k)
  | .if_ _ bs (some (.mk _ b)), k => ifs bs (block b k)
  | .if_ _ bs none, k => ifs bs k
  | .while_ _ e b, k | .for_ _ _ _ e b, k => expr e (block b k)
  | .match_ _ e (.present _ bs), k => expr e (matches_ bs k)
  | .match_ _ e (.missing _), k => expr e k
  | .assert _ e (some m), k => expr e (expr m k)
  | .assert _ e none, k => expr e k
  | .var _ _ _ _ none, k | .return_ _ none, k | .pass _, k | .break_ _, k | .continue_ _, k | .breakpoint _, k
  | .annotation _, k | .skipped _, k | .hole .., k => k

def block : Part (List Stmt) → List Types.NameId → List Types.NameId
  | .present _ ss, k => stmts ss k
  | .missing _, k => k

def stmts : List Stmt → List Types.NameId → List Types.NameId
  | [], k => k
  | s :: ss, k => stmt s (stmts ss k)

def ifs : List IfBranch → List Types.NameId → List Types.NameId
  | [], k => k
  | .mk _ e b :: bs, k => expr e (block b (ifs bs k))

def matches_ : List MatchBranch → List Types.NameId → List Types.NameId
  | [], k => k
  | .mk _ (.present _ ps) (some g) b :: bs, k => patterns ps (expr g (block b (matches_ bs k)))
  | .mk _ (.present _ ps) none b :: bs, k => patterns ps (block b (matches_ bs k))
  | .mk _ (.missing _) (some g) b :: bs, k => expr g (block b (matches_ bs k))
  | .mk _ (.missing _) none b :: bs, k => block b (matches_ bs k)

end

end Mention

def Expr.id : Expr → UInt32
  | .name l _ | .super l | .self l | .literal l _ | .getNode l _ | .array l _ | .dict l _ | .paren l _ | .lambda l .. | .postfix l ..
  | .binary l .. | .unary l .. | .await l _ | .cast l .. | .typeTest l .. | .ternary l .. | .type l _ | .hole l _ => l.id

/-! ## What a function gives -/

/-- A source of a lambda's inferred result: a `return e`, or a `?` (§3.2.2, §3.4.4). -/
inductive Exit where
  | return_ (node value : UInt32)
  | try_ (node : UInt32)

mutual

def Expr.exits : Expr → List Exit
  | .array _ es => exitsExprs es
  | .dict _ es => exitsEntries es
  | .paren _ e | .unary _ _ e | .await _ e | .cast _ e _ | .typeTest _ _ e _ => e.exits
  | .postfix _ e ls => e.exits ++ exitsLinks ls
  | .binary _ e es => e.exits ++ exitsOperands es
  | .ternary _ bs e => exitsArms bs ++ e.exits
  | .lambda .. | .name .. | .super _ | .self _ | .literal .. | .getNode .. | .type .. | .hole .. => []

def exitsExprs : List Expr → List Exit
  | [] => []
  | e :: es => e.exits ++ exitsExprs es

def exitsEntries : List DictEntry → List Exit
  | [] => []
  | .entry _ a b :: es => a.exits ++ b.exits ++ exitsEntries es
  | .named _ _ b :: es => b.exits ++ exitsEntries es
  | .missing _ :: es => exitsEntries es

def exitsLinks : List Link → List Exit
  | [] => []
  | .try_ l :: ls => .try_ l.id :: exitsLinks ls
  | .call _ as :: ls => exitsArgs as ++ exitsLinks ls
  | .subscript _ e :: ls => e.exits ++ exitsLinks ls
  | .member .. :: ls | .typeArgs .. :: ls => exitsLinks ls

def exitsArgs : List Arg → List Exit
  | [] => []
  | .value e :: as | .named _ _ e :: as => e.exits ++ exitsArgs as

def exitsOperands : List (SyntaxKinds.BinaryOp × Expr) → List Exit
  | [] => []
  | (_, e) :: es => e.exits ++ exitsOperands es

def exitsArms : List (Expr × Expr) → List Exit
  | [] => []
  | (v, c) :: bs => v.exits ++ c.exits ++ exitsArms bs

def exitsPattern : Pattern → List Exit
  | .value _ e => e.exits
  | .array _ ps _ => exitsPatterns ps
  | .dict _ es _ => exitsKeys es
  | .constructor _ _ _ (some e) => e.exits
  | .constructor _ _ (.present _ (ps, _)) none => exitsParts ps
  | .wildcard _ | .bind .. | .constructor _ _ (.missing _) none | .hole .. => []

def exitsPatterns : List Pattern → List Exit
  | [] => []
  | p :: ps => exitsPattern p ++ exitsPatterns ps

def exitsKeys : List DictPatternEntry → List Exit
  | [] => []
  | .entry _ e (some p) :: es => e.exits ++ exitsPattern p ++ exitsKeys es
  | .entry _ e none :: es => e.exits ++ exitsKeys es
  | .missing _ :: es => exitsKeys es

def exitsParts : List ConstructorPart → List Exit
  | [] => []
  | .pattern p :: ps | .field _ _ p :: ps => exitsPattern p ++ exitsParts ps

/-- Each `return` with a value and each `?`, excluding nested lambdas. -/
def Stmt.exits : Stmt → List Exit
  | .return_ l (some e) => e.exits ++ [.return_ l.id e.id]
  | .var _ _ _ _ (some e) | .expr _ e => e.exits
  | .assign _ _ t e => t.exits ++ e.exits
  | .if_ _ bs (some (.mk _ b)) => exitsIfs bs ++ exitsBlock b
  | .if_ _ bs none => exitsIfs bs
  | .while_ _ e b | .for_ _ _ _ e b => e.exits ++ exitsBlock b
  | .match_ _ e (.present _ bs) => e.exits ++ exitsMatches bs
  | .match_ _ e (.missing _) => e.exits
  | .return_ _ none | .var _ _ _ _ none | .const .. | .assert .. | .pass _ | .break_ _
  | .continue_ _ | .breakpoint _ | .annotation _ | .skipped _ | .hole .. => []

def exitsBlock : Part (List Stmt) → List Exit
  | .present _ ss => exitsAll ss
  | .missing _ => []

def exitsAll : List Stmt → List Exit
  | [] => []
  | s :: ss => s.exits ++ exitsAll ss

def exitsIfs : List IfBranch → List Exit
  | [] => []
  | .mk _ e b :: bs => e.exits ++ exitsBlock b ++ exitsIfs bs

def exitsMatches : List MatchBranch → List Exit
  | [] => []
  | .mk _ ps g b :: bs =>
    (match ps with | .present _ ps => exitsPatterns ps | .missing _ => []) ++
    (match g with | some g => g.exits | none => []) ++
    exitsBlock b ++ exitsMatches bs

end

/-- What a lambda without a written result takes its result from: its defaults, then its body (§3.2.2). -/
def lambdaExits (ps : Params) (b : Block) : List Exit :=
  let defaults := match ps with
    | .present _ ps => ps.flatMap fun | .mk _ _ _ _ _ _ d => d.elim [] Expr.exits
    | .missing _ => []
  defaults ++ exitsBlock b

end Syntax
