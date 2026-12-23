import Front.Syntax

/-
What code mentions, in the order of the source.

A lambda captures what stands outside it in the order in which it is mentioned first, whether that
is ever reached or not (docs/spec 03 §3.3 point 5), and lets it go the other way round (04 §4.3.1
point 4). So a program can see the order. What a name means, the check of the body tells.
-/

namespace Syntax

inductive Mention where
  /-- The name `x` at the node `n`, with nothing before it. -/
  | name (n : UInt32) (x : Types.NameId)
  /-- The member after a dot. -/
  | member (n : UInt32)
  /-- `self`, `super`, `$Path` and `%Name`. -/
  | self
  | lambda (n : UInt32)
  deriving DecidableEq, Repr

namespace Mention

/-! Each function puts what it finds before `k`. -/

mutual

def expr : Expr → List Mention → List Mention
  | .name l x, k => .name l.id x :: k
  | .super _, k | .self _, k | .getNode .., k => .self :: k
  | .literal .., k | .type .., k | .hole .., k => k
  | .array _ es, k => exprs es k
  | .dict _ es, k => entries es k
  | .paren _ e, k | .unary _ _ e, k | .await _ e, k | .cast _ e _, k | .typeTest _ _ e _, k => expr e k
  | .lambda l _ _ ps _ b, k => .lambda l.id :: params ps (block b k)
  | .postfix _ e ls, k => expr e (links ls k)
  | .binary _ e es, k => expr e (operands es k)
  | .ternary _ bs e, k => arms bs (expr e k)

def exprs : List Expr → List Mention → List Mention
  | [], k => k
  | e :: es, k => expr e (exprs es k)

def entries : List DictEntry → List Mention → List Mention
  | [], k => k
  | .entry _ a b :: es, k => expr a (expr b (entries es k))
  | .named _ _ b :: es, k => expr b (entries es k)
  | .missing _ :: es, k => entries es k

def links : List Link → List Mention → List Mention
  | [], k => k
  | .member l _ :: ls, k => .member l.id :: links ls k
  | .call _ as :: ls, k => args as (links ls k)
  | .subscript _ e :: ls, k => expr e (links ls k)
  | .typeArgs .. :: ls, k | .try_ _ :: ls, k => links ls k

def args : List Arg → List Mention → List Mention
  | [], k => k
  | .value e :: as, k | .named _ _ e :: as, k => expr e (args as k)

def operands : List (SyntaxKinds.BinaryOp × Expr) → List Mention → List Mention
  | [], k => k
  | (_, e) :: es, k => expr e (operands es k)

def arms : List (Expr × Expr) → List Mention → List Mention
  | [], k => k
  | (v, c) :: bs, k => expr v (expr c (arms bs k))

def params : Part (List Param) → List Mention → List Mention
  | .present _ ps, k => defaults ps k
  | .missing _, k => k

def defaults : List Param → List Mention → List Mention
  | [], k => k
  | .mk _ _ _ _ _ _ (some e) :: ps, k => expr e (defaults ps k)
  | .mk _ _ _ _ _ _ none :: ps, k => defaults ps k

def pattern : Pattern → List Mention → List Mention
  | .value _ e, k => expr e k
  | .array _ ps _, k => patterns ps k
  | .dict _ es _, k => keys es k
  | .constructor _ _ (.present _ (ps, _)), k => parts ps k
  | .wildcard _, k | .bind .., k | .constructor _ _ (.missing _), k | .hole .., k => k

def patterns : List Pattern → List Mention → List Mention
  | [], k => k
  | p :: ps, k => pattern p (patterns ps k)

def keys : List DictPatternEntry → List Mention → List Mention
  | [], k => k
  | .entry _ e (some p) :: es, k => expr e (pattern p (keys es k))
  | .entry _ e none :: es, k => expr e (keys es k)
  | .missing _ :: es, k => keys es k

def parts : List ConstructorPart → List Mention → List Mention
  | [], k => k
  | .pattern p :: ps, k | .field _ _ p :: ps, k => pattern p (parts ps k)

def stmt : Stmt → List Mention → List Mention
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

def block : Part (List Stmt) → List Mention → List Mention
  | .present _ ss, k => stmts ss k
  | .missing _, k => k

def stmts : List Stmt → List Mention → List Mention
  | [], k => k
  | s :: ss, k => stmt s (stmts ss k)

def ifs : List IfBranch → List Mention → List Mention
  | [], k => k
  | .mk _ e b :: bs, k => expr e (block b (ifs bs k))

def matches_ : List MatchBranch → List Mention → List Mention
  | [], k => k
  | .mk _ (.present _ ps) (some g) b :: bs, k => patterns ps (expr g (block b (matches_ bs k)))
  | .mk _ (.present _ ps) none b :: bs, k => patterns ps (block b (matches_ bs k))
  | .mk _ (.missing _) (some g) b :: bs, k => expr g (block b (matches_ bs k))
  | .mk _ (.missing _) none b :: bs, k => block b (matches_ bs k)

end

/-- The lambdas among them. A lambda in another one has its place behind it. -/
def lambdas (ms : List Mention) : List UInt32 := ms.filterMap fun | .lambda n => some n | _ => none

end Mention

/-! ## What a function gives -/

mutual

/-- Each `return` with a value, by its node, and the value. Those of lambdas are not among them. -/
def Stmt.returns : Stmt → List (UInt32 × Expr)
  | .return_ l (some e) => [(l.id, e)]
  | .if_ _ bs (some (.mk _ b)) => returnsIfs bs ++ returnsBlock b
  | .if_ _ bs none => returnsIfs bs
  | .while_ _ _ b | .for_ _ _ _ _ b => returnsBlock b
  | .match_ _ _ (.present _ bs) => returnsMatches bs
  | .match_ _ _ (.missing _) | .return_ _ none | .var .. | .const .. | .expr .. | .assign .. | .assert .. | .pass _ | .break_ _
  | .continue_ _ | .breakpoint _ | .annotation _ | .skipped _ | .hole .. => []

def returnsBlock : Part (List Stmt) → List (UInt32 × Expr)
  | .present _ ss => returnsAll ss
  | .missing _ => []

def returnsAll : List Stmt → List (UInt32 × Expr)
  | [] => []
  | s :: ss => s.returns ++ returnsAll ss

def returnsIfs : List IfBranch → List (UInt32 × Expr)
  | [] => []
  | .mk _ _ b :: bs => returnsBlock b ++ returnsIfs bs

def returnsMatches : List MatchBranch → List (UInt32 × Expr)
  | [] => []
  | .mk _ _ _ b :: bs => returnsBlock b ++ returnsMatches bs

end

end Syntax
