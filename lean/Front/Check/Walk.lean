import Front.Check.Literal

/-
The way through a body: one line for each form of the syntax, which gives the parts of the
checker the steps of what is inside. A form whose part is not there yet says so with
`Cx.unwritten`, after what is inside it.
-/

namespace Check.Walk
open Syntax Out

/-- One after the other. -/
local infixr:60 " ≫ " => Step.seq

mutual

/-- Works out `e`. What is known of it then stands at `e.id` (`Got`). -/
def expr (c : Cx) : Expr → Step
  | .literal l v => Literal.literal c l.id v
  | .array l es => items c l.id es ≫ .array l.id (es.map (·.id))
  | .dict l es => entries c l.id es ≫ .dict l.id (es.filterMap keyId) (es.filterMap valueId)
  | .ternary l bs last => Literal.chain c l.id (last.id, expr c last) (branches c bs)
  | .paren l e => .want e.id (look (.goal l.id)) ≫ expr c e ≫ .same l.id e.id
  | .name l _ | .self l | .super l | .type l _ => c.unwritten "names" l.id
  | .getNode l _ => c.unwritten "engine" l.id
  | .lambda l .. => c.unwritten "functions" l.id
  | .postfix l base ls => expr c base ≫ links c ls ≫ c.unwritten "calls" l.id
  | .binary l first rest => expr c first ≫ operands c rest ≫ c.unwritten (if rest.any (·.1 matches .and | .or) then "tests" else "calls") l.id
  | .unary l op e => expr c e ≫ c.unwritten (if op matches .not then "tests" else "calls") l.id
  | .await l e => expr c e ≫ c.unwritten "tasks" l.id
  | .cast l e _ | .typeTest l _ e _ => expr c e ≫ c.unwritten "tests" l.id
  | .hole l _ => c.hole l.id
where
  keyId : DictEntry → Option UInt32
    | .entry _ k _ => some k.id
    | .named l .. => some l.id
    | .missing _ => none
  valueId : DictEntry → Option UInt32
    | .entry _ _ v | .named _ _ v => some v.id
    | .missing _ => none

def items (c : Cx) (n : UInt32) : List Expr → Step
  | [] => .stay
  | e :: es => Literal.part n e.id Literal.item (expr c e) ≫ items c n es

def entries (c : Cx) (n : UInt32) : List DictEntry → Step
  | [] => .stay
  | .entry _ k v :: es => Literal.part n k.id Literal.key (expr c k) ≫ Literal.part n v.id Literal.entry (expr c v) ≫ entries c n es
  | .named l k v :: es => Literal.part n l.id Literal.key (Literal.text c l.id k) ≫ Literal.part n v.id Literal.entry (expr c v) ≫ entries c n es
  | .missing _ :: es => entries c n es

/-- The arms of a conditional, each with its condition. -/
def branches (c : Cx) : List (Expr × Expr) → List ((UInt32 × Step) × (UInt32 × Step))
  | [] => []
  | (v, k) :: bs => ((v.id, expr c v), (k.id, expr c k)) :: branches c bs

def operands (c : Cx) : List (SyntaxKinds.BinaryOp × Expr) → Step
  | [] => .stay
  | (_, e) :: es => expr c e ≫ operands c es

def links (c : Cx) : List Link → Step
  | [] => .stay
  | .call _ as :: ls => args c as ≫ links c ls
  | .subscript _ e :: ls => expr c e ≫ links c ls
  | _ :: ls => links c ls

def args (c : Cx) : List Arg → Step
  | [] => .stay
  | .value e :: as | .named _ _ e :: as => expr c e ≫ args c as

end

mutual

/-- Runs `s`. A statement has no value. -/
def stmt (c : Cx) : Stmt → Step
  | .expr l e => expr c e ≫ c.unwritten "flow" l.id
  | .var l _ _ _ e | .return_ l e => optional c e ≫ c.unwritten "flow" l.id
  | .const l _ _ _ e => expr c e ≫ c.unwritten "flow" l.id
  | .assign l _ target e => expr c target ≫ expr c e ≫ c.unwritten "places" l.id
  | .assert l e message => expr c e ≫ optional c message ≫ c.unwritten "flow" l.id
  | .if_ l bs last => ifs c bs ≫ (match last with | some (.mk _ b) => block c b | none => .stay) ≫ c.unwritten "flow" l.id
  | .while_ l e b => expr c e ≫ block c b ≫ c.unwritten "flow" l.id
  | .for_ l _ _ e b => expr c e ≫ block c b ≫ c.unwritten "flow" l.id
  | .match_ l e bs => expr c e ≫ (match bs with | .present _ bs => cases c bs | .missing _ => .stay) ≫ c.unwritten "patterns" l.id
  | .break_ l | .continue_ l | .breakpoint l => c.unwritten "flow" l.id
  | .pass _ | .skipped _ | .annotation _ => .stay
  | .hole l _ => c.hole l.id

def optional (c : Cx) : Option Expr → Step
  | some e => expr c e
  | none => .stay

def ifs (c : Cx) : List IfBranch → Step
  | [] => .stay
  | .mk _ e b :: bs => expr c e ≫ block c b ≫ ifs c bs

def cases (c : Cx) : List MatchBranch → Step
  | [] => .stay
  | .mk _ _ guard b :: bs => optional c guard ≫ block c b ≫ cases c bs

def block (c : Cx) : Syntax.Block → Step
  | .present _ ss => stmts c ss
  | .missing _ => .stay

def stmts (c : Cx) : List Stmt → Step
  | [] => .stay
  | s :: ss => stmt c s ≫ stmts c ss

end

end Check.Walk
