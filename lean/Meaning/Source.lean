/-
That a tree without its additions is the source: nothing lost, nothing twice.

Both are written as words, an operand before what takes it, each word with its node and
the number of its operands. Such a list has one reading, so equal lists are equal trees.
The tree's words leave out types, conversions, the `self` that no one wrote and what a name
means. The source's leave out parentheses, which only group. A form outside of the slice is
a word that no tree has.
-/
import Meaning.Tree

namespace Meaning
open Types (NameId)
open SyntaxKinds (BinaryOp UnaryOp AssignOp)

/-- §1.4.2 -/
inductive Word where
  | name (loc : At) (n : NameId)
  | super (loc : At)
  | self (loc : At)
  | literal (loc : At) (value : Syntax.Literal)
  | array (loc : At) (items : Nat)
  | dict (loc : At) (entries : Nat)
  | pair (loc : At)
  | key (loc : At) (name : String)
  | unary (loc : At) (op : UnaryOp)
  | operator (loc : At) (op : BinaryOp)
  | member (loc : At) (n : NameId)
  | call (loc : At) (args : Nat)
  | index (loc : At)
  | named (loc : At) (n : NameId)
  | var (loc : At) (n : NameId) (written init : Bool)
  | assign (loc : At) (op : Option BinaryOp)
  | expr (loc : At)
  | ret (loc : At) (value : Bool)
  | pass (loc : At)
  | outside (loc : At)
  deriving DecidableEq

/-! ## The words of a tree -/

/-- §2.3.5a2 -/
def Path.words : Path → List Word
  | [] => []
  | n :: rest => .name n.loc n.id :: rest.map fun m => .member m.loc m.id

/-- §2.3.3b What stands before a member, or nothing where it is a bare name. -/
def dotted (loc : At) (n : NameId) : List Word → List Word
  | [] => [.name loc n]
  | before => before ++ [.member loc n]

mutual

/-- §1.4.2 -/
def Expr.words : Expr → List Word
  | .lit loc v _ => [.literal loc v]
  | .here _ => []
  | .self loc _ => [.self loc]
  | .read s _ => s.words
  | .const loc by_ m _ => by_.words loc m.name
  | .field loc e n _ => e.words ++ [.member loc n]
  | .array loc es _ => Into.wordsAll es ++ [.array loc es.length]
  | .dict loc es _ => Entry.wordsAll es ++ [.dict loc es.length]
  | .unary loc op e _ => e.words ++ [.unary loc op]
  | .binary loc op l r _ => l.words ++ r.words ++ [.operator loc op]
  | .logic loc isOr l r => l.words ++ r.words ++ [.operator loc (if isOr then .or else .and)]
  | .call loc f args _ => f.words ++ Into.wordsAll args ++ [.call loc args.length]
  | .method loc e link args _ => dotted link.loc link.id e.words ++ Into.wordsAll args ++ [.call loc args.length]
  | .change loc p link args _ => p.words ++ [.member link.loc link.id] ++ Into.wordsAll args ++ [.call loc args.length]
  | .new loc path link _ args config _ =>
    path.words ++ [.member link.loc link.id] ++ Into.wordsAll args ++ Named.wordsAll config
      ++ [.call loc (args.length + config.length)]
  | .make loc path _ fields _ => path.words ++ Named.wordsAll fields ++ [.call loc fields.length]
  | .print loc callee args => [.name callee.loc callee.id] ++ Expr.wordsAll args ++ [.call loc args.length]

/-- §1.4.2 -/
def Expr.wordsAll : List Expr → List Word
  | [] => []
  | e :: es => e.words ++ Expr.wordsAll es

/-- §1.4.2 -/
def Into.words : Into → List Word
  | .mk e _ _ => e.words

/-- §1.4.2 -/
def Into.wordsAll : List Into → List Word
  | [] => []
  | e :: es => e.words ++ Into.wordsAll es

/-- §1.4.2 A bare name has no words of its object. -/
def Slot.words : Slot → List Word
  | .local loc _ n => [.name loc n]
  | .member loc e m => dotted loc m.name e.words
  | .static loc by_ m => by_.words loc m.name
  | .prop loc e n => dotted loc n e.words
  | .item loc e i => e.words ++ i.words ++ [.index loc]
  | .entry loc e k => e.words ++ k.words ++ [.index loc]
  | .key loc e n _ _ => e.words ++ [.member loc n]

/-- §2.3.5a2 §2.3.5d -/
def Owner.words (loc : At) (n : NameId) : Owner → List Word
  | .bare => [.name loc n]
  | .named path => path.words ++ [.member loc n]
  | .through e => e.words ++ [.member loc n]

/-- §1.4.2 -/
def Callee.words : Callee → List Word
  | .static loc by_ m => by_.words loc m.name
  | .method loc e m => dotted loc m.name e.words
  | .super loc none _ => [.super loc]
  | .super loc (some link) m => [.super loc, .member link m.name]

/-- §1.4.2b -/
def Entry.wordsAll : List Entry → List Word
  | [] => []
  | .pair loc k v :: es => k.words ++ v.words ++ [.pair loc] ++ Entry.wordsAll es
  | .named loc k _ _ v :: es => v.words ++ [.key loc k] ++ Entry.wordsAll es

/-- §1.4.2e -/
def Named.wordsAll : List Named → List Word
  | [] => []
  | .mk loc n v :: es => v.words ++ [.named loc n] ++ Named.wordsAll es

/-- §1.4.2 -/
def Place.words : Place → List Word
  | .mk root _ steps => root.words ++ Step.wordsAll steps

/-- §1.4.2 -/
def Step.wordsAll : List Step → List Word
  | [] => []
  | .field loc n _ :: ss => .member loc n :: Step.wordsAll ss
  | .index loc i _ :: ss => i.words ++ [.index loc] ++ Step.wordsAll ss

end
/-- §4.3.2.1 The words of the source, which has the place first. -/
def Stmt.words : Stmt → List Word
  | .var loc _ n written _ init => ((init.map Into.words).getD []) ++ [.var loc n written init.isSome]
  | .assign loc p e => p.words ++ e.words ++ [.assign loc none]
  | .update loc op p _ _ e _ _ => p.words ++ e.words ++ [.assign loc (some op)]
  | .expr loc e => e.words ++ [.expr loc]
  | .ret loc e => ((e.map Into.words).getD []) ++ [.ret loc e.isSome]
  | .pass loc => [.pass loc]

/-! ## The words of a source -/

/-- §1.4.2 -/
def node (loc : Syntax.Loc) : At := .node loc.id

/-- §1.4.2 -/
def operatorOf : AssignOp → Option BinaryOp
  | .equal => none
  | .plusEqual => some .add
  | .minusEqual => some .subtract
  | .starEqual => some .multiply
  | .starStarEqual => some .power
  | .slashEqual => some .divide
  | .percentEqual => some .modulo
  | .ampersandEqual => some .bitAnd
  | .pipeEqual => some .bitOr
  | .caretEqual => some .bitXor
  | .shiftLeftEqual => some .shiftLeft
  | .shiftRightEqual => some .shiftRight

mutual

/-- §1.4.2 §1.5 -/
def wordsOf : Syntax.Expr → List Word
  | .name loc n => [.name (node loc) n]
  | .super loc => [.super (node loc)]
  | .self loc => [.self (node loc)]
  | .literal loc v => [.literal (node loc) v]
  | .array loc es => wordsOfAll es ++ [.array (node loc) es.length]
  | .dict loc es => entriesOf es ++ [.dict (node loc) es.length]
  | .paren _ e => wordsOf e
  | .postfix _ e links => wordsOf e ++ linksOf links
  | .binary loc e rest => wordsOf e ++ operandsOf loc.id 0 rest
  | .unary loc op e => wordsOf e ++ [.unary (node loc) op]
  | .getNode loc _ | .lambda loc .. | .await loc _ | .cast loc .. | .typeTest loc .. | .ternary loc ..
  | .type loc _ | .hole loc _ => [.outside (node loc)]

/-- §1.4.2 -/
def wordsOfAll : List Syntax.Expr → List Word
  | [] => []
  | e :: es => wordsOf e ++ wordsOfAll es

/-- §1.5 The operators of a chain apply from the left. -/
def operandsOf (id i : UInt32) : List (BinaryOp × Syntax.Expr) → List Word
  | [] => []
  | (op, e) :: es => wordsOf e ++ [.operator (.operator id i) op] ++ operandsOf id (i + 1) es

/-- §1.5 -/
def linksOf : List Syntax.Link → List Word
  | [] => []
  | .member loc (some n) :: ls => .member (node loc) n.name :: linksOf ls
  | .call loc args :: ls => argsOf args ++ [.call (node loc) args.length] ++ linksOf ls
  | .subscript loc e :: ls => wordsOf e ++ [.index (node loc)] ++ linksOf ls
  | .member loc none :: _ | .typeArgs loc _ :: _ | .try_ loc :: _ => [.outside (node loc)]

/-- §1.4.2e -/
def argsOf : List Syntax.Arg → List Word
  | [] => []
  | .value e :: as => wordsOf e ++ argsOf as
  | .named loc n e :: as => wordsOf e ++ [.named (node loc) n.name] ++ argsOf as

/-- §1.4.2b -/
def entriesOf : List Syntax.DictEntry → List Word
  | [] => []
  | .entry loc k v :: es => wordsOf k ++ wordsOf v ++ [.pair (node loc)] ++ entriesOf es
  | .named loc k v :: es => wordsOf v ++ [.key (node loc) k] ++ entriesOf es
  | .missing loc :: _ => [.outside (node loc)]

end

/-- §1.4.2 -/
def wordsOfStmt : Syntax.Stmt → List Word
  | .var loc (some n) type _ init => ((init.map wordsOf).getD []) ++ [.var (node loc) n.name type.isSome init.isSome]
  | .assign loc op p e => wordsOf p ++ wordsOf e ++ [.assign (node loc) (operatorOf op)]
  | .expr loc e => wordsOf e ++ [.expr (node loc)]
  | .return_ loc e => ((e.map wordsOf).getD []) ++ [.ret (node loc) e.isSome]
  | .pass loc => [.pass (node loc)]
  | .var loc none .. | .const loc .. | .if_ loc .. | .while_ loc .. | .for_ loc .. | .match_ loc .. | .assert loc ..
  | .break_ loc | .continue_ loc | .breakpoint loc | .skipped loc | .hole loc _ => [.outside (node loc)]
  | .annotation _ => [.outside (.node 0)]

/-- §1.4.2 The body is the source's, statement for statement. -/
def bodyIs (body : List Stmt) (source : List Syntax.Stmt) : Bool :=
  body.map Stmt.words == source.map wordsOfStmt

end Meaning
