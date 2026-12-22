/-
The parser's tree (src/compiler/syntax/cst.h) as the front end reads it.

Each kind of node is a form of the sort of place it stands in (an expression, a
statement, a class member, ...), and a form has exactly the parts its kind can
have. So an operator that does not exist, a statement in the place of an
operand, or a `while` without a condition cannot be written down. What the
types do not exclude (a chain that mixes precedences, ranges out of order) is
a condition of `Tree`, stated once for all forms on the shape `Raw`.

What the parser could not read is in the tree in three ways, each only in a
file with a syntax error, which the parser has reported:

- `hole`: a required part that the source lacks, or code nested past the limit;
- `skipped`, among statements and members: tokens the parser passed over there;
- `Loc.damaged`: tokens it passed over inside any other node.

An Error node's own content, such as the statements of a block that nothing
opens, is left out: no stage reads it.
-/
import SyntaxKinds

namespace Front
open SyntaxKinds

/-! ## Common parts -/

/-- An interned name. C++ assigns the numbers (`base::NameId`). -/
abbrev NameId := UInt32

/-- A node of the parser's tree. Ids and tokens count from the root of the
`Tree`, so that a body's tree does not change with the code before it. -/
structure Loc where
  /-- Its place in the parser's preorder: `NodeIndex` less the root's. -/
  id : UInt32
  /-- Its tokens, from `first` up to and without `stop`, trivia counted. -/
  first : UInt32
  stop : UInt32
  /-- The parser skipped tokens among this node's parts, so what the form says
  may be incomplete. -/
  damaged : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A name written in a declaration, a member access or a named argument, and
its token. Where the forms below have an `Option Ident`, `none` is a name that
the source lacks, a syntax error, except for a lambda and an enum, which need
no name. -/
structure Ident where
  name : NameId
  token : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Why a required part has no form. -/
inductive Hole where
  /-- The source lacks it. It stands, empty, where it was expected. -/
  | missing
  /-- It is nested deeper than the parser reads. -/
  | tooDeep
  deriving DecidableEq, Repr, Inhabited

/-- A required block or bracketed list. The parser never gives up on one for its
depth, as it does not count one as a level. -/
inductive Part (α : Type) where
  | present (loc : Loc) (part : α)
  | missing (loc : Loc)

/-- A block or list that is in the tree only where it is written. -/
structure Group (α : Type) where
  loc : Loc
  items : List α

inductive Literal where
  /-- A hexadecimal or binary literal from `2^63` on is the negative number of
  the same bits (spec 01 §1.3.2). -/
  | int (value : Int64)
  /-- `9223372036854775808`, an `int` only after a unary minus. -/
  | twoTo63
  /-- The bits of the IEEE 754 binary64. -/
  | float (bits : UInt64)
  | string (value : String)
  | stringName (value : String)
  | nodePath (value : String)
  | bool (value : Bool)
  | null
  /-- `None`. -/
  | none
  deriving DecidableEq, Inhabited

/-- The precedence of each operator, as the table of spec 01 §1.5 numbers it: a
smaller number binds tighter. -/
def _root_.SyntaxKinds.BinaryOp.level : BinaryOp → Nat
  | .power => 4
  | .multiply | .divide | .modulo => 6
  | .add | .subtract => 7
  | .shiftLeft | .shiftRight => 8
  | .bitAnd => 9
  | .bitXor => 10
  | .bitOr => 11
  | .equal | .notEqual | .less | .lessEqual | .greater | .greaterEqual => 12
  | .in_ | .notIn => 13
  | .and => 15
  | .or => 16

/-! ## Types -/

mutual

/-- `options` counts the `?` after the type, as many as the parser takes. -/
inductive TypeExpr where
  /-- `A.B[T, U]`: `name` is `A` and `members` is `[B]`. -/
  | path (loc : Loc) (name : NameId) (members : List NameId) (args : List TypeExpr) (options : UInt8)
  | paren (loc : Loc) (inner : TypeExpr) (options : UInt8)
  | func (loc : Loc) (async : Bool) (params : Part (List FuncTypeParam)) (ret : Option TypeExpr)
  | hole (loc : Loc) (why : Hole)

inductive FuncTypeParam where
  /-- `elided`: written `T = ...`. -/
  | param (loc : Loc) (elided : Bool) (type : TypeExpr)
  | missing (loc : Loc)

end

/-! ## Expressions, patterns and statements -/

mutual

inductive Expr where
  | name (loc : Loc) (name : NameId)
  | super (loc : Loc)
  | self (loc : Loc)
  | literal (loc : Loc) (value : Literal)
  /-- `$A/B`, `%A` or `$"../B"`: the path as the engine takes it (`A/B`, `%A`,
  `../B`), or `none` where the source breaks off inside it, a syntax error. -/
  | getNode (loc : Loc) (path : Option String)
  | array (loc : Loc) (elements : List Expr)
  | dict (loc : Loc) (entries : List DictEntry)
  | paren (loc : Loc) (inner : Expr)
  | lambda (loc : Loc) (async : Bool) (name : Option Ident) (params : Part (List Param))
      (ret : Option TypeExpr) (body : Part (List Stmt))
  /-- `base` with one or more links, applied from the left. -/
  | postfix (loc : Loc) (base : Expr) (links : List Link)
  /-- One or more operators of one precedence, applied from the left. -/
  | binary (loc : Loc) (first : Expr) (rest : List (BinaryOp × Expr))
  | unary (loc : Loc) (op : UnaryOp) (operand : Expr)
  | await (loc : Loc) (operand : Expr)
  | cast (loc : Loc) (operand : Expr) (type : TypeExpr)
  /-- `operand is type`, or `is not` when `negated`. -/
  | typeTest (loc : Loc) (negated : Bool) (operand : Expr) (type : TypeExpr)
  /-- `v0 if c0 else v1 if c1 else last`: the branches are `(v0, c0), (v1, c1)`,
  one or more. -/
  | ternary (loc : Loc) (branches : List (Expr × Expr)) (last : Expr)
  | hole (loc : Loc) (why : Hole)

inductive DictEntry where
  /-- `named`: written `key = value`. -/
  | entry (loc : Loc) (named : Bool) (key value : Expr)
  | missing (loc : Loc)

inductive Link where
  | member (loc : Loc) (name : Option Ident)
  | call (loc : Loc) (args : List Arg)
  /-- `[e]`, or `[K, V]` after the name `Dictionary`. -/
  | subscript (loc : Loc) (args : List Expr)
  /-- The postfix `?`. -/
  | try_ (loc : Loc)

inductive Arg where
  | value (value : Expr)
  | named (loc : Loc) (name : Ident) (value : Expr)

inductive Param where
  /-- `rest`: written `...name`. `inferred`: written with `:=`. `elided`:
  written `= ...`, in place of a default. -/
  | mk (loc : Loc) (rest : Bool) (name : Option Ident) (type : Option TypeExpr)
      (inferred elided : Bool) (default : Option Expr)

/-- `@name`, or `@name(args)` when `parens`. -/
inductive Annotation where
  | mk (loc : Loc) (name : Option Ident) (parens : Bool) (args : List AnnotationArg)

inductive AnnotationArg where
  | value (value : Expr)
  /-- Of `@owner` and `@parent`. A missing argument is a `value`. -/
  | type (type : TypeExpr)

inductive Pattern where
  | wildcard (loc : Loc)
  | bind (loc : Loc) (name : Option Ident)
  | value (loc : Loc) (value : Expr)
  | array (loc : Loc) (items : List ArrayPatternItem)
  | dict (loc : Loc) (items : List DictPatternItem)
  /-- `A.B(parts)`: `name` is `A` and `members` is `[B]`. -/
  | constructor (loc : Loc) (name : NameId) (members : List NameId) (parts : List ConstructorPart)
  | hole (loc : Loc) (why : Hole)

/-- `rest` is `..`, here and below. That it comes last and once is not the
tree's to say: the parser reports it otherwise and keeps it in place. -/
inductive ArrayPatternItem where
  | pattern (pattern : Pattern)
  | rest (loc : Loc)

inductive DictPatternItem where
  | entry (loc : Loc) (key : Expr) (value : Option Pattern)
  | rest (loc : Loc)
  | missing (loc : Loc)

inductive ConstructorPart where
  | pattern (pattern : Pattern)
  | field (loc : Loc) (name : Ident) (pattern : Pattern)
  | rest (loc : Loc)

inductive Stmt where
  /-- `inferred`: written with `:=`. -/
  | var (loc : Loc) (name : Option Ident) (type : Option TypeExpr) (inferred : Bool) (init : Option Expr)
  | const (loc : Loc) (name : Option Ident) (type : Option TypeExpr) (inferred : Bool) (init : Expr)
  | expr (loc : Loc) (value : Expr)
  | assign (loc : Loc) (op : AssignOp) (target value : Expr)
  /-- The `if` and each `elif`, one or more. -/
  | if_ (loc : Loc) (branches : List IfBranch) (else_ : Option ElseBranch)
  | while_ (loc : Loc) (condition : Expr) (body : Part (List Stmt))
  | for_ (loc : Loc) (name : Option Ident) (type : Option TypeExpr) (iterable : Expr)
      (body : Part (List Stmt))
  | match_ (loc : Loc) (subject : Expr) (branches : Part (List MatchBranch))
  | return_ (loc : Loc) (value : Option Expr)
  | assert (loc : Loc) (condition : Expr) (message : Option Expr)
  | pass (loc : Loc)
  | break_ (loc : Loc)
  | continue_ (loc : Loc)
  | breakpoint (loc : Loc)
  /-- Of the statement after it, or a region of ignored warnings. -/
  | annotation (annotation : Annotation)
  | skipped (loc : Loc)
  | hole (loc : Loc) (why : Hole)

inductive IfBranch where
  | mk (loc : Loc) (condition : Expr) (body : Part (List Stmt))

inductive ElseBranch where
  | mk (loc : Loc) (body : Part (List Stmt))

inductive MatchBranch where
  | mk (loc : Loc) (patterns : Part (List Pattern)) (guard : Option Expr) (body : Part (List Stmt))

end

abbrev Block := Part (List Stmt)
abbrev Params := Part (List Param)

/-! ## Declarations -/

/-- An accessor of a property. `async` on a getter is an error that the parser
leaves to the check. -/
inductive Accessor where
  | setter (loc : Loc) (async : Bool) (params : Params) (body : Block)
  /-- `parens`: written `get():`. -/
  | getter (loc : Loc) (async parens : Bool) (body : Block)
  /-- `set = function` or `get = function`. -/
  | named (loc : Loc) (set : Bool) (function : Ident)

structure PayloadField where
  loc : Loc
  name : Ident
  type : TypeExpr

structure EnumValue where
  loc : Loc
  name : Ident
  payload : Option (Group PayloadField)
  value : Option Expr

/-- What `extends` names: a class, as in `TypeExpr.path`, or a script's path. -/
inductive Base where
  | names (loc : Loc) (name : NameId) (members : List NameId)
  | path (loc : Loc) (path : String)
  | missing (loc : Loc)

structure Extends where
  loc : Loc
  base : Base

inductive StructMember where
  | field (loc : Loc) (name : Option Ident) (type : Option TypeExpr) (inferred : Bool) (init : Option Expr)
  | method (loc : Loc) (static async : Bool) (name : Option Ident) (params : Params)
      (ret : Option TypeExpr) (body : Block)
  | pass (loc : Loc)
  | skipped (loc : Loc)

inductive InterfaceMember where
  | property (loc : Loc) (annotations : Option (Group Annotation)) (name : Option Ident) (type : TypeExpr)
  /-- `params` is `none` without parentheses. -/
  | signal (loc : Loc) (name : Option Ident) (params : Option Params)
  | method (loc : Loc) (async : Bool) (name : Option Ident) (params : Params) (ret : Option TypeExpr)
  | pass (loc : Loc)
  | skipped (loc : Loc)

mutual

/-- What stands in a file or in the body of an inner class. -/
inductive Item where
  /-- `class_name name`. -/
  | className (loc : Loc) (name : Option Ident)
  | extends_ (clause : Extends)
  | implements (clause : Group TypeExpr)
  /-- Of the class, or standing alone among the members, as an export group. -/
  | annotation (annotation : Annotation)
  /-- A string alone on its line. -/
  | comment (loc : Loc)
  | class_ (loc : Loc) (annotations : Option (Group Annotation)) (pub : Bool) (name : Option Ident)
      (base : Option Extends) (interfaces : Option (Group TypeExpr)) (body : ClassBody)
  | var (loc : Loc) (annotations : Option (Group Annotation)) (pub static : Bool) (name : Option Ident)
      (type : Option TypeExpr) (inferred : Bool) (init : Option Expr)
      (accessors : Option (Part (List Accessor)))
  /-- `static` is an error that the parser has reported. -/
  | const (loc : Loc) (annotations : Option (Group Annotation)) (pub static : Bool) (name : Option Ident)
      (type : Option TypeExpr) (inferred : Bool) (init : Expr)
  /-- `body` is `none` without a colon, as for an abstract method. -/
  | func (loc : Loc) (annotations : Option (Group Annotation)) (pub static async : Bool)
      (name : Option Ident) (params : Params) (ret : Option TypeExpr) (body : Option Block)
  /-- `params` is `none` without parentheses. -/
  | signal (loc : Loc) (annotations : Option (Group Annotation)) (pub : Bool) (name : Option Ident)
      (params : Option Params)
  | enum (loc : Loc) (annotations : Option (Group Annotation)) (pub : Bool) (name : Option Ident)
      (values : Part (List EnumValue))
  | struct (loc : Loc) (annotations : Option (Group Annotation)) (pub : Bool) (name : Option Ident)
      (body : Part (List StructMember))
  | interface (loc : Loc) (annotations : Option (Group Annotation)) (pub : Bool) (name : Option Ident)
      (bases : Option (Group TypeExpr)) (body : Part (List InterfaceMember))
  | pass (loc : Loc)
  | skipped (loc : Loc)

inductive ClassBody where
  | block (loc : Loc) (items : List Item)
  | hole (loc : Loc) (why : Hole)

end

/-- What a tree is of. A member of a struct or an interface is an `item` here,
as its kind is the same. -/
inductive Root where
  | file (loc : Loc) (items : List Item)
  | item (item : Item)
  | accessor (accessor : Accessor)
  | block (block : Block)
  | expr (expr : Expr)
  | type (type : TypeExpr)

/-! ## The headers that this file follows

The text below is what cst.h and token.h say. When it no longer holds, one of
them has changed: give the tree what the change needs here and in `Front.Tree`,
then write the new text. -/

/--
info: kinds File:List ClassNameClause:Slots ExtendsClause:Slots ImplementsClause:List
  Annotation:List CommentString:Slots ClassDecl:Slots VarDecl:Slots ConstDecl:Slots
  FuncDecl:Slots SignalDecl:Slots EnumDecl:Slots EnumValue:Slots PayloadField:Slots
  StructDecl:Slots InterfaceDecl:Slots Param:Slots AccessorList:List SetterDecl:Slots
  GetterDecl:Slots NamedAccessor:Slots Block:List List:List ExprStmt:Slots AssignStmt:Slots
  IfStmt:List IfBranch:Slots ElseBranch:Slots WhileStmt:Slots ForStmt:Slots MatchStmt:Slots
  MatchBranch:Slots ReturnStmt:Slots AssertStmt:List PassStmt:Slots BreakStmt:Slots
  ContinueStmt:Slots BreakpointStmt:Slots Name:Slots SelfExpr:Slots Literal:Slots
  GetNode:Slots ArrayLiteral:List DictLiteral:List DictEntry:Slots Paren:Slots Lambda:Slots
  PostfixChain:List MemberLink:Slots CallLink:List NamedArg:Slots SubscriptLink:List
  TryLink:Slots BinaryChain:List Unary:Slots Await:Slots Cast:Slots TypeTest:Slots
  TernaryChain:List TypeName:List FuncType:Slots FuncTypeParam:Slots ParenType:Slots
  WildcardPattern:Slots BindPattern:Slots ArrayPattern:List DictPattern:List
  DictPatternEntry:Slots RestPattern:Slots ConstructorPattern:List FieldPattern:Slots
  ValuePattern:Slots Error:List Missing:Slots TooDeep:List
slot::Extends Target
slot::Class Annotations Extends Implements Body
slot::Var Annotations Type Initializer Accessors
slot::Func Annotations Params Return Body
slot::Signal Annotations Params
slot::Enum Annotations Values
slot::EnumValue Payload Value
slot::Struct Annotations Body
slot::Interface Annotations Extends Body
slot::Param Type Default
slot::Setter Params Body
slot::Getter Body
slot::Single Value
slot::Typed Operand Type
slot::Field Type
slot::Assign Target Value
slot::Branch Condition Body
slot::Else Body
slot::For Type Iterable Body
slot::Match Subject Branches
slot::MatchBranch Patterns Guard Body
slot::Entry Key Value
slot::FuncType Params Return
attr PUB=1 STATIC=2 ASYNC=4 INFERRED=8 REST=16 ELIDED=32 NEGATED=64 PARENS=128 LUA_STYLE=1
  SETTER=1
BinaryOp Or And In NotIn Equal NotEqual Less LessEqual Greater GreaterEqual BitOr BitXor
  BitAnd ShiftLeft ShiftRight Add Subtract Multiply Divide Modulo Power
UnaryOp Negate Plus BitNot Not
assign Equal=64 PlusEqual=65 MinusEqual=66 StarEqual=67 StarStarEqual=68 SlashEqual=69
  PercentEqual=70 AmpersandEqual=71 PipeEqual=72 CaretEqual=73 ShiftLeftEqual=74
  ShiftRightEqual=75
value Identifier=4 Int=5 Float=6 String=7 StringName=8 NodePath=9 False=24 Null=31 Super=36
  True=39
-/
#guard_msgs in
#eval SyntaxKinds.table.forM IO.println

end Front
