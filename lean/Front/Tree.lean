/-
The conditions of a syntax tree: what the parser keeps to beyond what the types of
`Front.Syntax` already say, and `Tree`, a syntax tree that meets them.

Bytes and conditions both go over nodes of any kind alike, so each form of the
tree has a `raw`: its kind, place, attributes, what its own tokens say, and
parts. `raw` is where a kind of cst.h and the forms that stand for it meet, and
the only thing here that goes through the forms one by one. `Front.TreeWire`
writes a `Raw` as bytes.
-/
import Front.Syntax

namespace Syntax
open SyntaxKinds
open Types (NameId)

/-! ## A node of any kind -/

/-- What a node's own tokens say, besides its kind and attributes. -/
inductive Data where
  | nothing
  /-- The name it declares or uses, `none` where there is none. -/
  | name (name : Option Ident)
  /-- The name of a TypeSegment, its first token. -/
  | segment (name : NameId)
  /-- Of a Name: `none` is `super`. -/
  | root (name : Option NameId)
  | value (value : Literal)
  /-- A node path, `none` where it breaks off. -/
  | path (path : Option String)
  /-- The key of a NamedEntry. -/
  | key (key : String)
  | unary (op : UnaryOp)
  | assign (op : AssignOp)

/-- Which of the forms of `Data` a kind has. -/
inductive Says where
  | nothing | name | segment | root | value | path | key | unary | assign
  deriving DecidableEq

def Data.says : Data → Says
  | .nothing => .nothing
  | .name _ => .name
  | .segment _ => .segment
  | .root _ => .root
  | .value _ => .value
  | .path _ => .path
  | .key _ => .key
  | .unary _ => .unary
  | .assign _ => .assign

end Syntax

namespace SyntaxKinds
open Syntax (Says)

def NodeKind.says : NodeKind → Says
  | .classNameClause | .annotation | .classDecl | .varDecl | .constDecl | .funcDecl | .signalDecl
  | .enumDecl | .enumValue | .field | .structDecl | .interfaceDecl | .typeParam | .param
  | .namedAccessor | .forStmt | .lambda | .memberLink | .namedArg | .bindPattern | .fieldPattern => .name
  | .typeSegment => .segment
  | .name => .root
  | .literal => .value
  | .getNode => .path
  | .namedEntry => .key
  | .unary => .unary
  | .assignStmt => .assign
  | _ => .nothing

/-- How a node of the kind holds its parts: `NodeKind.layout`, but a
BinaryChain has an operator between any two. -/
inductive Form where
  | slots | list | chain
  deriving DecidableEq

def NodeKind.form (kind : NodeKind) : Form :=
  if kind = .binaryChain then .chain else match kind.layout with
    | .slots => .slots
    | .list => .list

end SyntaxKinds

namespace Syntax
open SyntaxKinds
open Types (NameId)

inductive Raw where
  /-- `a` to `e` are the parts in the kind's slots, in their order. -/
  | slots (kind : NodeKind) (form : kind.form = .slots) (loc : Loc) (attrs : UInt8) (data : Data)
      (a b c d e : Option Raw)
  | list (kind : NodeKind) (form : kind.form = .list) (loc : Loc) (attrs : UInt8) (data : Data)
      (items : List Raw)
  /-- A BinaryChain. -/
  | chain (loc : Loc) (first : Raw) (rest : List (BinaryOp × Raw))

def attributes (bits : List (Attr × Bool)) : UInt8 :=
  bits.foldl (fun all (attr, on) => if on then all ||| attr.bit else all) 0

/-- A node of a Slots kind, whose parts are what `part` gives for each slot. -/
def slotted {S : Type} [Slots S] (kind : NodeKind) (loc : Loc) (part : S → Option Raw)
    (attrs : UInt8 := 0) (data : Data := .nothing) (form : kind.form = .slots := by decide) : Raw :=
  let at_ (i : Nat) := (Slots.all (S := S))[i]?.bind part
  .slots kind form loc attrs data (at_ 0) (at_ 1) (at_ 2) (at_ 3) (at_ 4)

/-- A node of a Slots kind that has no parts. -/
def leaf (kind : NodeKind) (loc : Loc) (attrs : UInt8 := 0) (data : Data := .nothing)
    (form : kind.form = .slots := by decide) : Raw :=
  .slots kind form loc attrs data none none none none none

/-- A node of a List kind. -/
def listed (kind : NodeKind) (loc : Loc) (items : List Raw) (attrs : UInt8 := 0) (data : Data := .nothing)
    (form : kind.form = .list := by decide) : Raw :=
  .list kind form loc attrs data items

def Hole.raw (loc : Loc) : Hole → Raw
  | .missing => leaf .missing loc
  | .tooDeep => listed .tooDeep loc []

def skippedRaw (loc : Loc) : Raw := listed .error loc []

/-- A `..`, which only ends the parts of a pattern. -/
def restRaw : Option Loc → List Raw
  | some loc => [leaf .restPattern loc]
  | none => []

/-! ## The shape of each form -/

mutual

def TypeExpr.raw : TypeExpr → Raw
  | .path path options => path.raw options
  | .paren loc inner options =>
    slotted .parenType loc (attrs := options) fun | Slot.Single.value => some inner.raw
  | .func loc async params ret =>
    slotted .funcType loc (attrs := attributes [(.async, async)]) fun
      | Slot.FuncType.params => some (FuncTypeParam.rawPart params)
      | .return_ => TypeExpr.raw? ret
  | .hole loc why => why.raw loc

def TypeExpr.raw? : Option TypeExpr → Option Raw
  | some type => some type.raw
  | none => none

def TypeExpr.raws : List TypeExpr → List Raw
  | [] => []
  | type :: rest => type.raw :: TypeExpr.raws rest

def TypePath.raw (options : UInt8) : TypePath → Raw
  | .mk loc root members cut =>
    listed .typeName loc (root.raw :: TypeSegment.raws members ++ (cut.map (Hole.missing.raw ·)).toList)
      (attrs := options)

def TypeSegment.raw : TypeSegment → Raw
  | .mk loc name args => listed .typeSegment loc (TypeExpr.raws args) (data := .segment name)

def TypeSegment.raws : List TypeSegment → List Raw
  | [] => []
  | segment :: rest => segment.raw :: TypeSegment.raws rest

def FuncTypeParam.raw : FuncTypeParam → Raw
  | .param loc rest elided type =>
    slotted .funcTypeParam loc (attrs := attributes [(.rest, rest), (.elided, elided)]) fun
      | Slot.Single.value => some type.raw
  | .missing loc => Hole.missing.raw loc

def FuncTypeParam.raws : List FuncTypeParam → List Raw
  | [] => []
  | param :: rest => param.raw :: FuncTypeParam.raws rest

def FuncTypeParam.rawPart : Part (List FuncTypeParam) → Raw
  | .present loc params =>
    listed .list loc (FuncTypeParam.raws params)
  | .missing loc => Hole.missing.raw loc

end

def Constraint.raw : Constraint → Raw
  | .path of => of.raw 0
  | .missing loc => Hole.missing.raw loc

def TypeParam.raw (param : TypeParam) : Raw :=
  listed .typeParam param.loc (param.constraints.map Constraint.raw) (data := .name (some param.name))

mutual

def Expr.raw : Expr → Raw
  | .name loc name => leaf .name loc (data := .root (some name))
  | .super loc => leaf .name loc (data := .root none)
  | .self loc => leaf .selfExpr loc
  | .literal loc value => leaf .literal loc (data := .value value)
  | .getNode loc path => leaf .getNode loc (data := .path path)
  | .array loc elements => listed .arrayLiteral loc (Expr.raws elements)
  | .dict loc entries => listed .dictLiteral loc (DictEntry.raws entries)
  | .paren loc inner => slotted .paren loc fun | Slot.Single.value => some inner.raw
  | .lambda loc async name params ret body =>
    slotted .lambda loc (attrs := attributes [(.async, async)]) (data := .name name) fun
        | Slot.Func.annotations => none
        | .typeParams => none
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => some (Stmt.rawPart body)
  | .postfix loc base links =>
    listed .postfixChain loc (base.raw :: Link.raws links)
  | .binary loc first rest => .chain loc first.raw (Expr.rawOperands rest)
  | .unary loc op operand =>
    slotted .unary loc (data := .unary op) fun | Slot.Single.value => some operand.raw
  | .await loc operand => slotted .await loc fun | Slot.Single.value => some operand.raw
  | .cast loc operand type =>
    slotted .cast loc fun
      | Slot.Typed.operand => some operand.raw
      | .type => some type.raw
  | .typeTest loc negated operand type =>
    slotted .typeTest loc (attrs := attributes [(.negated, negated)]) fun
      | Slot.Typed.operand => some operand.raw
      | .type => some type.raw
  | .ternary loc branches last =>
    listed .ternaryChain loc (Expr.rawBranches branches ++ [last.raw])
  | .type loc type => slotted .typeOperand loc fun | Slot.Single.value => some type.raw
  | .hole loc why => why.raw loc

def Expr.raw? : Option Expr → Option Raw
  | some expr => some expr.raw
  | none => none

def Expr.raws : List Expr → List Raw
  | [] => []
  | expr :: rest => expr.raw :: Expr.raws rest

def Expr.rawOperands : List (BinaryOp × Expr) → List (BinaryOp × Raw)
  | [] => []
  | (op, operand) :: rest => (op, operand.raw) :: Expr.rawOperands rest

def Expr.rawBranches : List (Expr × Expr) → List Raw
  | [] => []
  | (value, condition) :: rest => value.raw :: condition.raw :: Expr.rawBranches rest

def DictEntry.raw : DictEntry → Raw
  | .entry loc key value =>
    slotted .dictEntry loc fun
      | Slot.Entry.key => some key.raw
      | .value => some value.raw
  | .named loc key value =>
    slotted .namedEntry loc (data := .key key) fun
      | Slot.Single.value => some value.raw
  | .missing loc => Hole.missing.raw loc

def DictEntry.raws : List DictEntry → List Raw
  | [] => []
  | entry :: rest => entry.raw :: DictEntry.raws rest

def Link.raw : Link → Raw
  | .member loc name =>
    leaf .memberLink loc (data := .name name)
  | .call loc args => listed .callLink loc (Arg.raws args)
  | .subscript loc index => slotted .subscriptLink loc fun | Slot.Single.value => some index.raw
  | .typeArgs loc args => listed .typeArgsLink loc (TypeExpr.raws args)
  | .try_ loc => leaf .tryLink loc

def Link.raws : List Link → List Raw
  | [] => []
  | link :: rest => link.raw :: Link.raws rest

def Arg.raw : Arg → Raw
  | .value value => value.raw
  | .named loc name value =>
    slotted .namedArg loc (data := .name (some name)) fun
      | Slot.Single.value => some value.raw

def Arg.raws : List Arg → List Raw
  | [] => []
  | arg :: rest => arg.raw :: Arg.raws rest

def Param.raw : Param → Raw
  | .mk loc rest name type inferred elided default =>
    slotted .param loc (attrs := attributes [(.inferred, inferred), (.rest, rest), (.elided, elided)])
      (data := .name name) fun
        | Slot.Param.type => TypeExpr.raw? type
        | .default => Expr.raw? default

def Param.raws : List Param → List Raw
  | [] => []
  | param :: rest => param.raw :: Param.raws rest

def Param.rawPart : Part (List Param) → Raw
  | .present loc params =>
    listed .list loc (Param.raws params)
  | .missing loc => Hole.missing.raw loc

def Annotation.raw : Annotation → Raw
  | .mk loc name parens args =>
    listed .annotation loc (Expr.raws args) (attrs := attributes [(.parens, parens)])
      (data := .name name)

def Pattern.raw : Pattern → Raw
  | .wildcard loc => leaf .wildcardPattern loc
  | .bind loc name =>
    leaf .bindPattern loc (data := .name name)
  | .value loc value => slotted .valuePattern loc fun | Slot.Single.value => some value.raw
  | .array loc items rest => listed .arrayPattern loc (Pattern.raws items ++ restRaw rest)
  | .dict loc entries rest => listed .dictPattern loc (DictPatternEntry.raws entries ++ restRaw rest)
  | .constructor loc path parts =>
    slotted .constructorPattern loc fun
      | Slot.Constructor.type => some (path.raw 0)
      | .parts => some (ConstructorPart.rawPart parts)
  | .hole loc why => why.raw loc

def Pattern.raw? : Option Pattern → Option Raw
  | some pattern => some pattern.raw
  | none => none

def Pattern.raws : List Pattern → List Raw
  | [] => []
  | pattern :: rest => pattern.raw :: Pattern.raws rest

def Pattern.rawPart : Part (List Pattern) → Raw
  | .present loc patterns => listed .list loc (Pattern.raws patterns)
  | .missing loc => Hole.missing.raw loc

def DictPatternEntry.raw : DictPatternEntry → Raw
  | .entry loc key value =>
    slotted .dictPatternEntry loc fun
      | Slot.Entry.key => some key.raw
      | .value => Pattern.raw? value
  | .missing loc => Hole.missing.raw loc

def DictPatternEntry.raws : List DictPatternEntry → List Raw
  | [] => []
  | entry :: rest => entry.raw :: DictPatternEntry.raws rest

def ConstructorPart.raw : ConstructorPart → Raw
  | .pattern pattern => pattern.raw
  | .field loc name pattern =>
    slotted .fieldPattern loc (data := .name (some name)) fun
      | Slot.Single.value => some pattern.raw

def ConstructorPart.raws : List ConstructorPart → List Raw
  | [] => []
  | part :: rest => part.raw :: ConstructorPart.raws rest

def ConstructorPart.rawPart : Part (List ConstructorPart × Option Loc) → Raw
  | .present loc (parts, rest) => listed .list loc (ConstructorPart.raws parts ++ restRaw rest)
  | .missing loc => Hole.missing.raw loc

def Stmt.raw : Stmt → Raw
  | .var loc name type inferred init =>
    slotted .varDecl loc (attrs := attributes [(.inferred, inferred)]) (data := .name name) fun
        | Slot.Var.annotations => none
        | .type => TypeExpr.raw? type
        | .initializer => Expr.raw? init
        | .accessors => none
  | .const loc name type inferred init =>
    slotted .constDecl loc (attrs := attributes [(.inferred, inferred)]) (data := .name name) fun
        | Slot.Var.annotations => none
        | .type => TypeExpr.raw? type
        | .initializer => some init.raw
        | .accessors => none
  | .expr loc value => slotted .exprStmt loc fun | Slot.Single.value => some value.raw
  | .assign loc op target value =>
    slotted .assignStmt loc (data := .assign op) fun
      | Slot.Assign.target => some target.raw
      | .value => some value.raw
  | .if_ loc branches else_ =>
    listed .ifStmt loc (IfBranch.raws branches ++ ElseBranch.rawOption else_)
  | .while_ loc condition body =>
    slotted .whileStmt loc fun
      | Slot.Branch.condition => some condition.raw
      | .body => some (Stmt.rawPart body)
  | .for_ loc name type iterable body =>
    slotted .forStmt loc (data := .name name) fun
      | Slot.For.type => TypeExpr.raw? type
      | .iterable => some iterable.raw
      | .body => some (Stmt.rawPart body)
  | .match_ loc subject branches =>
    slotted .matchStmt loc fun
      | Slot.Match.subject => some subject.raw
      | .branches => some (MatchBranch.rawPart branches)
  | .return_ loc value => slotted .returnStmt loc fun | Slot.Single.value => Expr.raw? value
  | .assert loc condition message =>
    listed .assertStmt loc (condition.raw :: (Expr.raw? message).toList)
  | .pass loc => leaf .passStmt loc
  | .break_ loc => leaf .breakStmt loc
  | .continue_ loc => leaf .continueStmt loc
  | .breakpoint loc => leaf .breakpointStmt loc
  | .annotation annotation => annotation.raw
  | .skipped loc => skippedRaw loc
  | .hole loc why => why.raw loc

def Stmt.raws : List Stmt → List Raw
  | [] => []
  | stmt :: rest => stmt.raw :: Stmt.raws rest

def Stmt.rawPart : Part (List Stmt) → Raw
  | .present loc stmts => listed .block loc (Stmt.raws stmts)
  | .missing loc => Hole.missing.raw loc

def IfBranch.raw : IfBranch → Raw
  | .mk loc condition body =>
    slotted .ifBranch loc fun
      | Slot.Branch.condition => some condition.raw
      | .body => some (Stmt.rawPart body)

def IfBranch.raws : List IfBranch → List Raw
  | [] => []
  | branch :: rest => branch.raw :: IfBranch.raws rest

def ElseBranch.rawOption : Option ElseBranch → List Raw
  | some (.mk loc body) => [slotted .elseBranch loc fun | Slot.Else.body => some (Stmt.rawPart body)]
  | none => []

def MatchBranch.raw : MatchBranch → Raw
  | .mk loc patterns guard body =>
    slotted .matchBranch loc fun
      | Slot.MatchBranch.patterns => some (Pattern.rawPart patterns)
      | .guard => Expr.raw? guard
      | .body => some (Stmt.rawPart body)

def MatchBranch.raws : List MatchBranch → List Raw
  | [] => []
  | branch :: rest => branch.raw :: MatchBranch.raws rest

def MatchBranch.rawPart : Part (List MatchBranch) → Raw
  | .present loc branches => listed .list loc (MatchBranch.raws branches)
  | .missing loc => Hole.missing.raw loc

end

/-! ## The shape of each declaration -/

/-- A list or block whose items do not hold it. -/
def Part.raw {α : Type} (kind : NodeKind) (item : α → Raw) (part : Part (List α))
    (form : kind.form = .list := by decide) : Raw :=
  match part with
  | .present loc items => .list kind form loc 0 .nothing (items.map item)
  | .missing loc => Hole.missing.raw loc

def Group.raw {α : Type} (item : α → Raw) (group : Group α) (kind : NodeKind := .list)
    (form : kind.form = .list := by decide) : Raw :=
  .list kind form group.loc 0 .nothing (group.items.map item)

def Accessor.raw : Accessor → Raw
  | .setter loc params body =>
    slotted .setterDecl loc fun
      | Slot.Setter.params => some (Param.rawPart params)
      | .body => some (Stmt.rawPart body)
  | .getter loc body =>
    slotted .getterDecl loc fun
      | Slot.Getter.body => some (Stmt.rawPart body)
  | .named loc set function =>
    leaf .namedAccessor loc (attrs := attributes [(.setter, set)]) (data := .name (some function))

def Field.raw (field : Field) : Raw :=
  slotted .field field.loc (data := .name (some field.name)) fun
    | Slot.Field.type => some field.type.raw

def EnumValue.raw (value : EnumValue) : Raw :=
  slotted .enumValue value.loc (data := .name (some value.name)) fun
    | Slot.EnumValue.payload => match value.case with
      | .payload fields => some (Group.raw Field.raw fields)
      | _ => none
    | .value => match value.case with
      | .number number => some number.raw
      | _ => none

def Base.raw : Base → Raw
  | .path of => of.raw 0
  | .script loc file => leaf .literal loc (data := .value (.string file))
  | .missing loc => Hole.missing.raw loc

def Extends.raw (clause : Extends) : Raw :=
  slotted .extendsClause clause.loc fun | Slot.Extends.target => some clause.base.raw

def rawAnnotations (annotations : Option Annotations) : Option Raw :=
  annotations.map (Group.raw Annotation.raw ·)

def rawTypeParams (params : Option TypeParams) : Option Raw :=
  params.map (Group.raw TypeParam.raw ·)

def StructMember.raw : StructMember → Raw
  | .field loc annotations name type inferred init =>
    slotted .varDecl loc (attrs := attributes [(.inferred, inferred)]) (data := .name name) fun
        | Slot.Var.annotations => rawAnnotations annotations
        | .type => TypeExpr.raw? type
        | .initializer => Expr.raw? init
        | .accessors => none
  | .method loc annotations static async name typeParams params ret body =>
    slotted .funcDecl loc (attrs := attributes [(.static, static), (.async, async)])
      (data := .name name) fun
        | Slot.Func.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => some (Stmt.rawPart body)
  | .annotation of => of.raw
  | .comment loc => leaf .commentString loc
  | .pass loc => leaf .passStmt loc
  | .skipped loc => skippedRaw loc

def InterfaceMember.raw : InterfaceMember → Raw
  | .property loc annotations name type =>
    slotted .varDecl loc (data := .name name) fun
      | Slot.Var.annotations => rawAnnotations annotations
      | .type => some type.raw
      | .initializer => none
      | .accessors => none
  | .signal loc annotations name fields =>
    slotted .signalDecl loc (data := .name name) fun
      | Slot.Signal.annotations => rawAnnotations annotations
      | .params => fields.map (Group.raw Field.raw ·)
  | .method loc annotations async name typeParams params ret =>
    slotted .funcDecl loc (attrs := attributes [(.async, async)]) (data := .name name) fun
        | Slot.Func.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => none
  | .annotation of => of.raw
  | .pass loc => leaf .passStmt loc
  | .skipped loc => skippedRaw loc

mutual

def Item.raw : Item → Raw
  | .className loc name typeParams =>
    slotted .classNameClause loc (data := .name name) fun
        | Slot.ClassName.typeParams => rawTypeParams typeParams
  | .extends_ clause => clause.raw
  | .implements clause => clause.raw TypeExpr.raw .implementsClause
  | .annotation of => of.raw
  | .comment loc => leaf .commentString loc
  | .class_ loc annotations pub name typeParams base interfaces body =>
    slotted .classDecl loc (attrs := attributes [(.pub, pub)]) (data := .name name) fun
        | Slot.Class.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .extends_ => base.map Extends.raw
        | .implements => interfaces.map (Group.raw TypeExpr.raw · .implementsClause)
        | .body => some body.raw
  | .var loc annotations pub static name type inferred init accessors =>
    slotted .varDecl loc (attrs := attributes [(.pub, pub), (.static, static), (.inferred, inferred)])
      (data := .name name) fun
        | Slot.Var.annotations => rawAnnotations annotations
        | .type => TypeExpr.raw? type
        | .initializer => Expr.raw? init
        | .accessors => accessors.map (Part.raw .accessorList Accessor.raw ·)
  | .const loc annotations pub name type inferred init =>
    slotted .constDecl loc (attrs := attributes [(.pub, pub), (.inferred, inferred)])
      (data := .name name) fun
        | Slot.Var.annotations => rawAnnotations annotations
        | .type => TypeExpr.raw? type
        | .initializer => some init.raw
        | .accessors => none
  | .func loc annotations pub static async name typeParams params ret body =>
    slotted .funcDecl loc (attrs := attributes [(.pub, pub), (.static, static), (.async, async)])
      (data := .name name) fun
        | Slot.Func.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => body.map Stmt.rawPart
  | .signal loc annotations pub name fields =>
    slotted .signalDecl loc (attrs := attributes [(.pub, pub)]) (data := .name name) fun
        | Slot.Signal.annotations => rawAnnotations annotations
        | .params => fields.map (Group.raw Field.raw ·)
  | .enum loc annotations pub name typeParams values =>
    slotted .enumDecl loc (attrs := attributes [(.pub, pub)]) (data := .name name) fun
        | Slot.Enum.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .values => some (Part.raw .list EnumValue.raw values)
  | .struct loc annotations pub name typeParams body =>
    slotted .structDecl loc (attrs := attributes [(.pub, pub)]) (data := .name name) fun
        | Slot.Struct.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .body => some (Part.raw .block StructMember.raw body)
  | .interface loc annotations pub name typeParams bases body =>
    slotted .interfaceDecl loc (attrs := attributes [(.pub, pub)]) (data := .name name) fun
        | Slot.Interface.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .extends_ => bases.map (Group.raw TypeExpr.raw ·)
        | .body => some (Part.raw .block InterfaceMember.raw body)
  | .pass loc => leaf .passStmt loc
  | .skipped loc => skippedRaw loc

def Item.raws : List Item → List Raw
  | [] => []
  | item :: rest => item.raw :: Item.raws rest

def ClassBody.raw : ClassBody → Raw
  | .block loc items => listed .block loc (Item.raws items)
  | .hole loc why => why.raw loc

end

def Root.raw : Root → Raw
  | .file loc items => listed .file loc (Item.raws items)
  | .item of => of.raw
  | .accessor of => of.raw
  | .block of => Stmt.rawPart of
  | .expr of => of.raw
  | .type of => of.raw

/-! ## The conditions -/

def Raw.kind : Raw → NodeKind
  | .slots kind .. | .list kind .. => kind
  | .chain .. => .binaryChain

def Raw.loc : Raw → Loc
  | .slots _ _ loc .. | .list _ _ loc .. | .chain loc .. => loc

def Raw.data : Raw → Data
  | .slots _ _ _ _ data .. | .list _ _ _ _ data _ => data
  | .chain .. => .nothing

def Raw.has (r : Raw) (attr : Attr) : Bool :=
  match r with
  | .slots _ _ _ attrs .. | .list _ _ _ attrs .. => attrs &&& attr.bit != 0
  | .chain .. => false

/-- The part in one of the slots of its kind. -/
def Raw.part {S : Type} [Slots S] [DecidableEq S] (r : Raw) (slot : S) : Option Raw :=
  match r with
  | .slots _ _ _ _ _ a b c d e => [a, b, c, d, e][(Slots.all (S := S)).idxOf slot]?.join
  | _ => none

/-- The parts of a List kind. -/
def Raw.items : Raw → List Raw
  | .list _ _ _ _ _ items => items
  | _ => []

def Raw.parts : Raw → List Raw
  | .slots _ _ _ _ _ a b c d e => [a, b, c, d, e].filterMap id
  | .list _ _ _ _ _ items => items
  | .chain _ first rest => first :: rest.map (·.2)

mutual

/-- The node and all below it, in preorder. -/
def Raw.nodes : Raw → List Raw
  | .slots kind form loc attrs data a b c d e =>
    .slots kind form loc attrs data a b c d e
      :: (Raw.nodesIn a ++ Raw.nodesIn b ++ Raw.nodesIn c ++ Raw.nodesIn d ++ Raw.nodesIn e)
  | .list kind form loc attrs data items => .list kind form loc attrs data items :: Raw.allNodes items
  | .chain loc first rest => .chain loc first rest :: (first.nodes ++ Raw.operandNodes rest)

def Raw.nodesIn : Option Raw → List Raw
  | some part => part.nodes
  | none => []

def Raw.allNodes : List Raw → List Raw
  | [] => []
  | part :: rest => part.nodes ++ Raw.allNodes rest

def Raw.operandNodes : List (BinaryOp × Raw) → List Raw
  | [] => []
  | (_, operand) :: rest => operand.nodes ++ Raw.operandNodes rest

end

/-- The tokens of the parts lie between two, in their order. -/
def inTokens (lower upper : UInt32) : List Raw → Bool
  | [] => lower ≤ upper
  | part :: rest => lower ≤ part.loc.first && part.loc.first ≤ part.loc.stop && inTokens part.loc.stop upper rest

/-- No token is before the end of a node that would have this one, so it says
that a name is not there. -/
def noIndex : UInt32 := 0xFFFFFFFF

def Ident.isIn (loc : Loc) (name : Ident) : Bool := loc.first ≤ name.token && name.token < loc.stop

/-- Its length in UTF-8 fits the bytes (`text` in Front.TreeWire). -/
def sized (s : String) : Bool := s.utf8ByteSize < 2 ^ 32

def Data.fits (loc : Loc) : Data → Bool
  | .name ident => ident.all (·.isIn loc)
  | .value (.string s) | .value (.stringName s) | .value (.nodePath s) | .key s => sized s
  | .path text => text.all sized
  | _ => true

/-- The kinds that hold what the parser could not read. -/
def recovery (kind : NodeKind) : Bool := kind matches .error | .missing | .tooDeep

/-- A list that is there has an item. -/
def filled (list : Option Raw) : Bool :=
  list.all fun r => !(r matches .list _ _ _ _ _ [])

/-- `:=` stands in place of a type and before a value. -/
def inferredFits (r : Raw) (type value : Option Raw) : Bool :=
  !r.has .inferred || (type.isNone && value.isSome)

/-- Operators of one level (`BinaryOp.level`). -/
def sameLevel : List (BinaryOp × Raw) → Bool
  | [] => false
  | (op, _) :: rest => rest.all fun (other, _) => other.level == op.level

/-- How many of the items are of the kind. -/
def count (kind : NodeKind) (items : List Raw) : Nat := items.countP (·.kind == kind)

/-- What the parser keeps to in a node, whatever errors the file has. -/
def Raw.keeps (r : Raw) : Bool :=
  r.data.says == r.kind.says && r.data.fits r.loc
    -- Only a missing part has no tokens.
    && inTokens r.loc.first r.loc.stop r.parts && (r.loc.first == r.loc.stop) == (r.kind == .missing)
    -- Among its items a file or a block keeps what was skipped.
    && (!r.loc.damaged || !(recovery r.kind || (r.kind matches .file | .block)))
    && match r.kind with
      -- A class says each part of its head once.
      | .file => count .classNameClause r.items ≤ 1 && count .extendsClause r.items ≤ 1
          && count .implementsClause r.items ≤ 1
      | .classDecl =>
        let items := ((r.part Slot.Class.body).map (·.items)).getD []
        filled (r.part Slot.Class.annotations)
          && count .classNameClause items == 0
          && count .extendsClause items + (if (r.part Slot.Class.extends_).isSome then 1 else 0) ≤ 1
          && count .implementsClause items + (if (r.part Slot.Class.implements).isSome then 1 else 0) ≤ 1
      | .varDecl | .constDecl =>
        filled (r.part Slot.Var.annotations)
          && inferredFits r (r.part Slot.Var.type) (r.part Slot.Var.initializer)
      | .funcDecl => filled (r.part Slot.Func.annotations)
      | .signalDecl => filled (r.part Slot.Signal.annotations)
      | .enumDecl => filled (r.part Slot.Enum.annotations)
      | .structDecl => filled (r.part Slot.Struct.annotations)
      | .interfaceDecl => filled (r.part Slot.Interface.annotations) && filled (r.part Slot.Interface.extends_)
      | .param =>
        inferredFits r (r.part Slot.Param.type) (r.part Slot.Param.default)
          && !(r.has .elided && (r.part Slot.Param.default).isSome)
      -- The type of a setter's one parameter is the property's.
      | .setterDecl => (r.part Slot.Setter.params).all fun params =>
          params.items.length ≤ 1 && params.items.all fun param =>
            !param.has .rest && !param.has .elided && param.parts.isEmpty
      | .annotation => r.has .parens || r.items.isEmpty
      | .implementsClause | .typeArgsLink => !r.items.isEmpty
      | .ifStmt => (r.items.head?.map (·.kind)) == some .ifBranch
      | .matchBranch => filled (r.part Slot.MatchBranch.patterns)
      | .postfixChain => 2 ≤ r.items.length
      | .ternaryChain => 3 ≤ r.items.length
      | .binaryChain => match r with
        | .chain _ _ rest => sameLevel rest
        | _ => true
      | _ => true

/-- The parameters that a call may leave out come after the others, and `...xs`
comes last and always may be left out (01 §1.4.1 item 3). -/
def inOrder (params : List Raw) : Bool :=
  go false params
where
  isOptional (param : Raw) : Bool := param.has .elided || (param.kind == .param && (param.part Slot.Param.default).isSome)
  /-- `seen`: one that may be left out came before. -/
  go (seen : Bool) : List Raw → Bool
    | [] => true
    | param :: params =>
      if param.has .rest then params.isEmpty && !isOptional param
      else (isOptional param || !seen) && go (seen || isOptional param) params

/-- A parameter that may be left out has its default where there is a body to
use it, and `...` where there is none. -/
def paramsSuit (body : Bool) (params : Option Raw) : Bool :=
  params.all fun list => inOrder list.items && list.items.all fun param =>
    !(if body then param.has .elided else (param.part Slot.Param.default).isSome)

/-- The arguments by position come before those by name. -/
def argsInOrder : List Raw → Bool
  | [] => true
  | arg :: args => if arg.kind == .namedArg then args.all (·.kind == .namedArg) else argsInOrder args

/-- What holds of a node where the file has no syntax error: nothing is missing,
skipped or cut off, and it is as 01 §1.4 to §1.6 say in what the types leave
open. -/
def Raw.isWhole (r : Raw) : Bool :=
  !recovery r.kind && !r.loc.damaged
    && (match r.data with
      | .name none => (r.kind matches .enumDecl | .lambda)
      | .path none => false
      | _ => true)
    && match r.kind with
      | .block | .accessorList => !r.items.isEmpty
      | .classNameClause => filled (r.part Slot.ClassName.typeParams)
      | .classDecl => filled (r.part Slot.Class.typeParams)
      | .structDecl => filled (r.part Slot.Struct.typeParams)
      | .interfaceDecl => filled (r.part Slot.Interface.typeParams)
      | .enumDecl => filled (r.part Slot.Enum.typeParams) && filled (r.part Slot.Enum.values)
      | .enumValue => filled (r.part Slot.EnumValue.payload)
      | .funcDecl => filled (r.part Slot.Func.typeParams)
          && paramsSuit (r.part Slot.Func.body).isSome (r.part Slot.Func.params)
      | .lambda => paramsSuit true (r.part Slot.Func.params)
      | .funcType => (r.part Slot.FuncType.params).all fun list => inOrder list.items
      | .setterDecl => filled (r.part Slot.Setter.params)
      | .matchStmt => filled (r.part Slot.Match.branches)
      | .callLink => argsInOrder r.items
      -- All entries are `key: value`, or all `name = value`.
      | .dictLiteral => r.items.all (·.kind == .dictEntry) || r.items.all (·.kind == .namedEntry)
      | _ => true

/-- What the parser makes, whatever it is part of. `errors`: the lexer or the
parser has reported an error in the file. -/
structure Raw.Kept (errors : Bool) (r : Raw) : Prop where
  /-- So an id names one node. -/
  ids : (r.nodes.map (·.loc.id)).Pairwise (· < ·)
  keeps : ∀ node ∈ r.nodes, node.keeps
  whole : errors = false → ∀ node ∈ r.nodes, node.isWhole

/-- What the parser makes, of the shape of a tree's root. -/
structure Raw.Valid (errors : Bool) (r : Raw) : Prop extends r.Kept errors where
  /-- Ids and tokens count from the root. -/
  origin : r.loc.id = 0 ∧ r.loc.first = 0

/-- A tree the parser can make: a file, or a part of one. -/
structure Tree where
  /-- The lexer or the parser has reported an error in the file. -/
  errors : Bool
  root : Root
  valid : root.raw.Valid errors

end Syntax
