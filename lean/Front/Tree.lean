/-
The conditions that every tree of the parser meets beyond what the forms of
`Front.Syntax` already say, and `Tree`, a syntax tree that meets them.

All of it is stated on `Raw`, the one shape in which a node of any kind is its
kind, attributes and slots as cst.h has them, the bytes that say what its own
tokens say, and its parts. `raw` gives each form's; nothing else goes through
the forms one by one. `Front.TreeWire` writes a `Raw` as bytes.
-/
import Front.Syntax

namespace Front
open SyntaxKinds

/-! ## Bytes -/

abbrev Bytes := List UInt8

def u32 (n : UInt32) : Bytes :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

def u64 (n : UInt64) : Bytes :=
  u32 n.toUInt32 ++ u32 (n >>> 32).toUInt32

/-- Its length in bytes, then its UTF-8. `sized` says that the length fits. -/
def text (s : String) : Bytes :=
  u32 s.utf8ByteSize.toUInt32 ++ s.toUTF8.toList

def sized (s : String) : Bool := s.utf8ByteSize < 2 ^ 32

/-- `noIndex` twice for a name that is not there: a token is before the end of
its node, so no `Ident` in a tree has that token. -/
def noIndex : UInt32 := 0xFFFFFFFF

def ident (name : Ident) : Bytes := u32 name.name ++ u32 name.token

def identOption : Option Ident → Bytes
  | some name => ident name
  | none => u32 noIndex ++ u32 noIndex

/-- Each name after the first follows a 1; a 0 ends them. -/
def dotted (name : NameId) (members : List NameId) : Bytes :=
  u32 name ++ members.flatMap (fun member => 1 :: u32 member) ++ [0]

/-- A literal's token (`ValueToken`), then its value. -/
def Literal.bytes : Literal → Bytes
  | .int value => ValueToken.int.code :: 0 :: u64 value.toUInt64
  | .twoTo63 => [ValueToken.int.code, 1]
  | .float bits => ValueToken.float.code :: u64 bits
  | .string value => ValueToken.string.code :: text value
  | .stringName value => ValueToken.stringName.code :: text value
  | .nodePath value => ValueToken.nodePath.code :: text value
  | .bool value => [if value then ValueToken.true.code else ValueToken.false.code]
  | .null => [ValueToken.null.code]
  | .none => [ValueToken.identifier.code]

def Literal.sized : Literal → Bool
  | .string value | .stringName value | .nodePath value => Front.sized value
  | _ => true

/-! ## The shape of a node -/

inductive Raw where
  /-- `fits` is what the parser keeps to in this form and the form's type does
  not say. `whole` is false where the form lacks a name or a path that only a
  syntax error takes away. -/
  | node (kind : NodeKind) (loc : Loc) (attrs slots : UInt8) (data : Bytes) (fits whole : Bool)
      (parts : List Raw)
  /-- Between two operands of a `BinaryChain`. -/
  | op (op : BinaryOp)

def attributes (bits : List (Attr × Bool)) : UInt8 :=
  bits.foldl (fun all (attr, on) => if on then all ||| attr.bit else all) 0

/-- A node of a Slots kind, whose parts are what `part` gives for each slot, in
the order of the slots. -/
def slotted {S : Type} [Slots S] (kind : NodeKind) (loc : Loc) (part : S → Option Raw)
    (attrs : UInt8 := 0) (data : Bytes := []) (fits : Bool := true) (whole : Bool := true)
    (_layout : kind.layout = .slots := by rfl) : Raw :=
  let parts := (Slots.all (S := S)).map part
  let mask := parts.foldr (fun part rest => 2 * rest + if part.isSome then 1 else 0) 0
  .node kind loc attrs mask data fits whole (parts.filterMap id)

/-- A node of a Slots kind that has no slots. -/
def leaf (kind : NodeKind) (loc : Loc) (attrs : UInt8 := 0) (data : Bytes := []) (fits : Bool := true)
    (whole : Bool := true) (_layout : kind.layout = .slots := by rfl) : Raw :=
  .node kind loc attrs 0 data fits whole []

/-- A node of a List kind. -/
def listed (kind : NodeKind) (loc : Loc) (parts : List Raw) (attrs : UInt8 := 0) (data : Bytes := [])
    (fits : Bool := true) (whole : Bool := true) (_layout : kind.layout = .list := by rfl) : Raw :=
  .node kind loc attrs 0 data fits whole parts

def Hole.raw (loc : Loc) : Hole → Raw
  | .missing => leaf .missing loc
  | .tooDeep => listed .tooDeep loc []

def skippedRaw (loc : Loc) : Raw := listed .error loc []

def Ident.fits (loc : Loc) (name : Ident) : Bool := loc.first ≤ name.token && name.token < loc.stop

/-- `:=` stands in place of a type and before a value. -/
def inferredFits (inferred : Bool) (type : Option TypeExpr) (value : Bool) : Bool :=
  !inferred || (type.isNone && value)

/-! ## The shape of each form -/

mutual

def TypeExpr.raw : TypeExpr → Raw
  | .path loc name members args options =>
    listed .typeName loc (TypeExpr.raws args) (attrs := options) (data := dotted name members)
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

def FuncTypeParam.raw : FuncTypeParam → Raw
  | .param loc elided type =>
    slotted .funcTypeParam loc (attrs := attributes [(.elided, elided)]) fun
      | Slot.Single.value => some type.raw
  | .missing loc => Hole.missing.raw loc

def FuncTypeParam.raws : List FuncTypeParam → List Raw
  | [] => []
  | param :: rest => param.raw :: FuncTypeParam.raws rest

def FuncTypeParam.rawPart : Part (List FuncTypeParam) → Raw
  | .present loc params => listed .list loc (FuncTypeParam.raws params)
  | .missing loc => Hole.missing.raw loc

end

def TypeExpr.isHole : TypeExpr → Bool
  | .hole .. => true
  | _ => false

def sameLevel : List (BinaryOp × Expr) → Bool
  | [] => false
  | (op, _) :: rest => rest.all (·.1.level == op.level)

mutual

def Expr.raw : Expr → Raw
  | .name loc name => leaf .name loc (data := ValueToken.identifier.code :: u32 name)
  | .super loc => leaf .name loc (data := [ValueToken.super.code])
  | .self loc => leaf .selfExpr loc
  | .literal loc value => leaf .literal loc (data := value.bytes) (fits := value.sized)
  | .getNode loc (some path) => leaf .getNode loc (data := 1 :: text path) (fits := sized path)
  | .getNode loc none => leaf .getNode loc (data := [0]) (whole := false)
  | .array loc elements => listed .arrayLiteral loc (Expr.raws elements)
  | .dict loc entries => listed .dictLiteral loc (DictEntry.raws entries)
  | .paren loc inner => slotted .paren loc fun | Slot.Single.value => some inner.raw
  | .lambda loc async name params ret body =>
    slotted .lambda loc (attrs := attributes [(.async, async)]) (data := identOption name)
      (fits := name.all (·.fits loc)) fun
        | Slot.Func.annotations => none
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => some (Stmt.rawPart body)
  | .postfix loc base links =>
    listed .postfixChain loc (base.raw :: Link.raws links) (fits := !links.isEmpty)
  | .binary loc first rest =>
    listed .binaryChain loc (first.raw :: Expr.rawOperands rest) (fits := sameLevel rest)
  | .unary loc op operand =>
    slotted .unary loc (data := [op.code]) fun | Slot.Single.value => some operand.raw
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
    listed .ternaryChain loc (Expr.rawBranches branches ++ [last.raw]) (fits := !branches.isEmpty)
  | .hole loc why => why.raw loc

def Expr.raw? : Option Expr → Option Raw
  | some expr => some expr.raw
  | none => none

def Expr.raws : List Expr → List Raw
  | [] => []
  | expr :: rest => expr.raw :: Expr.raws rest

def Expr.rawOperands : List (BinaryOp × Expr) → List Raw
  | [] => []
  | (op, operand) :: rest => .op op :: operand.raw :: Expr.rawOperands rest

def Expr.rawBranches : List (Expr × Expr) → List Raw
  | [] => []
  | (value, condition) :: rest => value.raw :: condition.raw :: Expr.rawBranches rest

def DictEntry.raw : DictEntry → Raw
  | .entry loc named key value =>
    slotted .dictEntry loc (attrs := attributes [(.luaStyle, named)]) fun
      | Slot.Entry.key => some key.raw
      | .value => some value.raw
  | .missing loc => Hole.missing.raw loc

def DictEntry.raws : List DictEntry → List Raw
  | [] => []
  | entry :: rest => entry.raw :: DictEntry.raws rest

def Link.raw : Link → Raw
  | .member loc name =>
    leaf .memberLink loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome)
  | .call loc args => listed .callLink loc (Arg.raws args)
  | .subscript loc args => listed .subscriptLink loc (Expr.raws args) (fits := !args.isEmpty)
  | .try_ loc => leaf .tryLink loc

def Link.raws : List Link → List Raw
  | [] => []
  | link :: rest => link.raw :: Link.raws rest

def Arg.raw : Arg → Raw
  | .value value => value.raw
  | .named loc name value =>
    slotted .namedArg loc (data := ident name) (fits := name.fits loc) fun
      | Slot.Single.value => some value.raw

def Arg.raws : List Arg → List Raw
  | [] => []
  | arg :: rest => arg.raw :: Arg.raws rest

def Param.raw : Param → Raw
  | .mk loc rest name type inferred elided default =>
    slotted .param loc (attrs := attributes [(.inferred, inferred), (.rest, rest), (.elided, elided)])
      (data := identOption name) (whole := name.isSome)
      (fits := name.all (·.fits loc) && inferredFits inferred type (elided || default.isSome)
        && !(elided && default.isSome)) fun
        | Slot.Param.type => TypeExpr.raw? type
        | .default => Expr.raw? default

def Param.raws : List Param → List Raw
  | [] => []
  | param :: rest => param.raw :: Param.raws rest

def Param.rawPart : Part (List Param) → Raw
  | .present loc params => listed .list loc (Param.raws params)
  | .missing loc => Hole.missing.raw loc

def Annotation.raw : Annotation → Raw
  | .mk loc name parens args =>
    listed .annotation loc (AnnotationArg.raws args) (attrs := attributes [(.parens, parens)])
      (data := identOption name) (whole := name.isSome)
      (fits := name.all (·.fits loc) && (parens || args.isEmpty) && args.all fun
        | .value _ => true
        | .type type => !type.isHole)

def AnnotationArg.raw : AnnotationArg → Raw
  | .value value => value.raw
  | .type type => type.raw

def AnnotationArg.raws : List AnnotationArg → List Raw
  | [] => []
  | arg :: rest => arg.raw :: AnnotationArg.raws rest

def Pattern.raw : Pattern → Raw
  | .wildcard loc => leaf .wildcardPattern loc
  | .bind loc name =>
    leaf .bindPattern loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome)
  | .value loc value => slotted .valuePattern loc fun | Slot.Single.value => some value.raw
  | .array loc items => listed .arrayPattern loc (ArrayPatternItem.raws items)
  | .dict loc items => listed .dictPattern loc (DictPatternItem.raws items)
  | .constructor loc name members parts =>
    listed .constructorPattern loc (ConstructorPart.raws parts) (data := dotted name members)
  | .hole loc why => why.raw loc

def Pattern.raw? : Option Pattern → Option Raw
  | some pattern => some pattern.raw
  | none => none

def Pattern.raws : List Pattern → List Raw
  | [] => []
  | pattern :: rest => pattern.raw :: Pattern.raws rest

def Pattern.rawPart : Part (List Pattern) → Raw
  | .present loc patterns => listed .list loc (Pattern.raws patterns) (fits := !patterns.isEmpty)
  | .missing loc => Hole.missing.raw loc

def ArrayPatternItem.raw : ArrayPatternItem → Raw
  | .pattern pattern => pattern.raw
  | .rest loc => leaf .restPattern loc

def ArrayPatternItem.raws : List ArrayPatternItem → List Raw
  | [] => []
  | item :: rest => item.raw :: ArrayPatternItem.raws rest

def DictPatternItem.raw : DictPatternItem → Raw
  | .entry loc key value =>
    slotted .dictPatternEntry loc fun
      | Slot.Entry.key => some key.raw
      | .value => Pattern.raw? value
  | .rest loc => leaf .restPattern loc
  | .missing loc => Hole.missing.raw loc

def DictPatternItem.raws : List DictPatternItem → List Raw
  | [] => []
  | item :: rest => item.raw :: DictPatternItem.raws rest

def ConstructorPart.raw : ConstructorPart → Raw
  | .pattern pattern => pattern.raw
  | .field loc name pattern =>
    slotted .fieldPattern loc (data := ident name) (fits := name.fits loc) fun
      | Slot.Single.value => some pattern.raw
  | .rest loc => leaf .restPattern loc

def ConstructorPart.raws : List ConstructorPart → List Raw
  | [] => []
  | part :: rest => part.raw :: ConstructorPart.raws rest

def Stmt.raw : Stmt → Raw
  | .var loc name type inferred init =>
    slotted .varDecl loc (attrs := attributes [(.inferred, inferred)]) (data := identOption name)
      (fits := name.all (·.fits loc) && inferredFits inferred type init.isSome) (whole := name.isSome) fun
        | Slot.Var.annotations => none
        | .type => TypeExpr.raw? type
        | .initializer => Expr.raw? init
        | .accessors => none
  | .const loc name type inferred init =>
    slotted .constDecl loc (attrs := attributes [(.inferred, inferred)]) (data := identOption name)
      (fits := name.all (·.fits loc) && inferredFits inferred type true) (whole := name.isSome) fun
        | Slot.Var.annotations => none
        | .type => TypeExpr.raw? type
        | .initializer => some init.raw
        | .accessors => none
  | .expr loc value => slotted .exprStmt loc fun | Slot.Single.value => some value.raw
  | .assign loc op target value =>
    slotted .assignStmt loc (data := [op.code]) fun
      | Slot.Assign.target => some target.raw
      | .value => some value.raw
  | .if_ loc branches else_ =>
    listed .ifStmt loc (IfBranch.raws branches ++ ElseBranch.rawOption else_) (fits := !branches.isEmpty)
  | .while_ loc condition body =>
    slotted .whileStmt loc fun
      | Slot.Branch.condition => some condition.raw
      | .body => some (Stmt.rawPart body)
  | .for_ loc name type iterable body =>
    slotted .forStmt loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome) fun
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
    (layout : kind.layout = .list := by rfl) : Raw :=
  match part with
  | .present loc items => listed kind loc (items.map item) (_layout := layout)
  | .missing loc => Hole.missing.raw loc

def Group.raw {α : Type} (item : α → Raw) (group : Group α) (kind : NodeKind := .list)
    (nonempty : Bool := true) (layout : kind.layout = .list := by rfl) : Raw :=
  listed kind group.loc (group.items.map item) (fits := !nonempty || !group.items.isEmpty) (_layout := layout)

/-- The one parameter of a setter, whose type is the property's. -/
def setterParams : Params → Bool
  | .present _ [] => true
  | .present _ [.mk _ rest _ type inferred elided default] =>
    !rest && type.isNone && !inferred && !elided && default.isNone
  | .present .. => false
  | .missing _ => true

def Accessor.raw : Accessor → Raw
  | .setter loc async params body =>
    slotted .setterDecl loc (attrs := attributes [(.async, async)]) (fits := setterParams params) fun
      | Slot.Setter.params => some (Param.rawPart params)
      | .body => some (Stmt.rawPart body)
  | .getter loc async parens body =>
    slotted .getterDecl loc (attrs := attributes [(.async, async), (.parens, parens)]) fun
      | Slot.Getter.body => some (Stmt.rawPart body)
  | .named loc set function =>
    leaf .namedAccessor loc (attrs := attributes [(.setter, set)]) (data := ident function)
      (fits := function.fits loc)

def PayloadField.raw (field : PayloadField) : Raw :=
  slotted .payloadField field.loc (data := ident field.name) (fits := field.name.fits field.loc) fun
    | Slot.Field.type => some field.type.raw

def EnumValue.raw (value : EnumValue) : Raw :=
  slotted .enumValue value.loc (data := ident value.name) (fits := value.name.fits value.loc) fun
    | Slot.EnumValue.payload => value.payload.map (Group.raw PayloadField.raw · (nonempty := false))
    | .value => Expr.raw? value.value

def Base.raw : Base → Raw
  | .names loc name members => listed .typeName loc [] (data := dotted name members)
  | .path loc script =>
    leaf .literal loc (data := (Literal.string script).bytes) (fits := sized script)
  | .missing loc => Hole.missing.raw loc

def Extends.raw (clause : Extends) : Raw :=
  slotted .extendsClause clause.loc fun | Slot.Extends.target => some clause.base.raw

def Param.rawPart? : Option Params → Option Raw
  | some params => some (Param.rawPart params)
  | none => none

def rawAnnotations (annotations : Option (Group Annotation)) : Option Raw :=
  annotations.map (Group.raw Annotation.raw ·)

def StructMember.raw : StructMember → Raw
  | .field loc name type inferred init =>
    slotted .varDecl loc (attrs := attributes [(.inferred, inferred)]) (data := identOption name)
      (fits := name.all (·.fits loc) && inferredFits inferred type init.isSome) (whole := name.isSome) fun
        | Slot.Var.annotations => none
        | .type => TypeExpr.raw? type
        | .initializer => Expr.raw? init
        | .accessors => none
  | .method loc static async name params ret body =>
    slotted .funcDecl loc (attrs := attributes [(.static, static), (.async, async)])
      (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Func.annotations => none
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => some (Stmt.rawPart body)
  | .pass loc => leaf .passStmt loc
  | .skipped loc => skippedRaw loc

def InterfaceMember.raw : InterfaceMember → Raw
  | .property loc annotations name type =>
    slotted .varDecl loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome) fun
      | Slot.Var.annotations => rawAnnotations annotations
      | .type => some type.raw
      | .initializer => none
      | .accessors => none
  | .signal loc name params =>
    slotted .signalDecl loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome) fun
      | Slot.Signal.annotations => none
      | .params => Param.rawPart? params
  | .method loc async name params ret =>
    slotted .funcDecl loc (attrs := attributes [(.async, async)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Func.annotations => none
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => none
  | .pass loc => leaf .passStmt loc
  | .skipped loc => skippedRaw loc

/-- `class_name` is of the file's class alone, and `pass` of an inner one's body. -/
def Item.inFile : Item → Bool
  | .pass _ => false
  | _ => true

def Item.inClass : Item → Bool
  | .className .. => false
  | _ => true

mutual

def Item.raw : Item → Raw
  | .className loc name =>
    leaf .classNameClause loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome)
  | .extends_ clause => clause.raw
  | .implements clause => clause.raw TypeExpr.raw .implementsClause
  | .annotation of => of.raw
  | .comment loc => leaf .commentString loc
  | .class_ loc annotations pub name base interfaces body =>
    slotted .classDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Class.annotations => rawAnnotations annotations
        | .extends_ => base.map Extends.raw
        | .implements => interfaces.map (Group.raw TypeExpr.raw · .implementsClause)
        | .body => some body.raw
  | .var loc annotations pub static name type inferred init accessors =>
    slotted .varDecl loc (attrs := attributes [(.pub, pub), (.static, static), (.inferred, inferred)])
      (data := identOption name)
      (fits := name.all (·.fits loc) && inferredFits inferred type init.isSome) (whole := name.isSome) fun
        | Slot.Var.annotations => rawAnnotations annotations
        | .type => TypeExpr.raw? type
        | .initializer => Expr.raw? init
        | .accessors => accessors.map (Part.raw .accessorList Accessor.raw ·)
  | .const loc annotations pub static name type inferred init =>
    slotted .constDecl loc (attrs := attributes [(.pub, pub), (.static, static), (.inferred, inferred)])
      (data := identOption name)
      (fits := name.all (·.fits loc) && inferredFits inferred type true) (whole := name.isSome) fun
        | Slot.Var.annotations => rawAnnotations annotations
        | .type => TypeExpr.raw? type
        | .initializer => some init.raw
        | .accessors => none
  | .func loc annotations pub static async name params ret body =>
    slotted .funcDecl loc (attrs := attributes [(.pub, pub), (.static, static), (.async, async)])
      (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Func.annotations => rawAnnotations annotations
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => body.map Stmt.rawPart
  | .signal loc annotations pub name params =>
    slotted .signalDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Signal.annotations => rawAnnotations annotations
        | .params => Param.rawPart? params
  | .enum loc annotations pub name values =>
    slotted .enumDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) fun
        | Slot.Enum.annotations => rawAnnotations annotations
        | .values => some (Part.raw .list EnumValue.raw values)
  | .struct loc annotations pub name body =>
    slotted .structDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Struct.annotations => rawAnnotations annotations
        | .body => some (Part.raw .block StructMember.raw body)
  | .interface loc annotations pub name bases body =>
    slotted .interfaceDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Interface.annotations => rawAnnotations annotations
        | .extends_ => bases.map (Group.raw TypeExpr.raw ·)
        | .body => some (Part.raw .block InterfaceMember.raw body)
  | .pass loc => leaf .passStmt loc
  | .skipped loc => skippedRaw loc

def Item.raws : List Item → List Raw
  | [] => []
  | item :: rest => item.raw :: Item.raws rest

def ClassBody.raw : ClassBody → Raw
  | .block loc items => listed .block loc (Item.raws items) (fits := items.all Item.inClass)
  | .hole loc why => why.raw loc

end

def Root.raw : Root → Raw
  | .file loc items => listed .file loc (Item.raws items) (fits := items.all Item.inFile)
  | .item of => of.raw
  | .accessor of => of.raw
  | .block of => Stmt.rawPart of
  | .expr of => of.raw
  | .type of => of.raw

/-! ## The conditions -/

/-- The kinds that hold what the parser could not read. -/
def recovery (kind : NodeKind) : Bool := kind matches .error | .missing | .tooDeep

/-- A file or block keeps what was skipped in it among its items, and a node of
a recovery kind has no parts. -/
def canBeDamaged (kind : NodeKind) : Bool := !recovery kind && !(kind matches .file | .block)

mutual

/-- The node's tokens lie between `lower` and `upper`, its parts' within its
own and in order, only a missing part has none, and every form fits. -/
def Raw.fits (lower upper : UInt32) : Raw → Bool
  | .node kind loc _ _ _ fits _ parts =>
    lower ≤ loc.first && loc.first ≤ loc.stop && loc.stop ≤ upper
      && (loc.first == loc.stop) == (kind == .missing)
      && (!loc.damaged || canBeDamaged kind)
      && fits && Raw.fitAll loc.first loc.stop parts
  | .op _ => true

def Raw.fitAll (lower upper : UInt32) : List Raw → Bool
  | [] => true
  | part :: rest =>
    part.fits lower upper && Raw.fitAll (match part with | .node _ loc .. => loc.stop | .op _ => lower) upper rest

end

mutual

/-- No syntax error is to be seen: nothing is missing, skipped or cut off. -/
def Raw.isWhole : Raw → Bool
  | .node kind loc _ _ _ _ whole parts => !recovery kind && !loc.damaged && whole && Raw.areWhole parts
  | .op _ => true

def Raw.areWhole : List Raw → Bool
  | [] => true
  | part :: rest => part.isWhole && Raw.areWhole rest

end

mutual

/-- The ids of the nodes in preorder. -/
def Raw.ids : Raw → List UInt32
  | .node _ loc _ _ _ _ _ parts => loc.id :: Raw.allIds parts
  | .op _ => []

def Raw.allIds : List Raw → List UInt32
  | [] => []
  | part :: rest => part.ids ++ Raw.allIds rest

end

/-- Ids and tokens count from here. -/
def Raw.isOrigin : Raw → Bool
  | .node _ loc .. => loc.id == 0 && loc.first == 0
  | .op _ => false

/-- What the parser makes, of the shape of a tree's root. -/
structure Raw.Valid (errors : Bool) (r : Raw) : Prop where
  origin : r.isOrigin
  /-- So an id names one node. -/
  ids : r.ids.Pairwise (· < ·)
  fits : r.fits 0 noIndex
  /-- What is missing, skipped or cut off is a syntax error of the file. -/
  whole : errors = false → r.isWhole

/-- A tree the parser can make: a file, or a part of one. -/
structure Tree where
  /-- The lexer or the parser has reported an error in the file. -/
  errors : Bool
  root : Root
  valid : root.raw.Valid errors

end Front
