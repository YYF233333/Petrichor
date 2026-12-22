/-
The conditions that every tree of the parser meets beyond what the forms of
`Front.Syntax` already say, and `Tree`, a syntax tree that meets them.

All of it is stated on `Raw`, the one shape in which a node of any kind is its
kind, attributes and slots as cst.h has them, the bytes that say what its own
tokens say, and its parts. `raw` gives each form's; nothing else goes through
the forms one by one. `Front.TreeWire` writes a `Raw` as bytes.
-/
import Front.Syntax

namespace Syntax
open SyntaxKinds
open Types (NameId)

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
  | .string value | .stringName value | .nodePath value => Syntax.sized value
  | _ => true

/-! ## The shape of a node -/

inductive Raw where
  /-- `fits` is what the parser keeps to in this form and the form's type does
  not say. `whole` is false where the form lacks what only a syntax error takes
  away: a name, a path, or the first item of a block or list that needs one. -/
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

/-- The parameters that a call may leave out come after the others, and `...xs`
comes last and always may be left out (01 §1.4.1 item 3). -/
def inOrder {α : Type} (rest optional : α → Bool) (params : List α) : Bool :=
  go false params
where
  /-- `seen`: one that may be left out came before. -/
  go (seen : Bool) : List α → Bool
    | [] => true
    | param :: params =>
      if rest param then params.isEmpty && !optional param
      else (optional param || !seen) && go (seen || optional param) params

def Param.isRest : Param → Bool
  | .mk _ rest .. => rest

def Param.isElided : Param → Bool
  | .mk _ _ _ _ _ elided _ => elided

def Param.hasDefault : Param → Bool
  | .mk _ _ _ _ _ _ default => default.isSome

def Params.all (holds : Param → Bool) : Part (List Param) → Bool
  | .present _ params => params.all holds
  | .missing _ => true

/-- A parameter that may be left out has its default where there is a body to
use it, and `...` where there is none. -/
def paramsSuit (body : Bool) : Part (List Param) → Bool :=
  Params.all fun param => !(if body then param.isElided else param.hasDefault)

def FuncTypeParam.isRest : FuncTypeParam → Bool
  | .param _ rest .. => rest
  | .missing _ => false

def FuncTypeParam.isElided : FuncTypeParam → Bool
  | .param _ _ elided _ => elided
  | .missing _ => false

/-- The arguments by position come before those by name. -/
def argsInOrder : List Arg → Bool
  | [] => true
  | .value _ :: args => argsInOrder args
  | .named .. :: args => args.all (· matches .named ..)

/-- The entries are all `key: value` or all `name = value`. -/
def oneStyle (entries : List DictEntry) : Bool :=
  entries.all (· matches .entry ..) || entries.all (· matches .named ..)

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
  | .mk loc name args => listed .typeSegment loc (TypeExpr.raws args) (data := u32 name)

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
    listed .list loc (FuncTypeParam.raws params) (whole := inOrder (·.isRest) (·.isElided) params)
  | .missing loc => Hole.missing.raw loc

end

def Constraint.raw : Constraint → Raw
  | .path of => of.raw 0
  | .missing loc => Hole.missing.raw loc

def TypeParam.raw (param : TypeParam) : Raw :=
  listed .typeParam param.loc (param.constraints.map Constraint.raw) (data := ident param.name)
    (fits := param.name.fits param.loc)

/-- A `..`, which only ends the parts of a pattern. -/
def restRaw : Option Loc → List Raw
  | some loc => [leaf .restPattern loc]
  | none => []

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
  | .dict loc entries => listed .dictLiteral loc (DictEntry.raws entries) (whole := oneStyle entries)
  | .paren loc inner => slotted .paren loc fun | Slot.Single.value => some inner.raw
  | .lambda loc async name params ret body =>
    slotted .lambda loc (attrs := attributes [(.async, async)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := paramsSuit true params) fun
        | Slot.Func.annotations => none
        | .typeParams => none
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
  | .type loc type => slotted .typeOperand loc fun | Slot.Single.value => some type.raw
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
  | .entry loc key value =>
    slotted .dictEntry loc fun
      | Slot.Entry.key => some key.raw
      | .value => some value.raw
  | .named loc key value =>
    slotted .namedEntry loc (data := text key) (fits := sized key) fun
      | Slot.Single.value => some value.raw
  | .missing loc => Hole.missing.raw loc

def DictEntry.raws : List DictEntry → List Raw
  | [] => []
  | entry :: rest => entry.raw :: DictEntry.raws rest

def Link.raw : Link → Raw
  | .member loc name =>
    leaf .memberLink loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome)
  | .call loc args => listed .callLink loc (Arg.raws args) (whole := argsInOrder args)
  | .subscript loc index => slotted .subscriptLink loc fun | Slot.Single.value => some index.raw
  | .typeArgs loc args => listed .typeArgsLink loc (TypeExpr.raws args) (fits := !args.isEmpty)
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
      (fits := name.all (·.fits loc) && inferredFits inferred type default.isSome
        && !(elided && default.isSome)) fun
        | Slot.Param.type => TypeExpr.raw? type
        | .default => Expr.raw? default

def Param.raws : List Param → List Raw
  | [] => []
  | param :: rest => param.raw :: Param.raws rest

def Param.rawPart : Part (List Param) → Raw
  | .present loc params =>
    listed .list loc (Param.raws params)
      (whole := inOrder (·.isRest) (fun param => param.isElided || param.hasDefault) params)
  | .missing loc => Hole.missing.raw loc

def Annotation.raw : Annotation → Raw
  | .mk loc name parens args =>
    listed .annotation loc (Expr.raws args) (attrs := attributes [(.parens, parens)])
      (data := identOption name) (whole := name.isSome)
      (fits := name.all (·.fits loc) && (parens || args.isEmpty))

def Pattern.raw : Pattern → Raw
  | .wildcard loc => leaf .wildcardPattern loc
  | .bind loc name =>
    leaf .bindPattern loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome)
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
  | .present loc patterns => listed .list loc (Pattern.raws patterns) (fits := !patterns.isEmpty)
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
    slotted .fieldPattern loc (data := ident name) (fits := name.fits loc) fun
      | Slot.Single.value => some pattern.raw

def ConstructorPart.raws : List ConstructorPart → List Raw
  | [] => []
  | part :: rest => part.raw :: ConstructorPart.raws rest

def ConstructorPart.rawPart : Part (List ConstructorPart × Option Loc) → Raw
  | .present loc (parts, rest) => listed .list loc (ConstructorPart.raws parts ++ restRaw rest)
  | .missing loc => Hole.missing.raw loc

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
  | .present loc stmts => listed .block loc (Stmt.raws stmts) (whole := !stmts.isEmpty)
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
  | .present loc branches => listed .list loc (MatchBranch.raws branches) (whole := !branches.isEmpty)
  | .missing loc => Hole.missing.raw loc

end

/-! ## The shape of each declaration -/

/-- A list or block whose items do not hold it, and which needs one. -/
def Part.raw {α : Type} (kind : NodeKind) (item : α → Raw) (part : Part (List α))
    (layout : kind.layout = .list := by rfl) : Raw :=
  match part with
  | .present loc items => listed kind loc (items.map item) (whole := !items.isEmpty) (_layout := layout)
  | .missing loc => Hole.missing.raw loc

/-- A group needs an item too. The parser makes one without any only where
`brackets` tell that it is there. -/
def Group.raw {α : Type} (item : α → Raw) (group : Group α) (kind : NodeKind := .list)
    (brackets : Bool := false) (layout : kind.layout = .list := by rfl) : Raw :=
  let some? := !group.items.isEmpty
  listed kind group.loc (group.items.map item) (fits := brackets || some?) (whole := some?) (_layout := layout)

/-- The one parameter of a setter, whose type is the property's. -/
def setterParams : Params → Bool
  | .present _ [] => true
  | .present _ [.mk _ rest _ type _ elided default] =>
    !rest && type.isNone && !elided && default.isNone
  | .present .. => false
  | .missing _ => true

/-- A signal says what it gives: all of it, always. -/
def signalParams (params : Option Params) : Bool :=
  params.all (Params.all fun param => !param.isRest && !param.isElided && !param.hasDefault)

def Accessor.raw : Accessor → Raw
  | .setter loc params body =>
    slotted .setterDecl loc (fits := setterParams params) (whole := !(params matches .present _ [])) fun
      | Slot.Setter.params => some (Param.rawPart params)
      | .body => some (Stmt.rawPart body)
  | .getter loc body =>
    slotted .getterDecl loc fun
      | Slot.Getter.body => some (Stmt.rawPart body)
  | .named loc set function =>
    leaf .namedAccessor loc (attrs := attributes [(.setter, set)]) (data := ident function)
      (fits := function.fits loc)

def PayloadField.raw (field : PayloadField) : Raw :=
  slotted .payloadField field.loc (data := ident field.name) (fits := field.name.fits field.loc) fun
    | Slot.Field.type => some field.type.raw

def EnumValue.raw (value : EnumValue) : Raw :=
  slotted .enumValue value.loc (data := ident value.name) (fits := value.name.fits value.loc) fun
    | Slot.EnumValue.payload => match value.case with
      | .payload fields => some (Group.raw PayloadField.raw fields (brackets := true))
      | _ => none
    | .value => match value.case with
      | .number number => some number.raw
      | _ => none

def Base.raw : Base → Raw
  | .path of => of.raw 0
  | .script loc file => leaf .literal loc (data := (Literal.string file).bytes) (fits := sized file)
  | .missing loc => Hole.missing.raw loc

def Extends.raw (clause : Extends) : Raw :=
  slotted .extendsClause clause.loc fun | Slot.Extends.target => some clause.base.raw

def Param.rawPart? : Option Params → Option Raw
  | some params => some (Param.rawPart params)
  | none => none

def rawAnnotations (annotations : Option Annotations) : Option Raw :=
  annotations.map (Group.raw Annotation.raw ·)

def rawTypeParams (params : Option TypeParams) : Option Raw :=
  params.map (Group.raw TypeParam.raw · (brackets := true))

def StructMember.raw : StructMember → Raw
  | .field loc annotations name type inferred init =>
    slotted .varDecl loc (attrs := attributes [(.inferred, inferred)]) (data := identOption name)
      (fits := name.all (·.fits loc) && inferredFits inferred type init.isSome) (whole := name.isSome) fun
        | Slot.Var.annotations => rawAnnotations annotations
        | .type => TypeExpr.raw? type
        | .initializer => Expr.raw? init
        | .accessors => none
  | .method loc annotations static async name typeParams params ret body =>
    slotted .funcDecl loc (attrs := attributes [(.static, static), (.async, async)])
      (data := identOption name) (fits := name.all (·.fits loc))
      (whole := name.isSome && paramsSuit true params) fun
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
    slotted .varDecl loc (data := identOption name) (fits := name.all (·.fits loc)) (whole := name.isSome) fun
      | Slot.Var.annotations => rawAnnotations annotations
      | .type => some type.raw
      | .initializer => none
      | .accessors => none
  | .signal loc annotations name params =>
    slotted .signalDecl loc (data := identOption name)
      (fits := name.all (·.fits loc) && signalParams params) (whole := name.isSome) fun
      | Slot.Signal.annotations => rawAnnotations annotations
      | .params => Param.rawPart? params
  | .method loc annotations async name typeParams params ret =>
    slotted .funcDecl loc (attrs := attributes [(.async, async)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome && paramsSuit false params) fun
        | Slot.Func.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => none
  | .annotation of => of.raw
  | .pass loc => leaf .passStmt loc
  | .skipped loc => skippedRaw loc

/-- A class says each part of its head once: `names`, `bases` and `interfaces`
say how many `class_name`, `extends` and `implements` lines may stand among its
items. -/
def headOnce (items : List Item) (names bases interfaces : Nat) : Bool :=
  items.countP (· matches .className ..) ≤ names
    && items.countP (· matches .extends_ _) ≤ bases
    && items.countP (· matches .implements _) ≤ interfaces

def ClassBody.items : ClassBody → List Item
  | .block _ items => items
  | .hole .. => []

mutual

def Item.raw : Item → Raw
  | .className loc name typeParams =>
    slotted .classNameClause loc (data := identOption name) (fits := name.all (·.fits loc))
      (whole := name.isSome) fun
        | Slot.ClassName.typeParams => rawTypeParams typeParams
  | .extends_ clause => clause.raw
  | .implements clause => clause.raw TypeExpr.raw .implementsClause
  | .annotation of => of.raw
  | .comment loc => leaf .commentString loc
  | .class_ loc annotations pub name typeParams base interfaces body =>
    slotted .classDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)
        && headOnce body.items 0 (if base.isSome then 0 else 1) (if interfaces.isSome then 0 else 1))
      (whole := name.isSome) fun
        | Slot.Class.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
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
  | .const loc annotations pub name type inferred init =>
    slotted .constDecl loc (attrs := attributes [(.pub, pub), (.inferred, inferred)])
      (data := identOption name)
      (fits := name.all (·.fits loc) && inferredFits inferred type true) (whole := name.isSome) fun
        | Slot.Var.annotations => rawAnnotations annotations
        | .type => TypeExpr.raw? type
        | .initializer => some init.raw
        | .accessors => none
  | .func loc annotations pub static async name typeParams params ret body =>
    slotted .funcDecl loc (attrs := attributes [(.pub, pub), (.static, static), (.async, async)])
      (data := identOption name) (fits := name.all (·.fits loc))
      (whole := name.isSome && paramsSuit body.isSome params) fun
        | Slot.Func.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .params => some (Param.rawPart params)
        | .return_ => TypeExpr.raw? ret
        | .body => body.map Stmt.rawPart
  | .signal loc annotations pub name params =>
    slotted .signalDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc) && signalParams params) (whole := name.isSome) fun
        | Slot.Signal.annotations => rawAnnotations annotations
        | .params => Param.rawPart? params
  | .enum loc annotations pub name typeParams values =>
    slotted .enumDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) fun
        | Slot.Enum.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .values => some (Part.raw .list EnumValue.raw values)
  | .struct loc annotations pub name typeParams body =>
    slotted .structDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome) fun
        | Slot.Struct.annotations => rawAnnotations annotations
        | .typeParams => rawTypeParams typeParams
        | .body => some (Part.raw .block StructMember.raw body)
  | .interface loc annotations pub name typeParams bases body =>
    slotted .interfaceDecl loc (attrs := attributes [(.pub, pub)]) (data := identOption name)
      (fits := name.all (·.fits loc)) (whole := name.isSome) fun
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
  | .block loc items => listed .block loc (Item.raws items) (whole := !items.isEmpty)
  | .hole loc why => why.raw loc

end

def Root.raw : Root → Raw
  | .file loc items => listed .file loc (Item.raws items) (fits := headOnce items 1 1 1)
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

end Syntax
