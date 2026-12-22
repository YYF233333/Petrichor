/-
From bytes back to a syntax tree, in three passes that each do one thing:

- `Raw.read` reads nodes of any kind alike and knows nothing of the forms;
- `Raw.check` decides the conditions of `Raw.Valid`, going over the nodes once;
- `Root.ofRaw?` finds the form that each node stands for.

`readRoot` runs them. It is checked on the trees of real sources by
`lake exe syntax-check`, not proved.
-/
import Front.TreeWire

namespace Syntax
open SyntaxKinds
open Types (NameId)

/-! ## Reading nodes -/

inductive Read.Result (α : Type) where
  | ok (value : α) (next : Nat)
  | refused (place : Nat)

/-- Reads from a place in the bytes. -/
def Read (α : Type) : Type := ByteArray → Nat → Read.Result α

namespace Read

@[inline] def refuse {α : Type} : Read α := fun _ i => .refused i

@[inline] protected def pure {α : Type} (value : α) : Read α := fun _ i => .ok value i

@[inline] protected def bind {α β : Type} (x : Read α) (f : α → Read β) : Read β := fun b i =>
  match x b i with
  | .ok value next => f value b next
  | .refused place => .refused place

instance : Monad Read where
  pure := Read.pure
  bind := Read.bind

@[inline] def check (holds : Bool) : Read Unit := fun _ i => if holds then .ok () i else .refused i

@[inline] def ofOption {α : Type} (value? : Option α) : Read α := fun _ i =>
  match value? with
  | some value => .ok value i
  | none => .refused i

@[inline] def byte : Read UInt8 := fun b i => if h : i < b.size then .ok b[i] (i + 1) else .refused i

@[inline] def join (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

@[inline] def word : Read UInt32 := fun b i =>
  if h : i + 4 ≤ b.size then .ok (join b[i] b[i + 1] b[i + 2] b[i + 3]) (i + 4) else .refused i

def doubleWord : Read UInt64 := do
  let low ← word
  let high ← word
  return low.toUInt64 ||| (high.toUInt64 <<< 32)

def flag : Read Bool := do
  let value ← byte
  check (value ≤ 1)
  return value == 1

def string : Read String := do
  let size ← word
  fun b i =>
    let stop := i + size.toNat
    if stop ≤ b.size then
      match String.fromUTF8? (b.extract i stop) with
      | some value => .ok value stop
      | none => .refused i
    else .refused i

def value : Read Literal := do
  match ValueToken.ofCode? (← byte) with
  | some .int => if ← flag then return .twoTo63 else return .int (← doubleWord).toInt64
  | some .float => return .float (← doubleWord)
  | some .string => return .string (← string)
  | some .stringName => return .stringName (← string)
  | some .nodePath => return .nodePath (← string)
  | some .true => return .bool true
  | some .false => return .bool false
  | some .null => return .null
  | some .identifier => return .none
  | _ => refuse

def data : Says → Read Data
  | .nothing => return .nothing
  | .name => do
    let name ← word
    let token ← word
    if token != noIndex then return .name (some ⟨name, token⟩) else
    check (name == noIndex)
    return .name none
  | .segment => return .segment (← word)
  | .root => do
    match ValueToken.ofCode? (← byte) with
    | some .identifier => return .root (some (← word))
    | some .super => return .root none
    | _ => refuse
  | .value => return .value (← value)
  | .path => do if ← flag then return .path (some (← string)) else return .path none
  | .key => return .key (← string)
  | .unary => return .unary (← ofOption (UnaryOp.ofCode? (← byte)))
  | .assign => return .assign (← ofOption (AssignOp.ofCode? (← byte)))

/-- Whether a list ends here, past its end if so. -/
@[inline] def atEnd : Read Bool := fun b i =>
  if h : i < b.size then if b[i] == listEnd then .ok true (i + 1) else .ok false i else .refused i

structure Head where
  kind : NodeKind
  attrs : UInt8
  mask : UInt8
  loc : Loc

@[inline] def head : Read Head := fun b i =>
  if h : i + 16 ≤ b.size then
    match NodeKind.ofCode? b[i] with
    | none => .refused i
    | some kind =>
      let damaged := b[i + 3]
      if 1 < damaged then .refused (i + 3) else
      .ok { kind, attrs := b[i + 1], mask := b[i + 2], loc := {
          id := join b[i + 4] b[i + 5] b[i + 6] b[i + 7]
          first := join b[i + 8] b[i + 9] b[i + 10] b[i + 11]
          stop := join b[i + 12] b[i + 13] b[i + 14] b[i + 15]
          damaged := damaged == 1 } } (i + 16)
  else .refused i

end Read

open Read in
mutual

/-- The bytes are read with as many steps of recursion as they could need. -/
def Raw.read : Nat → Read Raw
  | 0 => refuse
  | n + 1 => do
    let ⟨kind, attrs, mask, loc⟩ ← head
    match form : kind.form with
    | .slots =>
      check (mask < 32)
      let data ← Read.data kind.says
      let a ← Raw.readSlot n (mask &&& 1 != 0)
      let b ← Raw.readSlot n (mask &&& 2 != 0)
      let c ← Raw.readSlot n (mask &&& 4 != 0)
      let d ← Raw.readSlot n (mask &&& 8 != 0)
      let e ← Raw.readSlot n (mask &&& 16 != 0)
      return .slots kind form loc attrs data a b c d e
    | .list =>
      check (mask == 0)
      let data ← Read.data kind.says
      return .list kind form loc attrs data (← Raw.readItems n)
    | .chain =>
      check (attrs == 0 && mask == 0)
      let first ← Raw.read n
      return .chain loc first (← Raw.readOperands n)

def Raw.readSlot : Nat → Bool → Read (Option Raw)
  | 0, _ => refuse
  | n + 1, present => do if present then return some (← Raw.read n) else return none

def Raw.readItems : Nat → Read (List Raw)
  | 0 => refuse
  | n + 1 => do
    if ← atEnd then return [] else
    let item ← Raw.read n
    return item :: (← Raw.readItems n)

def Raw.readOperands : Nat → Read (List (BinaryOp × Raw))
  | 0 => refuse
  | n + 1 => do
    if ← atEnd then return [] else
    let op ← ofOption (BinaryOp.ofCode? (← byte))
    let operand ← Raw.read n
    return (op, operand) :: (← Raw.readOperands n)

end

/-! ## Checking them -/

mutual

/-- Whether the nodes keep to the conditions, given the least id the first may
have: the least that the next may have. -/
def Raw.check (errors : Bool) : Raw → Nat → Option Nat
  | .slots kind form loc attrs data a b c d e, next =>
    if next ≤ loc.id.toNat && (Raw.slots kind form loc attrs data a b c d e).keeps
        && (errors || (Raw.slots kind form loc attrs data a b c d e).isWhole) then
      Raw.checkSlot errors a (loc.id.toNat + 1) >>= Raw.checkSlot errors b >>= Raw.checkSlot errors c
        >>= Raw.checkSlot errors d >>= Raw.checkSlot errors e
    else none
  | .list kind form loc attrs data items, next =>
    if next ≤ loc.id.toNat && (Raw.list kind form loc attrs data items).keeps
        && (errors || (Raw.list kind form loc attrs data items).isWhole) then
      Raw.checkItems errors items (loc.id.toNat + 1)
    else none
  | .chain loc first rest, next =>
    if next ≤ loc.id.toNat && (Raw.chain loc first rest).keeps && (errors || (Raw.chain loc first rest).isWhole) then
      first.check errors (loc.id.toNat + 1) >>= Raw.checkOperands errors rest
    else none

def Raw.checkSlot (errors : Bool) : Option Raw → Nat → Option Nat
  | some part, next => part.check errors next
  | none, next => some next

def Raw.checkItems (errors : Bool) : List Raw → Nat → Option Nat
  | [], next => some next
  | item :: rest, next => item.check errors next >>= Raw.checkItems errors rest

def Raw.checkOperands (errors : Bool) : List (BinaryOp × Raw) → Nat → Option Nat
  | [], next => some next
  | (_, operand) :: rest, next => operand.check errors next >>= Raw.checkOperands errors rest

end

/-! ## Finding their forms -/

@[inline] def on (attrs : UInt8) (attr : Attr) : Bool := attrs &&& attr.bit != 0

/-- The attributes are these and no other. -/
@[inline] def exactly (attrs : UInt8) (bits : List (Attr × Bool)) : Option Unit :=
  if attrs == attributes bits then some () else none

def Hole.ofRaw? : Raw → Option (Loc × Hole)
  | .slots .missing _ loc 0 .nothing none none none none none => some (loc, .missing)
  | .list .tooDeep _ loc 0 .nothing [] => some (loc, .tooDeep)
  | _ => none

def missing? : Raw → Option Loc
  | .slots .missing _ loc 0 .nothing none none none none none => some loc
  | _ => none

/-- A last `..`. -/
def rest? : Raw → List Raw → Option Loc
  | .slots .restPattern _ loc 0 .nothing none none none none none, [] => some loc
  | _, _ => none

mutual

def TypeExpr.ofRaw? : Raw → Option TypeExpr
  | .list .typeName _ loc options .nothing items => return .path (← TypePath.ofItems? loc items) options
  | .slots .parenType _ loc options .nothing (some inner) none none none none =>
    return .paren loc (← TypeExpr.ofRaw? inner) options
  | .slots .funcType _ loc attrs .nothing (some params) ret none none none => do
    exactly attrs [(.async, on attrs .async)]
    return .func loc (on attrs .async) (← FuncTypeParam.partOfRaw? params) (← TypeExpr.ofSlot? ret)
  | r => do let (loc, why) ← Hole.ofRaw? r; return .hole loc why

def TypeExpr.ofSlot? : Option Raw → Option (Option TypeExpr)
  | some r => return some (← TypeExpr.ofRaw? r)
  | none => some none

def TypeExpr.ofItems? : List Raw → Option (List TypeExpr)
  | [] => some []
  | r :: rest => return (← TypeExpr.ofRaw? r) :: (← TypeExpr.ofItems? rest)

def TypePath.ofItems? (loc : Loc) : List Raw → Option TypePath
  | [] => none
  | root :: members => do
    let root ← TypeSegment.ofRaw? root
    let (members, cut) ← TypeSegment.ofMembers? members
    return .mk loc root members cut

def TypeSegment.ofRaw? : Raw → Option TypeSegment
  | .list .typeSegment _ loc 0 (.segment name) args => return .mk loc name (← TypeExpr.ofItems? args)
  | _ => none

def TypeSegment.ofMembers? : List Raw → Option (List TypeSegment × Option Loc)
  | [] => some ([], none)
  | [.slots .missing _ loc 0 .nothing none none none none none] => some ([], some loc)
  | r :: rest => do
    let segment ← TypeSegment.ofRaw? r
    let (members, cut) ← TypeSegment.ofMembers? rest
    return (segment :: members, cut)

def FuncTypeParam.ofRaw? : Raw → Option FuncTypeParam
  | .slots .funcTypeParam _ loc attrs .nothing (some type) none none none none => do
    exactly attrs [(.rest, on attrs .rest), (.elided, on attrs .elided)]
    return .param loc (on attrs .rest) (on attrs .elided) (← TypeExpr.ofRaw? type)
  | r => return .missing (← missing? r)

def FuncTypeParam.ofItems? : List Raw → Option (List FuncTypeParam)
  | [] => some []
  | r :: rest => return (← FuncTypeParam.ofRaw? r) :: (← FuncTypeParam.ofItems? rest)

def FuncTypeParam.partOfRaw? : Raw → Option (Part (List FuncTypeParam))
  | .list .list _ loc 0 .nothing params => return .present loc (← FuncTypeParam.ofItems? params)
  | r => return .missing (← missing? r)

end

/-- A type path without a `?` after it. -/
def TypePath.ofRaw? : Raw → Option TypePath
  | .list .typeName _ loc 0 .nothing items => TypePath.ofItems? loc items
  | _ => none

def Constraint.ofRaw? (r : Raw) : Option Constraint :=
  match missing? r with
  | some loc => some (.missing loc)
  | none => return .path (← TypePath.ofRaw? r)

def TypeParam.ofRaw? : Raw → Option TypeParam
  | .list .typeParam _ loc 0 (.name (some name)) constraints =>
    return ⟨loc, name, ← constraints.mapM Constraint.ofRaw?⟩
  | _ => none

mutual

def Expr.ofRaw? : Raw → Option Expr
  | .slots .name _ loc 0 (.root (some name)) none none none none none => some (.name loc name)
  | .slots .name _ loc 0 (.root none) none none none none none => some (.super loc)
  | .slots .selfExpr _ loc 0 .nothing none none none none none => some (.self loc)
  | .slots .literal _ loc 0 (.value value) none none none none none => some (.literal loc value)
  | .slots .getNode _ loc 0 (.path path) none none none none none => some (.getNode loc path)
  | .list .arrayLiteral _ loc 0 .nothing elements => return .array loc (← Expr.ofItems? elements)
  | .list .dictLiteral _ loc 0 .nothing entries => return .dict loc (← DictEntry.ofItems? entries)
  | .slots .paren _ loc 0 .nothing (some inner) none none none none => return .paren loc (← Expr.ofRaw? inner)
  | .slots .lambda _ loc attrs (.name name) none none (some params) ret (some body) => do
    exactly attrs [(.async, on attrs .async)]
    return .lambda loc (on attrs .async) name (← Param.partOfRaw? params) (← TypeExpr.ofSlot? ret)
      (← Stmt.partOfRaw? body)
  | .list .postfixChain _ loc 0 .nothing (base :: links) =>
    return .postfix loc (← Expr.ofRaw? base) (← Link.ofItems? links)
  | .chain loc first rest => return .binary loc (← Expr.ofRaw? first) (← Expr.ofOperands? rest)
  | .slots .unary _ loc 0 (.unary op) (some operand) none none none none =>
    return .unary loc op (← Expr.ofRaw? operand)
  | .slots .await _ loc 0 .nothing (some operand) none none none none => return .await loc (← Expr.ofRaw? operand)
  | .slots .cast _ loc 0 .nothing (some operand) (some type) none none none =>
    return .cast loc (← Expr.ofRaw? operand) (← TypeExpr.ofRaw? type)
  | .slots .typeTest _ loc attrs .nothing (some operand) (some type) none none none => do
    exactly attrs [(.negated, on attrs .negated)]
    return .typeTest loc (on attrs .negated) (← Expr.ofRaw? operand) (← TypeExpr.ofRaw? type)
  | .list .ternaryChain _ loc 0 .nothing items => do
    let (branches, last) ← Expr.ofBranches? items
    return .ternary loc branches last
  | .slots .typeOperand _ loc 0 .nothing (some type) none none none none => return .type loc (← TypeExpr.ofRaw? type)
  | r => do let (loc, why) ← Hole.ofRaw? r; return .hole loc why

def Expr.ofSlot? : Option Raw → Option (Option Expr)
  | some r => return some (← Expr.ofRaw? r)
  | none => some none

def Expr.ofItems? : List Raw → Option (List Expr)
  | [] => some []
  | r :: rest => return (← Expr.ofRaw? r) :: (← Expr.ofItems? rest)

def Expr.ofOperands? : List (BinaryOp × Raw) → Option (List (BinaryOp × Expr))
  | [] => some []
  | (op, r) :: rest => return (op, ← Expr.ofRaw? r) :: (← Expr.ofOperands? rest)

def Expr.ofBranches? : List Raw → Option (List (Expr × Expr) × Expr)
  | [last] => return ([], ← Expr.ofRaw? last)
  | value :: condition :: rest => do
    let value ← Expr.ofRaw? value
    let condition ← Expr.ofRaw? condition
    let (branches, last) ← Expr.ofBranches? rest
    return ((value, condition) :: branches, last)
  | [] => none

def DictEntry.ofRaw? : Raw → Option DictEntry
  | .slots .dictEntry _ loc 0 .nothing (some key) (some value) none none none =>
    return .entry loc (← Expr.ofRaw? key) (← Expr.ofRaw? value)
  | .slots .namedEntry _ loc 0 (.key key) (some value) none none none none =>
    return .named loc key (← Expr.ofRaw? value)
  | r => return .missing (← missing? r)

def DictEntry.ofItems? : List Raw → Option (List DictEntry)
  | [] => some []
  | r :: rest => return (← DictEntry.ofRaw? r) :: (← DictEntry.ofItems? rest)

def Link.ofRaw? : Raw → Option Link
  | .slots .memberLink _ loc 0 (.name name) none none none none none => some (.member loc name)
  | .list .callLink _ loc 0 .nothing args => return .call loc (← Arg.ofItems? args)
  | .slots .subscriptLink _ loc 0 .nothing (some index) none none none none =>
    return .subscript loc (← Expr.ofRaw? index)
  | .list .typeArgsLink _ loc 0 .nothing args => return .typeArgs loc (← TypeExpr.ofItems? args)
  | .slots .tryLink _ loc 0 .nothing none none none none none => some (.try_ loc)
  | _ => none

def Link.ofItems? : List Raw → Option (List Link)
  | [] => some []
  | r :: rest => return (← Link.ofRaw? r) :: (← Link.ofItems? rest)

def Arg.ofRaw? : Raw → Option Arg
  | .slots .namedArg _ loc 0 (.name (some name)) (some value) none none none none =>
    return .named loc name (← Expr.ofRaw? value)
  | r => return .value (← Expr.ofRaw? r)

def Arg.ofItems? : List Raw → Option (List Arg)
  | [] => some []
  | r :: rest => return (← Arg.ofRaw? r) :: (← Arg.ofItems? rest)

def Param.ofRaw? : Raw → Option Param
  | .slots .param _ loc attrs (.name name) type default none none none => do
    exactly attrs [(.inferred, on attrs .inferred), (.rest, on attrs .rest), (.elided, on attrs .elided)]
    return .mk loc (on attrs .rest) name (← TypeExpr.ofSlot? type) (on attrs .inferred) (on attrs .elided)
      (← Expr.ofSlot? default)
  | _ => none

def Param.ofItems? : List Raw → Option (List Param)
  | [] => some []
  | r :: rest => return (← Param.ofRaw? r) :: (← Param.ofItems? rest)

def Param.partOfRaw? : Raw → Option (Part (List Param))
  | .list .list _ loc 0 .nothing params => return .present loc (← Param.ofItems? params)
  | r => return .missing (← missing? r)

def Annotation.ofRaw? : Raw → Option Annotation
  | .list .annotation _ loc attrs (.name name) args => do
    exactly attrs [(.parens, on attrs .parens)]
    return .mk loc name (on attrs .parens) (← Expr.ofItems? args)
  | _ => none

def Pattern.ofRaw? : Raw → Option Pattern
  | .slots .wildcardPattern _ loc 0 .nothing none none none none none => some (.wildcard loc)
  | .slots .bindPattern _ loc 0 (.name name) none none none none none => some (.bind loc name)
  | .slots .valuePattern _ loc 0 .nothing (some value) none none none none => return .value loc (← Expr.ofRaw? value)
  | .list .arrayPattern _ loc 0 .nothing items => do
    let (items, rest) ← Pattern.ofRest? items
    return .array loc items rest
  | .list .dictPattern _ loc 0 .nothing entries => do
    let (entries, rest) ← DictPatternEntry.ofRest? entries
    return .dict loc entries rest
  | .slots .constructorPattern _ loc 0 .nothing (some path) (some parts) none none none =>
    return .constructor loc (← TypePath.ofRaw? path) (← ConstructorPart.partOfRaw? parts)
  | r => do let (loc, why) ← Hole.ofRaw? r; return .hole loc why

def Pattern.ofSlot? : Option Raw → Option (Option Pattern)
  | some r => return some (← Pattern.ofRaw? r)
  | none => some none

def Pattern.ofItems? : List Raw → Option (List Pattern)
  | [] => some []
  | r :: rest => return (← Pattern.ofRaw? r) :: (← Pattern.ofItems? rest)

/-- The items, and the `..` after them. -/
def Pattern.ofRest? : List Raw → Option (List Pattern × Option Loc)
  | [] => some ([], none)
  | r :: rest =>
    match rest? r rest with
    | some loc => some ([], some loc)
    | none => do
      let item ← Pattern.ofRaw? r
      let (items, end_) ← Pattern.ofRest? rest
      return (item :: items, end_)

def Pattern.partOfRaw? : Raw → Option (Part (List Pattern))
  | .list .list _ loc 0 .nothing patterns => return .present loc (← Pattern.ofItems? patterns)
  | r => return .missing (← missing? r)

def DictPatternEntry.ofRaw? : Raw → Option DictPatternEntry
  | .slots .dictPatternEntry _ loc 0 .nothing (some key) value none none none =>
    return .entry loc (← Expr.ofRaw? key) (← Pattern.ofSlot? value)
  | r => return .missing (← missing? r)

def DictPatternEntry.ofRest? : List Raw → Option (List DictPatternEntry × Option Loc)
  | [] => some ([], none)
  | r :: rest =>
    match rest? r rest with
    | some loc => some ([], some loc)
    | none => do
      let item ← DictPatternEntry.ofRaw? r
      let (items, end_) ← DictPatternEntry.ofRest? rest
      return (item :: items, end_)

def ConstructorPart.ofRaw? : Raw → Option ConstructorPart
  | .slots .fieldPattern _ loc 0 (.name (some name)) (some pattern) none none none none =>
    return .field loc name (← Pattern.ofRaw? pattern)
  | r => return .pattern (← Pattern.ofRaw? r)

def ConstructorPart.ofRest? : List Raw → Option (List ConstructorPart × Option Loc)
  | [] => some ([], none)
  | r :: rest =>
    match rest? r rest with
    | some loc => some ([], some loc)
    | none => do
      let item ← ConstructorPart.ofRaw? r
      let (items, end_) ← ConstructorPart.ofRest? rest
      return (item :: items, end_)

def ConstructorPart.partOfRaw? : Raw → Option (Part (List ConstructorPart × Option Loc))
  | .list .list _ loc 0 .nothing parts => return .present loc (← ConstructorPart.ofRest? parts)
  | r => return .missing (← missing? r)

def Stmt.ofRaw? : Raw → Option Stmt
  | .slots .varDecl _ loc attrs (.name name) none type init none none => do
    exactly attrs [(.inferred, on attrs .inferred)]
    return .var loc name (← TypeExpr.ofSlot? type) (on attrs .inferred) (← Expr.ofSlot? init)
  | .slots .constDecl _ loc attrs (.name name) none type (some init) none none => do
    exactly attrs [(.inferred, on attrs .inferred)]
    return .const loc name (← TypeExpr.ofSlot? type) (on attrs .inferred) (← Expr.ofRaw? init)
  | .slots .exprStmt _ loc 0 .nothing (some expr) none none none none => return .expr loc (← Expr.ofRaw? expr)
  | .slots .assignStmt _ loc 0 (.assign op) (some target) (some value) none none none =>
    return .assign loc op (← Expr.ofRaw? target) (← Expr.ofRaw? value)
  | .list .ifStmt _ loc 0 .nothing items => do
    let (branches, else_) ← IfBranch.ofItems? items
    return .if_ loc branches else_
  | .slots .whileStmt _ loc 0 .nothing (some condition) (some body) none none none =>
    return .while_ loc (← Expr.ofRaw? condition) (← Stmt.partOfRaw? body)
  | .slots .forStmt _ loc 0 (.name name) type (some iterable) (some body) none none =>
    return .for_ loc name (← TypeExpr.ofSlot? type) (← Expr.ofRaw? iterable) (← Stmt.partOfRaw? body)
  | .slots .matchStmt _ loc 0 .nothing (some subject) (some branches) none none none =>
    return .match_ loc (← Expr.ofRaw? subject) (← MatchBranch.partOfRaw? branches)
  | .slots .returnStmt _ loc 0 .nothing value none none none none => return .return_ loc (← Expr.ofSlot? value)
  | .list .assertStmt _ loc 0 .nothing [condition] => return .assert loc (← Expr.ofRaw? condition) none
  | .list .assertStmt _ loc 0 .nothing [condition, message] =>
    return .assert loc (← Expr.ofRaw? condition) (some (← Expr.ofRaw? message))
  | .slots .passStmt _ loc 0 .nothing none none none none none => some (.pass loc)
  | .slots .breakStmt _ loc 0 .nothing none none none none none => some (.break_ loc)
  | .slots .continueStmt _ loc 0 .nothing none none none none none => some (.continue_ loc)
  | .slots .breakpointStmt _ loc 0 .nothing none none none none none => some (.breakpoint loc)
  | .list .annotation _ loc attrs (.name name) args => do
    exactly attrs [(.parens, on attrs .parens)]
    return .annotation (.mk loc name (on attrs .parens) (← Expr.ofItems? args))
  | .list .error _ loc 0 .nothing [] => some (.skipped loc)
  | r => do let (loc, why) ← Hole.ofRaw? r; return .hole loc why

def Stmt.ofItems? : List Raw → Option (List Stmt)
  | [] => some []
  | r :: rest => return (← Stmt.ofRaw? r) :: (← Stmt.ofItems? rest)

def Stmt.partOfRaw? : Raw → Option (Part (List Stmt))
  | .list .block _ loc 0 .nothing stmts => return .present loc (← Stmt.ofItems? stmts)
  | r => return .missing (← missing? r)

def IfBranch.ofItems? : List Raw → Option (List IfBranch × Option ElseBranch)
  | [] => some ([], none)
  | [.slots .elseBranch _ loc 0 .nothing (some body) none none none none] =>
    return ([], some (.mk loc (← Stmt.partOfRaw? body)))
  | .slots .ifBranch _ loc 0 .nothing (some condition) (some body) none none none :: rest => do
    let condition ← Expr.ofRaw? condition
    let body ← Stmt.partOfRaw? body
    let (branches, else_) ← IfBranch.ofItems? rest
    return (.mk loc condition body :: branches, else_)
  | _ => none

def MatchBranch.ofRaw? : Raw → Option MatchBranch
  | .slots .matchBranch _ loc 0 .nothing (some patterns) guard (some body) none none =>
    return .mk loc (← Pattern.partOfRaw? patterns) (← Expr.ofSlot? guard) (← Stmt.partOfRaw? body)
  | _ => none

def MatchBranch.ofItems? : List Raw → Option (List MatchBranch)
  | [] => some []
  | r :: rest => return (← MatchBranch.ofRaw? r) :: (← MatchBranch.ofItems? rest)

def MatchBranch.partOfRaw? : Raw → Option (Part (List MatchBranch))
  | .list .list _ loc 0 .nothing branches => return .present loc (← MatchBranch.ofItems? branches)
  | r => return .missing (← missing? r)

end

/-! ### Declarations -/

def Part.ofRaw? {α : Type} (kind : NodeKind) (item : Raw → Option α) : Raw → Option (Part (List α))
  | .list kind' _ loc 0 .nothing items =>
    if kind' = kind then return .present loc (← items.mapM item) else none
  | r => return .missing (← missing? r)

def Group.ofRaw? {α : Type} (item : Raw → Option α) (kind : NodeKind := .list) : Raw → Option (Group α)
  | .list kind' _ loc 0 .nothing items => if kind' = kind then return ⟨loc, ← items.mapM item⟩ else none
  | _ => none

def slot? {α : Type} (part : Raw → Option α) : Option Raw → Option (Option α)
  | some r => return some (← part r)
  | none => some none

def annotations? : Option Raw → Option (Option Annotations) := slot? (Group.ofRaw? Annotation.ofRaw?)

def typeParams? : Option Raw → Option (Option TypeParams) := slot? (Group.ofRaw? TypeParam.ofRaw?)

def Accessor.ofRaw? : Raw → Option Accessor
  | .slots .setterDecl _ loc 0 .nothing (some params) (some body) none none none =>
    return .setter loc (← Param.partOfRaw? params) (← Stmt.partOfRaw? body)
  | .slots .getterDecl _ loc 0 .nothing (some body) none none none none => return .getter loc (← Stmt.partOfRaw? body)
  | .slots .namedAccessor _ loc attrs (.name (some function)) none none none none none => do
    exactly attrs [(.setter, on attrs .setter)]
    return .named loc (on attrs .setter) function
  | _ => none

def Field.ofRaw? : Raw → Option Field
  | .slots .field _ loc 0 (.name (some name)) (some type) none none none none =>
    return ⟨loc, name, ← TypeExpr.ofRaw? type⟩
  | _ => none

def EnumValue.ofRaw? : Raw → Option EnumValue
  | .slots .enumValue _ loc 0 (.name (some name)) none none none none none => some ⟨loc, name, .plain⟩
  | .slots .enumValue _ loc 0 (.name (some name)) (some fields) none none none none =>
    return ⟨loc, name, .payload (← Group.ofRaw? Field.ofRaw? .list fields)⟩
  | .slots .enumValue _ loc 0 (.name (some name)) none (some number) none none none =>
    return ⟨loc, name, .number (← Expr.ofRaw? number)⟩
  | _ => none

def Base.ofRaw? : Raw → Option Base
  | .slots .literal _ loc 0 (.value (.string file)) none none none none none => some (.script loc file)
  | r => match missing? r with
    | some loc => some (.missing loc)
    | none => return .path (← TypePath.ofRaw? r)

def Extends.ofRaw? : Raw → Option Extends
  | .slots .extendsClause _ loc 0 .nothing (some base) none none none none => return ⟨loc, ← Base.ofRaw? base⟩
  | _ => none

def StructMember.ofRaw? : Raw → Option StructMember
  | .slots .varDecl _ loc attrs (.name name) annotations type init none none => do
    exactly attrs [(.inferred, on attrs .inferred)]
    return .field loc (← annotations? annotations) name (← TypeExpr.ofSlot? type) (on attrs .inferred)
      (← Expr.ofSlot? init)
  | .slots .funcDecl _ loc attrs (.name name) annotations typeParams (some params) ret (some body) => do
    exactly attrs [(.static, on attrs .static), (.async, on attrs .async)]
    return .method loc (← annotations? annotations) (on attrs .static) (on attrs .async) name
      (← typeParams? typeParams) (← Param.partOfRaw? params) (← TypeExpr.ofSlot? ret) (← Stmt.partOfRaw? body)
  | .slots .commentString _ loc 0 .nothing none none none none none => some (.comment loc)
  | .slots .passStmt _ loc 0 .nothing none none none none none => some (.pass loc)
  | .list .error _ loc 0 .nothing [] => some (.skipped loc)
  | r => return .annotation (← Annotation.ofRaw? r)

def InterfaceMember.ofRaw? : Raw → Option InterfaceMember
  | .slots .varDecl _ loc 0 (.name name) annotations (some type) none none none =>
    return .property loc (← annotations? annotations) name (← TypeExpr.ofRaw? type)
  | .slots .signalDecl _ loc 0 (.name name) annotations fields none none none =>
    return .signal loc (← annotations? annotations) name (← slot? (Group.ofRaw? Field.ofRaw?) fields)
  | .slots .funcDecl _ loc attrs (.name name) annotations typeParams (some params) ret none => do
    exactly attrs [(.async, on attrs .async)]
    return .method loc (← annotations? annotations) (on attrs .async) name (← typeParams? typeParams)
      (← Param.partOfRaw? params) (← TypeExpr.ofSlot? ret)
  | .slots .passStmt _ loc 0 .nothing none none none none none => some (.pass loc)
  | .list .error _ loc 0 .nothing [] => some (.skipped loc)
  | r => return .annotation (← Annotation.ofRaw? r)

mutual

def Item.ofRaw? : Raw → Option Item
  | .slots .classNameClause _ loc 0 (.name name) typeParams none none none none =>
    return .className loc name (← typeParams? typeParams)
  | .slots .extendsClause form loc 0 .nothing base none none none none =>
    return .extends_ (← Extends.ofRaw? (.slots .extendsClause form loc 0 .nothing base none none none none))
  | .list .implementsClause form loc 0 .nothing types =>
    return .implements (← Group.ofRaw? TypeExpr.ofRaw? .implementsClause (.list .implementsClause form loc 0 .nothing types))
  | .slots .commentString _ loc 0 .nothing none none none none none => some (.comment loc)
  | .slots .classDecl _ loc attrs (.name name) annotations typeParams base interfaces (some body) => do
    exactly attrs [(.pub, on attrs .pub)]
    return .class_ loc (← annotations? annotations) (on attrs .pub) name (← typeParams? typeParams)
      (← slot? Extends.ofRaw? base) (← slot? (Group.ofRaw? TypeExpr.ofRaw? .implementsClause) interfaces)
      (← ClassBody.ofRaw? body)
  | .slots .varDecl _ loc attrs (.name name) annotations type init accessors none => do
    exactly attrs [(.pub, on attrs .pub), (.static, on attrs .static), (.inferred, on attrs .inferred)]
    return .var loc (← annotations? annotations) (on attrs .pub) (on attrs .static) name (← TypeExpr.ofSlot? type)
      (on attrs .inferred) (← Expr.ofSlot? init) (← slot? (Part.ofRaw? .accessorList Accessor.ofRaw?) accessors)
  | .slots .constDecl _ loc attrs (.name name) annotations type (some init) none none => do
    exactly attrs [(.pub, on attrs .pub), (.inferred, on attrs .inferred)]
    return .const loc (← annotations? annotations) (on attrs .pub) name (← TypeExpr.ofSlot? type)
      (on attrs .inferred) (← Expr.ofRaw? init)
  | .slots .funcDecl _ loc attrs (.name name) annotations typeParams (some params) ret body => do
    exactly attrs [(.pub, on attrs .pub), (.static, on attrs .static), (.async, on attrs .async)]
    return .func loc (← annotations? annotations) (on attrs .pub) (on attrs .static) (on attrs .async) name
      (← typeParams? typeParams) (← Param.partOfRaw? params) (← TypeExpr.ofSlot? ret)
      (← slot? Stmt.partOfRaw? body)
  | .slots .signalDecl _ loc attrs (.name name) annotations fields none none none => do
    exactly attrs [(.pub, on attrs .pub)]
    return .signal loc (← annotations? annotations) (on attrs .pub) name (← slot? (Group.ofRaw? Field.ofRaw?) fields)
  | .slots .enumDecl _ loc attrs (.name name) annotations typeParams (some values) none none => do
    exactly attrs [(.pub, on attrs .pub)]
    return .enum loc (← annotations? annotations) (on attrs .pub) name (← typeParams? typeParams)
      (← Part.ofRaw? .list EnumValue.ofRaw? values)
  | .slots .structDecl _ loc attrs (.name name) annotations typeParams (some body) none none => do
    exactly attrs [(.pub, on attrs .pub)]
    return .struct loc (← annotations? annotations) (on attrs .pub) name (← typeParams? typeParams)
      (← Part.ofRaw? .block StructMember.ofRaw? body)
  | .slots .interfaceDecl _ loc attrs (.name name) annotations typeParams bases (some body) none => do
    exactly attrs [(.pub, on attrs .pub)]
    return .interface loc (← annotations? annotations) (on attrs .pub) name (← typeParams? typeParams)
      (← slot? (Group.ofRaw? TypeExpr.ofRaw?) bases) (← Part.ofRaw? .block InterfaceMember.ofRaw? body)
  | .slots .passStmt _ loc 0 .nothing none none none none none => some (.pass loc)
  | .list .error _ loc 0 .nothing [] => some (.skipped loc)
  | r => return .annotation (← Annotation.ofRaw? r)

def Item.ofItems? : List Raw → Option (List Item)
  | [] => some []
  | r :: rest => return (← Item.ofRaw? r) :: (← Item.ofItems? rest)

def ClassBody.ofRaw? : Raw → Option ClassBody
  | .list .block _ loc 0 .nothing items => return .block loc (← Item.ofItems? items)
  | r => do let (loc, why) ← Hole.ofRaw? r; return .hole loc why

end

/-- `code` is that of the part asked for (`Root.code`). -/
def Root.ofRaw? (code : UInt8) (r : Raw) : Option Root :=
  match code with
  | 0 => match r with
    | .list .file _ loc 0 .nothing items => return .file loc (← Item.ofItems? items)
    | _ => none
  | 1 => return .item (← Item.ofRaw? r)
  | 2 => return .accessor (← Accessor.ofRaw? r)
  | 3 => return .block (← Stmt.partOfRaw? r)
  | 4 => return .expr (← Expr.ofRaw? r)
  | 5 => return .type (← TypeExpr.ofRaw? r)
  | _ => none

/-- The code of the part asked for, whether the file has errors, and the root;
or the place where the bytes stop to be nodes. -/
def readRaw (bytes : ByteArray) : Except Nat (UInt8 × Bool × Raw) :=
  let read : Read (UInt8 × Bool × Raw) := do
    Read.check ((← Read.word) == magic)
    let code ← Read.byte
    let errors ← Read.flag
    return (code, errors, ← Raw.read bytes.size)
  match read bytes 0 with
  | .refused place => .error place
  | .ok value next => if next == bytes.size then .ok value else .error next

/-- Whether the conditions of `Raw.Valid` hold. -/
def Raw.isValid (errors : Bool) (r : Raw) : Bool :=
  r.loc.id == 0 && r.loc.first == 0 && (r.check errors 0).isSome

/-- Whether the file has errors, and the tree's root; or the place where the
bytes stop to be nodes, their end where the nodes are no tree. -/
def readRoot (bytes : ByteArray) : Except Nat (Bool × Root) := do
  let (code, errors, r) ← readRaw bytes
  if r.isValid errors then
    if let some root := Root.ofRaw? code r then return (errors, root)
  throw bytes.size

end Syntax
