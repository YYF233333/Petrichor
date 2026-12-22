/-
From bytes back to a syntax tree, in three passes that each do one thing:

- `Raw.read` reads nodes of any kind alike and knows nothing of the forms;
- `Raw.check` decides the conditions of `Raw.Kept`, going over the nodes once;
- `Expr.ofRaw?` and its like find the form that each node stands for.

`lake exe syntax-check` runs them on the trees of real sources.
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
  | .slots .missing _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return (loc, .missing)
  | .list .tooDeep _ loc attrs .nothing [] => do
    exactly attrs []
    return (loc, .tooDeep)
  | _ => none

def missing? : Raw → Option Loc
  | .slots .missing _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return loc
  | _ => none

/-- A last `..`. -/
def rest? : Raw → List Raw → Option Loc
  | .slots .restPattern _ loc attrs .nothing none none none none none, [] => do
    exactly attrs []
    return loc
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
  | .list .typeSegment _ loc attrs (.segment name) args => do
    exactly attrs []
    return .mk loc name (← TypeExpr.ofItems? args)
  | _ => none

def TypeSegment.ofMembers? : List Raw → Option (List TypeSegment × Option Loc)
  | [] => some ([], none)
  | [.slots .missing _ loc attrs .nothing none none none none none] => do
    exactly attrs []
    return ([], some loc)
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
  | .list .list _ loc attrs .nothing params => do
    exactly attrs []
    return .present loc (← FuncTypeParam.ofItems? params)
  | r => return .missing (← missing? r)

end

/-- A type path without a `?` after it. -/
def TypePath.ofRaw? : Raw → Option TypePath
  | .list .typeName _ loc attrs .nothing items => do
    exactly attrs []
    TypePath.ofItems? loc items
  | _ => none

def Constraint.ofRaw? (r : Raw) : Option Constraint :=
  match missing? r with
  | some loc => some (.missing loc)
  | none => return .path (← TypePath.ofRaw? r)

def TypeParam.ofRaw? : Raw → Option TypeParam
  | .list .typeParam _ loc attrs (.name (some name)) constraints => do
    exactly attrs []
    return ⟨loc, name, ← constraints.mapM Constraint.ofRaw?⟩
  | _ => none

mutual

def Expr.ofRaw? : Raw → Option Expr
  | .slots .name _ loc attrs (.root (some name)) none none none none none => do
    exactly attrs []
    return .name loc name
  | .slots .name _ loc attrs (.root none) none none none none none => do
    exactly attrs []
    return .super loc
  | .slots .selfExpr _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return .self loc
  | .slots .literal _ loc attrs (.value value) none none none none none => do
    exactly attrs []
    return .literal loc value
  | .slots .getNode _ loc attrs (.path path) none none none none none => do
    exactly attrs []
    return .getNode loc path
  | .list .arrayLiteral _ loc attrs .nothing elements => do
    exactly attrs []
    return .array loc (← Expr.ofItems? elements)
  | .list .dictLiteral _ loc attrs .nothing entries => do
    exactly attrs []
    return .dict loc (← DictEntry.ofItems? entries)
  | .slots .paren _ loc attrs .nothing (some inner) none none none none => do
    exactly attrs []
    return .paren loc (← Expr.ofRaw? inner)
  | .slots .lambda _ loc attrs (.name name) none none (some params) ret (some body) => do
    exactly attrs [(.async, on attrs .async)]
    return .lambda loc (on attrs .async) name (← Param.partOfRaw? params) (← TypeExpr.ofSlot? ret)
      (← Stmt.partOfRaw? body)
  | .list .postfixChain _ loc attrs .nothing (base :: links) => do
    exactly attrs []
    return .postfix loc (← Expr.ofRaw? base) (← Link.ofItems? links)
  | .chain loc first rest => return .binary loc (← Expr.ofRaw? first) (← Expr.ofOperands? rest)
  | .slots .unary _ loc attrs (.unary op) (some operand) none none none none => do
    exactly attrs []
    return .unary loc op (← Expr.ofRaw? operand)
  | .slots .await _ loc attrs .nothing (some operand) none none none none => do
    exactly attrs []
    return .await loc (← Expr.ofRaw? operand)
  | .slots .cast _ loc attrs .nothing (some operand) (some type) none none none => do
    exactly attrs []
    return .cast loc (← Expr.ofRaw? operand) (← TypeExpr.ofRaw? type)
  | .slots .typeTest _ loc attrs .nothing (some operand) (some type) none none none => do
    exactly attrs [(.negated, on attrs .negated)]
    return .typeTest loc (on attrs .negated) (← Expr.ofRaw? operand) (← TypeExpr.ofRaw? type)
  | .list .ternaryChain _ loc attrs .nothing items => do
    exactly attrs []
    let (branches, last) ← Expr.ofBranches? items
    return .ternary loc branches last
  | .slots .typeOperand _ loc attrs .nothing (some type) none none none none => do
    exactly attrs []
    return .type loc (← TypeExpr.ofRaw? type)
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
  | .slots .dictEntry _ loc attrs .nothing (some key) (some value) none none none => do
    exactly attrs []
    return .entry loc (← Expr.ofRaw? key) (← Expr.ofRaw? value)
  | .slots .namedEntry _ loc attrs (.key key) (some value) none none none none => do
    exactly attrs []
    return .named loc key (← Expr.ofRaw? value)
  | r => return .missing (← missing? r)

def DictEntry.ofItems? : List Raw → Option (List DictEntry)
  | [] => some []
  | r :: rest => return (← DictEntry.ofRaw? r) :: (← DictEntry.ofItems? rest)

def Link.ofRaw? : Raw → Option Link
  | .slots .memberLink _ loc attrs (.name name) none none none none none => do
    exactly attrs []
    return .member loc name
  | .list .callLink _ loc attrs .nothing args => do
    exactly attrs []
    return .call loc (← Arg.ofItems? args)
  | .slots .subscriptLink _ loc attrs .nothing (some index) none none none none => do
    exactly attrs []
    return .subscript loc (← Expr.ofRaw? index)
  | .list .typeArgsLink _ loc attrs .nothing args => do
    exactly attrs []
    return .typeArgs loc (← TypeExpr.ofItems? args)
  | .slots .tryLink _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return .try_ loc
  | _ => none

def Link.ofItems? : List Raw → Option (List Link)
  | [] => some []
  | r :: rest => return (← Link.ofRaw? r) :: (← Link.ofItems? rest)

def Arg.ofRaw? : Raw → Option Arg
  | .slots .namedArg _ loc attrs (.name (some name)) (some value) none none none none => do
    exactly attrs []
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
  | .list .list _ loc attrs .nothing params => do
    exactly attrs []
    return .present loc (← Param.ofItems? params)
  | r => return .missing (← missing? r)

def Annotation.ofRaw? : Raw → Option Annotation
  | .list .annotation _ loc attrs (.name name) args => do
    exactly attrs [(.parens, on attrs .parens)]
    return .mk loc name (on attrs .parens) (← Expr.ofItems? args)
  | _ => none

def Pattern.ofRaw? : Raw → Option Pattern
  | .slots .wildcardPattern _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return .wildcard loc
  | .slots .bindPattern _ loc attrs (.name name) none none none none none => do
    exactly attrs []
    return .bind loc name
  | .slots .valuePattern _ loc attrs .nothing (some value) none none none none => do
    exactly attrs []
    return .value loc (← Expr.ofRaw? value)
  | .list .arrayPattern _ loc attrs .nothing items => do
    exactly attrs []
    let (items, rest) ← Pattern.ofRest? items
    return .array loc items rest
  | .list .dictPattern _ loc attrs .nothing entries => do
    exactly attrs []
    let (entries, rest) ← DictPatternEntry.ofRest? entries
    return .dict loc entries rest
  | .slots .constructorPattern _ loc attrs .nothing (some path) (some parts) none none none => do
    exactly attrs []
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
  | .list .list _ loc attrs .nothing patterns => do
    exactly attrs []
    return .present loc (← Pattern.ofItems? patterns)
  | r => return .missing (← missing? r)

def DictPatternEntry.ofRaw? : Raw → Option DictPatternEntry
  | .slots .dictPatternEntry _ loc attrs .nothing (some key) value none none none => do
    exactly attrs []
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
  | .slots .fieldPattern _ loc attrs (.name (some name)) (some pattern) none none none none => do
    exactly attrs []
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
  | .list .list _ loc attrs .nothing parts => do
    exactly attrs []
    return .present loc (← ConstructorPart.ofRest? parts)
  | r => return .missing (← missing? r)

def Stmt.ofRaw? : Raw → Option Stmt
  | .slots .varDecl _ loc attrs (.name name) none type init none none => do
    exactly attrs [(.inferred, on attrs .inferred)]
    return .var loc name (← TypeExpr.ofSlot? type) (on attrs .inferred) (← Expr.ofSlot? init)
  | .slots .constDecl _ loc attrs (.name name) none type (some init) none none => do
    exactly attrs [(.inferred, on attrs .inferred)]
    return .const loc name (← TypeExpr.ofSlot? type) (on attrs .inferred) (← Expr.ofRaw? init)
  | .slots .exprStmt _ loc attrs .nothing (some expr) none none none none => do
    exactly attrs []
    return .expr loc (← Expr.ofRaw? expr)
  | .slots .assignStmt _ loc attrs (.assign op) (some target) (some value) none none none => do
    exactly attrs []
    return .assign loc op (← Expr.ofRaw? target) (← Expr.ofRaw? value)
  | .list .ifStmt _ loc attrs .nothing items => do
    exactly attrs []
    let (branches, else_) ← IfBranch.ofItems? items
    return .if_ loc branches else_
  | .slots .whileStmt _ loc attrs .nothing (some condition) (some body) none none none => do
    exactly attrs []
    return .while_ loc (← Expr.ofRaw? condition) (← Stmt.partOfRaw? body)
  | .slots .forStmt _ loc attrs (.name name) type (some iterable) (some body) none none => do
    exactly attrs []
    return .for_ loc name (← TypeExpr.ofSlot? type) (← Expr.ofRaw? iterable) (← Stmt.partOfRaw? body)
  | .slots .matchStmt _ loc attrs .nothing (some subject) (some branches) none none none => do
    exactly attrs []
    return .match_ loc (← Expr.ofRaw? subject) (← MatchBranch.partOfRaw? branches)
  | .slots .returnStmt _ loc attrs .nothing value none none none none => do
    exactly attrs []
    return .return_ loc (← Expr.ofSlot? value)
  | .list .assertStmt _ loc attrs .nothing [condition] => do
    exactly attrs []
    return .assert loc (← Expr.ofRaw? condition) none
  | .list .assertStmt _ loc attrs .nothing [condition, message] => do
    exactly attrs []
    return .assert loc (← Expr.ofRaw? condition) (some (← Expr.ofRaw? message))
  | .slots .passStmt _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return .pass loc
  | .slots .breakStmt _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return .break_ loc
  | .slots .continueStmt _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return .continue_ loc
  | .slots .breakpointStmt _ loc attrs .nothing none none none none none => do
    exactly attrs []
    return .breakpoint loc
  | .list .annotation _ loc attrs (.name name) args => do
    exactly attrs [(.parens, on attrs .parens)]
    return .annotation (.mk loc name (on attrs .parens) (← Expr.ofItems? args))
  | .list .error _ loc attrs .nothing [] => do
    exactly attrs []
    return .skipped loc
  | r => do let (loc, why) ← Hole.ofRaw? r; return .hole loc why

def Stmt.ofItems? : List Raw → Option (List Stmt)
  | [] => some []
  | r :: rest => return (← Stmt.ofRaw? r) :: (← Stmt.ofItems? rest)

def Stmt.partOfRaw? : Raw → Option (Part (List Stmt))
  | .list .block _ loc attrs .nothing stmts => do
    exactly attrs []
    return .present loc (← Stmt.ofItems? stmts)
  | r => return .missing (← missing? r)

def IfBranch.ofItems? : List Raw → Option (List IfBranch × Option ElseBranch)
  | [] => some ([], none)
  | [.slots .elseBranch _ loc attrs .nothing (some body) none none none none] => do
    exactly attrs []
    return ([], some (.mk loc (← Stmt.partOfRaw? body)))
  | .slots .ifBranch _ loc attrs .nothing (some condition) (some body) none none none :: rest => do
    exactly attrs []
    let condition ← Expr.ofRaw? condition
    let body ← Stmt.partOfRaw? body
    let (branches, else_) ← IfBranch.ofItems? rest
    return (.mk loc condition body :: branches, else_)
  | _ => none

def MatchBranch.ofRaw? : Raw → Option MatchBranch
  | .slots .matchBranch _ loc attrs .nothing (some patterns) guard (some body) none none => do
    exactly attrs []
    return .mk loc (← Pattern.partOfRaw? patterns) (← Expr.ofSlot? guard) (← Stmt.partOfRaw? body)
  | _ => none

def MatchBranch.ofItems? : List Raw → Option (List MatchBranch)
  | [] => some []
  | r :: rest => return (← MatchBranch.ofRaw? r) :: (← MatchBranch.ofItems? rest)

def MatchBranch.partOfRaw? : Raw → Option (Part (List MatchBranch))
  | .list .list _ loc attrs .nothing branches => do
    exactly attrs []
    return .present loc (← MatchBranch.ofItems? branches)
  | r => return .missing (← missing? r)

end

def Base.ofRaw? : Raw → Option Base
  | .slots .literal _ loc attrs (.value (.string file)) none none none none none => do
    exactly attrs []
    return .script loc file
  | r => match missing? r with
    | some loc => some (.missing loc)
    | none => return .path (← TypePath.ofRaw? r)

def Extends.ofRaw? : Raw → Option Extends
  | .slots .extendsClause _ loc attrs .nothing (some base) none none none none => do
    exactly attrs []
    return ⟨loc, ← Base.ofRaw? base⟩
  | _ => none

end Syntax
