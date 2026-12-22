import Front.InputDecode

/-!
`syntax-check <file>` reads what the C++ encoder wrote
(tests/compiler/syntax/wire_record.h) and holds it to the forms, conditions and
bytes of lean/Front: trees to `Syntax.Tree`, the inputs of calls to
`Front.InputWire`. It exits with the number of records that fail, at most 100.
-/

namespace Syntax
open SyntaxKinds

/-! ## Whole declarations

No call gets one: the declarations of a file reach Lean as the answers of its
outline (`Front.Decl`), and their parts as `Front.Head` and bodies. That the C++
trees have the forms of `Syntax.Item` is held here alone. -/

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

/-- `code` is the TreePart: which of the roots it is. -/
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

end Syntax

namespace SyntaxCheck
open Syntax Front Front.InputWire

/-! ## The checks -/

/-- What is wrong with a part that `Raw.check` refuses. -/
def refusal (errors : Bool) (r : Raw) : String :=
  match r.nodes.find? fun node => !node.keeps || !(errors || node.isWhole) with
  | some node => s!"node {node.loc.id}, a {repr node.kind}, does not {if node.keeps then "stand without an error" else "keep the conditions"}"
  | none => "its ids do not go upwards"

def same (written read : ByteArray) : Option String :=
  if written == read then none else some "encodes to other bytes"

/-- What is wrong with a tree. -/
def tree (code : UInt8) (bytes : ByteArray) : Option String :=
  match Raw.read bytes.size bytes 1 with
  | .refused place => some s!"no node from byte {place} of {bytes.size}"
  | .ok r next =>
    let errors := bytes[0]! == 1
    if next != bytes.size then some s!"more after byte {next}" else
    if (r.check errors 0).isNone then some (refusal errors r) else
    if r.loc.id != 0 || r.loc.first != 0 then some "it does not count from its root" else
    match Root.ofRaw? code r with
    | none => some "a node is of no form"
    | some root => same ⟨(bytes[0]! :: root.raw.bytes).toArray⟩ bytes

/-- What is wrong with an input. -/
def input {α : Type} (form : Form α) (get : Get α) (bytes : ByteArray) : Option String :=
  match InputWire.read get bytes with
  | .ok (errors, value) =>
    same ⟨(InputWire.bytes (form.words value (Codec.bool.put errors .empty)) (form.trees value)).toArray⟩ bytes
  | .error place =>
    match (do let (first, stop) ← wordsAt bytes; return (first, ← readTrees bytes bytes.size stop)) with
    | .error _ => some s!"no input from byte {place} of {bytes.size}"
    | .ok (first, trees) =>
      let errors := Codec.bool.get bytes first matches .ok true _
      match trees.find? fun r => (r.check errors 0).isNone with
      | some r => some (refusal errors r)
      | none => some "the words and the trees are of no form"

def record (bytes : ByteArray) : Option String :=
  let rest := bytes.extract 1 bytes.size
  match bytes[0]! with
  | 6 => input item Get.item rest
  | 7 => input cycle Get.cycle rest
  | 8 => input file Get.file rest
  | code => tree code rest

/-! ## A run -/

/-- How many records there were, how many of them failed, and how long the file
inputs took to read, in nanoseconds, with their bytes. -/
structure Seen where
  count : Nat := 0
  failed : Nat := 0
  bytes : Nat := 0
  time : Nat := 0

partial def run (file : IO.FS.Handle) (seen : Seen) : IO Seen := do
  let head ← file.read 4
  if head.size < 4 then return seen
  let size := (Read.join head[0]! head[1]! head[2]! head[3]!).toNat
  let mut bytes := ByteArray.emptyWithCapacity size
  while bytes.size < size do
    let more ← file.read (size - bytes.size).toUSize
    if more.isEmpty then throw (IO.userError "the file ends inside a record")
    bytes := bytes ++ more
  let mut seen := { seen with count := seen.count + 1 }
  if bytes[0]! == 8 then
    let rest := bytes.extract 1 bytes.size
    let start ← IO.monoNanosNow
    let _ ← IO.lazyPure fun _ => InputWire.read Get.file rest
    seen := { seen with bytes := seen.bytes + rest.size, time := seen.time + ((← IO.monoNanosNow) - start) }
  match record bytes with
  | none => run file seen
  | some what =>
    if seen.failed < 20 then IO.println s!"record {seen.count - 1}, of kind {bytes[0]!}: {what}"
    run file { seen with failed := seen.failed + 1 }

end SyntaxCheck

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: syntax-check <file>")
  let seen ← IO.FS.withFile path .read fun file => SyntaxCheck.run file {}
  IO.println s!"{seen.count - seen.failed}/{seen.count} records passed; the file inputs, {seen.bytes} bytes, were read in {seen.time / 1000000} ms"
  return min seen.failed 100 |>.toUInt32
