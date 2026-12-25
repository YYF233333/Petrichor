import Front.Place
import Front.Symbol

/-
What a type written in a script means (§2.3, §2.7.2), and the calls
that work out the header of a declaration from it: `alias`, `base`, `params`,
`cls`, `iface` and the written `type`s.

A lookup asks scope by scope and stops at the first hit, so it asks for nothing
behind it (`front-test` checks this on the compiled code). The hit is final
(§2.3): an error after it does not go on searching.
-/

namespace Front
open Types

/-! ## Types as written -/

/-- A type, or the initializer of a constant that may be an alias. `at_` is the
node it stands at, for errors. Parentheses are left out. -/
inductive Written where
  | name (at_ : UInt32) (n : NameId)
  /-- `preload("...")`, and the string after `extends`. -/
  | preload (at_ : UInt32) (path : String)
  | member (at_ : UInt32) (of : Written) (n : NameId)
  /-- `of[args]`. -/
  | apply (at_ : UInt32) (of : Written) (args : List Written)
  /-- `of?`. -/
  | option (at_ : UInt32) (of : Written)
  /-- `rest` is the type after `...`, an array (§1.4.1). -/
  | func (at_ : UInt32) (async : Bool) (req opt : List Written) (rest ret : Option Written)
  /-- An expression of any other form. -/
  | value (at_ : UInt32)
  /-- The source lacks it, which the parser has reported. -/
  | hole (at_ : UInt32)
  deriving Inhabited

def Written.at_ : Written → UInt32
  | .name a _ | .preload a _ | .member a _ _ | .apply a _ _ | .option a _ | .func a .. | .value a
  | .hole a => a

/-- Where a type stands. -/
structure Scope where
  /-- The declaration it belongs to. -/
  decl : DeclId
  /-- It stands in the `extends` of this class, whose base is just being
  looked for: what the class inherits is not searched (§2.3). -/
  under : Option DeclId := none
  /-- What the code around it declares: aliases in a body, nearest first. -/
  locals : List (NameId × Named) := []

/-! ## Names -/

/-- What a name was found to be. -/
inductive Meaning where
  /-- `is`: what the name itself stands for, which can be a constant that is an alias of `n`; none
  for an alias in a body. -/
  | named (n : Named) (is : Option Out.Symbol)
  /-- A variable, function, plain constant, ... -/
  | value
  /-- A constant or a base class with an error stands in the way. -/
  | failed (why : Out.Reason)
  /-- A type of which nobody has supplied more than that the name is taken (`Global.unsupplied`). -/
  | unsupplied (what : Unsupplied)
  deriving DecidableEq, Inhabited

/-- The types and constraints that the language names itself (§2.1.1,
§2.6.1). -/
def languageType : String → Option Named
  | "void" => some .void
  | "Variant" => some (.type .variant)
  | "Array" => some .array
  | "Dictionary" => some .dict
  | "PackedScene" => some .packedScene
  | "Result" => some .result
  | "Task" => some .task
  | "Settled" => some .settled
  | "Default" => some (.cap .default)
  | "Ord" => some (.cap .ord)
  | "Native" => some (.cap .native)
  | "ToVariant" => some (.cap .toVariant)
  | "NativeKey" => some (.cap .nativeKey)
  | s => (builtins.lookup s).map (.type <| .builtin ·)
where
  builtins : List (String × Builtin) :=
    [("bool", .bool), ("int", .int), ("float", .float), ("String", .string),
     ("StringName", .stringName), ("NodePath", .nodePath), ("RID", .rid),
     ("Vector2", .vector2), ("Vector2i", .vector2i), ("Vector3", .vector3),
     ("Vector3i", .vector3i), ("Vector4", .vector4), ("Vector4i", .vector4i),
     ("Rect2", .rect2), ("Rect2i", .rect2i), ("Transform2D", .transform2D),
     ("Transform3D", .transform3D), ("Plane", .plane), ("Quaternion", .quaternion),
     ("AABB", .aabb), ("Basis", .basis), ("Projection", .projection), ("Color", .color),
     ("Callable", .bareCallable), ("Signal", .bareSignal),
     ("PackedByteArray", .packedByteArray), ("PackedInt32Array", .packedInt32Array),
     ("PackedInt64Array", .packedInt64Array), ("PackedFloat32Array", .packedFloat32Array),
     ("PackedFloat64Array", .packedFloat64Array), ("PackedStringArray", .packedStringArray),
     ("PackedVector2Array", .packedVector2Array), ("PackedVector3Array", .packedVector3Array),
     ("PackedVector4Array", .packedVector4Array), ("PackedColorArray", .packedColorArray)]

def languageTypes : Array (Option Named) := words.map languageType

/-- `languageType` of the word `n`. -/
def languageTypeOf (n : NameId) : Option Named := languageTypes[n.toNat]?.getD none

def builtinWords : List (Builtin × NameId) :=
  languageType.builtins.map fun (s, b) => (b, .ofNat (words.idxOf s))

/-- The name of a value type, which owns enums such as `Vector3.Axis`. A container without type
arguments is none of `languageType.builtins`, as its name takes some. -/
def builtinName (b : Builtin) : NameId := match b with
  | .bareArray => .ofNat (words.idxOf "Array")
  | .bareDict => .ofNat (words.idxOf "Dictionary")
  | b => (builtinWords.lookup b).getD 0

-- Each has a name of its own.
#guard ((.bareArray :: .bareDict :: builtinWords.map (·.1)).map builtinName).Nodup
#guard builtinWords.length + 2 = Builtin.packedColorArray.ctorIdx + 1

/-- What a lookup counts as a hit. -/
inductive Find where
  /-- Types only: where a type is expected, a value does not hide one
  (§2.3). -/
  | types
  /-- Every name, as in an expression. -/
  | all
  /-- The same without what belongs to instances: the classes around the
  innermost one (§2.3). -/
  | statics
  deriving DecidableEq, Repr, Inhabited

/-- The script's class that a name outside every class means, if it is also that of another one, of
a class of the engine or of another language, or of an autoload. That is an error at the `class_name` (§2.1.1 point 2), and no
use tells which one it means. `legal` of the class fails for it and reports it (`Check.solveLegal`).
A lookup names that item as its reason and does not ask for it, as it can still be to be worked
out. The names of the prelude are the language's, whoever takes them. -/
def disputed : List Global → Option DeclId
  | .decl d :: others =>
    if d.file != 0 && others.any Global.isTaken then some d else none
  | _ => none

/-- Type arguments put in. -/
def Named.subst (σ : Subst Unit) : Named → Named
  | .type t => .type (t.subst σ)
  | .decl d outer => .decl d (outer.map (Ty.subst σ))
  | n => n

namespace DeclView
variable (v : DeclView)

/-- The parameters of `d`'s scope, as arguments for themselves. -/
def scopeArgs (d : DeclId) : List Ty :=
  (v.around d).reverse.flatMap fun e => (List.range (v.arity e)).map fun i => .param ⟨e, i⟩

/-- `args` for the parameters of `d`'s scope. -/
def substAt (d : DeclId) (args : List Ty) : Subst Unit :=
  ((v.around d).reverse.flatMap fun e => (List.range (v.arity e)).map (⟨e, ·⟩)).zip args

/-- A class of this language or any other as a type path names it. Where the
language names a type as the engine does a class, as `PackedScene`, the name means
the language's, which can take type arguments. -/
def classNamed (c : ClassRef) : Named :=
  match c with
  | .script d => if (v.decl? d).isSome then .decl d [] else .type (.cls c [])
  | .engine n => (languageTypeOf n).getD (.type (.cls c []))

/-- An enum of the engine; a bitfield is an `int` (§2.1.4). -/
def enumNamed (owner : Option NameId) (n : NameId) (bitfield : Bool) : Named :=
  .type (if bitfield then .builtin .int else .enum_ (.engine owner n) [])

/-- What the class `d`, at the type arguments `args` of its scope, declares
itself under the name `n`. -/
def ownMeaning (under : Option DeclId) (find : Find) (d : DeclId) (args : List Ty) (n : NameId) :
    Option Meaning :=
  (v.fact (.named d n)).findSome? fun m =>
    let value (static : Bool) : Option Meaning :=
      if find == .all || find == .statics && static then some .value else none
    match v.decl? m with
    | some { kind := .cls, .. } | some { kind := .struct_, .. } | some { kind := .iface, .. }
    | some { kind := .enum_, .. } => some (.named (.decl m args) (some (.decl m)))
    | some { kind := .const, typed := false, .. } =>
      match v.item (.alias m under) with
      | .named x => some (.named (x.subst (v.substAt d args)) (some (.decl m)))
      | .value => value true
      | .failed => some (.failed (.item (.alias m under)))
    | some e => value (e.static || e.kind == .const || e.kind == .case)
    | none => none

/-- The same for a class of the engine or an external script, what it inherits
included, and for a value type. -/
def hostMeaning (find : Find) (h : HostRef) (n : NameId) : Option Meaning :=
  let value (static : Bool) : Option Meaning :=
    if find == .all || find == .statics && static then some .value else none
  match v.fact (.hostMember h n), h with
  | some (_, .enum_ bitfield), .builtin b =>
    some (.named (enumNamed (some (builtinName b)) n bitfield) (some (.hostMember h n)))
  | some (some (.engine c), .enum_ bitfield), _ =>
    some (.named (enumNamed (some c) n bitfield) (some (.hostMember (.cls (.engine c)) n)))
  | some (_, .cls c), _ => some (.named (.type (.cls c [])) (some (.hostClass c)))
  | some (_, .method f), _ => value f.static
  | some (_, .const ..), _ => value true
  | some _, _ => value false
  | none, _ => none

/-- What the class `d` inherits under the name `n`: from its nearest base
first. The walk ends at the class whose base is being looked for, and where
`extends` leads back to a class in `seen`: that one is on a circle, so its `cls`
fails. Nothing here asks for `cls`, so the reason can name one that is still to be
worked out. `k` is more than the number of classes, so it never runs out. -/
def inherited (under : Option DeclId) (find : Find) (n : NameId) :
    Nat → DeclId → List Ty → (seen : List DeclId) → Option Meaning
  | 0, d, _, _ => some (.failed (.item (.cls d)))
  | k + 1, d, args, seen =>
    if under = some d then none
    else if seen.contains d then some (.failed (.item (.cls d)))
    else
      match v.item (.base d) with
      | none => some (.failed (.item (.base d)))
      | some ⟨.script b, as⟩ =>
        if (v.decl? b).isSome then
          let as := as.map (Ty.subst (v.substAt d args))
          v.ownMeaning under find b as n <|> inherited under find n k b as (d :: seen)
        else v.hostMeaning find (.cls (.script b)) n
      | some ⟨c, _⟩ => v.hostMeaning find (.cls c) n

def walkBound : Nat := (v.fact .counts).classes + 1

/-- A nested name of the class `d`, its own or inherited: `C.n`. -/
def classMeaning (under : Option DeclId) (find : Find) (d : DeclId) (args : List Ty) (n : NameId) :
    Option Meaning :=
  v.ownMeaning under find d args n <|> v.inherited under find n v.walkBound d args []

/-- Of a type parameter and a member of one scope with one name, an expression means
the member if it is a value (§2.3). -/
def beside (param : Option Meaning) : Option Meaning → Option Meaning
  | some .value => some .value
  | some (.failed why) => some (.failed why)
  | member => param <|> member

/-- What `n` means in the declaration `d` around the place: its type parameters and
the members of a class, inherited ones too, are one scope (§2.3). -/
def levelMeaning (under : Option DeclId) (find : Find) (n : NameId) (d : DeclId) : Option Meaning :=
  match v.decl? d with
  | none => none
  | some e =>
    let param := (e.typeParams.idxOf? n).map fun i => Meaning.named (.type (.param ⟨d, i⟩)) (some (.typeParam ⟨d, i⟩))
    if find == .types && param.isSome then param
    else beside param (if e.kind == .cls then v.classMeaning under find d (v.scopeArgs d) n else none)

/-- The same in the declarations `ds`, one around the other. In an expression,
the classes around the first class give only what is static. -/
def aroundMeaning (under : Option DeclId) (find : Find) (n : NameId) : List DeclId → Option Meaning
  | [] => none
  | d :: ds =>
    let further := if find == .all && (v.decl? d).any (·.kind == .cls) then .statics else find
    v.levelMeaning under find n d <|> aroundMeaning under further n ds

/-- Outside every class: the project's names, then the engine's (§2.3). An
autoload names a type as well as an object (§2.3). -/
def globalMeaning (find : Find) (n : NameId) : Option Meaning :=
  if let some d := disputed (v.fact (.global n)) then some (.failed (.item (.legal d))) else
  (v.fact (.global n)).findSome? fun
    | .decl d => some (.named (.decl d []) (some (.decl d)))
    | .autoload c =>
      if find == .types then some (.named (v.classNamed (c.getD (.engine Word.Node))) (some (.global n)))
      else some .value
    | .host c => some (.named (v.classNamed c) (some (.hostClass c)))
    | .enum_ bitfield => some (.named (enumNamed none n bitfield) (some (.global n)))
    | .const .. | .utility _ => if find == .types then none else some .value
    -- As in the cases above, an autoload is a value too, and a class only a type.
    | .unsupplied .autoload => if find == .types then some (.unsupplied .autoload) else some .value
    | .unsupplied .script => some (.unsupplied .script)

/-- What a name means at a place: where a type is expected (§2.3), or with
`.all` as in an expression, in which a value hides a type behind it. The root of
an alias is looked up in the second way (§2.3). -/
def meaning (sc : Scope) (find : Find) (n : NameId) : Option Meaning :=
  (sc.locals.lookup n).map (.named · none)
  <|> v.aroundMeaning sc.under find n (v.around sc.decl)
  <|> v.globalMeaning find n
  <|> (languageTypeOf n).map (.named · (some (.language n)))

/-! ## Names that are nowhere -/

/-- The scripts' classes that `inherited` goes through from `d` on, `d`
included. It is for a search that has found nothing, so there is no circle. -/
def chain (under : Option DeclId) : Nat → DeclId → List DeclId
  | 0, _ => []
  | k + 1, d =>
    if under = some d || !(v.decl? d).any (·.kind == .cls) then [d]
    else
      match v.item (.base d) with
      | some ⟨.script b, _⟩ => d :: chain under k b
      | _ => [d]

/-- Why a name that was not found in `ds` or what they inherit can be there all
the same: the parser has skipped something in one of them. It asks for nothing
that the search has not asked for. -/
def hidden (under : Option DeclId) (ds : List DeclId) : Option Out.Reason :=
  ds.findSome? fun d => (v.chain under v.walkBound d).findSome? fun c =>
    if (v.decl? c).any (·.skipped) then some (.syntax c.file) else none

/-- The same for a name that was found nowhere: a file whose `class_name` the
parser could not read may be the one that has it. -/
def nowhere (sc : Scope) : Option Out.Reason :=
  v.hidden sc.under (v.around sc.decl) <|> (v.fact .headless).map .syntax

/-! ## Types -/

/-- Why a written type is none. -/
inductive Why where
  | undeclared (n : NameId)
  | noMember (n : NameId) (of : Ty)
  /-- A value, or a name that only a constraint can use. -/
  | notType (is : Option Named)
  /-- The member `n` of the type `of` is a value. -/
  | valueOf (n : NameId) (of : Ty)
  /-- A type that `extends` or `implements` cannot name (§2.1.1). -/
  | notBase (is : Ty)
  /-- A type that is no constraint (§2.7.1). -/
  | notBound (is : Ty)
  /-- §2.7.2: type arguments are written in full, and only where the
  declaration takes them. -/
  | arity (of : Named) (want got : Nat)
  /-- `void` stands only as a result (§2.6.1). -/
  | void
  /-- The type after `...` is an array (§3.2.2). -/
  | notArray (is : Ty)
  | noFile (path : String)
  /-- It rests on something that nobody has supplied, as what is in a file (`Resource.unsupplied`) or
  which class an autoload is (`Global.unsupplied`): that is no error of the source. -/
  | unsupplied (what : String)
  deriving DecidableEq, Inhabited

inductive Fail where
  /-- An expression for a value: an error only where a type is expected. -/
  | value (at_ : UInt32)
  | error (at_ : UInt32) (why : Why)
  /-- It rests on something whose error has been reported. -/
  | quiet (why : Out.Reason)
  deriving DecidableEq, Inhabited

abbrev Res := Except Fail

def tyOf (k : DeclKind) (d : DeclId) (args : List Ty) : Option Ty :=
  match k with
  | .cls => some (.cls (.script d) args)
  | .struct_ => some (.struct_ d args)
  | .iface => some (.iface d args)
  | .enum_ => some (.enum_ (.script d) args)
  | _ => none

/-- A declaration or built-in type at the type arguments `args`. -/
def put (at_ : UInt32) (x : Named) (args : List Ty) : Res Ty :=
  let wrong (n : Nat) : Res Ty := .error (.error at_ (.arity x n args.length))
  match x, args with
  | .type t, [] => .ok t
  | .type _, _ => wrong 0
  | .decl d outer, args =>
    if args.length = v.arity d then
      match (v.decl? d).bind fun e => tyOf e.kind d (outer ++ args) with
      | some t => .ok t
      | none => .error (.error at_ (.notType (some x)))
    else wrong (v.arity d)
  | .array, [] => .ok (.builtin .bareArray)
  | .array, [t] => .ok (.array t)
  | .array, _ => wrong 1
  | .dict, [] => .ok (.builtin .bareDict)
  | .dict, [s, t] => .ok (.dict s t)
  | .dict, _ => wrong 2
  | .packedScene, [] => .ok v.hier.scene
  | .packedScene, [t] => .ok (.packedScene t)
  | .packedScene, _ => wrong 1
  | .result, [s, t] => .ok (.result s t)
  | .result, _ => wrong 2
  | .task, [t] => .ok (.task t)
  | .task, _ => wrong 1
  | .settled, [t] => .ok (.settled t)
  | .settled, _ => wrong 1
  | .void, _ => .error (.error at_ .void)
  | .cap _, _ => .error (.error at_ (.notType (some x)))

/-- `x[...]` gives it type arguments. After any other name the brackets are a
subscript (§1.4.2). -/
def takesArgs : Named → Bool
  | .type _ | .void | .cap _ => false
  | .decl d _ => v.arity d != 0
  | _ => true

/-- `Task` and `Settled` take `void` as an argument (§2.6.1). -/
def takesVoid : Named → Bool
  | .task | .settled => true
  | _ => false

/-- A type on its own, `void` only where `void` says so. -/
def whole (void : Bool) (at_ : UInt32) (x : Named) : Res Ty :=
  if void && x == .void then .ok .void else v.put at_ x []

/-- What the name `n` means in the type `t`. The cases of an enum and the static
methods of a struct are values. -/
def typeMeaning (under : Option DeclId) (find : Find) (t : Ty) (n : NameId) : Option Meaning :=
  match t with
  | .cls (.script d) args =>
    if (v.decl? d).isSome then v.classMeaning under find d args n
    else v.hostMeaning find (.cls (.script d)) n
  | .cls c _ => v.hostMeaning find (.cls c) n
  | .builtin b => v.hostMeaning find (.builtin b) n
  | _ => some .value

/-- Nothing was found, in a type `n` or around the place. -/
def notFound (find : Find) (at_ : UInt32) (hidden : Option Out.Reason) (why : Why) : Fail :=
  match hidden with
  | some r => .quiet r
  | none => if find == .types then .error at_ why else .value at_

/-- What `x.n` names. -/
def memberOf (sc : Scope) (find : Find) (at_ : UInt32) (x : Named) (n : NameId) : Res Named := do
  let t ← v.whole false at_ x
  match v.typeMeaning sc.under find t n with
  | some (.named x _) => .ok x
  | some .value => .error (if find == .types then .error at_ (.valueOf n t) else .value at_)
  | some (.failed why) => .error (.quiet why)
  | some (.unsupplied what) => .error (.error at_ (.unsupplied what.text))
  | none =>
    let within := match t with | .cls (.script d) _ => [d] | _ => []
    .error (notFound find at_ (v.hidden sc.under within) (.noMember n t))

/-- The element type of a variadic tail written `...t`: `t` is an array. -/
def restOf (at_ : UInt32) : Ty → Res (Option Ty)
  | .array t => .ok (some t)
  | .builtin .bareArray => .ok (some .variant)
  | t => .error (.error at_ (.notArray t))

mutual

/-- What a written type names, type arguments still open. With `.all`, as for an
alias, a name is looked up as in an expression, and what is no type is a value
and no error. -/
def resolve (sc : Scope) (find : Find) : Written → Res Named
  | .name at_ n =>
    match v.meaning sc find n with
    | some (.named x _) => .ok x
    | some .value => .error (.value at_)
    | some (.failed why) => .error (.quiet why)
    | some (.unsupplied what) => .error (.error at_ (.unsupplied what.text))
    | none => .error (notFound find at_ (v.nowhere sc) (.undeclared n))
  | .preload at_ path =>
    if v.fact (.resource (some sc.decl.file) path) = .unsupplied then .error (.error at_ (.unsupplied "files that are no scripts")) else
    match v.fact (.resource (some sc.decl.file) path) with
    | .script c => .ok (v.classNamed c)
    -- An error in a value too, so whoever uses the constant that has it knows why.
    | .missing => .error (.error at_ (.noFile path))
    | _ => .error (.value at_)
  | .member at_ of n => do v.memberOf sc find at_ (← resolve sc find of) n
  | .apply at_ of args => do
    let x ← resolve sc find of
    if find != .types && !v.takesArgs x then .error (.value at_)
    else return .type (← v.put at_ x (← types sc (takesVoid x) args))
  | .option at_ of => do
    return .type (.option (← v.whole false at_ (← resolve sc find of)))
  | .func _ async req opt rest ret => do
    let req ← types sc false req
    let opt ← types sc false opt
    let rest ← (match rest with
      | none => .ok none
      | some r => do restOf r.at_ (← v.whole false r.at_ (← resolve sc .types r)) : Res (Option Ty))
    let ret ← (match ret with
      | none => .ok .void
      | some r => do v.whole true r.at_ (← resolve sc .types r) : Res Ty)
    return .type (Ty.mkFunc async req opt rest ret)
  | .value at_ => .error (.value at_)
  | .hole _ => .error (.quiet (.syntax sc.decl.file))

/-- Types in a list, each on its own. -/
def types (sc : Scope) (void : Bool) : List Written → Res (List Ty)
  | [] => .ok []
  | w :: ws => do
    let t ← v.whole void w.at_ (← resolve sc .types w)
    return t :: (← types sc void ws)

end

/-- A type written where a value has one, or with `void` where a result has. -/
def typeAt (sc : Scope) (void : Bool) (w : Written) : Res Ty := do
  v.whole void w.at_ (← v.resolve sc .types w)

/-- What the last step of the path `w` stands for, once `resolve` has found it. None for an alias in a
body. -/
def symbol (sc : Scope) (find : Find) (w : Written) : Res (Option Out.Symbol) :=
  match w with
  | .name _ n => of (v.meaning sc find n)
  | .member at_ x n => do
    let t ← v.whole false at_ (← v.resolve sc find x)
    of (v.typeMeaning sc.under find t n)
  | .preload _ path =>
    if v.fact (.resource (some sc.decl.file) path) = .unsupplied then .ok none else
    match v.fact (.resource (some sc.decl.file) path) with
    | .script (.script d) => .ok (some (.file d.file))
    | _ => .ok none
  | _ => .ok none
where
  of : Option Meaning → Res (Option Out.Symbol)
    | some (.named _ x) => .ok x
    | some (.failed why) => .error (.quiet why)
    | _ => .ok none

/-! ## The calls that work out headers

Each gives the item's answer and what is to be said of it. If the answer failed
(`Item.failed`), there is an error or a reason. -/

structure Report where
  /-- To report, at a node of the declaration, or of the initializer of an
  alias. -/
  errors  : List (UInt32 × Why) := []
  /-- Errors that others have reported. -/
  because : List Out.Reason := []
  deriving DecidableEq, Inhabited

instance : Append Report := ⟨fun a b => ⟨a.errors ++ b.errors, a.because ++ b.because⟩⟩

def Report.at_ (node : UInt32) (why : Why) : Report := { errors := [(node, why)] }

/-- An expression for a value where a type has to stand is an error. -/
def Fail.report : Fail → Report
  | .value at_ => .at_ at_ (.notType none)
  | .error at_ why => .at_ at_ why
  | .quiet why => { because := [why] }

/-- `alias k under` (§2.3), from the initializer of `k`. What is no type
is no error here: the constant is then an ordinary one, whose own check reports
what is wrong with it. -/
def solveAlias (k : DeclId) (under : Option DeclId) (init : Written) : AliasAns × Report :=
  match v.resolve { decl := k, under } .all init with
  | .ok x => (.named x, {})
  | .error (.value _) => (.value, {})
  | .error e => (.failed, e.report)

/-- `base c` (§2.1.1), from its `extends`; without one it is `RefCounted`
(§2.1.1). An external script is no base (§7.3.1). -/
def solveBase (c : DeclId) : Option Written → Option ClassApp × Report
  | none => (some ⟨.engine Word.RefCounted, []⟩, {})
  | some w =>
    match v.typeAt { decl := c, under := some c } false w with
    | .ok (.cls (.engine n) args) => (some ⟨.engine n, args⟩, {})
    | .ok (.cls (.script d) args) =>
      if (v.decl? d).isSome then (some ⟨.script d, args⟩, {})
      else (none, .at_ w.at_ (.notBase (.cls (.script d) args)))
    | .ok t => (none, .at_ w.at_ (.notBase t))
    | .error e => (none, e.report)

/-- Whether each alias through which `extends` finds the base of `c` names the
same there as elsewhere: in `extends` what the class inherits is not searched,
and everywhere else it is (§2.3). If one does not, its `alias k (some c)` is the
reason. That is an error at `k`, unless `alias k none` has failed, whose error
has been reported. To be asked when the header of `c` has no fault, so that
nothing on the way has failed. -/
def twoMeanings (c : DeclId) (w : Option Written) : Option Out.Reason :=
  let one : DeclView :=
    { v with item := fun
        | .alias k (some u) =>
          let here := v.item (.alias k (some u))
          if here == v.item (.alias k none) then here else .failed
        | i => v.item i }
  (one.solveBase c w).2.because.head?

/-- One constraint, written as a type (§2.7.1). -/
def solveBound (d : DeclId) (b : Bound) (w : Written) : Except Fail Bound :=
  match v.resolve { decl := d } .types w with
  | .ok (.cap c) => .ok { b with caps := b.caps ++ [c] }
  | .ok x => do
    match ← v.whole false w.at_ x with
    | .cls c args => .ok { b with uppers := b.uppers ++ [.cls ⟨c, args⟩] }
    | .iface i args => .ok { b with uppers := b.uppers ++ [.iface ⟨i, args⟩] }
    | t => .error (.error w.at_ (.notBound t))
  | .error e => .error e

/-- `params d`, from the constraints of each parameter. One with an error is
left out. -/
def solveParams (d : DeclId) (bounds : List (List Written)) : Header (List Bound) × Report :=
  let all := bounds.map fun ws =>
    ws.foldl (init := (({} : Bound), false, ({} : Report))) fun (b, fault, r) w =>
      match v.solveBound d b w with
      | .ok b => (b, fault, r)
      | .error e => (b, true, r ++ e.report)
  (⟨all.map (·.1), all.any (·.2.1)⟩, all.foldr (fun x r => x.2.2 ++ r) {})

/-- The interfaces that a list names. Another type in it, or one with an
error, is left out. -/
def solveIfaces (d : DeclId) (ws : List Written) : List IfaceApp × Bool × Report :=
  ws.foldr (init := ([], false, {})) fun w (is, fault, r) =>
    match v.typeAt { decl := d } false w with
    | .ok (.iface i args) => (⟨i, args⟩ :: is, fault, r)
    | .ok t => (is, true, .at_ w.at_ (.notBase t) ++ r)
    | .error e => (is, true, e.report ++ r)

/-- One more than the deepest of `is`, 0 if there is none. -/
def depthOver (is : List IfaceApp) : Nat :=
  is.foldr (init := 0) fun i n => max n (v.ifaceDepth i.iface + 1)

/-- The interfaces that `is` names whose header has a fault. -/
def ifacesFault (is : List IfaceApp) : List Out.Reason :=
  (is.filter fun i => (v.item (.iface i.iface)).fault).map fun i => .item (.iface i.iface)

def classFault : ClassRef → List Out.Reason
  | .script d => if (v.decl? d).isSome && (v.item (.cls d)).fault then [.item (.cls d)] else []
  | .engine _ => []

/-- `cls c`, from its `implements`. The base comes from `base c`. A base with an
error is replaced by `Object`. -/
def solveCls (c : DeclId) (ifaces : List Written) : Header ClassLinks × Report :=
  let (is, wrong, r) := v.solveIfaces c ifaces
  let found := v.item (.base c)
  let b := found.getD object
  let above := (if found.isNone then [.item (.base c)] else v.classFault b.cls) ++ v.ifacesFault is
  (⟨{ base := b, implements := is
      depth := max (v.classDepth b.cls + 1) (v.depthOver is) }, wrong || !above.isEmpty⟩,
    r ++ { because := above })

/-- `iface i`, from its `extends`. -/
def solveIface (i : DeclId) (parents : List Written) : Header IfaceLinks × Report :=
  let (is, wrong, r) := v.solveIfaces i parents
  let above := v.ifacesFault is
  (⟨{ parents := is, depth := v.depthOver is }, wrong || !above.isEmpty⟩, r ++ { because := above })

/-- The part is the last parameter, written `...xs`. -/
def isRest (d : DeclId) : Part → Bool
  | .param i => (v.decl? d).any fun e => e.params[i]?.any (·.rest)
  | _ => false

/-- The written type of a part. -/
def partAt (d : DeclId) (p : Part) (w : Written) : Res Ty := do
  let t ← v.typeAt { decl := d } (p == .result) w
  if v.isRest d p then let _ ← restOf w.at_ t
  return t

/-- A written `type d p`. Only a result may be `void`. No signal type can be
written (§2.6.1), so it has no parameter names to keep. -/
def solveType (d : DeclId) (p : Part) (w : Written) : Option View × Report :=
  match v.partAt d p w with
  | .ok t => (some t.unnamed, {})
  | .error e => (none, e.report)

end DeclView

/-- What an item answers when working it out leads back to itself. The call
that gets the cycle reports it on every declaration in it, asks nothing, and
gives this. -/
def onCycle : (i : Item) → i.Ans
  | .cls _ => ⟨{ base := object, implements := [], depth := 1 }, true⟩
  | .iface _ => ⟨{ parents := [], depth := 0 }, true⟩
  | i => (inferInstance : Inhabited i.Ans).default

end Front
