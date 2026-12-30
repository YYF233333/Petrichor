/-
Core-K abstract syntax (spec §8.2.2) and the descriptor table Σ.

Types are hash-consed into one table per program, so structural type equality
is id equality. Variables, blocks and entries are numbered; names are kept only
for printing.
-/
module

public import CoreK.Loc

public section

namespace CoreK

abbrev TyId := UInt32
abbrev VarId := UInt32
abbrev BlockId := UInt32

/-- The `ref` of an op reference that no declaration matched. -/
def noRef : UInt32 := 0xFFFFFFFF

/-- Type parameter `X` or `X: A & B` of an entry or contract head (Θ, §8.2.2).
A bound is a class, an interface, or one of the capability names `Default`,
`Ord`, `Native`, `ToVariant` and `NativeKey` (§2.7.1). -/
structure TypeParam where
  name : String
  bounds : Array TyId
  deriving Repr, DecidableEq, Inhabited

inductive ExecCtx where
  | sync
  | run
  deriving Repr, DecidableEq, Hashable, Inhabited

def ExecCtx.tag : ExecCtx → String
  | .sync => "sync"
  | .run => "run"

/-- Only the two built-in protocols may lend a value inside a sum.
Their identity is independent of constructor spelling and of layout. -/
inductive SumRole where
  | value
  | storage
  | context
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- One node of the type system A. Children are ids into the same table.

The named types without a declaration, beside the language's own (`int`,
`float`, `String`, `Vector2`, `Variant`, `Array`, `Array[T]`, `Dictionary[K, V]`,
`Callable`, ...), which are spelled as in source:
- `Signal[P]`: a signal with signature, `P` the product of its parameters:
  `Signal[()]`, `Signal[int]`, `Signal[(x: int, y: int)]`. `Signal` is the bare one;
- `Task[R]`, `Settled[R]`, `Ticket[A]`: `()` stands for `void` in an argument;
- `Seg[C]`: the arguments of a variadic tail, any number of `C`s that `make`
  puts together and nothing changes. It carries a holding;
- `Type[T]`: the run-time description of type `T`, by which code with type
  parameters handles values of them (§8.2.2: passed as an input, never read
  off a value's layout). It carries no holding;
- `Unowned[C]`: a reference to an object of the RefCounted class `C`, with its
  binding, that neither keeps the object alive nor is a borrow, so it may
  cross a wait: the receiver of a task body and of a method value (§5.3.1,
  §4.2.3 point 1). A slot takes it as a locator where it takes a `C`;
- `Fault`, `Reason`, `Site`.

No value is converted where it is seen at another type, neither by an upcast
nor in code with type parameters, so one object can be read at both types and
keeps its identity:
- Where `S` goes up to `T` (§2.6.2 point 3), `T` reads the slots that `S`
  fills. Every reference to an object therefore takes the slots of its object
  and of a binding, and an engine class leaves the second unread. A type that
  carries a holding goes up only to types that carry one.
- A value of a type parameter `X` takes the slots of the type that `X` stands
  for. Code with type parameters is one entry here, checked once; an executor
  lays its frame out once for each layout it is entered with (how many slots,
  and whether `None` has a value of its own among them), and may go on to a
  copy for each type, in which `Type[X]` is a constant. -/
inductive TyNode where
  /-- Language value type `T`, type parameter `X`, named type `name[A*]`,
  internal atom (`Nat`, `Ticket`, `V`, ...) and `Entry[λ]`. -/
  | named (name : String) (args : Array TyId)
  /-- `(A1, A2, ...)`. -/
  | tuple (elems : Array TyId)
  /-- `(x: A1, y: A2)`: a struct's fields in declaration order, or the record
  a signal of two or more parameters gives (§3.4.3). Two records are one type
  where names and types agree in order. -/
  | record (fields : Array (String × TyId))
  /-- `{ Tag1(...), Tag2(x: A, ...) }`. A payload position has its field's
  name, `""` where the declaration gives none. -/
  | sum (arms : Array (String × Array (String × TyId))) (role : SumRole)
  /-- `func(A, B =, ...C) -> R`: a function value with signature. The last
  `opt` of `params` may be left out, `rest` is the element type of a variadic
  tail, `res` is `()` for `void`. An `async func` with completion type `R` has
  `res = Task[R]`: calling it starts the task. -/
  | func (params : Array TyId) (opt : UInt32) (rest : Option TyId) (res : TyId)
  /-- `&A`. -/
  | borrow (a : TyId)
  /-- `∃X. A`. -/
  | exist (x : String) (body : TyId)
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- The storage protocol of §8.2.2. A sum with the same names in source
does not thereby acquire permission to contain a borrow. -/
def TyNode.stored (a : TyId) : TyNode :=
  .sum #[("Empty", #[]), ("Full", #[("", a)])] .storage

def TyNode.stored? (t : TyNode) : Option TyId := do
  let .sum arms .storage := t | none
  let (_, fs) ← arms[1]?
  let (_, a) ← fs[0]?
  if t == .stored a then return a else none

/-- The execution context (§8.2.3). Only the run-time boundary makes
one. Its second arm lends the task, never a holding on it. -/
def TyNode.context (serial taskRef : TyId) : TyNode :=
  .sum #[(ExecCtx.sync.tag, #[("", serial)]), (ExecCtx.run.tag, #[("", taskRef)])] .context

/-- Both the compiler and the text reader intern the two payloads first. -/
def internContext {m : Type → Type} [Monad m] (put : TyNode → m TyId) : m TyId := do
  let serial ← put (.named "int" #[])
  let task ← put (.named "Task" #[])
  let taskRef ← put (.borrow task)
  put (.context serial taskRef)

inductive Lit where
  | int (v : Int64)
  /-- The bits of the IEEE 754 binary64 form, so that no reader rounds again;
  infinities and NaN are literals like any other. Text writes all 16 digits:
  `0x3ff8000000000000` is 1.5. -/
  | float (bits : UInt64)
  | bool (b : Bool)
  | none
  /-- `"..."`, `&"..."` and `^"..."`: a `String`, `StringName` or `NodePath`
  that the program's image keeps. A use only borrows it, for as long as it
  likes; a place that takes a holding needs a copy (`value.copy`). -/
  | str (text : String)
  | name (text : String)
  | path (text : String)
  | loc (l : Loc)
  deriving Repr, DecidableEq, Inhabited

inductive Atom where
  | var (x : VarId)
  | lit (l : Lit)
  deriving Repr, DecidableEq, Inhabited

/-- `id [ "[" static_args "]" ]`. `ref` is the matched declaration: a primitive
for `pure` (its position in `Prim.all`, or `Prim.all.size` and up for the rows
of `Program.prims`), a storage family for `load` and `swap`, a host request for
`ask`, an entry for `call`, a slot's contract for `call dispatch`; `noRef` when
none matched, as for the `pure` forms that no row declares:
- `make(...)` and `make.Tag(...)` build a value of the declared type, a
  product or a sum;
- `field.x(a)` reads field `x`, `field._0(a)` the first of a tuple;
- `borrow(a)` lends a held value;
- `type(w...)` describes the `T` of the declared type `Type[T]`, given the
  descriptions of the type parameters `T` names. -/
structure OpRef where
  name : String
  args : Array TyId
  ref : UInt32
  deriving Repr, DecidableEq, Inhabited

inductive Callee where
  | op (r : OpRef)
  /-- A function value: a variable of type `func(...)`, or `Entry[λ]`. -/
  | var (x : VarId)
  /-- `dispatch k`: the entry that implements slot `k` for the class the
  receiver's binding records (`Program.impls`). -/
  | slot (r : OpRef)
  deriving Repr, DecidableEq, Inhabited

/-- Argument of a fact: a variable of the entry, a literal, or the content of
the slot `s(locs)` of the storage family with name `s` and type arguments
`targs` (`@s(locs)`, `@s[A*](locs)`), read where the fact is known. -/
inductive CArg where
  | var (x : VarId)
  | lit (l : Lit)
  | read (s : String) (targs : Array TyId) (locs : Array Atom)
  deriving Repr, DecidableEq, Inhabited

/-- That primitive `pred` gives `true` on `args`; with `pred` empty, that the
one argument is `true`. A fact whose arguments read slots is about the store
where it is known (Σ③, Σ⑤ and `call direct` preconditions). -/
structure Fact where
  pred : String
  args : Array CArg
  deriving Repr, DecidableEq, Inhabited

/-- The statements. `ty` is the declared type of `dst`; for `swap` and
`pure Empty` it is the whole `Empty+A`. `new = none` is `Empty`, `some a` is
`Full(a)`. `check` gives whether fact `f` holds now, `false` where a slot it
reads is `Empty`; it reads slots and writes nothing. -/
inductive Stmt where
  | pure (dst : VarId) (ty : TyId) (op : OpRef) (args : Array Atom)
  | load (dst : VarId) (ty : TyId) (op : OpRef) (args : Array Atom)
  | swap (dst : VarId) (ty : TyId) (op : OpRef) (args : Array Atom) (new : Option Atom)
  | check (dst : VarId) (ty : TyId) (f : Fact)
  deriving Repr, DecidableEq, Inhabited

def Stmt.dst : Stmt → VarId
  | .pure x .. | .load x .. | .swap x .. | .check x .. => x

def Stmt.ty : Stmt → TyId
  | .pure _ t .. | .load _ t .. | .swap _ t .. | .check _ t .. => t

structure Target where
  block : BlockId
  args : Array Atom
  deriving Repr, DecidableEq, Inhabited

structure Arm where
  tag : String
  binds : Array VarId
  target : Target
  deriving Repr, DecidableEq, Inhabited

/-- The eight edges. -/
inductive Edge where
  | jump (t : Target)
  | case (scrut : Atom) (arms : Array Arm)
  | call (callee : Callee) (args : Array Atom) (loc : Loc) (arms : Array Arm)
  | ask (op : OpRef) (args : Array Atom) (loc : Loc) (arms : Array Arm)
  /-- `onDeep`: where a wake that fails the call key's precondition goes
  (§8.2.3 point 5); present exactly where Σ's call key has one. -/
  | park (ticket : Atom) (resume : VarId) (onResume : Target) (stop : VarId) (onStop : Target)
      (onDeep : Option Target)
  /-- `hand` lists, in establishment order, the holdings a final exit hands to
  the finisher (§5.3.2); empty for an entry entered by `call`. -/
  | endOk (vals : Array Atom) (hand : Array VarId)
  | endFault (a : Atom) (hand : Array VarId)
  | endStop (a : Atom) (hand : Array VarId)
  deriving Repr, DecidableEq, Inhabited

/-- What a borrow rests on (§8.2.3 point 3), and so what ends it. -/
inductive Lender where
  /-- A slot it was read from: the next `swap`, or step that may yield, ends it. -/
  | slot
  /-- The holding of `x`, which stays where it is as long as the borrow lives. -/
  | held (x : VarId)
  /-- The caller, which lent an input typed `&A` until the entry returns. -/
  | caller
  deriving Repr, DecidableEq, Inhabited

/-- A borrow that a block needs on arrival: a parameter or carried variable
typed `&A` or `Empty+&A`, and what it rests on. -/
structure Loan where
  var : VarId
  lender : Lender
  deriving Repr, DecidableEq, Inhabited

/-- Σ② block contract: the variables carried over from predecessors, and
facts and live borrows required on arrival. Stored with its block. Its
holdings are not written: they are the parameters and carried variables whose
type carries a holding (`Program.owns`). -/
structure BlockContract where
  uses : Array VarId := #[]
  facts : Array Fact := #[]
  borrows : Array Loan := #[]
  deriving Repr, DecidableEq, Inhabited

def BlockContract.isEmpty (c : BlockContract) : Bool :=
  c.uses.isEmpty && c.facts.isEmpty && c.borrows.isEmpty

structure Block where
  name : String
  params : Array (VarId × TyId)
  stmts : Array Stmt
  edge : Edge
  contract : BlockContract := {}
  deriving Repr, DecidableEq, Inhabited

structure Entry where
  name : String
  typeParams : Array TypeParam
  inputs : Array TyId
  outputs : Array TyId
  blocks : Array Block
  /-- Variable names, indexed by `VarId`. -/
  vars : Array String
  deriving Repr, DecidableEq, Inhabited

/-! ## Σ -/

inductive ExitKind where
  | ok
  | fault
  | stop
  deriving Repr, DecidableEq, Inhabited

def ExitKind.tag : ExitKind → String
  | .ok => "ok"
  | .fault => "fault"
  | .stop => "stop"

/-- One allowed exit. The positions of its payload whose type carries a
holding hand it to the receiver. -/
structure ExitSpec where
  kind : ExitKind
  deriving Repr, DecidableEq, Inhabited

/-- An operand of a precondition term: `#i`, or a literal. -/
inductive PArg where
  | arg (i : Nat)
  | lit (l : Lit)
  deriving Repr, DecidableEq, Inhabited

/-- An argument of a precondition's check: an operand, or a read `@s(...)` of
storage family `s` on operands, at type arguments `targs`. -/
inductive PLeaf where
  | val (a : PArg)
  | read (s : String) (targs : Array TyId) (locs : List PArg)
  deriving Repr, DecidableEq, Inhabited

/-- `pre TERM else K` (Σ③, Σ⑤, `call direct`): TERM is a check primitive
`check(args)`, or one `bool` leaf (`check` empty, one argument); `K` is the
program error raised where it is false. -/
structure Pre where
  check : String
  args : List PLeaf
  fault : String
  deriving Repr, DecidableEq, Inhabited

/-- Σ① entry contract λ: of an entry of this program, of an entry of another
unit (`Program.units`), or of a slot.

An entry with type parameters takes one input `Type[X]` for each, after its
`Ctx`. An entry whose parameters may be left out takes them as one value of
the sum `Args[G]` (§8.2.1): the tag `Aj` carries the first `j` of them, and the
last tag also the `Seg[C]` of a variadic tail, of which the entry makes its
array.
The entry starts with a `case` on it, whose arms evaluate the defaults that
are missing. -/
structure Contract where
  name : String
  typeParams : Array TypeParam
  inputs : Array TyId
  outputs : Array TyId
  /-- The execution contexts the entry accepts; its `ctx` input carries one
  of them. Text leaves the list out when it is both. -/
  ctxs : List ExecCtx := [.sync, .run]
  /-- A task body or an independent `sync(i)`: its exits are final and hand
  what remains held to the finisher; `call` cannot enter it. -/
  final : Bool := false
  /-- Active call depth increment δ ∈ {0, 1}. -/
  delta : Option Bool
  version : Option String
  /-- A slot: what every implementation of an overridable method, of an
  accessor or of an interface's requirement takes and gives, seen from a call
  through the class or interface that declares it. It has no entry of its
  name; `dispatch` enters the entry that `impls` gives for the receiver. -/
  slot : Bool := false
  /-- What a call through a slot needs beside the call key's check, in order:
  that the receiver's binding still holds. -/
  pres : List Pre := []
  /-- The entry takes the holding of each input whose type carries one, and
  borrows an input typed `&A` until it returns. -/
  exits : Array ExitSpec
  deriving Repr, DecidableEq, Inhabited

/-- A contract with type parameters, or a slot of such a contract, at the type
arguments `targs`: `inputs` and `outputs` are its own with the arguments put
in. A call names the row, so only the row is ever substituted. -/
structure Inst where
  name : String
  targs : Array TyId
  inputs : Array TyId
  outputs : Array TyId
  deriving Repr, DecidableEq, Inhabited

/-- `impl owner: key = entry`. For a class, `entry` implements the slot `key`,
at the slot's contract with the receiver typed `owner`; where neither the class
nor a base has a row for a slot, the class is abstract. A lookup takes the
nearest row up the class's chain. Where `owner` has type parameters, the
dispatch reads the class's type arguments off the binding and passes a
`Type[X]` for each. The key `class.attach` names the entry that gives a new object
of the class its first values, and an abstract class has no such row. For a struct,
the key `default.x` names the entry that gives field `x` its default (§5.1.2),
which `value.default` and `value.decode` enter. For a class, `default.m._i` gives
the constant default at position `i` of its own `extends.m` (§6.3.2). The keys `extends.m`,
`extends.x.get` and `extends.x.set` name what the host enters for a member of a
class, by the nearest row like a slot. -/
structure Impl where
  owner : String
  key : String
  entry : String
  deriving Repr, DecidableEq, Inhabited

/-- `unit "path" at "print" [names]`: what this program takes from another
unit, by the names of its type declarations, contracts and storage families.
Whatever no row lists is this program's own. The units are the scripts, by
path, `engine` and `library`. A row listed here says what this program relies
on. The loader compares it with the unit's own row and refuses the program
where they differ; `print` is the fingerprint of the rows listed. -/
structure UnitRef where
  name : String
  print : String
  names : Array String
  deriving Repr, DecidableEq, Inhabited

/-- `home "path" C`: the script that this program is the part of, and the class of
the file. -/
structure Home where
  path : String
  root : String
  deriving Repr, DecidableEq, Inhabited

/-- Whether a class has objects of its own (§2.1.1), or the type is an interface. -/
inductive DeclForm where
  | concrete
  | abstract
  | interface
  deriving Repr, DecidableEq, Inhabited

/-- `s @loc`: a storage family that must be full when an object is handed over (§5.1.2), and where its variable is declared,
for the error that no code of the program raises. -/
structure Required where
  name : String
  loc : Loc := .none
  deriving Repr, DecidableEq, Inhabited

/-- `decl T form [in U] [required [s @loc]] at "print"`: what a class or interface of a script is beside
its `TypeDecl`, of which this is a part (§8.2.2). `print` is the fingerprint of what the
declaration tells other files, so a program that was checked against another
declaration is refused. -/
structure DeclInfo where
  name : String
  form : DeclForm
  /-- The type that it stands in; none for the class of a file. -/
  outer : Option String
  /-- Including inherited fields. -/
  required : Array Required := #[]
  print : String
  deriving Repr, DecidableEq, Inhabited

/-- `property C: "name" [usage, hint] "text"`: how the host shows a member that it can
reach, beside its type: `usage`, `hint` and `hint_string` of Godot's `PropertyInfo`. A
group of members has such a row and no entry. -/
structure HostProperty where
  owner : String
  name : String
  usage : UInt32
  hint : UInt32
  /-- Literal text following any item hints or range arguments. None for reflection only. -/
  text : Option String
  /-- A specialized editor can show a Variant as one particular kind. -/
  kind : Option UInt32 := none
  className : String := ""
  /-- Godot capitalizes the labels after each prefix and formats the range numbers. -/
  parts : Array (String × Array (String × Int64)) := #[]
  numbers : Array UInt64 := #[]
  deriving Repr, DecidableEq, Inhabited

/-- A signal that the host can look up (§6.3.2). Its type is the same `Signal[P]`
as a read gives. Parameter names are not part of that type. -/
structure HostSignal where
  owner : String
  name : String
  names : Array String
  type : TyId
  loc : Loc
  deriving Repr, DecidableEq, Inhabited

/-- `rpc C: m mode [local b] [transfer t] [channel n]`: what `@rpc` says of the method `m`, in the
numbers of `MultiplayerAPI.RPCMode` and `MultiplayerPeer.TransferMode`. What it leaves out is
none, since GDScript leaves it out of the configuration too. -/
structure HostRpc where
  owner : String
  name : String
  mode : UInt32
  callLocal : Option Bool
  transferMode : Option UInt32
  channel : Option Int64
  deriving Repr, DecidableEq, Inhabited

/-- A row of Σ④ that `Prim` does not have: a primitive on scalars, or on the
engine's values without identity (`Vector2.add`). A result never carries a
holding, and an operand is only read. -/
structure PrimDecl where
  name : String
  targs : Array TyId := #[]
  params : Array TyId
  result : TyId
  pres : List Pre := []
  deriving Repr, DecidableEq, Inhabited

inductive Access where
  | read
  | readWrite
  deriving Repr, DecidableEq, Inhabited

/-- Σ③ storage family. A slot whose content type carries a holding owns the
holding of its content. A row of Σ③, Σ④ or Σ⑤ made for some types lists them
in `targs`, and name and `targs` together are its key: the types of a row are
never substituted. -/
structure Storage where
  name : String
  targs : Array TyId := #[]
  locators : Array TyId
  content : TyId
  access : Access
  shared : Bool
  /-- What reading or writing a slot needs first, checked in order. -/
  pres : List Pre := []
  /-- What writing one needs beside, checked after `pres`: that the container
  is not read-only (§4.4.4), or that a static slot is not of a class that
  failed to start. -/
  wpres : List Pre := []
  /-- The program error a read raises when it finds the slot `Empty`. Where a line
  names none, a read gives the zero of the content's type (`Kind.zero`). -/
  empty : Option String := none
  deriving Repr, DecidableEq, Inhabited

/-- What writing a slot needs first. -/
def Storage.writePres (s : Storage) : List Pre := s.pres ++ s.wpres

/-- What a reply is to a Core-E `op` (Σ⑤): its normal result, a program
error carrying one `Fault`, or a task stop carrying one `Reason`. -/
inductive ReplyKind where
  | normal | fault | stop
  deriving Repr, DecidableEq, Inhabited

/-- One visible reply of a host request. -/
structure Reply where
  tag : String
  /-- A payload position whose type carries a holding comes with a new one. -/
  payload : Array TyId
  kind : ReplyKind := .normal
  deriving Repr, DecidableEq, Inhabited

/-- Σ⑤ host request ω. Where the type arguments of a row name type
parameters, its parameters start with a `Type[X]` for each of them: a value
whose type names `X` is released by `(Type[X], ...)`, with the description
that the entry took. -/
structure Request where
  name : String
  targs : Array TyId := #[]
  params : Array TyId
  /-- Argument positions whose holding the request takes. -/
  take : Array UInt32
  /-- Argument positions borrowed until the request answers. A position whose
  type carries a holding is in exactly one of `take` and `borrows`. -/
  borrows : Array UInt32
  /-- Whether the request may hand over control (callbacks, reentry) while it
  still reads what it borrows. One that answers an error reports it after that
  (§4.1.3), which can run code of others whatever stands here. -/
  yields : Bool
  /-- The request releases a holding of the type of its one parameter (Σ⑤). -/
  releases : Bool := false
  /-- The request raises the program error of this kind (`rt.fail[K]`): it
  takes the site of the error, and its one reply is that error. -/
  fails : Option String := none
  /-- The contract of the entry that the request runs or wraps: `task.start`
  runs it as a task's body, `func.new` makes a function value of it, which
  owns the values captured and lends them to each call, as the first inputs
  after `Ctx`. The request's parameters and replies follow from that
  contract. -/
  enters : Option String := none
  /-- What the request needs before it is asked, checked in order. -/
  pres : List Pre := []
  replies : Array Reply
  deriving Repr, DecidableEq, Inhabited

/-- Named types used by `name[A*]`. Not one of Σ's five tables. -/
inductive TypeDecl where
  /-- A reference class, with its direct base class if it has one, its type
  parameters (`Task[R]`), whether its values carry the binding they were
  formed with (`bound`: a script class or an interface, §8.2.2), the type
  arguments its base class is taken at, and the interfaces it lists. -/
  | cls (name : String) (base : Option String) (params : Array String) (bound : Bool)
      (baseArgs : Array TyId) (ifaces : Array TyId)
  /-- An interface and its parents. Its values carry a binding. -/
  | iface (name : String) (params : Array String) (parents : Array TyId)
  /-- A struct, whose `body` is a record, or an enum with payloads, `Option`, `Result`
  or `Settled`, whose `body` is a sum. -/
  | data (name : String) (params : Array String) (body : TyId)
  /-- An enum without payloads, by its distinct numbers, each with the first
  name declared for it: a `case` on a value has one arm for each. The values
  of an `isOpen` one, the engine's, may be other numbers too, so no `case`
  takes it. -/
  | enum (name : String) (isOpen : Bool) (cases : Array (String × Int64))
  deriving Repr, DecidableEq, Inhabited

def TypeDecl.name : TypeDecl → String
  | .cls n .. | .iface n .. | .data n .. | .enum n .. => n

/-- One unit: the classes of one script file, inner classes included, with
their entries, or a part of the library. Σ④'s rows of `CoreK.Prim` are not
written in text; the others are `prims`. -/
structure Program where
  types : Array TyNode
  typeDecls : Array TypeDecl
  units : Array UnitRef := #[]
  /-- None for a program that belongs to no file: one of the tests, or a whole that
  is made of the parts of several files (`Program.parts`). -/
  home : Option Home := none
  decls : Array DeclInfo := #[]
  properties : Array HostProperty := #[]
  signals : Array HostSignal := #[]
  rpcs : Array HostRpc := #[]
  prims : Array PrimDecl := #[]
  storages : Array Storage
  requests : Array Request
  contracts : Array Contract
  insts : Array Inst := #[]
  impls : Array Impl := #[]
  /-- What every `call` of an entry needs first (`call direct pre ...`), the
  call depth check; its terms use no operand. -/
  callPres : List Pre := []
  entries : Array Entry
  deriving Repr, DecidableEq, Inhabited

/-! ## Builtin primitives (Σ④) -/

/-- The names are the op table's (src/ops/ops.txt), except `isRun`, which only
facts name. `and` and `or` short-circuit, so they are `case`s, not primitives. -/
inductive Prim where
  | addInt | subInt | mulInt | negInt | divInt | modInt
  | eqInt | ltInt | leInt
  | notBool | eqBool
  /-- A check: the divisor of `divInt` or `modInt` is not zero. -/
  | divisorOk
  /-- A check: the active call depth is below 1024 (§4.1.3 point 2). -/
  | depthOk
  /-- The execution context is `run(t)`: the fact the `run` arm of a `case` on
  a `Ctx` adds (§8.2.3 point 5). -/
  | isRun
  deriving Repr, DecidableEq, Inhabited

def Prim.all : Array Prim :=
  #[.addInt, .subInt, .mulInt, .negInt, .divInt, .modInt, .eqInt, .ltInt, .leInt, .notBool, .eqBool,
    .divisorOk, .depthOk, .isRun]

def Prim.name : Prim → String
  | .addInt => "addInt" | .subInt => "subInt" | .mulInt => "mulInt" | .negInt => "negInt"
  | .divInt => "divInt" | .modInt => "modInt"
  | .eqInt => "eqInt" | .ltInt => "ltInt" | .leInt => "leInt"
  | .notBool => "notBool" | .eqBool => "eqBool"
  | .divisorOk => "divisorOk" | .depthOk => "depthOk" | .isRun => "isRun"

/-- The position of a primitive in `Prim.all`. -/
def Prim.idx : Prim → Nat
  | .addInt => 0 | .subInt => 1 | .mulInt => 2 | .negInt => 3 | .divInt => 4 | .modInt => 5
  | .eqInt => 6 | .ltInt => 7 | .leInt => 8
  | .notBool => 9 | .eqBool => 10
  | .divisorOk => 11 | .depthOk => 12 | .isRun => 13

theorem Prim.all_idx (q : Prim) : Prim.all[q.idx]? = some q := by
  cases q <;> rfl

def Prim.byName (n : String) : Option Prim := Prim.all.find? (·.name == n)

/-- A row's precondition (Σ④): the check applied to the operands at
positions `args`, and the program error raised where it is false. -/
structure PrimPre where
  check : Prim
  args : List Nat
  fault : String
  deriving Repr, DecidableEq, Inhabited

def Prim.pre : Prim → Option PrimPre
  | .divInt | .modInt => some { check := .divisorOk, args := [1], fault := "IntDivByZero" }
  | _ => none

end CoreK
