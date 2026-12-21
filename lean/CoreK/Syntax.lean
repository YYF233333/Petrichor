/-
Core-K abstract syntax (spec §8.2.2) and the descriptor table Σ.

Types are hash-consed into one table per program, so structural type equality
is id equality. Variables, blocks and entries are numbered; names are kept only
for printing.
-/
namespace CoreK

abbrev TyId := UInt32
abbrev VarId := UInt32
abbrev BlockId := UInt32

/-- The `ref` of an op reference that no declaration matched. -/
def noRef : UInt32 := 0xFFFFFFFF

/-- Type parameter `X` or `X: A` of an entry or contract head. -/
structure TypeParam where
  name : String
  bound : Option TyId
  deriving Repr, DecidableEq, Inhabited

/-- One node of the type system A. Children are ids into the same table. -/
inductive TyNode where
  /-- Language value type `T`, type parameter `X`, named type `name[A*]`,
  internal atom (`Nat`, `Ticket`, `V`, ...) and `Entry[λ]`. -/
  | named (name : String) (args : Array TyId)
  /-- `T?`. -/
  | option (a : TyId)
  /-- `(A1, A2, ...)`. -/
  | tuple (elems : Array TyId)
  /-- `{ Tag1(...), Tag2(...) }`. -/
  | sum (arms : Array (String × Array TyId))
  /-- `Empty+A`, written short for `{ Empty(), Full(A) }`. -/
  | emptyPlus (a : TyId)
  /-- `&A`. -/
  | borrow (a : TyId)
  /-- `∃X. A`. -/
  | exist (x : String) (body : TyId)
  deriving Repr, DecidableEq, Hashable, Inhabited

inductive Lit where
  | int (v : Int64)
  /-- Kept as written; no float arithmetic is defined here. -/
  | float (text : String)
  | bool (b : Bool)
  | none
  /-- Source position `L<line>_<from>_<to>` or `ℓ`. -/
  | loc (text : String)
  deriving Repr, DecidableEq, Inhabited

inductive Atom where
  | var (x : VarId)
  | lit (l : Lit)
  deriving Repr, DecidableEq, Inhabited

/-- `id [ "[" static_args "]" ]`. `ref` is the matched declaration: a builtin
primitive for `pure`, a storage family for `load` and `swap`, a host request
for `ask`, an entry for `call`; `noRef` when none matched. -/
structure OpRef where
  name : String
  args : Array TyId
  ref : UInt32
  deriving Repr, DecidableEq, Inhabited

inductive Callee where
  | op (r : OpRef)
  | var (x : VarId)
  deriving Repr, DecidableEq, Inhabited

/-- Argument of a fact: an input position of a contract (`#i`), a variable of
the entry, a literal, or the content of the slot `s(locs)` of the storage
family named `s` (`@s(locs)`), read where the fact is known. -/
inductive CArg where
  | pos (i : UInt32)
  | var (x : VarId)
  | lit (l : Lit)
  | read (s : String) (locs : Array Atom)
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

/-- The eight edges. `loc` is the text after `@`. -/
inductive Edge where
  | jump (t : Target)
  | case (scrut : Atom) (arms : Array Arm)
  | call (callee : Callee) (args : Array Atom) (loc : String) (arms : Array Arm)
  | ask (op : OpRef) (args : Array Atom) (loc : String) (arms : Array Arm)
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

/-- Σ② block contract: the variables carried over from predecessors, and
facts and live borrows required on arrival. Stored with its block. Its
holdings are not written: they are the parameters and carried variables whose
type carries a holding (`Program.owns`). -/
structure BlockContract where
  uses : Array VarId := #[]
  facts : Array Fact := #[]
  borrows : Array VarId := #[]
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

inductive ExecCtx where
  | sync
  | run
  deriving Repr, DecidableEq, Hashable, Inhabited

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

/-- Σ① entry contract λ. -/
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
  thread : Option String
  version : Option String
  pre : Array Fact
  /-- The entry takes the holding of each input whose type carries one, and
  borrows an input typed `&A` until it returns. -/
  exits : Array ExitSpec
  effects : Array String
  deriving Repr, DecidableEq, Inhabited

/-- An operand of a precondition term: `#i`, or a literal. -/
inductive PArg where
  | arg (i : Nat)
  | lit (l : Lit)
  deriving Repr, DecidableEq, Inhabited

/-- An argument of a precondition's check: an operand, or a read `@s(...)` of
storage family `s` on operands. -/
inductive PLeaf where
  | val (a : PArg)
  | read (s : String) (locs : List PArg)
  deriving Repr, DecidableEq, Inhabited

/-- `pre TERM else K` (Σ③, Σ⑤, `call direct`): TERM is a check primitive
`check(args)`, or one `bool` leaf (`check` empty, one argument); `K` is the
program error raised where it is false. -/
structure Pre where
  check : String
  args : List PLeaf
  fault : String
  deriving Repr, DecidableEq, Inhabited

inductive Access where
  | read
  | readWrite
  deriving Repr, DecidableEq, Inhabited

/-- Σ③ storage family. A slot whose content type carries a holding owns the
holding of its content. -/
structure Storage where
  name : String
  locators : Array TyId
  content : TyId
  access : Access
  shared : Bool
  /-- What reading or writing a slot needs first, checked in order. -/
  pres : List Pre := []
  /-- The program error a read raises when it finds the slot `Empty`. -/
  empty : Option String := none
  deriving Repr, DecidableEq, Inhabited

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

/-- Σ⑤ host request ω. -/
structure Request where
  name : String
  params : Array TyId
  /-- Argument positions whose holding the request takes. -/
  take : Array UInt32
  /-- Argument positions borrowed until the request answers. A position whose
  type carries a holding is in exactly one of `take` and `borrows`. -/
  borrows : Array UInt32
  /-- Whether the request may hand over control (callbacks, reentry). -/
  yields : Bool
  /-- The request releases a holding of the type of its one parameter (Σ⑤). -/
  releases : Bool := false
  /-- The request raises the program error of this kind (`rt.fail[K]`): it
  takes the site of the error, and its one reply is that error. -/
  fails : Option String := none
  /-- What the request needs before it is asked, checked in order. -/
  pres : List Pre := []
  replies : Array Reply
  deriving Repr, DecidableEq, Inhabited

/-- Named types used by `name[A*]`. Not one of Σ's five tables. -/
inductive TypeDecl where
  /-- A reference class, with its direct base class if it has one, its type
  parameters (`Task[R]`), and whether its values carry the binding they were
  formed with (`bound`: a script class or an interface, §8.2.2). -/
  | cls (name : String) (base : Option String) (params : Array String) (bound : Bool)
  | sum (name : String) (params : Array String) (body : TyId)
  deriving Repr, DecidableEq, Inhabited

def TypeDecl.name : TypeDecl → String
  | .cls n .. | .sum n .. => n

/-- Σ④ is the builtin primitive table in `CoreK.Prim`; it is not written in text. -/
structure Program where
  types : Array TyNode
  typeDecls : Array TypeDecl
  storages : Array Storage
  requests : Array Request
  contracts : Array Contract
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
