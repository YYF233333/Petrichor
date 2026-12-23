/-
The tree of the chosen meaning: a file with its declarations and bodies, each
expression with its type, the operation chosen for it, and the conversions put in.
Whoever checks a source hands this over. The verifier (`Meaning.Verify`) says whether
chapters 2 and 3 allow each choice, and `Meaning.Run` what the tree does by chapters 4
and 5.

A comment that begins with § cites rules of docs/spec by the addresses of
tests/cases/index.py. `Meaning.Clauses` has the fingerprint of each one's text.

What the form itself rules out:
- a conversion anywhere but where the text converts (`Into`), and two in a row;
- a write to anything but a place, whose root is one slot and whose steps are values
  (`Place`). A shared container or an object on the way to it is an ordinary
  expression, so "read before the next index" needs no rule of its own;
- a choice that the evaluation would have to make: nothing here is looked up by name
  in scope, by type or by overload.
-/
import CoreK.Loc
import Front.Syntax
import Types.Spec.Conv

namespace Meaning
open Types (Ty ConvKind NameId DeclId ClassRef)
open SyntaxKinds (BinaryOp UnaryOp)

/-- §4.1.3.1a A place in the piece that the tree is of, a body or a first value, as
Core-E's `@loc` has it. It names the node whose own operation it is: a link of a chain,
one operator of a chain, else the node. -/
abbrev At := CoreK.Spot

/-- §2.2.1 A variable, constant or function of a class, by the class that declares it. -/
structure Member where
  of : DeclId
  name : NameId
  deriving DecidableEq, Repr, Inhabited

/-- §2.3.2 A parameter or local variable by its number in the function: the parameters
in their order, then each `var` in the order of the text. -/
abbrev Local := Nat

/-- §1.4.2a A name as the source writes it. -/
structure Name where
  loc : At
  id : NameId
  deriving DecidableEq, Repr, Inhabited

/-- §2.3.5a2 `Outer.C` before a member. -/
abbrev Path := List Name

mutual

inductive Expr where
  /-- §1.3.2a §1.3.2b §1.3.2c §1.3.2d §1.3.2e `None` has the type that asked for it, any other literal its own. -/
  | lit (loc : At) (value : Syntax.Literal) (ty : Ty)
  /-- §2.3.3b The object whose code this is, where the source leaves it out: the `self`
  of a bare `hp`. -/
  | here (ty : Ty)
  /-- §4.3.1.3 -/
  | self (loc : At) (ty : Ty)
  /-- §4.1.1.1 §4.3.1.1b The content of a slot. -/
  | read (slot : Slot) (ty : Ty)
  /-- §3.6.3.3 -/
  | const (loc : At) (by_ : Owner) (of : Member) (ty : Ty)
  /-- §4.2.1a A field of a struct that is a value. -/
  | field (loc : At) (of : Expr) (name : NameId) (ty : Ty)
  /-- §4.1.1.1 §3.2.1 §3.2.3 -/
  | array (loc : At) (items : List Into) (ty : Ty)
  /-- §4.1.1.1d §3.2.1 §3.2.3 -/
  | dict (loc : At) (entries : List Entry) (ty : Ty)
  /-- §3.5.1a §3.5.1d -/
  | unary (loc : At) (op : UnaryOp) (of : Into) (ty : Ty)
  /-- §4.1.1.1a §3.5.1a §3.5.1e2 §3.5.1e3 The row is `op` with the types that the two
  operands are converted to. A comparison of an `int` with a `float` converts neither. -/
  | binary (loc : At) (op : BinaryOp) (left right : Into) (ty : Ty)
  /-- §4.1.1.2a `and`, or `or` where `isOr`. -/
  | logic (loc : At) (isOr : Bool) (left right : Expr)
  /-- §4.1.1.1b §3.3.1a A function of the file. -/
  | call (loc : At) (of : Callee) (args : List Into) (ty : Ty)
  /-- §3.5.2.2 §4.3.2.3a A method of a container, which is read before the arguments. -/
  | method (loc : At) (of : Expr) (link : Name) (args : List Into) (ty : Ty)
  /-- §4.3.2.3b A method that changes a packed array which an engine property gives as a
  copy: read after the arguments, and written back. -/
  | change (loc : At) (of : Place) (link : Name) (args : List Into) (ty : Ty)
  /-- §5.1.2.2 `C.new(args, x = e)`. -/
  | new (loc : At) (path : Path) (link : Name) (of : ClassRef) (args : List Into) (config : List Named) (ty : Ty)
  /-- §5.1.2.1 §2.1.2.2 `S(x = e)`, the fields in the order written. -/
  | make (loc : At) (path : Path) (of : DeclId) (fields : List Named) (ty : Ty)
  /-- §3.5.3b §2.3.3a -/
  | print (loc : At) (callee : Name) (args : List Expr)

/-- §3.1.1 An expression where a type is asked for, and the one conversion to it. -/
inductive Into where
  | mk (e : Expr) (kind : ConvKind) (to : Ty)

/-- §4.3.2.2a One place that holds a value. The expressions in it are evaluated from the
outside in, as anywhere: a container on the way is read before the index after it. -/
inductive Slot where
  /-- §2.3.3b -/
  | local (loc : At) (x : Local) (name : NameId)
  /-- §2.3.3b §4.2.2.2b A variable of an object. -/
  | member (loc : At) (of : Expr) (var : Member)
  /-- §5.2.1a2 -/
  | static (loc : At) (by_ : Owner) (var : Member)
  /-- §3.5.5.2 A property of an engine class. -/
  | prop (loc : At) (of : Expr) (name : NameId)
  /-- §4.3.2.2b §4.5.1a An element of an array, or of a packed array that is shared. -/
  | item (loc : At) (of : Expr) (index : Into)
  /-- §4.3.2.2b §4.5.1a §3.5.2.2b -/
  | entry (loc : At) (of : Expr) (key : Into)
  /-- §4.5.1a §3.5.2.2b `d.k`. -/
  | key (loc : At) (of : Expr) (name : NameId) (kind : ConvKind) (to : Ty)

/-- §2.3.5a2 §2.3.5d How the source names the class of a static member. -/
inductive Owner where
  /-- §2.3.3b Not at all. -/
  | bare
  /-- §2.3.5a2 -/
  | named (path : Path)
  /-- §2.3.5d §4.1.1.1c Through a value, which is evaluated. -/
  | through (of : Expr)

inductive Callee where
  /-- §5.2.1a3 -/
  | static (loc : At) (by_ : Owner) (func : Member)
  /-- §2.6.3.2a `func` is the declaration that the type of `of` shows. Which one runs,
  the class of the object says. -/
  | method (loc : At) (of : Expr) (func : Member)
  /-- §2.6.3.3b §2.6.3.3c `super(...)`, or `super.m(...)` with the node of `.m`. -/
  | super (loc : At) (link : Option At) (func : Member)

inductive Entry where
  /-- §4.1.1.1d `k: v`. -/
  | pair (loc : At) (key value : Into)
  /-- §4.1.1.1d §1.4.2 `k = v`. -/
  | named (loc : At) (key : String) (kind : ConvKind) (to : Ty) (value : Into)

/-- §5.1.2.1 §5.1.2.2c `x = e` among arguments. -/
inductive Named where
  | mk (loc : At) (name : NameId) (value : Into)

/-- §3.5.5.1 §4.3.2.2c What an assignment writes: a slot with a value of type `ty`, or the
part of that value that the steps lead to, which are values all the way. The whole goes
back into the slot. -/
inductive Place where
  | mk (root : Slot) (ty : Ty) (steps : List Step)

inductive Step where
  /-- §4.3.2.2c A field of a struct. -/
  | field (loc : At) (name : NameId) (ty : Ty)
  /-- §4.3.2.2c §4.3.2.3b An element of a packed array that the root gives as a copy. -/
  | index (loc : At) (index : Into) (ty : Ty)

end

inductive Stmt where
  /-- §4.3.1.2a §2.3.1 §2.2.3a §3.2.2a `written`: with its type. -/
  | var (loc : At) (x : Local) (name : NameId) (written : Bool) (ty : Ty) (init : Option Into)
  /-- §4.3.2.1 -/
  | assign (loc : At) (to : Place) (value : Into)
  /-- §4.3.2.1 §3.5.5.3 `p op= e`: the value read is converted to `left` for the operator,
  whose result of type `result` is converted back to the type of the place. -/
  | update (loc : At) (op : BinaryOp) (to : Place) (leftKind : ConvKind) (left : Ty) (right : Into)
      (result : Ty) (back : ConvKind)
  /-- §4.3.1.1b -/
  | expr (loc : At) (e : Expr)
  /-- §4.3.1.2d -/
  | ret (loc : At) (value : Option Into)
  /-- §1.4.2 -/
  | pass (loc : At)

/-- §5.1.1 When a variable gets its first value. -/
inductive When where
  /-- §5.1.1.1 §5.2.2.1b As its object is made or its class set up. -/
  | first
  /-- §5.1.1.3 §2.2.3b `@late`: the code writes it. -/
  | late
  /-- §5.1.1.2 §2.2.3c `@onready` -/
  | ready
  deriving DecidableEq, Repr, Inhabited

/-- §2.2.3 A variable or constant of a class, or a field of a struct. `piece` is the path of
the declaration in the file, as Core-E's places have it; places in `init` are of its role
`init`. -/
structure Var where
  piece : String
  name : NameId
  written : Bool
  ty : Ty
  start : When := .first
  init : Option Into

/-- §4.1.1.1b §4.3.1.2d -/
structure Func where
  piece : String
  name : NameId
  static : Bool
  params : List (NameId × Ty)
  ret : Ty
  body : List Stmt

/-- §2.1.1.4 §5.1.1 A class of the file, its members in the order of the text. `key` is its
name in Core-E. -/
structure Class where
  id : DeclId
  key : String
  base : ClassRef
  vars : List Var := []
  statics : List Var := []
  consts : List Var := []
  funcs : List Func := []

/-- §2.1.2.1 -/
structure Struct where
  id : DeclId
  key : String
  fields : List Var

/-- §2.1.1.1 The class of the file comes first. `text` spells a name. -/
structure File where
  classes : List Class
  structs : List Struct := []
  text : NameId → String

/-- §3.2.1 The type of the value an expression gives. -/
def Expr.ty : Expr → Ty
  | .lit _ _ t | .here t | .self _ t | .read _ t | .const _ _ _ t | .field _ _ _ t | .array _ _ t
  | .dict _ _ t | .unary _ _ _ t | .binary _ _ _ _ t | .call _ _ _ t | .method _ _ _ _ t
  | .change _ _ _ _ t | .new _ _ _ _ _ _ t | .make _ _ _ _ t => t
  | .logic .. => .builtin .bool
  | .print .. => .void

/-- §3.1.1 -/
def Into.to : Into → Ty
  | .mk _ _ t => t

/-- §4.1.3.1a -/
def Slot.loc : Slot → At
  | .local l .. | .member l .. | .static l .. | .prop l .. | .item l .. | .entry l .. | .key l .. => l

/-- §4.3.2.2c -/
def Step.ty : Step → Ty
  | .field _ _ t | .index _ _ t => t

/-- §3.5.5.3 The type that the place reads as and is written as. In this slice nothing narrows,
so the two are one. -/
def Place.ty : Place → Ty
  | .mk _ t steps => (steps.getLast?.map Step.ty).getD t

end Meaning
