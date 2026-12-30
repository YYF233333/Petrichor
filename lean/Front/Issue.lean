module

public import Front.Place
public import Front.Resolve

public section

/-
What the front end reports: every error and warning of spec chapters 1 to 7
that Lean finds. tests/front/diagnostics.txt has the rules behind each, together
with those that C++ finds.

An `Issue` says what is wrong, in names and types and not in words. The text
that a user reads is made from it in one place, when a tool asks. Tests compare
its `code` and its place.

Where an error stands, for a rule that does not say it:

1. A value, type or name that is wrong: there, at the smallest node that would
   have to change. If the name as such is wrong (not declared, declared twice,
   private), at the name; if an operator does not take its operands, at the
   operator.
2. Something that does not fit something else: at what is used, not at what it is
   used for. Of two declarations that exclude each other, at the later one, or
   at both if they are in different files. The other one is in `also`.
3. Something that is missing: at what lacks it. That is the declaration (at its
   name), the arguments of the call, or the subject of the `match`.
4. A circle: at every declaration in it.
-/

namespace Out
open Syntax SyntaxKinds Types
open Front (DeclView)

/-- What a type can lack: a capability (§3.6.1), a value that can be built
(§3.6.2), or the form of an exported property (§6.5). -/
inductive Ability where
  | default | ord | native | data | nativeKey | finite | exported
  deriving DecidableEq, Repr, Inhabited

/-- Why an annotation or a modifier does not fit where it is written
(§2.5). -/
inductive Misuse where
  /-- It is for declarations of another kind. -/
  | kind
  /-- It is written twice, or excludes another one of the declaration. -/
  | clash
  /-- Only in a class below `Node`. -/
  | node
  /-- Only in a file marked `@tool`. -/
  | tool
  /-- The variable must have an initial value, or must have none. -/
  | value
  /-- Its arguments, by number, kind or value. -/
  | args
  /-- The type of the variable. -/
  | type
  /-- By name, the host could not tell which type arguments are meant (§6.3.1). -/
  | generic
  | hook (name : NameId)
  deriving DecidableEq, Repr, Inhabited

inductive Modifier where
  | static | async | abstract | typeParams
  deriving DecidableEq, Repr, Inhabited

/-- Why a member cannot stand for the one above it (§2.6.3). -/
inductive Mismatch where
  /-- What an interface asks for is served by a member of another kind, as a
  property by a method. A class that takes the name of a member above for
  another kind has `inherited`. -/
  | kind
  | async
  /-- The least and the most arguments, if there is a most: that the function takes, and that a
  call can pass. -/
  | count (is wants : Nat × Option Nat)
  /-- A stored connection takes away more arguments than its signal gives. -/
  | unbinds (drops gives : Nat)
  /-- What the parameter `i` takes, and what a call passes there, if that has a type. -/
  | param (i : Nat) (is : Ty) (wants : Option Ty)
  | result (is wants : Ty)
  /-- The type of a property or of a signal. -/
  | type (is wants : Ty)
  /-- Its own type parameters or their constraints. -/
  | typeParams
  /-- An interface asks for a `pub` member. -/
  | pub
  /-- An interface asks for a property that can be written. -/
  | write
  deriving DecidableEq, Inhabited

/-- Why a place cannot be written (§3.5.5). -/
inductive Fixed where
  | const
  /-- An outer local, in a lambda (§3.3). -/
  | captured
  /-- A struct's own fields, in its methods (§2.1.2). -/
  | structSelf
  /-- A property without a setter, or one that an interface has as `@readonly`. -/
  | readonly
  /-- A part of a value that is not stored anywhere. -/
  | temporary
  /-- A character of a string. -/
  | string
  deriving DecidableEq, Repr, Inhabited

/-- Why the engine cannot create an instance of a class there (§2.1.1, §5.1.2, §6.3.1). -/
inductive Mount where
  | abstract
  /-- It needs type arguments. -/
  | generic
  /-- The object is of the engine class `is`, and the script extends `own`. -/
  | base (own is : NameId)
  /-- `_init` needs arguments. -/
  | init
  /-- Marked `@owner`, on the root of a scene. -/
  | owner
  /-- The object's engine class has members of these names, which the script
  publishes to the host (§6.3.1). -/
  | clash (names : List NameId)
  deriving DecidableEq, Repr, Inhabited

/-- Why nothing can be taken out of a value one by one. -/
inductive NoItems where
  /-- `for x in e`, where the type has no items. -/
  | loop
  /-- `for x in e`, where the object has no such method. It is a text, since a name that no file
  writes has no number. -/
  | lacks (method : String)
  /-- `e[i]` -/
  | subscript
  deriving DecidableEq, Repr, Inhabited

inductive Issue where
  -- Names (§2.3, §2.4)
  | undeclared (name : NameId)
  /-- The same for a name that stands where a type is wanted, where only types are looked up
  (§2.3). `under` is the class whose `extends` has it, if that is where it stands. -/
  | undeclaredType (name : NameId) (under : Option DeclId)
  /-- `of` is the type that lacks it, if it is one. -/
  | noMember (name : NameId) (of : Option Ty)
  /-- Nobody knows which members the external script `of` has (`Front.HostMember.unknown`), and
  a program cannot rest on a guess (§7.3.1). -/
  | unknownMember (name : NameId) (of : ClassRef)
  /-- The upper bounds of a type parameter give different members (§2.7.3). -/
  | ambiguousMember (name : NameId)
  /-- Not `pub`, and used from outside. -/
  | notPub (name : NameId)
  /-- Instance state, `self` or `super` where there is no instance. -/
  | noSelf
  /-- `super` as anything but a call (§2.6.3). -/
  | superValue
  /-- `super(...)` where no method around it gives the name (§2.6.3). -/
  | superPlace
  /-- `_init`, but not by `super` in another `_init` (§2.2, §2.6.3). -/
  | initCall
  /-- `super` leads to a method without a body (§2.6.3). -/
  | noBody (name : NameId)
  /-- A name in a second place of one scope. -/
  | duplicate (name : NameId)
  /-- The name of an inherited member for one that does not override it (§2.2):
  only one instance method overrides another. Or `script`, which every object
  has, for a member that is published (§6.3.1). -/
  | inherited (name : NameId)
  /-- A `class_name` that the project, the engine or the language has given
  another meaning (§2.1.1). -/
  | taken (name : NameId)
  /-- `new` for a method (§2.2). -/
  | reserved (name : NameId)
  /-- No file is there (§6.6.3). -/
  | noFile (path : String)
  -- Types as written (§2.6, §2.7)
  /-- `is` is the name of a condition, or none if a value stands there. -/
  | notType (is : Option Front.Named)
  /-- The member `name` of the type `of` is a value, and stands where a type does. -/
  | valueOf (name : NameId) (of : Ty)
  | typeArgs (of : Front.Named) (want got : Nat)
  /-- `void` for a value (§2.6.1). -/
  | voidPlace
  /-- What `extends` or `implements` cannot name (§2.1.1). -/
  | notBase (is : Ty)
  /-- What no constraint can name (§2.7.1). -/
  | notBound (is : Ty)
  /-- Two constraints that no type meets (§2.7.3). -/
  | boundsExclude (one other : Ty)
  /-- A type argument, or the type of `@parent` or `@owner`, that is not below
  the class or interface asked for. -/
  | notBelow (is wants : Ty)
  | lacks (type : Ty) (what : Ability)
  /-- An alias that names one thing in the `extends` of its class, where what the
  class inherits is not searched, and another elsewhere (§2.3). -/
  | twoMeanings (name : NameId)
  /-- What is only known through itself (§2.1.1, §2.3, §3.2.2, §3.6.3, §6.6.3). -/
  | cycle (through : List Front.Item)
  -- Declarations (§2.1 to §2.6)
  /-- Neither a type nor anything that tells it. -/
  | needsType (name : NameId)
  /-- A type in a public declaration that is not public itself (§2.4). -/
  | leaks (name : NameId)
  | annotation (name : NameId) (why : Misuse)
  /-- A function has a modifier that it cannot have, or lacks one that it must
  have (§2.2). -/
  | modifier (what : Modifier) (missing : Bool)
  /-- A function whose signature a rule fixes: `_init`, `_static_init`, an
  accessor. -/
  | signature (is wants : Ty)
  | override (name : NameId) (why : Mismatch)
  /-- Members without a body, in a class not marked `@abstract` (§2.1.1). -/
  | unimplemented (names : List NameId)
  /-- The interfaces above ask for different things (§2.1.3). -/
  | parentsClash (name : NameId)
  /-- The number after the largest `int` (§2.1.4). -/
  | enumOverflow
  /-- The number of a case names the case itself or one that stands behind it
  (§2.1.4). -/
  | laterCase (name : NameId)
  -- Values and their types (§3.1 to §3.5)
  | mismatch (is wants : Ty)
  /-- A `void` call, or a name that stands for no value, where one is needed. -/
  | noValue
  /-- Nothing says which type it has: `[]` alone, `None` alone (§3.2.3). -/
  | untyped
  | noCommonType (types : List Ty)
  | noOperator (op : BinaryOp) (left right : Ty)
  | noUnary (op : UnaryOp) (operand : Ty)
  | notTestable (is target : Ty)
  /-- After `is` or `as`: `T?`, `void`, or a type parameter that no class or
  interface bounds (§3.1.3). -/
  | badTarget (type : Ty)
  -- Calls (§3.3, §3.5.4)
  | notCallable (type : Ty)
  | argCount (min : Nat) (max : Option Nat) (got : Nat)
  /-- An argument by name where there is none of that name: `fields` are those that a struct or
  an enum's value has, `none` for a function, whose arguments have no names. -/
  | namedArg (name : NameId) (fields : Option (List NameId))
  /-- An argument or a pattern for a field of a struct or a case that does not
  name it (§2.1.2, §3.8). `names` are the fields. -/
  | unnamedField (names : List NameId)
  /-- Fields that the construction has to give, and does not (§2.1.2, §5.1.2). -/
  | missingFields (names : List NameId)
  /-- No candidate takes the arguments, or several do equally well (§3.3). -/
  | overload (args : List Ty) (several : Bool)
  /-- The same of a function value: nothing says which of its signatures is meant, or none is what its place wants. -/
  | overloadValue (wants : Option Ty)
  /-- Type parameters that nothing determines (§2.7.2). -/
  | needsTypeArgs (names : List NameId)
  | abstractNew (is : Ty)
  /-- The lengths that a `bind` leaves have no one signature (§3.3). -/
  | bindLengths
  -- Tasks, signals, `?` (§3.4)
  | awaitPlace
  | notAwaitable (type : Ty)
  | tryPlace
  | notTryable (type : Ty)
  /-- `?` leaves the function with something it does not return. -/
  | tryResult (is result : Ty)
  /-- A `Task` or a `Result` that nobody takes (§3.4.2). -/
  | dropped (type : Ty)
  -- Flow (§3.7, §5.1.1)
  | unassigned (name : NameId)
  /-- A member that certainly has no value yet (§5.1.1). -/
  | emptySlot (name : NameId)
  | notWritable (why : Fixed)
  /-- `return e` in a function that returns `void`. -/
  | returnsValue
  | returnsNothing (wants : Ty)
  /-- The end can be reached without a value. -/
  | noReturn (wants : Ty)
  | outsideLoop
  | notIterable (type : Ty) (why : NoItems := .loop)
  /-- The types at a loop's head do not settle (§3.7.2). -/
  | loopTypes (names : List NameId)
  -- Constants (§3.6.3)
  | notConst
  /-- Computing it fails, whenever it is done (§3.6.3). -/
  | constFails
  -- Patterns (§3.8)
  /-- `names` are the cases without a branch; none, if a branch for everything
  else is missing. -/
  | notExhaustive (names : List NameId)
  /-- A pattern of this form matches no value of the type. -/
  | badPattern (type : Ty)
  /-- The alternatives of a branch do not bind the same (§3.8). -/
  | alternatives (name : NameId)
  -- Scenes and names in strings (§6.3, §6.6, §7.1.2)
  | noNode (path : String)
  /-- It is there, but the host cannot find it by its name: it has neither
  `@reflect` nor `@export` or `@rpc`. Also for a signal that the program hands to
  the host (§6.4.1). -/
  | notByName (name : NameId)
  | notRpc (name : NameId)
  /-- The path ends at an exported struct, before a leaf (§6.3.1 point 2). -/
  | exportPrefix (path : String)
  /-- A script that cannot stand where a scene, a resource or an autoload has
  it. -/
  | mount (why : Mount)
  /-- A mistake of the compiler, which it has found itself while it was compiling
  `what`. No rule leads to it. -/
  | internal (what : String)
  -- Warnings and hints
  /-- `@onready` may overwrite what the scene has stored for `@export` (§2.2). -/
  | onreadyExport
  /-- It changes a resource that other places share (§7.1.2). -/
  | sharedResource
  /-- Text of one kind is made from another where that costs (§7.1.2). -/
  | textConversion (of : Option NameId) (is wants : Ty)
  /-- `get_node_or_null` finds nothing in any scene (§6.6.2). -/
  | nodeNowhere (path : String)
  /-- `/root/X` finds a node by its name, not the autoload `X` (§6.6.2). -/
  | rootPath (name : NameId)
  /-- A scene that nothing uses lacks what `missingFields` says (§6.6.1). -/
  | orphanFields (names : List NameId)
  /-- An animation finds no node there, in one of the scenes that share it
  (§7.1.2). -/
  | animationTarget
  deriving DecidableEq, Inhabited

/-- For a list of issues, warnings and hints do not count. -/
inductive Severity where
  | error | warning | hint
  deriving DecidableEq, Repr, Inhabited

/-- What kind of place an issue stands at. -/
inductive Stands where
  | node | name | operator
  /-- At the operator that asks for something, or at the argument or item that has
  to have it where no operator is written. -/
  | nodeOrOperator
  /-- The name of a declaration, or its node where it has none: the class of a
  file without `class_name`, a lambda. -/
  | declaration
  deriving DecidableEq, Repr, Inhabited

namespace Issue

/-- By which tests, `@warning_ignore` and the tools know it. -/
def code : Issue → String
  | .undeclared _ => "undeclared"
  | .undeclaredType .. => "undeclared"
  | .noMember .. | .unknownMember .. => "no_member"
  | .ambiguousMember _ => "ambiguous_member"
  | .notPub _ => "not_pub"
  | .noSelf => "no_self"
  | .superValue => "super_value"
  | .superPlace => "misplaced"
  | .initCall => "init_call"
  | .noBody _ => "no_body"
  | .duplicate _ => "duplicate"
  | .inherited _ => "inherited"
  | .taken _ => "taken"
  | .reserved _ => "reserved"
  | .noFile _ => "no_file"
  | .notType _ | .valueOf .. => "not_type"
  | .typeArgs .. => "type_args"
  | .voidPlace => "void_place"
  | .notBase _ => "not_base"
  | .notBound _ => "not_bound"
  | .boundsExclude .. => "bounds_exclude"
  | .notBelow .. => "not_below"
  | .lacks .. => "lacks"
  | .twoMeanings _ => "two_meanings"
  | .cycle _ => "cycle"
  | .needsType _ => "needs_type"
  | .leaks _ => "leaks"
  | .annotation .. => "annotation"
  | .modifier .. => "modifier"
  | .signature .. => "signature"
  | .override .. => "override"
  | .unimplemented _ => "unimplemented"
  | .parentsClash _ => "parents_clash"
  | .enumOverflow => "enum_overflow"
  | .laterCase _ => "later_case"
  | .mismatch .. => "mismatch"
  | .noValue => "no_value"
  | .untyped => "untyped"
  | .noCommonType _ => "no_common_type"
  | .noOperator .. => "no_operator"
  | .noUnary .. => "no_unary"
  | .notTestable .. => "not_testable"
  | .badTarget _ => "bad_target"
  | .notCallable _ => "not_callable"
  | .argCount .. => "arg_count"
  | .namedArg .. => "named_arg"
  | .unnamedField _ => "unnamed_field"
  | .missingFields _ => "missing_fields"
  | .overload .. | .overloadValue _ => "overload"
  | .needsTypeArgs _ => "needs_type_args"
  | .abstractNew _ => "abstract_new"
  | .bindLengths => "bind_lengths"
  | .awaitPlace => "await_place"
  | .notAwaitable _ => "not_awaitable"
  | .tryPlace => "try_place"
  | .notTryable _ => "not_tryable"
  | .tryResult .. => "try_result"
  | .dropped _ => "dropped"
  | .unassigned _ => "unassigned"
  | .emptySlot _ => "empty_slot"
  | .notWritable _ => "not_writable"
  | .returnsValue => "returns_value"
  | .returnsNothing _ => "returns_nothing"
  | .noReturn _ => "no_return"
  | .outsideLoop => "outside_loop"
  | .notIterable .. => "not_iterable"
  | .loopTypes _ => "loop_types"
  | .notConst => "not_const"
  | .constFails => "const_fails"
  | .notExhaustive _ => "not_exhaustive"
  | .badPattern _ => "bad_pattern"
  | .alternatives _ => "alternatives"
  | .noNode _ => "no_node"
  | .notByName _ | .notRpc _ | .exportPrefix _ => "not_by_name"
  | .mount _ => "mount"
  | .internal _ => "internal"
  | .onreadyExport => "onready_export"
  | .sharedResource => "shared_resource"
  | .textConversion .. => "text_conversion"
  | .nodeNowhere _ => "node_nowhere"
  | .rootPath _ => "root_path"
  | .orphanFields _ => "orphan_fields"
  | .animationTarget => "animation_target"

@[expose] def severity : Issue → Severity
  | .onreadyExport | .sharedResource | .orphanFields _ | .animationTarget => .warning
  | .textConversion .. | .nodeNowhere _ | .rootPath _ => .hint
  | _ => .error

def stands : Issue → Stands
  | .undeclared _ | .undeclaredType .. | .noMember .. | .unknownMember .. | .ambiguousMember _ | .notPub _
  | .duplicate _ | .inherited _
  | .taken _ | .reserved _ | .needsType _ | .annotation .. | .modifier .. | .signature ..
  | .override .. | .parentsClash _ | .enumOverflow | .namedArg .. | .leaks _ | .onreadyExport
  | .unassigned _ | .emptySlot _ | .twoMeanings _ | .laterCase _ => .name
  | .noUnary .. => .operator
  | .noOperator .. | .lacks .. => .nodeOrOperator
  | .unimplemented _ | .cycle _ | .noReturn _ => .declaration
  | _ => .node

/-- The place is of the kind that the issue stands at. A scene file has only one
kind. -/
def fits (i : Issue) : Stand → Bool
  | .code s =>
    match i.stands, s.spot with
    | .node, .node _ | .name, .name _ | .operator, .operator .. | .declaration, .name _
    | .declaration, .node _ | .nodeOrOperator, .node _ | .nodeOrOperator, .operator .. => true
    -- A member can be named in a string too (§7.1.2).
    | .name, .node _ => (i matches .noMember ..)
    | _, _ => false
  | .saved .. | .autoload _ => true

end Issue

/-- One thing reported. What `also` points to follows from the issue: the other
declaration, the places that make the circle, the scenes without the node. -/
structure Diag where
  issue : Issue
  at_   : Stand
  also  : List Stand := []
  deriving DecidableEq, Inhabited

namespace Diag

def isError (d : Diag) : Bool := d.issue.severity == .error

/-- By which two reports are the same one: the types and names in it can differ
between two versions of a declaration that it mentions. -/
def key (d : Diag) : String × Stand := (d.issue.code, d.at_)

/-- Its places are in the trees `rs` of the piece `p`, or known without, and its
own is of the kind that the issue asks for. -/
def on (v : DeclView) (p : Piece) (rs : List Raw) (d : Diag) : Bool :=
  d.at_.on v p rs && d.issue.fits d.at_ && d.also.all (·.on v p rs)

end Diag

/-! ## The errors of a written type -/

/-- An error that `Front.Resolve` gives for a type or a header, at the node
`at_` of the declaration's tree. `under` is that of the item (`Front.Item.under`). -/
def ofWhy (p : Piece) (under : Option DeclId) (at_ : UInt32) : Front.DeclView.Why → Diag
  | .undeclared n => ⟨.undeclaredType n under, .code ⟨p, .name at_⟩, []⟩
  | .noMember n t => ⟨.noMember n (some t), .code ⟨p, .name at_⟩, []⟩
  | .notType x => ⟨.notType x, .code ⟨p, .node at_⟩, []⟩
  | .valueOf n t => ⟨.valueOf n t, .code ⟨p, .node at_⟩, []⟩
  | .notBase t => ⟨.notBase t, .code ⟨p, .node at_⟩, []⟩
  | .notBound t => ⟨.notBound t, .code ⟨p, .node at_⟩, []⟩
  | .arity x want got => ⟨.typeArgs x want got, .code ⟨p, .node at_⟩, []⟩
  | .void => ⟨.voidPlace, .code ⟨p, .node at_⟩, []⟩
  | .notArray t => ⟨.mismatch t (.builtin .bareArray), .code ⟨p, .node at_⟩, []⟩
  | .noFile path => ⟨.noFile path, .code ⟨p, .node at_⟩, []⟩
  | .unsupplied what => ⟨.internal what, .code ⟨p, .node at_⟩, []⟩

end Out
