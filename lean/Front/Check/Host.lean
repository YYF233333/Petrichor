import Front.Check.Common
import Front.Decls

/-
What the engine's API gives, as entries: constructors, methods, operators and members of its
value types, and its functions. tests/core-e/catalogue.py says at its head by which rule a row
of the library follows from the API, and lists the rows; this follows the same rule from what
C++ answers. A row whose result the language says itself is not here (`Front.Check.Lookup`).

Not here yet: a call that leaves out an argument for which the API has a default, since the
view does not say what it is.
-/

namespace Check.Builtin.Host
open Types SyntaxKinds
open Front (HostFunc HostBuiltin)

/-- Functions whose result is not that of their operands alone: they read or change what the
engine keeps. -/
def stateful : List String :=
  ["randomize", "randi", "randf", "randi_range", "randf_range", "randfn", "seed", "rid_allocate_id", "is_instance_id_valid"]

/-- Rows that can run code of a program, which may wait. -/
def yielding : List Lean.Name :=
  [`Callable.call, `Callable.callv, `Callable.rpc, `Callable.rpc_id, `Signal.emit]

/-- A row by the rule. It is a primitive where no type in it carries a holding and its result
is that of the operands alone; else a request, which borrows each operand that carries one. -/
def row (name : Names → Lean.Name) (state : Bool := false) (needs : List Need := []) {ps : List Ty} {r : Ty} (N : Names) : Row ps r :=
  if state || r == .void || N.owns r || ps.any N.owns then
    request N (name N) [] (ps.zipIdx.filterMap fun (p, i) => if N.owns p then some i else none)
      { yields := yielding.contains (name N) } fun _ => needs
  else primitive N (name N) [] fun _ => needs

/-- `T.word.A.B`. -/
def named (t : Builtin) (word : String) (types : List Ty := []) (N : Names) : Lean.Name :=
  types.foldl (fun n t => .str n (match t with | .builtin b => N.builtin b | .variant => "Variant" | _ => "Object"))
    (.str (.mkSimple (N.builtin t)) word)

/-- Each operand of the row at its place. -/
def operands : (done ts : List Ty) → Forms (done ++ ts) ts
  | _, [] => .nil
  | done, t :: ts => .cons (.arg done.length (by simp)) (by simpa using operands (done ++ [t]) ts)

/-- An operation that is one row on its operands. -/
def one (ps : List Ty) (r : Ty) (name : Names → Lean.Name) (state : Bool := false) (needs : List Need := []) : Entry :=
  .plain ps r (.row (row name state needs) (operands [] ps))

/-- An enum of the engine stands in a row as its number, for which there is no form yet. -/
def hasEnum (ts : List Ty) : Bool := ts.any (· matches .enum_ ..)

/-- The constructors `T(...)`. -/
def create (t : Builtin) (h : HostBuiltin) : List Entry :=
  h.create.filterMap fun f =>
    let ps := f.params.map (·.type.ty)
    if hasEnum ps then none else some (one ps (.builtin t) (named t "new" ps))

/-- The method `x.name(...)` of a value type, or the static `T.name(...)`. The receiver is the
first operand. -/
def method (t : Builtin) (name : String) (f : HostFunc) : Option Entry :=
  let ps := f.params.map (·.type.ty)
  if f.rest.isSome || hasEnum (f.result.ty :: ps) then none
  else if f.static then some (one ps f.result.ty (named t name))
  else
    let r := f.result.ty
    some { known := fun u => if u = .builtin t then some [] else none, receiver := fun _ => [.builtin t]
           params := fun _ => ps, least := ps.length, result := fun _ => r
           form := fun _ given =>
             if h : given = ps.length then
               have same : [.builtin t] ++ spread false ps given = .builtin t :: ps := by simp [spread, h]
               some (same.symm ▸ .row (row (named t name)) (operands [] (.builtin t :: ps)))
             else none }

/-- The function `name(...)` of the engine. One that takes any number of values gets the text
of them all (§3.5.3). -/
def utility (name : String) (f : HostFunc) (given : Nat) : Option Entry :=
  let ps := f.params.map (·.type.ty)
  let r := f.result.ty
  let at_ (_ : Names) : Lean.Name := .str `util name
  if hasEnum (r :: ps) then none
  else if f.rest.isSome then some (onAny given r fun ts => (joined ts).map (of1 (row at_ true)))
  else some (one ps r at_ (stateful.contains name))

def word : BinaryOp → Option String
  | .add => some "add" | .subtract => some "sub" | .multiply => some "mul" | .divide => some "div" | .modulo => some "mod"
  | .power => some "pow" | .bitAnd => some "and" | .bitOr => some "or" | .bitXor => some "xor" | .shiftLeft => some "shl"
  | .shiftRight => some "shr" | .equal => some "eq" | .less => some "lt" | .lessEqual => some "le"
  | _ => none

/-- A vector of `int` checks the divisor (§3.5.1). -/
def divisor (op : BinaryOp) (l r : Builtin) (N : Names) : List Need :=
  if (op matches .divide | .modulo) && (l matches .vector2i | .vector3i | .vector4i) && r != .float then
    [.mk (if r == .int then "divisorOk" else s!"{N.builtin l}.divisorOk") [.val (.arg 1)] "IntDivByZero"]
  else []

/-- `l op r` with the result `t`, as the engine has it. `!=`, `>` and `>=` are made of the
others, on operands that have run. -/
def binary (op : BinaryOp) (l r : Builtin) (t : Ty) : Option Entry :=
  let on {a b c : Ty} (w : String) (l r : Builtin) (N : Names) : Row [a, b] c :=
    row (named l w [.builtin r]) false (divisor op l r N) N
  match op with
  | .notEqual => some (.plain [.builtin l, .builtin r] _ (negated (of2 (on "eq" l r) (.arg 0) (.arg 1))))
  | .greater => some (.plain [.builtin l, .builtin r] bool (of2 (on "lt" r l) (.arg 1) (.arg 0)))
  | .greaterEqual => some (.plain [.builtin l, .builtin r] bool (of2 (on "le" r l) (.arg 1) (.arg 0)))
  | op => (word op).map fun w => .plain [.builtin l, .builtin r] t (of2 (on w l r) (.arg 0) (.arg 1))

def unary (op : UnaryOp) (t : Builtin) (result : Ty) : Option Entry :=
  match op with
  | .negate => some (.plain [.builtin t] result (of1 (row (named t "neg")) (.arg 0)))
  | .bitNot => some (.plain [.builtin t] result (of1 (row (named t "inv")) (.arg 0)))
  | .plus => some (.plain [.builtin t] _ (.arg 0))
  | .not => none

/-- `v.x`, and the value that is like `v` but for its `x`. -/
def member (t : Builtin) (name : String) (type : Ty) : Form [.builtin t] type × Form [.builtin t, type] (.builtin t) :=
  (of1 (row (named t name)) (.arg 0), of2 (row (named t s!"with_{name}")) (.arg 0) (.arg 1))

/-- `T.K`. -/
def constant (t : Builtin) (name : String) (type : Ty) : Form [] type := .row (row (named t name)) .nil

end Check.Builtin.Host
