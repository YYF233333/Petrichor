import Front.Check.Common
import Front.Decls

/-
What the engine's API gives, as entries: constructors, methods, operators and members of its
value types, its functions, and the methods, properties and signals of its classes.
tests/core-e/catalogue.py says at its head by which rule a row of the library follows from the
API of the value types, and lists the rows; this follows the same rule from what C++ answers.
The rows of classes go by the line engine.call.Class.method of src/ops/library.e.
What the language says itself is not here (`Front.Check.Lookup`).
-/

namespace Check.Builtin.Host
open Types SyntaxKinds
open Front (HostFunc HostBuiltin HostParam ConstVal)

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

/-- The operands of a row at the types `ts`, which stand from `i` on, and `last` after them. -/
def operandsAnd {Γ : List Ty} {t : Ty} (last : Form Γ t) : (i : Nat) → (ts : List Ty) → Option (Forms Γ (ts ++ [t]))
  | _, [] => some (.cons last .nil)
  | i, s :: ts => if h : Γ[i]? = some s then (operandsAnd last (i + 1) ts).map (.cons (.arg i h)) else none

/-! ## Values that are known

The API says what a call passes for an argument that it leaves out (§6.2), and all of them are
values. -/

/-- The code of a value, and its type. -/
abbrev Made (Γ : List Ty) := (t : Ty) × Form Γ t

/-- The same as a `t`; anything is a `Variant` too. -/
def Made.as {Γ : List Ty} (x : Made Γ) (t : Ty) : Option (Form Γ t) :=
  if h : x.1 = t then some (h ▸ x.2)
  else if h : t = .variant then some (h ▸ of1 (Library.variant_of · x.1) x.2)
  else none

/-- `T.new.A.B` on these operands. -/
def constructed {Γ : List Ty} (t : Builtin) (xs : List (Made Γ)) : Made Γ :=
  let rec all : List (Made Γ) → (ts : List Ty) × Forms Γ ts
    | [] => ⟨[], .nil⟩
    | x :: xs => let ⟨ts, es⟩ := all xs; ⟨x.1 :: ts, .cons x.2 es⟩
  let ⟨ts, es⟩ := all xs
  ⟨.builtin t, .row (row (named t "new" ts)) es⟩

def arrayOf {Γ : List Ty} (t : Ty) (xs : List (Made (Γ ++ [.array t]))) : Option (Form Γ (.array t)) := do
  let new : Form Γ (.array t) := .row (Library.array_new · t) .nil
  if xs.isEmpty then return new
  have it : (Γ ++ [(.array t : Ty)])[Γ.length]? = some (.array t) := by simp
  let xs ← xs.mapM (·.as t)
  return .keep new (xs.foldr (fun x f => .seq (of2 (Library.array_push · t) (.arg _ it) x) f) (.arg _ it))

def dictOf {Γ : List Ty} (k v : Ty) (xs : List (Made (Γ ++ [.dict k v]) × Made (Γ ++ [.dict k v]))) : Option (Form Γ (.dict k v)) := do
  let new : Form Γ (.dict k v) := .row (Library.dict_new · k v) .nil
  if xs.isEmpty then return new
  have it : (Γ ++ [(.dict k v : Ty)])[Γ.length]? = some (.dict k v) := by simp
  let xs ← xs.mapM fun (x, y) => return (← x.as k, ← y.as v)
  return .keep new (xs.foldr (fun (x, y) f => .seq (of3 (Library.dict_set · k v) (.arg _ it) x y) f) (.arg _ it))

mutual

/-- The code of a value for a place that takes a `want`, of that type if it can have it, or else
of the one that it has by itself. `none` for one that no code makes: an object, or what only the
running program knows. -/
def make {Γ : List Ty} (want : Ty) : ConstVal → Option (Made Γ)
  | .none => some (match want with | .option t => ⟨.option t, .row makeNone .nil⟩ | _ => ⟨.variant, null⟩)
  | .bool b => some ⟨_, .bool b⟩
  | .int n => some ⟨_, .int n⟩
  | .float x => some ⟨_, .float x⟩
  | .string s => some ⟨_, .text s⟩
  | .stringName s => some ⟨_, .text s .name⟩
  | .nodePath s => some ⟨_, .text s .path⟩
  | .enum_ _ n => some (match want with | .enum_ (.engine o x) [] => ⟨.enum_ (.engine o x) [], .openEnum (.int n)⟩ | _ => ⟨int, .int n⟩)
  | .array of vs => match (match want with | .array t => some t | _ => of.map TyN.ty) with
    | some t => do return ⟨_, ← arrayOf t (← makeAll t vs)⟩
    | none => do return ⟨_, bare (← arrayOf .variant (← makeAll .variant vs))⟩
  | .dict of vs => match (match want with | .dict k v => some (k, v) | _ => of.map fun (k, v) => (k.ty, v.ty)) with
    | some (k, v) => do return ⟨_, ← dictOf k v (← makePairs k v vs)⟩
    | none => do
      return ⟨_, of1 (Library.container_bare · (.dict .variant .variant) (.builtin .bareDict)) (← dictOf .variant .variant (← makePairs .variant .variant vs))⟩
  | .parts t vs => match vs with
    | [] => some (constructed t [])
    -- The API can fill a packed array only from an array.
    | vs => if isPacked (.builtin t) then do return constructed t [⟨_, bare (← arrayOf .variant (← makeAll .variant vs))⟩]
      else (makeAll .void vs).map (constructed t)
  | _ => none
where
  bare {Γ : List Ty} (x : Form Γ (.array .variant)) : Form Γ (.builtin .bareArray) :=
    of1 (Library.container_bare · (.array .variant) (.builtin .bareArray)) x

def makeAll {Γ : List Ty} (want : Ty) : List ConstVal → Option (List (Made Γ))
  | [] => some []
  | v :: vs => do return (← make want v) :: (← makeAll want vs)

def makePairs {Γ : List Ty} (k v : Ty) : List (ConstVal × ConstVal) → Option (List (Made Γ × Made Γ))
  | [] => some []
  | (x, y) :: vs => do return (← make k x, ← make v y) :: (← makePairs k v vs)

end

/-- What is passed for a parameter that a call leaves out. -/
def leftOut {Γ : List Ty} (p : HostParam) : Option (Form Γ p.type.ty) := do (← make p.type.ty (← p.default)).as _

/-! ## Entries -/

/-- The numbers that an integer of the engine can hold. -/
def bounds : Front.IntRange → Int64 × Int64
  | .int8 => (-128, 127)
  | .int16 => (-32768, 32767)
  | .int32 => (-2147483648, 2147483647)
  | .uint8 => (0, 255)
  | .uint16 => (0, 65535)
  | .uint32 | .char32 => (0, 4294967295)

/-- What the call has to keep of `p`: nothing if it passes the default, which fits. -/
def rangeOf (p : HostParam) (isGiven : Bool) : Option Front.IntRange :=
  p.range.filter fun r => isGiven || match p.default with
    | some (.int n) => n < (bounds r).1 || (bounds r).2 < n
    | _ => true

/-- `self` and the arguments that a call gives, which stand from `i` on, and the defaults of the
other parameters. -/
def filled {Γ : List Ty} (ps : List HostParam) : (i : Nat) → (self : List Ty) → Option (Forms Γ (self ++ ps.map (·.type.ty)))
  | i, s :: self => do
    if h : Γ[i]? = some s then return .cons (.arg i h) (← filled ps (i + 1) self) else none
  | i, [] => rest i ps
where
  rest (i : Nat) : (ps : List HostParam) → Option (Forms Γ (ps.map (·.type.ty)))
    | [] => some .nil
    | p :: ps => do
      let x ← if h : Γ[i]? = some p.type.ty then some (.arg i h) else if i < Γ.length then none else leftOut p
      return .cons x (← rest (i + 1) ps)

/-- How many arguments a call has to give. Where the host does not tell the default (`later`),
it has to give that one too. -/
def least (ps : List HostParam) : Nat := (ps.reverse.dropWhile fun p => (leftOut (Γ := []) p).isSome).length

/-- An operation that is one row on `self` and the operands of the parameters `params`, with
what `ranges` says of the numbers in them. If `rest`, any number of Variants follow, which the
row takes as one array; no such function of the engine has a default. -/
def entry (self : List Ty) (params : List HostParam) (rest : Option Ty) (r : Ty) (known : Ty → Option (List Ty))
    (row : {ps : List Ty} → (ranges : List (Option Front.IntRange)) → Names → Row ps r)
    (first : (Γ : List Ty) → Form Γ r → Form Γ r := fun _ f => f) : Option Entry :=
  let ps := params.map (·.type.ty)
  let ranges (given : Nat) := self.map (fun _ => none) ++ params.zipIdx.map fun (p, i) => rangeOf p (i < given)
  match rest with
  | none => some { known, receiver := fun _ => self, params := fun _ => ps, least := least params, result := fun _ => r
                   form := fun _ given =>
                     if given < least params || ps.length < given then none
                     else (filled params 0 self).map fun es => first _ (.row (row (ranges given)) es) }
  | some .variant => some { onRest self ps r fun _ xs =>
      (operandsAnd xs 0 (self ++ ps)).map fun es => first _ (.row (row (ranges ps.length)) es) with known }
  | some _ => none

/-- The constructors `T(...)`. -/
def create (t : Builtin) (h : HostBuiltin) : List Entry :=
  h.create.map fun f =>
    let ps := f.params.map (·.type.ty)
    one ps (.builtin t) (named t "new" ps)

/-- The method `x.name(...)` of a value type, or the static `T.name(...)`. The receiver is the
first operand. -/
def method (t : Builtin) (name : String) (f : HostFunc) : Option Entry :=
  let self : List Ty := if f.static then [] else [.builtin t]
  entry self f.params (f.rest.map (·.ty)) f.result.ty
    (fun u => if f.static || u = .builtin t then some [] else none) (fun _ => row (named t name))

/-- The method `e` of a `t` on a `self`, which `as_` makes one. -/
def onSeen (self t : Ty) (as_ : Names → Row [self] t) (e : Option Entry) : Option Entry :=
  e.map fun e =>
    { e with
      known := fun u => if u = self then some [] else none
      receiver := fun _ => [self]
      form := fun ts given => (e.form ts given).bind fun g =>
        if h : e.receiver ts = [t] then
          have g : Form ([t] ++ spread e.rest (e.params ts) given) (e.result ts) := h ▸ g
          some (.on (.cons (of1 as_ (.arg 0)) (operands [self] _)) g)
        else none }

/-- A method of the engine on a container with item types, `self`, which goes to it as the bare
one of the type `t`: `xs.is_typed()`. For those that the language does not list (§3.5.2
point 2). -/
def onContainer (self : Ty) (t : Builtin) (name : String) (f : HostFunc) : Option Entry :=
  onSeen self (.builtin t) (Library.container_bare · self (.builtin t)) (method t name f)

/-- The function `name(...)` of the engine. One that takes any number of values gets the text
of them all (§3.5.3). -/
def utility (name : String) (f : HostFunc) (given : Nat) : Option Entry :=
  let ps := f.params.map (·.type.ty)
  let r := f.result.ty
  let at_ (_ : Names) : Lean.Name := .str `util name
  if f.rest.isSome then some (onAny given r fun ts => (joined ts).map (of1 (row at_ true)))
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

/-- How many items `v[i]` can reach. -/
def items : Builtin → Option Nat
  | .vector2 | .vector2i => some 2
  | .vector3 | .vector3i | .transform2D | .basis => some 3
  | .vector4 | .vector4i | .quaternion | .color | .transform3D | .projection => some 4
  | _ => none

/-- `v[i]` for a value of a few items of the type `type`, and the value that is like `v` but for
that item. -/
def item (t : Builtin) (type : Ty) : Option (Form [.builtin t, int] type × Form [.builtin t, int, type] (.builtin t)) :=
  (items t).map fun n =>
    let within : List Need := [.mk "inRange" [.val (.arg 1), .val (.lit (.int (.ofNat n)))] "IndexOutOfRange"]
    (of2 (row (named t "axis") false within) (.arg 0) (.arg 1),
     of3 (row (named t "with_axis") false within) (.arg 0) (.arg 1) (.arg 2))

/-- `T.K`. -/
def constant (t : Builtin) (name : String) (type : Ty) : Form [] type := .row (row (named t name)) .nil

/-! ## Classes -/

def isObject (t : Ty) : Bool := t matches .cls .. | .iface .. | .packedScene _

/-- What stands before a call of the engine (§6.1.1, §6.2): each object that it gets is alive,
and each `int` fits the parameter. -/
def before (N : Names) (ps : List Ty) (ranges : List (Option Front.IntRange)) : List Need :=
  ps.zipIdx.filterMap fun (p, i) =>
    if isObject p then some (.mk "" [.read (Library.rt_object_alive_family N) [.arg i]] "ObjectFreed")
    else (ranges.getD i none).map fun r =>
      .mk "fitsInt" [.val (.arg i), .val (.lit (.int (bounds r).1)), .val (.lit (.int (bounds r).2))] "NarrowInt"

/-- `engine.call.Class.method`. An object that the engine promises can still be missing, which
is the answer `null` (§6.2 point 2). An `int` that it gives always fits: ptrcall widens it
(6b1d992, core/variant/method_ptrcall.h:149-168). -/
def call (c m : NameId) (ranges : List (Option Front.IntRange)) {ps : List Ty} {r : Ty} (N : Names) : Row ps r :=
  request N (.num (.num `engine.call c.toNat) m.toNat) [] (List.range ps.length)
    { yields := true, fails := isObject r, tag := "ok", fault := "null" } (fun _ => before N ps ranges)
    (text := fun _ => s!"engine.call.{N.host (.engine c)}.{N.field m}")

/-- An object that may be absent has to be alive if it is there. The row cannot look into a
`T?`, so this stands before it. -/
def aliveIfThere {Γ : List Ty} (t : Ty) (x : Form Γ (.option t)) : Form Γ .void :=
  have it : (Γ ++ [t])[Γ.length]? = some t := by simp
  .case x (fun _ => .option) (.cons .unit
    (.cons (.case (of1 Library.rt_object_alive (asObject t (.arg Γ.length it))) (fun _ => .bool)
      (.raise "ObjectFreed" (.cons .unit .nil))) .nil))

def allAlive (Γ : List Ty) {r : Ty} (f : Form Γ r) : Form Γ r :=
  (List.range Γ.length).foldr (init := f) fun i f =>
    match h : (Γ[i]? : Option Ty) with
    | some (TyN.option t) => if isObject t then .seq (aliveIfThere t (.arg i h)) f else f
    | _ => f

/-- What methods.txt says of single methods of `Object` and `WeakRef` (§6.2, §6.3.2, §2.6.1). -/
def special (c m : NameId) : Option Entry :=
  let name : Ty := .builtin .stringName
  let args : Ty := .builtin .bareArray
  let on (ps : List Ty) (r : Ty) (row : Names → Row (object :: ps) r) : Option Entry :=
    some { receiver := fun _ => [object], params := fun _ => ps, least := ps.length, result := fun _ => r
           form := fun _ given =>
             if h : given = ps.length then
               have same : [object] ++ spread false ps given = object :: ps := by simp [spread, h]
               some (same.symm ▸ .row row (operands [] (object :: ps)))
             else none }
  if c = Front.Word.Object then
    match m with
    | Front.Word.call => some <| onRest [object] [name] .variant fun Γ xs =>
        (operandsAnd xs 0 [object, name]).map (.row (ps := [object, name, args]) Library.object_call)
    | Front.Word.callv => on [name, args] .variant Library.object_call
    | Front.Word.get => on [name] .variant Library.object_get
    | Front.Word.set => on [name, .variant] .void Library.object_set
    | Front.Word.free => on [] .void Library.engine_free
    | _ => none
  else if c = Front.Word.WeakRef && m = Front.Word.get_ref then
    some { receiver := fun _ => [.cls (.engine c) []], params := fun _ => [], least := 0, result := fun _ => .option object
           form := fun _ given =>
             if h : given = 0 then some (by subst h; exact (.row weakRef (.cons (.arg 0) .nil) : Form [.cls (.engine c) []] (.option object)))
             else none }
  else none
where
  weakRef (N : Names) : Row [.cls (.engine c) []] (.option object) :=
    request N `object.weakref_get [object] [0]

/-- The method `m` of the class `c` of the engine with the types that its API says.
`ofClass` (Check/Scenes.lean) looks first whether the project says more. -/
def asDeclared (c m : NameId) (f : HostFunc) : Option Entry :=
  (special c m).or <|
    let self : List Ty := if f.static then [] else [.cls (.engine c) []]
    entry self f.params (f.rest.map (·.ty)) f.result.ty (fun _ => some []) (fun rs => call c m rs) (fun Γ f => allAlive Γ f)

/-- `C.try_m(...)` of a method that gives nothing when it fails, a `T?` or an empty value: a `T`,
or the `error` that says why not (§6.2 point 3). -/
def tried (c m : NameId) (f : HostFunc) (error : Ty) : Option Entry :=
  match error, (match f.result.ty with | .option t => t | t => t : Ty) with
  | .enum_ (.engine o n) [], t =>
    let self : List Ty := if f.static then [] else [.cls (.engine c) []]
    let row {ps : List Ty} (ranges : List (Option Front.IntRange)) (N : Names) : Row ps (.result t (.enum_ (.engine o n) [])) :=
      request N (.num (.num `engine.try c.toNat) m.toNat) [] (List.range ps.length) { yields := true, fails := true, tag := "ok" }
        (fun _ => before N ps ranges) (text := fun _ => s!"engine.try.{N.host (.engine c)}.{N.field m}")
    entry self f.params (f.rest.map (·.ty)) _ (fun _ => some []) row (fun Γ f => allAlive Γ f)
  | _, _ => none

/-- A property is what its getter and its setter are (§6.2): the method `m` of `c`, which takes
`index` first where several properties share it. -/
def accessor (c m : NameId) (f : HostFunc) (index : Option Int32) (ps : List Ty) : Option (Form (.cls (.engine c) [] :: ps) f.result.ty) :=
  let self : Ty := .cls (.engine c) []
  let ranges := none :: f.params.map (·.range)
  let Γ := self :: ps
  let types := f.params.map (·.type.ty)
  match index, types with
  | none, ts => if ts = ps then some (allAlive Γ (.row (call c m ranges) (operands [] Γ))) else none
  | some k, .builtin .int :: ts => if h : ts = ps then
      some (allAlive Γ (.row (ps := self :: int :: ts) (call c m ranges) (.cons (.arg 0) (.cons (.int k.toInt64) (h ▸ operands [self] ps))))) else none
  | some k, .enum_ (.engine o n) [] :: ts => if h : ts = ps then
      some (allAlive Γ (.row (ps := self :: .enum_ (.engine o n) [] :: ts) (call c m ranges)
        (.cons (.arg 0) (.cons (.openEnum (.int k.toInt64)) (h ▸ operands [self] ps))))) else none
  | _, _ => none

/-- `x.s` for the signal `s` that the class `c` declares. -/
def signal (c s : NameId) (type : Ty) : Form [.cls (.engine c) []] type :=
  .row (ps := [object]) (fun N => request N (.num (.num `signal.engine c.toNat) s.toNat) [] [0]
      (text := fun _ => s!"signal.engine.{N.host (.engine c)}.{N.field s}"))
    (.cons (asObject _ (.arg 0)) .nil)

/-- `x.m` as a value, for the method `m` that the class `c` declares: the engine's own
`Callable(x, "m")` with the signature `F`. So it equals one that GDScript has, and does not keep the
object (§4.2.3 point 1). -/
def asValue (c m : NameId) (F : Ty) : Form [.cls (.engine c) []] F :=
  .row (ps := [object]) (fun N => request N (.num (.num `func.method.engine c.toNat) m.toNat) [] [0] { tag := "made" }
      (needs := fun _ => [.mk "" [.read (Library.rt_object_alive_family N) [.arg 0]] "ObjectFreed"])
      (text := fun _ => s!"func.method.engine.{N.host (.engine c)}.{N.field m}"))
    (.cons (asObject _ (.arg 0)) .nil)

/-- `Input` as a value: the object that has the name of its class. -/
def singleton (c : NameId) : Form [] (.cls (.engine c) []) :=
  .row (fun N => request N (.num `engine.singleton c.toNat) [] [] { fails := true, tag := "ok", fault := "null" }
    (text := fun _ => s!"engine.singleton.{N.host (.engine c)}")) .nil

/-- `C.new()`. -/
def new (c : NameId) : Form [] (.cls (.engine c) []) :=
  .row (fun N => request N (.num `engine.new c.toNat) [] [] { yields := true, fails := true, tag := "made" }
    (text := fun _ => s!"engine.new.{N.host (.engine c)}")) .nil

end Check.Builtin.Host
