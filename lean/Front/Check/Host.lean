module

public import Front.Check.Common
public import Front.Decls

public section

/-
What the engine's API gives, as entries: constructors, methods, operators and members of its
value types, its functions, and the methods, properties and signals of its classes.
tests/core-e/catalogue.py says at its head by which rule a row of the library follows from the
API of the value types, and lists the rows; this follows the same rule from what C++ answers.
The rows of classes go by the line engine.call.Class.method of src/ops/library.e.
What the language says itself is not here (`Front.Check.Lookup`).
-/

namespace Check.Builtin
open Types

def scriptTy : Ty := .cls (.engine Front.Word.Script) []

/-- The script of the class `d`, which the run time makes for the first who asks for it. No class is set up for that (§5.2.1). -/
def classScript {Γ : List Ty} (d : DeclId) : Form Γ scriptTy := .row ⟨.num (.num `class.script d.file.toNat) d.path.toNat⟩ .nil

def preloaded {Γ : List Ty} (t : Ty) (path : String) : Form Γ t := of1 (Library.resource_preloaded t) (.text path)

end Check.Builtin

namespace Check.Builtin.Host
open Types SyntaxKinds
open Front (HostFunc HostBuiltin HostParam ConstVal)

def row {ps : List Ty} {r : Ty} (name : Lean.Name) : Row ps r := ⟨name⟩

/-- Each operand of the row at its place. -/
def operands : (done ts : List Ty) → Forms (done ++ ts) ts
  | _, [] => .nil
  | done, t :: ts => .cons (.arg done.length (by simp)) (by simpa using operands (done ++ [t]) ts)

/-- An operation that is one row on its operands. -/
def one (ps : List Ty) (r : Ty) (name : Lean.Name) : Entry :=
  .plain ps r (.row (row name) (operands [] ps))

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
  else if h : t = .variant then some (h ▸ of1 (Library.variant_of x.1) x.2)
  else match x with
    | ⟨.array u, a⟩ => if h : t = .builtin .bareArray then
        some (h ▸ of1 (Library.container_bare (.array u) (.builtin .bareArray)) a) else none
    | ⟨.dict k v, d⟩ => if h : t = .builtin .bareDict then
        some (h ▸ of1 (Library.container_bare (.dict k v) (.builtin .bareDict)) d) else none
    | _ => none

def construct {Γ : List Ty} (t : Builtin) : {ps : List Ty} → Forms Γ ps → Form Γ (.builtin t)
  | [], .nil => emptyValue t
  | ps, es => .row (row (named t "new" ps)) es

def constructed {Γ : List Ty} (t : Builtin) (xs : List (Made Γ)) : Made Γ :=
  let rec all : List (Made Γ) → (ts : List Ty) × Forms Γ ts
    | [] => ⟨[], .nil⟩
    | x :: xs => let ⟨ts, es⟩ := all xs; ⟨x.1 :: ts, .cons x.2 es⟩
  let ⟨_, es⟩ := all xs
  ⟨.builtin t, construct t es⟩

def arrayOf {Γ : List Ty} (t : Ty) (xs : List (Made (Γ ++ [.array t]))) : Option (Form Γ (.array t)) := do
  let xs ← xs.mapM (·.as t)
  return newArray t xs

def dictOf {Γ : List Ty} (k v : Ty) (xs : List (Made (Γ ++ [.dict k v]) × Made (Γ ++ [.dict k v]))) : Option (Form Γ (.dict k v)) := do
  let xs ← xs.mapM fun (x, y) => return (← x.as k, ← y.as v)
  return newDict k v xs

def bareDictOf {Γ : List Ty} (xs : List (Made (Γ ++ [.builtin .bareDict]) × Made (Γ ++ [.builtin .bareDict]))) :
    Option (Form Γ (.builtin .bareDict)) := do
  return newBareDict (← xs.mapM fun (k, v) => return (← k.as .variant, ← v.as .variant))

mutual

/-- The code of a value for a place that takes a `want`, of that type if it can have it, or else
of the one that it has by itself. `none` for one that no code makes: an object, or what only the
running program knows. -/
def make {Γ : List Ty} (want : Ty) : ConstVal → Option (Made Γ)
  | .none => some (match want with | .option t => ⟨.option t, .row makeNone .nil⟩ | _ => ⟨.variant, null⟩)
  | .some v => do
    let .option t := want | none
    return ⟨_, of1 makeSome (← (← make t v).as t)⟩
  | .ok v => do
    let .result t e := want | none
    return ⟨.result t e, of1 makeOk (← (← make t v).as t)⟩
  | .err v => do
    let .result t e := want | none
    return ⟨.result t e, of1 makeErr (← (← make e v).as e)⟩
  | .bool b => some ⟨_, .bool b⟩
  | .int n => some ⟨_, .int n⟩
  | .float x => some ⟨_, .float x⟩
  | .string s => some ⟨_, .text s⟩
  | .stringName s => some ⟨_, .text s .name⟩
  | .nodePath s => some ⟨_, .text s .path⟩
  | .enum_ _ n => some (match want with
    | .enum_ (.engine o x) [] => ⟨.enum_ (.engine o x) [], .openEnum (.int n)⟩
    | .enum_ (.script d) [] => ⟨_, .closedEnum d n⟩
    | _ => ⟨int, .int n⟩)
  | .array of vs => match (match want with | .array t => some t | _ => of.map TyN.ty) with
    | some t => do return ⟨_, ← arrayOf t (← makeAll t vs)⟩
    | none => do return ⟨_, bare (← arrayOf .variant (← makeAll .variant vs))⟩
  | .dict of vs => match (match want with | .dict k v => some (k, v) | _ => of.map fun (k, v) => (k.ty, v.ty)) with
    | some (k, v) => do return ⟨_, ← dictOf k v (← makePairs k v vs)⟩
    | none => do return ⟨_, ← bareDictOf (← makePairs .variant .variant vs)⟩
  | .parts t vs => match vs with
    | [] => some (constructed t [])
    -- The API can fill a packed array only from an array.
    | vs => if isPacked (.builtin t) then do return constructed t [⟨_, bare (← arrayOf .variant (← makeAll .variant vs))⟩]
      else (makeAll .void vs).map (constructed t)
  | .script d => some (if want != scriptTy && isObject want then ⟨want, asType want (classScript d)⟩ else ⟨scriptTy, classScript d⟩)
  | .preload t path => some (if want != t && isObject want then ⟨want, asType want (preloaded t path)⟩ else ⟨t, preloaded t path⟩)
  | _ => none
where
  bare {Γ : List Ty} (x : Form Γ (.array .variant)) : Form Γ (.builtin .bareArray) :=
    of1 (Library.container_bare (.array .variant) (.builtin .bareArray)) x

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

/-- Every parameter after the last required one has a default. Variadic arguments
are passed together. -/
def entry (self : List Ty) (params : List HostParam) (rest : Option Ty) (r : Ty) (known : Ty → Option (List Ty))
    (name : Lean.Name) : Option Entry :=
  let ps := params.map (·.type.ty)
  match rest with
  | none => some { known, receiver := fun _ => self, params := fun _ => ps, least := least params, result := fun _ => r
                   form := fun _ given =>
                     if given < least params || ps.length < given then none
                     else (filled params 0 self).map fun es => .row (row name) es }
  | some .variant => some { onRest self ps r fun _ xs =>
      (operandsAnd xs 0 (self ++ ps)).map fun es => .row (row name) es with known }
  | some _ => none

/-- The constructors `T(...)`. -/
def create (t : Builtin) (h : HostBuiltin) : List Entry :=
  h.create.map fun f =>
    let ps := f.params.map (·.type.ty)
    .plain ps _ (construct t (operands [] ps))

/-- The method `x.name(...)` of a value type, or the static `T.name(...)`. The receiver is the
first operand. -/
def method (t : Builtin) (name : String) (f : HostFunc) : Option Entry :=
  let self : List Ty := if f.static then [] else [.builtin t]
  entry self f.params (f.rest.map (·.ty)) f.result.ty
    (fun u => if f.static || u = .builtin t then some [] else none) (named t name)

/-- The method `e` of a `t` on a `self`, which `as_` makes one. -/
def onView (self t : Ty) (as_ : {Γ : List Ty} → Form Γ self → Form Γ t) (e : Option Entry) : Option Entry :=
  e.map fun e =>
    { e with
      known := fun u => if u = self then some [] else none
      receiver := fun _ => [self]
      form := fun ts given => (e.form ts given).bind fun g =>
        if h : e.receiver ts = [t] then
          have g : Form ([t] ++ spread e.rest (e.params ts) given) (e.result ts) := h ▸ g
          some (.on (.cons (as_ (.arg 0)) (operands [self] _)) g)
        else none }

def onSeen (self t : Ty) (as_ : Row [self] t) : Option Entry → Option Entry :=
  onView self t (fun x => of1 as_ x)

/-- A method of the engine on a container with item types, `self`, which goes to it as the bare
one of the type `t`: `xs.is_typed()`. For those that the language does not list (§3.5.2
point 2). Of an array they ask nothing about its items. -/
def onContainer (self : Ty) (t : Builtin) (name : String) (f : HostFunc) : Option Entry :=
  match self, t with
  | .array u, .bareArray => onSeen (.array u) (.builtin .bareArray) (Library.array_raw u) (method .bareArray name f)
  | _, _ => onSeen self (.builtin t) (Library.container_bare self (.builtin t)) (method t name f)

/-- The function `name(...)` of the engine. One that takes any number of values gets the text
of them all (§3.5.3). -/
def utility (name : String) (f : HostFunc) («given» : Nat) : Option Entry :=
  let ps := f.params.map (·.type.ty)
  let r := f.result.ty
  let at_ := Lean.Name.str `util name
  if f.rest.isSome then some (onAny 0 given r fun ts => of1 (row at_) (joined ts))
  else some (one ps r at_)

def word : BinaryOp → Option String
  | .add => some "add" | .subtract => some "sub" | .multiply => some "mul" | .divide => some "div" | .modulo => some "mod"
  | .power => some "pow" | .bitAnd => some "and" | .bitOr => some "or" | .bitXor => some "xor" | .shiftLeft => some "shl"
  | .shiftRight => some "shr" | .equal => some "eq" | .less => some "lt" | .lessEqual => some "le"
  | _ => none

/-- Core-K checks scalar divisors. Keep both vector operands, then use
that check and the 64-bit operation for each pair of components (§4.4.1). -/
def divideItems (b : Builtin) (op : BinaryOp) : Entry :=
  let scalar : Row [int,int] int := if op == .divide then core .divInt else core .modInt
  let part (name : String) : Made [.builtin b,.builtin b] :=
    let get : Row [.builtin b] int := row (named b name)
    ⟨int, of2 scalar (of1 get (.arg 0)) (of1 get (.arg 1))⟩
  let ⟨_, result⟩ := constructed b ((Front.storedMembers b).map part)
  .plain _ _ result

/-- `l op r` with the result `t`, as the engine has it. `!=`, `>` and `>=` are made of the
others, on operands that have run. -/
def binary (op : BinaryOp) (l r : Builtin) (t : Ty) : Option Entry :=
  let on {a b c : Ty} (w : String) (l r : Builtin) : Row [a, b] c := row (named l w [.builtin r])
  if (op == .divide || op == .modulo) && l == r && ints.contains l then some (divideItems l op) else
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

/-- Both directions of a component such as `position.x`. The read also serves
constant evaluation and the first step of a compound assignment. -/
def component (t : Builtin) (name : String) (type : Ty) :
    Form [.builtin t] type × Form [.builtin t, type] (.builtin t) :=
  (of1 (row (named t name)) (.arg 0), of2 (row (named t s!"with_{name}")) (.arg 0) (.arg 1))

def item (t : Builtin) (type : Ty) : Option (Form [.builtin t, int] type) :=
  (items t).map fun _ => of2 (row (named t "axis")) (.arg 0) (.arg 1)

/-- `T.K`. -/
def constant (t : Builtin) (name : String) (type : Ty) : Form [] type := .row (row (named t name)) .nil

/-! ## Classes -/

/-- What methods.txt says of single methods of `Object` and `WeakRef` (§6.2, §6.3.2, §2.6.1). -/
def special (c m : NameId) : Option Entry :=
  let name : Ty := .builtin .stringName
  let args : Ty := .builtin .bareArray
  let on (ps : List Ty) (r : Ty) (row : Row (object :: ps) r) : Option Entry :=
    some { receiver := fun _ => [object], params := fun _ => ps, least := ps.length, result := fun _ => r
           form := fun _ given =>
             if h : given = ps.length then
               have same : [object] ++ spread false ps given = object :: ps := by simp [spread, h]
               some (same.symm ▸ .row row (operands [] (object :: ps)))
             else none }
  let rest (r : Ty) (row : Row [object, name, args] r) : Option Entry :=
    some <| onRest [object] [name] r fun Γ xs => (operandsAnd xs 0 [object, name]).map (.row row)
  if c = Front.Word.Object then
    match m with
    | Front.Word.call => rest .variant Library.object_call
    | Front.Word.call_deferred => rest .variant Library.object_call_deferred
    | Front.Word.emit_signal => some <| onRest [object] [name] errorTy fun Γ xs =>
        (operandsAnd xs 0 [object, name]).map fun xs => .openEnum (.row (ps := [object, name, args]) Library.object_emit_signal xs)
    | Front.Word.callv => on [name, args] .variant Library.object_call
    | Front.Word.get => on [name] .variant Library.object_get
    | Front.Word.set => on [name, .variant] .void Library.object_set
    | Front.Word.set_deferred => on [name, .variant] .void Library.object_set_deferred
    | Front.Word.free => on [] .void Library.engine_free
    | _ => none
  else if c = Front.Word.WeakRef && m = Front.Word.get_ref then
    some { receiver := fun _ => [.cls (.engine c) []], params := fun _ => [], least := 0, result := fun _ => .option object
           form := fun _ given =>
             if h : given = 0 then some (by subst h; exact (.row weakRef (.cons (.arg 0) .nil) : Form [.cls (.engine c) []] (.option object)))
             else none }
  else none
where
  weakRef : Row [.cls (.engine c) []] (.option object) := ⟨`object.weakref_get⟩

/-- The method `m` of the class `c` of the engine with the types that its API says.
`ofClass` (Check/Scenes.lean) looks first whether the project says more. -/
def asDeclared (c m : NameId) (f : HostFunc) : Option Entry :=
  (special c m).or <|
    let self : List Ty := if f.static then [] else [.cls (.engine c) []]
    entry self f.params (f.rest.map (·.ty)) f.result.ty (fun _ => some []) (call c m)

/-- `C.new()`. -/
def new (c : NameId) : Form [] (.cls (.engine c) []) :=
  .row ⟨.num `engine.new c.toNat⟩ .nil

end Check.Builtin.Host
