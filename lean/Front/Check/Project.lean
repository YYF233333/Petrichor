import Front.Check.Body
import Front.Naming
import Front.Text

/-
What the writer asks of a project (`Names`): what Core-E calls its types and rows
(`Front.Naming`), and what the values of its types hold (docs/spec 08 §8.2.1).
-/

namespace Check
open Types CoreK Out
open Front (DeclView BodyId)

namespace Project
variable (v : DeclView)

/-! ## What values hold -/

/-- The first class above `c` that is none of this language. -/
def native (c : ClassRef) : Option ClassRef :=
  ((ascend (σ := Unit) (α := Unit) (fun _ _ _ => pure (.on ())) (fun _ _ _ => pure ()) (fun _ c => pure c) v.walkBound () c []).run v ()).1.toOption

/-- The class is `RefCounted` or below, or `Object`, which can be one. So can an external script. -/
def isCounted (c : ClassRef) : Bool :=
  match native v c with
  | some (.engine n) => n = Front.Word.Object || engine 64 n
  | _ => true
where
  /-- The engine's classes are not that deep. -/
  engine : Nat → NameId → Bool
    | 0, _ => true
    | k + 1, n => n = Front.Word.RefCounted || match (v.fact (.hostClass (.engine n))).bind (·.base) with
      | some (.engine b) => engine k b
      | _ => false

/-!
A struct can contain itself in several places, and even with type arguments that grow
(`Chain[Task[X]]`, §3.6.1). So no type is followed down. What counts of a declaration is only
whether a value of it is a part of the value (`inside := false`) or stands in a container of it,
where only `seen` counts, and the same for each of its type parameters. `weigh` looks at each such
pair once.
-/

/-- A type to look at. `around` is how the declaration is looked at whose parameters it can name;
none for the type that is asked for. -/
structure Look where
  type   : Ty
  inside : Bool
  around : Option Bool
  deriving DecidableEq

structure Weighing where
  sum    : Emit.Weight := {}
  /-- What is still to be looked at. -/
  todo   : List Look
  /-- Declarations whose fields have been. -/
  decls  : List (DeclId × Bool) := []
  /-- What each type parameter of them stands for, and how its values are looked at. -/
  bound  : List ((TypeParamId × Bool) × Look) := []
  asked  : List ((TypeParamId × Bool) × Bool) := []

namespace Weighing

def add (w : Weighing) (inside : Bool) (x : Emit.Weight) : Weighing :=
  { w with sum := .with w.sum (if inside then { seen := x.seen } else x) }

/-- `d` with the type arguments `args`, and the types of its fields. -/
def enter (w : Weighing) (d : DeclId) (params : List TypeParamId) (args : List Ty) (from_ : Look) (fields : Unit → List Ty) : Weighing :=
  let i := from_.inside
  let w := (params.zip args).foldl (init := w) fun w (p, a) =>
    let b := ((p, i), { from_ with type := a })
    if w.bound.contains b then w else
      let more := w.asked.filterMap fun (q, j) => if q = b.1 then some { b.2 with inside := j } else none
      { w with bound := b :: w.bound, todo := more ++ w.todo }
  if w.decls.contains (d, i) then w else
    { w with decls := (d, i) :: w.decls, todo := (fields ()).map ({ type := ·, inside := i, around := some i }) ++ w.todo }

/-- A value of the type parameter `p`. -/
def ask (w : Weighing) (p : TypeParamId × Bool) (inside : Bool) : Weighing :=
  if w.asked.contains (p, inside) then w else
    let more := w.bound.filterMap fun (q, l) => if q = p then some { l with inside } else none
    { w with asked := (p, inside) :: w.asked, todo := more ++ w.todo }

end Weighing

def object : Emit.Weight := { owns := true, object := true, seen := true }

/-- The types of the fields of a struct or of a case. -/
def fieldTypes (d : DeclId) : List Ty :=
  (v.fact (.members d)).filterMap fun f => match v.decl? f with
    | some { kind := .field, .. } => (v.item (.type f .value)).map (·.ty)
    | _ => none

def look (l : Look) (w : Weighing) : Weighing :=
  let also (inside : Bool) (ts : List Ty) (w : Weighing) : Weighing := { w with todo := ts.map ({ l with type := ·, inside }) ++ w.todo }
  let i := l.inside
  match l.type with
  | .void => w
  | .builtin b =>
    if [.string, .stringName, .nodePath].contains b || b.elem?.isSome then w.add i { owns := true }
    else if [.bareArray, .bareDict, .bareSignal, .bareCallable].contains b then w.add i .handle
    else w
  | .variant | .func .. | .task _ => w.add i .handle
  | .signal .. => w.add i { owns := true }
  | .cls c _ => if isCounted v c then w.add i object else w
  | .iface .. | .packedScene _ => w.add i object
  | .array t | .settled t => also true [t] (w.add i { owns := true })
  | .dict a b => also true [a, b] (w.add i { owns := true })
  | .option t => also i [t] w
  | .result a b => also i [a, b] w
  | .record _ ts => also i ts w
  | .struct_ s args => w.enter s (v.scopeIds s) args l fun _ => fieldTypes v s
  | .enum_ (.script e) args => w.enter e (v.scopeIds e) args l fun _ => (v.fact (.members e)).flatMap (fieldTypes v)
  | .enum_ (.engine ..) _ => w
  | .param p => match l.around with
    | none => w.add i .handle
    | some a => w.ask (p, a) i

/-- `fuel` counts the types that are looked at. There are at most four for each type in a field and
each type argument in one, so a project would need 250,000 of them for `weigh` to run out. Then
the type counts as one that can hold anything, and its values are held and let go like objects. -/
def weighing : (fuel : Nat) → Weighing → Emit.Weight
  | 0, _ => object
  | fuel + 1, w => match w.todo with
    | [] => w.sum
    | l :: ls => if w.sum = object then object else weighing fuel (look v l { w with todo := ls })

def start (t : Ty) : Weighing := { todo := [{ type := t, inside := false, around := none }], bound := [], asked := [] }

/-- What a value of the type holds. -/
def weigh (t : Ty) : Emit.Weight := weighing v 1000000 (start t)

/-! ## What things are called -/

def text (n : NameId) : String := v.fact (.text n)

def builtin (b : Builtin) : String := text v (Front.builtinName b)

def typeText (d : DeclId) : String := ((v.typeSym? d).map (·.text)).getD s!"script.?{d.file}_{d.path}"

/-- The type that `d` stands in. -/
def owner (d : DeclId) : Option Front.TypeName := ((v.decl? d).bind (·.parent)).bind v.typeName?

/-- The row `what` of the declaration `d` (`Front.Check.Rows`). -/
def row (what : Lean.Name) (d : DeclId) : String :=
  let x := ((v.decl? d).bind (·.name)).elim "" (text v)
  let of (t : Option Front.TypeName) (w : Front.Of) : String := match t with
    | some t => (Front.Sym.of t w).text
    | none => s!"{what}.?{d.file}_{d.path}"
  match what with
  | .num `given i => of (owner v d) (.code (.given x i))
  | .num (.num `asCall file) path =>
    -- What the class puts into the slot of the method `d` of an interface.
    match v.typeName? ⟨.ofNat file, .ofNat path⟩, owner v d with
    | some c, some i => (Front.Sym.of c (.impl i (.call x))).text
    | _, _ => s!"asCall.?{file}_{path}.{d.file}_{d.path}"
  | `decl => v.pathText d
  | `member => of (owner v d) (.member x)
  | `static => of (owner v d) (.static x)
  | `func => of (owner v d) (.code (.func x))
  | `getter => of (owner v d) (.code (.get x))
  | `setter => of (owner v d) (.code (.set x))
  | `default => of (owner v d) (.code (.init x))
  | `call => of (owner v d) (.slot (.call x))
  | `get => of (owner v d) (.slot (.get x))
  | `set => of (owner v d) (.slot (.set x))
  | `shares => "rt.shares." ++ of (owner v d) (.slot (.get x))
  | `new => of (v.typeName? d) .new
  | `attach => of (v.typeName? d) .attach
  | `ready => of (v.typeName? d) .ready
  | `host => of (owner v d) (.host (.call x))
  | `fields => of (v.typeName? d) .fields
  | `start => of (v.typeName? d) .start
  | `alive => "rt.binding_live." ++ typeText v d
  | `signal => "signal.of." ++ of (owner v d) (.signal x)
  | w => s!"{w}.{typeText v d}"

def names : Names where
  host
    -- The one class of the engine that has a type parameter in the language (§6.6.3), and any argument
    -- without one.
    | .engine n => if n = Front.Word.PackedScene then "PackedScene" else (Front.Sym.engine (text v n)).text
    | .script d => typeText v d
  decl := typeText v
  enum := typeText v
  param p := (Front.Sym.param p.idx ((((v.decl? p.owner).bind (·.typeParams[p.idx]?)).elim "" (text v)))).text
  builtin := builtin v
  field := text v
  own := row v
  weight := weigh v
  parts t := match t with
    | .struct_ s args => [("", fields s args)]
    | .enum_ (.script e) args => (v.fact (.members e)).filterMap fun c =>
        match v.decl? c with
        | some { kind := .case, name := some x, .. } => some (text v x, fields c args)
        | _ => none
    | _ => []
where
  fields (d : DeclId) (args : List View) : List View :=
    let ps := v.scopeIds d
    (v.fact (.members d)).filterMap fun f => match v.decl? f, v.item (.type f .value) with
      | some { kind := .field, .. }, some t => some (if args.isEmpty then t else t.subst (ps.zip args))
      | _, _ => none

/-! ## A body and a file -/

/-- One body, as its file has it. A part that is missing is said once, and what stands behind it
says nothing of it again. -/
def body (N : Names) (b : BodyId) (t : b.role.Tree) : BodyOut :=
  let s := runBody v N b t {}
  { diags := once false s.reports.reverse }
where
  once (seen : Bool) : List Diag → List Diag
    | [] => []
    | d :: ds => if d.issue matches .internal _ then if seen then once true ds else d :: once true ds else d :: once seen ds

end Project
end Check
