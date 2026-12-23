/-
Whether a program's trees are the source's, and whether chapters 2 and 3 allow their choices.

`Program.report` gives the breaches and, apart from them, what was not compared as it lies
outside of the slice. A program without breaches is accepted only where that is empty too.

The verifier goes down each tree once and looks at each choice by itself. It never searches:
what it needs to know, the tree says. The relations on types are those of lean/Types, asked
through the functions that are proved to decide them. New here are the tables that they leave
to the checker (Types/Spec.lean): operators, methods of containers, properties, what may be
written, and which names a place sees.

Of chapter 5 two compile errors are not looked at: a read of a slot that is certain to be empty
(§5.1.1), which the evaluation reports when it happens, and `@abstract`.
-/
import Meaning.Rules
import Meaning.Slice
import Types.Dec.Common

namespace Meaning
open Types (Ty Hier NameId DeclId ClassRef ConvKind)
open SyntaxKinds (BinaryOp)

/-- §1.4.2 What is wrong: the rule, the file, and the number of the node in the source's tree of it.
The rule `outside` says of a node that it names or is something left out, which is no breach. An
item that is left out without a reason is the rule `left out`. -/
structure Breach where
  rule : String
  file : Nat
  node : UInt32
  deriving DecidableEq, Repr

/-- §2.3.3b What the code sees. -/
structure Ctx where
  P : Program
  H : Hier
  file : Nat
  /-- §1.4.2 The number in the file of the root of the piece. -/
  root : UInt32 := 0
  /-- §2.3.3b The class that the code is in, and whether there is a `self`. -/
  cls : Class
  self : Bool := false
  ret : Ty := .void
  /-- §2.6.3.3a The function that the code is in. -/
  func : Option NameId := none
  /-- §3.7.1.1 Name, type and whether it has a value, by number. A body of this slice is one
  block without branches, so no paths meet. -/
  locals : List (NameId × Ty × Bool) := []
  /-- §1.4.1.2a What is left out of the classes: the class, the name, and whether an object or a class
  cannot be made without it, as its first value or `_init` runs then. -/
  left : List (DeclId × String × Bool) := []

/-- §3.1.1 -/
def Ctx.need (c : Ctx) (rule : String) (loc : At) (ok : Bool) : List Breach :=
  if ok then [] else [⟨rule, c.file, placed c.root loc⟩]

/-- §1.4.1.2a -/
def Ctx.leftOut (c : Ctx) (loc : At) : List Breach := [⟨"outside", c.file, placed c.root loc⟩]

/-! ## Declarations in sight -/

/-- §2.1.1.4 -/
def Program.class? (p : Program) (id : DeclId) : Option Class := p.classes.find? (·.id == id)

/-- §2.1.1.3 `c` and the classes of scripts above it, the nearest first. -/
def Program.chain (p : Program) : Nat → Class → List Class
  | 0, c => [c]
  | n + 1, c => c :: match c.base with
    | .script d => ((p.class? d).map (p.chain n)).getD []
    | .engine _ => []

/-- §2.1.1.3 -/
def Program.supers (p : Program) (c : Class) : List Class := p.chain p.classes.length c

/-- §2.1.1.4 The classes around `c`, the nearest first and without it. -/
def Program.around (p : Program) : Nat → Class → List Class
  | 0, _ => []
  | n + 1, c => match c.outer.bind p.class? with
    | some o => o :: p.around n o
    | none => []

/-- §2.1.1.4 §2.1.2.1 The types that stand in the class `c`, by name. -/
def Program.nested (p : Program) (c : Class) : List (NameId × TypeName) :=
  (p.classes.filter (·.outer == some c.id)).filterMap (fun d => d.name.map (·, .cls (.script d.id)))
    ++ (p.structs.filter (·.outer == c.id)).map fun s => (s.head.name, .struct_ s.id)

/-- §2.3.3c §2.1.1.2 The types that every place sees: the global classes, and those of the language and the
engine. -/
def Program.global (p : Program) (name : String) : Option TypeName :=
  match p.files.findSome? fun f => f.classes.head?.filter fun c => (c.name.map p.text) == some name with
  | some c => some (.cls (.script c.id))
  | none => match name with
    | "void" => some .void
    | "Variant" => some .variant
    | _ => match builtinNames.lookup name with
      | some b => some (.builtin b)
      | none => if (engineClasses.lookup name).isSome then
          (p.names.find? (·.2 == name)).map fun n => .cls (.engine n.1)
        else none

/-- §2.3.3c What the name of a type means in the class `c`: a type in it or in a base of it, then one in the
classes around it with their bases, then a global one. `scopes` are these classes in order. -/
def Program.typeNamed (p : Program) (scopes : List Class) (name : NameId) : Option TypeName :=
  match scopes.findSome? fun d => (p.nested d).lookup name with
  | some t => some t
  | none => p.global (p.text name)

/-- §2.3.3c -/
def Program.scopes (p : Program) (c : Class) : List Class :=
  (c :: p.around p.classes.length c).flatMap p.supers

/-! ## Written types -/

mutual

/-- §1.4.1.4 §2.3.3c The type that is written, by what its names mean. -/
def Written.ty : Written → Option Ty
  | .path _ root members options =>
    match (match members.getLast? with
      | none => root.ty
      | some _ => Part.lastTy members) with
    | some t => if options == 0 then some t else if t = .void then none else some (Types.Ty.options options t)
    | none => none
  | .paren _ of options => of.ty.bind fun t => if t = .void then none else some (Types.Ty.options options t)

/-- §1.4.1.4 -/
def Written.tys : List Written → Option (List Ty)
  | [] => some []
  | w :: ws => match w.ty, Written.tys ws with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- §2.6.1g1 §2.7.2.1a -/
def Part.ty : Part → Option Ty
  | .mk _ _ args means => match means, Written.tys args with
    | .void, some [] => some .void
    | .variant, some [] => some .variant
    | .builtin .bareArray, some [t] => if t = .void then none else some (.array t)
    | .builtin .bareDict, some [k, v] => if k = .void || v = .void then none else some (.dict k v)
    | .builtin b, some [] => some (.builtin b)
    | .cls c, some [] => some (.cls c [])
    | .struct_ d, some [] => some (.struct_ d [])
    | _, _ => none

/-- §1.4.1.4c -/
def Part.lastTy : List Part → Option Ty
  | [] => none
  | [p] => p.ty
  | _ :: ps => Part.lastTy ps

end

/-- §1.4.1.4c -/
def Part.loc : Part → At
  | .mk loc .. => loc

/-- §2.3.4 -/
def Part.means : Part → TypeName
  | .mk _ _ _ means => means

mutual

/-- §2.3.3c §2.3.4 Each name means what it says it means. -/
def Written.check (c : Ctx) (scopes : List Class) : Written → List Breach
  | .path _ (.mk loc name args means) members _ =>
    c.need §"2.3.3c" loc (c.P.typeNamed scopes name == some means)
      ++ Written.checkAll c scopes args ++ Part.check c scopes means members
  | .paren _ of _ => of.check c scopes

/-- §2.3.3c -/
def Written.checkAll (c : Ctx) (scopes : List Class) : List Written → List Breach
  | [] => []
  | w :: ws => w.check c scopes ++ Written.checkAll c scopes ws

/-- §2.3.4 A name after a dot is a type in the class before it or in a base of that. -/
def Part.check (c : Ctx) (scopes : List Class) (before : TypeName) : List Part → List Breach
  | [] => []
  | .mk loc name args means :: ps =>
    let found := match before with
      | .cls (.script d) => ((c.P.class? d).map c.P.supers).getD [] |>.findSome? fun d => (c.P.nested d).lookup name
      | _ => none
    c.need §"2.3.4" loc (found == some means) ++ Written.checkAll c scopes args ++ Part.check c scopes means ps

end

/-- §1.4.1.4 -/
def Written.loc : Written → At
  | .path loc .. | .paren loc .. => loc

/-- §3.2.2a §2.3.3c A type that is written, for something of the type `ty`. -/
def Ctx.typed (c : Ctx) (type : Option Written) (ty : Ty) : List Breach :=
  match type with
  | none => []
  | some w => w.check c (c.P.scopes c.cls) ++ c.need §"1.4.1.4" w.loc (w.ty == some ty)

/-! ## Operators -/

/-- §3.5.1a §3.5.1c §3.5.1e2 §3.5.1e3 §3.5.1e5 §3.5.2.2a The one row of an operator for operands of the types `s` and
`t`: what each is converted to, and the type of the result. A comparison leaves its operands
as they are (§4.4.2a). -/
def row (H : Hier) (op : BinaryOp) (s t : Ty) : Option (Ty × Ty × Ty) :=
  let int : Ty := .builtin .int
  let float : Ty := .builtin .float
  let compared (ok : Bool) := if ok then some (s, t, .builtin .bool) else none
  match op with
  | .add | .subtract | .multiply | .divide | .modulo | .power =>
    if s.isNumber && t.isNumber then
      if s = float || t = float then if op == .modulo then none else some (float, float, float)
      else some (int, int, int)
    else if op != .add then none
    else if s.isText && t.isText then some (s, t, .builtin .string)
    else if s = t && (s.isArrayLike) then some (s, s, s) else none
  | .bitAnd | .bitOr | .bitXor | .shiftLeft | .shiftRight => if s = int && t = int then some (int, int, int) else none
  | .equal | .notEqual => compared (Types.eqable H [] {} {} s t)
  | .less | .lessEqual | .greater | .greaterEqual => compared (Types.orderable H [] s t)
  | .and | .or | .in_ | .notIn => none

/-! ## Methods of containers -/

/-- §3.5.2.2 What a method takes at one position. -/
inductive Takes where
  /-- §3.3.1a The argument is converted to the type. -/
  | to (t : Ty)
  /-- §3.2.4a §3.2.4b A value that `==` compares with one of the type, and that stays as it is. -/
  | equal (t : Ty)
  /-- §3.5.2.2a An array whose items convert to the type, or a bare one. -/
  | items (t : Ty)
  /-- §3.5.2.2b -/
  | entries (k v : Ty)

/-- §3.5.2.2 -/
structure Method where
  takes : List Takes
  /-- What a call may leave out. -/
  more : List Takes := []
  gives : Ty
  /-- §3.5.5.2 It changes its container. -/
  changes : Bool := false

/-- §3.5.2.2a §3.5.2.2c §3.5.2.2d The type of an element. -/
def elementOf : Ty → Option Ty
  | .array t => some t
  | .builtin .bareArray => some .variant
  | .builtin b => b.elem?.map .builtin
  | _ => none

/-- §3.5.2.2b §3.5.2.2c -/
def entryOf : Ty → Option (Ty × Ty)
  | .dict k v => some (k, v)
  | .builtin .bareDict => some (.variant, .variant)
  | _ => none

/-- §3.5.2.2a §3.5.2.2c §3.5.2.2d The method `name` of the array type `self` with elements `t`, called with `n` arguments. The
types that the engine alone decides (`int` for `insert` and `resize`) are not checked against it. -/
def arrayMethod (H : Hier) (self t : Ty) (name : String) : Option Method :=
  let int : Ty := .builtin .int
  let bool : Ty := .builtin .bool
  let packed := !(self matches .array _ | .builtin .bareArray)
  let ordered (m : Method) := if Types.has H [] .ord t then some m else none
  let plain (m : Method) := if packed then none else some m
  match name with
  | "size" => some { takes := [], gives := int }
  | "is_empty" | "is_read_only" => some { takes := [], gives := bool }
  | "clear" | "reverse" => some { takes := [], gives := .void, changes := true }
  | "make_read_only" => plain { takes := [], gives := .void }
  | "sort" => ordered { takes := [], gives := .void, changes := true }
  | "front" | "back" => plain { takes := [], gives := t }
  | "min" | "max" => if packed then none else ordered { takes := [], gives := t }
  | "get" => some { takes := [.to int], gives := if packed then t else .option t }
  | "set" => some { takes := [.to int, .to t], gives := .void, changes := true }
  | "pop_front" | "pop_back" => plain { takes := [], gives := .option t, changes := true }
  | "pop_at" => plain { takes := [.to int], gives := t, changes := true }
  | "append" | "push_back" => some { takes := [.to t], gives := if packed then bool else .void, changes := true }
  | "push_front" => plain { takes := [.to t], gives := .void, changes := true }
  | "insert" => some { takes := [.to int, .to t], gives := int, changes := true }
  | "remove_at" => some { takes := [.to int], gives := .void, changes := true }
  | "fill" => some { takes := [.to t], gives := .void, changes := true }
  | "resize" => some { takes := [.to int], gives := int, changes := true }
  | "erase" => some { takes := [.equal t], gives := if packed then bool else .void, changes := true }
  | "count" => some { takes := [.equal t], gives := int }
  | "has" => some { takes := [.equal t], gives := bool }
  | "find" | "rfind" => some { takes := [.equal t], more := [.to int], gives := int }
  | "bsearch" => ordered { takes := [.to t], more := [.to bool], gives := int }
  | "append_array" => some { takes := [if packed then .to self else .items t], gives := .void, changes := true }
  | "assign" => plain { takes := [.items t], gives := .void, changes := true }
  | "duplicate" => some { takes := [], more := if packed then [] else [.to bool], gives := self }
  | "slice" => some { takes := [.to int], more := if packed then [.to int] else [.to int, .to int, .to bool], gives := self }
  | _ => none

/-- §3.5.2.2b §3.5.2.2c The same for a dictionary. `n` arguments decide between the two forms of `get`. -/
def dictMethod (H : Hier) (self k v : Ty) (name : String) (n : Nat) : Option Method :=
  let bool : Ty := .builtin .bool
  match name with
  | "size" => some { takes := [], gives := .builtin .int }
  | "is_empty" | "is_read_only" => some { takes := [], gives := bool }
  | "clear" => some { takes := [], gives := .void, changes := true }
  | "make_read_only" => some { takes := [], gives := .void }
  | "has" => some { takes := [.to k], gives := bool }
  | "has_all" => some { takes := [.items k], gives := bool }
  | "get" => if n == 1 then some { takes := [.to k], gives := .option v } else some { takes := [.to k, .to v], gives := v }
  | "set" => some { takes := [.to k, .to v], gives := bool, changes := true }
  | "get_or_add" =>
    if n == 1 then if Types.has H [] .default v then some { takes := [.to k], gives := v, changes := true } else none
    else some { takes := [.to k, .to v], gives := v, changes := true }
  | "erase" => some { takes := [.to k], gives := bool, changes := true }
  | "keys" => some { takes := [], gives := .array k }
  | "values" => some { takes := [], gives := .array v }
  | "merge" => some { takes := [.entries k v], more := [.to bool], gives := .void, changes := true }
  | "merged" => some { takes := [.entries k v], more := [.to bool], gives := self }
  | "assign" => some { takes := [.entries k v], gives := .void, changes := true }
  | "duplicate" => some { takes := [], more := [.to bool], gives := self }
  | "find_key" => some { takes := [.equal v], gives := .option k }
  | "sort" => if Types.has H [] .ord k then some { takes := [], gives := .void, changes := true } else none
  | _ => none

/-- §3.5.2.2 -/
def methodOf (H : Hier) (self : Ty) (name : String) (n : Nat) : Option Method :=
  match elementOf self, entryOf self with
  | some t, _ => arrayMethod H self t name
  | _, some (k, v) => dictMethod H self k v name n
  | _, _ => none

/-- §3.2.4a §3.3.1a §3.5.2.2a §3.5.2.2b -/
def Takes.accepts (H : Hier) (takes : Takes) (kind : ConvKind) (to : Ty) : Bool :=
  let converts (s t : Ty) := (Types.conv H [] {} s t).isSome
  match takes with
  | .to t => to == t
  | .equal t => kind == .same && Types.eqable H [] {} {} to t
  | .items t => kind == .same && match to with
    | .array s => converts s t
    | _ => to == .builtin .bareArray
  | .entries k v => kind == .same && match to with
    | .dict s t => converts s k && converts t v
    | _ => to == .builtin .bareDict

/-! ## Names of values -/

/-- §2.2.1 What a class declares by a name. -/
inductive Declared where
  | var (v : Var)
  | static (v : Var)
  | const (v : Var)
  | func (f : Func)

/-- §2.2.1 -/
def Class.member? (c : Class) (name : NameId) : Option Declared :=
  match c.vars.find? (·.head.name == name) with
  | some v => some (.var v)
  | none => match c.statics.find? (·.head.name == name) with
    | some v => some (.static v)
    | none => match c.consts.find? (·.head.name == name) with
      | some v => some (.const v)
      | none => (c.funcs.find? (·.head.name == name)).map .func

/-- §2.4.1a -/
def Declared.pub : Declared → Bool
  | .var v | .static v | .const v => v.head.pub
  | .func f => f.head.pub

/-- §2.3.3b -/
def Declared.onClass : Declared → Bool
  | .var _ => false
  | .static _ | .const _ => true
  | .func f => f.static

/-- §2.3.4 What a lookup finds: a member and its class, or that the nearest one by that name is left out. -/
inductive Found where
  | member (of : DeclId) (what : Declared)
  | left
  | none

/-- §2.3.4 The nearest class of `scopes` that has the name decides. -/
def Ctx.find (c : Ctx) (scopes : List Class) (name : NameId) : Found :=
  match scopes with
  | [] => .none
  | d :: ds => match d.member? name with
    | some m => .member d.id m
    | none => if c.left.any fun (o, n, _) => o == d.id && n == c.P.text name then .left else c.find ds name

/-- §2.3.3b What a bare name means that is no variable of the function: a member of the class or a base of it,
or what a class around it has without an object. -/
def Ctx.bare (c : Ctx) (name : NameId) : Found :=
  if c.locals.any (·.1 == name) then .none
  else match c.find (c.P.supers c.cls) name with
    | .none => match c.find ((c.P.around c.P.classes.length c.cls).flatMap c.P.supers) name with
      | .member of what => if what.onClass then .member of what else .none
      | found => found
    | .member of what => if what.onClass || c.self then .member of what else .none
    | .left => .left

/-- §2.4.1a §2.4.1c -/
def Ctx.sees (c : Ctx) (of : DeclId) (pub : Bool) : Bool :=
  pub || of.file == c.cls.id.file || (c.P.supers c.cls).any (·.id == of)

/-- §2.3.5a2 §2.3.4 What `Outer.C` means. -/
def Ctx.path (c : Ctx) (path : Path) : Option TypeName :=
  match path with
  | [] => none
  | first :: rest =>
    if (c.bare first.id matches .member ..) || c.locals.any (·.1 == first.id) then none
    else rest.foldl (init := c.P.typeNamed (c.P.scopes c.cls) first.id) fun before n => match before with
      | some (.cls (.script d)) => ((c.P.class? d).map c.P.supers).getD [] |>.findSome? fun d => (c.P.nested d).lookup n.id
      | _ => none

/-- §2.1.1.3 The class of the engine that a class is of. -/
def Program.native (p : Program) : ClassRef → Option String
  | .engine n => some (p.text n)
  | .script d => (p.class? d).bind fun c => (p.supers c).getLast?.bind fun top => match top.base with
    | .engine n => some (p.text n)
    | .script _ => none

/-- §2.1.1.3 A class of the engine and those above it. -/
def engineChain : Nat → String → List String
  | 0, n => [n]
  | fuel + 1, n => n :: match engineClasses.lookup n with
    | some (some b) => engineChain fuel b
    | _ => []

/-- §3.5.5.2 -/
def Program.property? (p : Program) (of : Ty) (name : NameId) : Option Ty :=
  match of with
  | .cls c [] => (p.native c).bind fun n =>
    (engineProperties.find? fun (o, x, _) => x == p.text name && (engineChain engineClasses.length n).contains o).map
      fun (_, _, b) => .builtin b
  | _ => none

/-- §2.3.3a §3.5.3b §3.5.3c The preset functions that the spec names. A bare call of such a name means it. -/
def presets : List String :=
  ["len", "char", "ord", "str", "print", "print_debug", "print_stack", "get_stack", "is_instance_valid", "weakref", "floor",
   "ceil", "round", "abs", "sign", "min", "max", "clamp", "wrap", "posmod", "lerp", "snapped", "snappedi", "floori", "ceili",
   "roundi", "range"]

/-- §5.1.2.2d1 §5.1.2.2d2 The variables that `C.new(...)` has to be given: without a first value, a default or an assignment in an
`_init` that runs. -/
def Program.required (P : Program) (H : Hier) (c : Class) : List Member :=
  let supers := P.supers c
  let inits := supers.filterMap fun d => (d.funcs.find? (P.text ·.head.name == "_init")).map (d, ·)
  let given := (running inits).flatMap fun f => f.body.filterMap fun
    | .assign _ (.mk (.member _ (.here _) m) _ []) _ | .assign _ (.mk (.member _ (.self ..) m) _ []) _ => some m
    | _ => none
  supers.flatMap fun d => d.vars.filterMap fun v =>
    let m : Member := ⟨d.id, v.head.name⟩
    if v.start == .first && v.init.isNone && !Types.has H [] .default v.ty && !given.contains m then some m else none
where
  /-- §5.1.2.2b2 An `_init` runs where it is the nearest, or where the one below calls it. -/
  running : List (Class × Func) → List Func
    | [] => []
    | (_, f) :: rest =>
      let calls := f.body.any fun | .expr _ (.call _ (.super ..) ..) => true | _ => false
      f :: if calls then running rest else []

/-! ## Expressions -/

/-- §4.1.3.1a -/
def Expr.loc : Expr → At
  | .lit l .. | .self l _ | .const l .. | .field l .. | .array l .. | .dict l .. | .unary l .. | .binary l ..
  | .logic l .. | .call l .. | .method l .. | .change l .. | .new l .. | .make l .. | .print l .. | .text l ..
  | .packed l .. => l
  | .read s _ => s.loc
  | .here _ => .name 0

mutual

/-- §3.2.3 What the common type of a literal's items is worked out from. -/
def Expr.src : Expr → Types.Src
  | .array _ es _ => .array (Into.srcs es)
  | .dict _ es _ => .dict (Entry.srcs es).1 (Entry.srcs es).2
  | .lit _ .none _ | .lit _ .null _ => .none
  | e => .val {} e.ty

/-- §3.2.3 -/
def Into.srcs : List Into → List Types.Src
  | [] => []
  | .mk e _ _ :: es => e.src :: Into.srcs es

/-- §3.2.3 §1.4.2b -/
def Entry.srcs : List Entry → List Types.Src × List Types.Src
  | [] => ([], [])
  | .pair _ (.mk k _ _) (.mk v _ _) :: es => (k.src :: (Entry.srcs es).1, v.src :: (Entry.srcs es).2)
  | .named _ _ _ _ (.mk v _ _) :: es => (.val {} (.builtin .string) :: (Entry.srcs es).1, v.src :: (Entry.srcs es).2)

end

/-- §3.2.1h §3.2.1h1 §3.2.3 The type `t` of a literal, where `want` is asked for or nothing is. -/
def Ctx.built (c : Ctx) (want : Option Ty) (e : Expr) (loc : At) (t bare : Ty) : List Breach :=
  match want with
  | some w => c.need §"3.2.1h" loc (t == if w.peel.2 == .variant then bare else w.peel.2)
  | none => c.need §"3.2.3" loc (Types.common c.H [] [e.src] == some t)

/-- §3.5.5.1 A container that is known to be a constant's. -/
def Expr.fromConst : Expr → Bool
  | .const .. => true
  | .field _ e _ _ => e.fromConst
  | .read (.item _ e _) _ | .read (.entry _ e _) _ | .read (.key _ e ..) _ => e.fromConst
  | _ => false

/-- §4.3.2.3b What is read from a property of the engine is a copy. -/
def Expr.isCopy : Expr → Bool
  | .read (.prop ..) t => (elementOf t).isSome
  | _ => false

/-- §3.1.1 -/
def Into.from_ : Into → Ty
  | .mk e _ _ => e.ty

/-- §3.1.1 -/
def Into.kind : Into → ConvKind
  | .mk _ k _ => k

/-- §3.5.2.2 The arguments of a method, as many as it takes. -/
def Method.fits (H : Hier) (m : Method) (args : List Into) : Bool :=
  m.takes.length ≤ args.length && args.length ≤ m.takes.length + m.more.length
    && ((m.takes ++ m.more).zip args).all fun (t, a) => t.accepts H a.kind a.to

mutual

/-- §3.2.1 `want` is the type that the place asks for, `none` where it asks for none. -/
def Expr.check (c : Ctx) (want : Option Ty) : Expr → List Breach
  | .lit loc v t => match v with
    | .int _ | .twoTo63 => c.need §"1.3.2c" loc (t = .builtin .int)
    | .float _ => c.need §"1.3.2d" loc (t = .builtin .float)
    | .bool _ => c.need §"1.3.2a" loc (t = .builtin .bool)
    | .string _ => c.need §"1.3.2e" loc (t = .builtin .string)
    | .stringName _ => c.need §"1.3.2e" loc (t = .builtin .stringName)
    | .nodePath _ => c.need §"1.3.2e" loc (t = .builtin .nodePath)
    | .none | .null => c.need §"3.2.1g1" loc (want == some t && (t == .variant || t.peel.1 != 0))
  | .here t => c.need §"2.3.3b" (.name 0) (c.self && t == .cls (.script c.cls.id) [])
  | .self loc t => c.need §"2.3.3b" loc (c.self && t == .cls (.script c.cls.id) [])
  | .read s t => s.check c true ++ c.need §"2.2.3" s.loc (s.ty c == some t)
  | .const loc by_ m t => by_.check c loc m false ++ match (c.P.class? m.of).bind (·.member? m.name) with
    | some (.const v) => c.need §"2.2.3" loc (v.ty == t)
    | _ => []
  | .field loc e name t => e.check c none ++ match e.ty with
    | .struct_ d [] => c.need §"2.1.2.1" loc (c.fieldTy d name == some t)
    | _ => c.need §"2.1.2.1" loc false
  | .array loc items t => Into.checkAll c items
      ++ c.need §"3.2.1h1" loc ((elementOf t).any fun u => Into.allTo u items)
      ++ c.built want (.array loc items t) loc t (.builtin .bareArray)
  | .dict loc entries t => Entry.checkAll c entries
      ++ c.need §"3.2.1h1" loc ((entryOf t).any fun (k, v) => Entry.allTo k v entries)
      ++ c.built want (.dict loc entries t) loc t (.builtin .bareDict)
  | .unary loc op e t =>
    let ok := match op with
      | .negate | .plus => e.from_.isNumber
      | .bitNot => e.from_ == .builtin .int
      | .not => e.from_ == .builtin .bool
    e.check c ++ c.need (if op == .not then §"3.5.1d" else §"3.5.1a") loc (ok && e.to == e.from_ && t == e.from_)
  | .binary loc op l r t =>
    l.check c ++ r.check c ++ c.need §"3.5.1a" loc (row c.H op l.from_ r.from_ == some (l.to, r.to, t))
  | .logic loc _ l r =>
    l.check c none ++ r.check c none ++ c.need §"3.5.1d" loc (l.ty == .builtin .bool && r.ty == .builtin .bool)
  | .call loc f args t => f.check c ++ Into.checkAll c args ++ match (c.P.class? f.func.of).bind (·.member? f.func.name) with
    | some (.func g) => c.need §"3.3.1a" loc (Into.areTo (g.params.map (·.ty)) args && t == g.ret)
    | _ => []
  | .method loc e link args t => e.check c none ++ Into.checkAll c args ++
    match methodOf c.H e.ty (c.P.text link.id) args.length with
    | some m => c.need §"3.5.2.2" loc (m.fits c.H args && t == m.gives)
        ++ c.need §"3.5.5.1" loc (!(m.changes && e.fromConst)) ++ c.need §"4.3.2.3b" loc (!(m.changes && e.isCopy))
    | none => c.need §"3.5.2.2" loc false
  | .change loc p link args t => p.check c true ++ Into.checkAll c args ++
    match methodOf c.H p.ty (c.P.text link.id) args.length with
    | some m => c.need §"3.5.2.2" loc (m.fits c.H args && t == m.gives && m.changes)
        ++ c.need §"4.3.2.3b" loc (match p with | .mk (.prop ..) _ [] => true | _ => false)
    | none => c.need §"3.5.2.2" loc false
  | .new loc path link of args config t => Into.checkAll c args ++ Named.checkAll c config
      ++ c.need §"2.3.5a2" loc (c.path path == some (.cls of) && c.P.text link.id == "new" && t == .cls of [])
      ++ match of with
        | .engine _ => c.need §"5.1.2.2b1" loc (args.isEmpty && config.isEmpty)
        | .script d => match c.P.class? d with
          | none => c.need §"2.3.4" loc false
          | some k =>
            let supers := c.P.supers k
            if supers.any fun s => c.left.any fun (o, _, runs) => o == s.id && runs then c.leftOut loc else
            let vars := supers.flatMap fun s => s.vars.map fun v => ((⟨s.id, v.head.name⟩ : Member), v)
            let configured := Named.names config
            (match supers.findSome? fun s => (s.funcs.find? (c.P.text ·.head.name == "_init")).map (s, ·) with
              | some (s, f) => c.need §"5.1.2.2b2" loc (Into.areTo (f.params.map (·.ty)) args)
                  ++ c.need §"2.4.1b" loc (c.sees s.id f.head.pub)
              | none => c.need §"5.1.2.2b2" loc args.isEmpty)
            ++ c.need §"5.1.2.2c" loc (configured.Nodup && Named.all (fun x to => vars.any fun (m, v) =>
                m.name == x && v.ty == to && c.sees m.of v.head.pub) config)
            ++ c.need §"5.1.2.2d2a" loc ((c.P.required c.H k).all fun m => configured.contains m.name)
  | .make loc path d fields t => Named.checkAll c fields
      ++ c.need §"2.3.5a2" loc (c.path path == some (.struct_ d) && t == .struct_ d [])
      ++ match c.P.structs.find? (·.id == d) with
        | none => c.need §"2.3.4" loc false
        | some s =>
          let given := Named.names fields
          c.need §"2.1.2.2" loc (given.Nodup && Named.all (fun x to => s.fields.any fun f => f.head.name == x && f.ty == to) fields
            && s.fields.all fun f => given.contains f.head.name || f.init.isSome)
  | .print loc callee args => Expr.checkAll c args ++ c.need §"2.3.3a" loc (c.P.text callee.id == "print")
  | .text loc callee isLen args => Expr.checkAll c args
      ++ c.need §"2.3.3a" loc (c.P.text callee.id == if isLen then "len" else "str")
      ++ c.need §"3.5.3b" loc (if isLen then match Expr.types args with
          | [t] => t == .builtin .string || t == .builtin .stringName || (elementOf t).isSome || (entryOf t).isSome
          | _ => false
        else !args.isEmpty)
  | .packed loc callee items t => items.check c (some t) ++ c.need §"3.3.2b" loc (items.ty == t
      && (packedNames.lookup (c.P.text callee.id)).map .builtin == some t && match items with | .array .. => true | _ => false)

/-- §3.5.3b -/
def Expr.types : List Expr → List Ty
  | [] => []
  | e :: es => e.ty :: Expr.types es

/-- §3.5.3b What `print` shows has no type asked for it, and has a value. -/
def Expr.checkAll (c : Ctx) : List Expr → List Breach
  | [] => []
  | e :: es => e.check c none ++ c.need §"3.5.3b" e.loc (e.ty != .void) ++ Expr.checkAll c es

/-- §3.1.1 The conversion is there and is the one that `s ⇒ t` says. -/
def Into.check (c : Ctx) : Into → List Breach
  | .mk e kind t => e.check c (some t) ++ c.need §"3.1.1" e.loc (Types.conv c.H [] {} e.ty t == some kind)

/-- §3.1.1 -/
def Into.checkAll (c : Ctx) : List Into → List Breach
  | [] => []
  | e :: es => e.check c ++ Into.checkAll c es

/-- §3.2.1h1 -/
def Into.allTo (t : Ty) : List Into → Bool
  | [] => true
  | .mk _ _ u :: es => u == t && Into.allTo t es

/-- §3.3.1a -/
def Into.areTo : List Ty → List Into → Bool
  | [], [] => true
  | t :: ts, .mk _ _ u :: es => u == t && Into.areTo ts es
  | _, _ => false

/-- §1.4.2b §3.1.1 -/
def Entry.checkAll (c : Ctx) : List Entry → List Breach
  | [] => []
  | .pair _ k v :: es => k.check c ++ v.check c ++ Entry.checkAll c es
  | .named loc _ kind to v :: es => v.check c
      ++ c.need §"3.1.1" loc (Types.conv c.H [] {} (.builtin .string) to == some kind) ++ Entry.checkAll c es

/-- §3.2.1h1 -/
def Entry.allTo (k v : Ty) : List Entry → Bool
  | [] => true
  | .pair _ (.mk _ _ s) (.mk _ _ t) :: es | .named _ _ _ s (.mk _ _ t) :: es => s == k && t == v && Entry.allTo k v es

/-- §1.4.2e -/
def Named.checkAll (c : Ctx) : List Named → List Breach
  | [] => []
  | .mk _ _ v :: es => v.check c ++ Named.checkAll c es

/-- §1.4.2e -/
def Named.names : List Named → List NameId
  | [] => []
  | .mk _ n _ :: es => n :: Named.names es

/-- §1.4.2e -/
def Named.all (p : NameId → Ty → Bool) : List Named → Bool
  | [] => true
  | .mk _ n (.mk _ _ t) :: es => p n t && Named.all p es

/-- §2.3.3b §2.3.5a2 §2.3.5d §2.4.1c The class that a member without an object is named through, and that the member is the one
which the name means there. `called`: it is a call, where a bare name can be a preset function. -/
def Owner.check (c : Ctx) (loc : At) (m : Member) (called : Bool) : Owner → List Breach
  | .bare => c.found loc m (c.bare m.name) true
      ++ c.need §"2.3.3a" loc (!(called && presets.contains (c.P.text m.name)))
  | .named path => match c.path path with
    | some (.cls (.script d)) => c.found loc m (c.find (((c.P.class? d).map c.P.supers).getD []) m.name) true
    | _ => c.need §"2.3.5a2" loc false
  | .through e => e.check c none ++ match e.ty with
    | .cls (.script d) [] => c.found loc m (c.find (((c.P.class? d).map c.P.supers).getD []) m.name) true
    | _ => c.need §"2.3.5d" loc false

/-- §2.6.3.2a §2.6.3.3a §2.6.3.3b -/
def Callee.check (c : Ctx) : Callee → List Breach
  | .static loc by_ m => by_.check c loc m true
  | .method loc e m => e.check c none ++ match e with
    | .here _ => c.found loc m (c.bare m.name) false ++ c.need §"2.3.3a" loc (!(presets.contains (c.P.text m.name)))
    | _ => match e.ty with
      | .cls (.script d) [] => c.found loc m (c.find (((c.P.class? d).map c.P.supers).getD []) m.name) false
          ++ c.need §"2.2.2b" loc (c.P.text m.name != "_init")
      | _ => c.need §"2.3.4" loc false
  | .super loc link m =>
    let name := if link.isSome then some m.name else c.func
    c.need §"2.6.3.3a" loc (c.self && name == some m.name && (c.P.text m.name != "_init" || c.func == some m.name))
      ++ c.found loc m (c.find (c.P.supers c.cls).tail m.name) false

/-- §2.3.4 §2.4.1a What a lookup found is the member, may be used from here, and is or is not one `onClass`. -/
def Ctx.found (c : Ctx) (loc : At) (m : Member) (found : Found) (onClass : Bool) : List Breach :=
  match found with
  | .left => c.leftOut loc
  | .none => c.need §"2.3.3b" loc false
  | .member of what => c.need §"2.3.4" loc (of == m.of && what.onClass == onClass) ++ c.need §"2.4.1a" loc (c.sees of what.pub)

/-- §2.3.3b §3.7.1.1 §4.5.1a §3.5.2.2b `reads`: the value in the slot is read. -/
def Slot.check (c : Ctx) (reads : Bool) : Slot → List Breach
  | .local loc x n =>
    -- The last variable of that name is the one that the name means, and it has a value.
    c.need §"2.3.3b" loc (c.locals.length - 1 - (c.locals.reverse.findIdx (·.1 == n)) == x && x < c.locals.length)
      ++ c.need §"3.7.1.1" loc (!reads || (c.locals[x]?.map (·.2.2)).getD false)
  | .member loc e m => e.check c none ++ match e with
    | .here _ => c.found loc m (c.bare m.name) false
    | _ => match e.ty with
      | .cls (.script d) [] => c.found loc m (c.find (((c.P.class? d).map c.P.supers).getD []) m.name) false
      | _ => c.need §"2.3.4" loc false
  | .static loc by_ m => by_.check c loc m false
  | .prop loc e name => e.check c none ++ c.need §"3.5.5.2" loc ((c.P.property? e.ty name).isSome)
      ++ match e with
        | .here _ => c.need §"2.3.3b" loc (match c.bare name with | .none => !c.locals.any (·.1 == name) | _ => false)
        | _ => []
  | .item loc e i => e.check c none ++ i.check c
      ++ c.need §"4.5.1a" loc (i.to == .builtin .int && (elementOf e.ty).isSome)
  | .entry loc e k => e.check c none ++ k.check c
      ++ c.need §"3.5.2.2b" loc ((entryOf e.ty).any (·.1 == k.to))
  | .key loc e name kind to => e.check c none
      ++ c.need §"3.5.2.2b" loc ((entryOf e.ty).any (·.1 == to) && !containerMethods.contains (c.P.text name)
        && Types.conv c.H [] {} (.builtin .string) to == some kind)

/-- §2.2.3 The type of what the slot holds, by its declaration or its container. -/
def Slot.ty (c : Ctx) : Slot → Option Ty
  | .local _ x _ => c.locals[x]?.map (·.2.1)
  | .member _ _ m => match (c.P.class? m.of).bind (·.member? m.name) with
    | some (.var v) => some v.ty
    | _ => none
  | .static _ _ m => match (c.P.class? m.of).bind (·.member? m.name) with
    | some (.static v) => some v.ty
    | _ => none
  | .prop _ e name => c.P.property? e.ty name
  | .item _ e _ => elementOf e.ty
  | .entry _ e _ | .key _ e _ _ _ => (entryOf e.ty).map (·.2)

/-- §3.5.5.1 §3.5.5.2 §4.3.2.3b -/
def Place.check (c : Ctx) (reads : Bool) : Place → List Breach
  | .mk root t steps => root.check c (reads || !steps.isEmpty) ++ c.need §"2.2.3" root.loc (root.ty c == some t)
      ++ (match root with
        | .item loc e _ | .entry loc e _ | .key loc e .. =>
          c.need §"3.5.5.1" loc (!e.fromConst) ++ c.need §"4.3.2.3b" loc (!e.isCopy)
        | _ => [])
      ++ Step.check c (match root with | .prop .. => true | _ => false) t steps

/-- §4.3.2.2c §4.3.2.3b `copy`: the value is what an engine property gives. -/
def Step.check (c : Ctx) (copy : Bool) (before : Ty) : List Step → List Breach
  | [] => []
  | .field loc name t :: ss => (match before with
      | .struct_ d [] => c.need §"2.1.2.1" loc (c.fieldTy d name == some t)
      | _ => c.need §"3.5.5.1" loc false) ++ Step.check c false t ss
  | .index loc i t :: ss => i.check c
      ++ c.need §"4.3.2.3b" loc (copy && i.to == .builtin .int && elementOf before == some t) ++ Step.check c false t ss

/-- §2.1.2.1 -/
def Ctx.fieldTy (c : Ctx) (d : DeclId) (name : NameId) : Option Ty :=
  (c.P.structs.find? (·.id == d)).bind fun s => (s.fields.find? (·.head.name == name)).map (·.ty)

/-- §2.3.4 -/
def Callee.func : Callee → Member
  | .static _ _ m | .method _ _ m | .super _ _ m => m

end

/-! ## Statements -/

/-- §3.2.2a §3.2.1a §2.2.3 A first value or `return`, for a type that is written or taken from it. -/
def Ctx.first (c : Ctx) (typed : Bool) (ty : Ty) : Into → List Breach
  | .mk e kind to =>
    c.need §"3.2.2a" e.loc (to == ty && ty != .void)
      ++ if typed then Into.check c (.mk e kind to) else e.check c none ++ c.need §"3.2.2a" e.loc (kind == .same && e.ty == ty)

/-- §3.7.1.1 The breaches of a statement, and what the next one sees. -/
def Stmt.check (c : Ctx) : Stmt → List Breach × Ctx
  | .var loc x n type t init =>
    (c.typed type t ++ (init.map (c.first type.isSome t)).toList.flatten
        ++ c.need §"3.2.2a" loc (type.isSome || init.isSome) ++ c.need §"2.6.1a" loc (t != .void)
        ++ c.need §"2.3.2" loc (x == c.locals.length && !c.locals.any (·.1 == n)),
      { c with locals := c.locals ++ [(n, t, init.isSome || Types.has c.H [] .default t)] })
  | .assign loc p e =>
    (p.check c false ++ e.check c ++ c.need §"3.2.1a" loc (e.to == p.ty), match p with
      | .mk (.local _ x _) _ [] => { c with locals := c.locals.modify x fun (n, t, _) => (n, t, true) }
      | _ => c)
  | .update loc op p leftKind left right result back =>
    (p.check c true ++ right.check c
      ++ c.need §"3.5.5.3" loc (row c.H op p.ty right.from_ == some (left, right.to, result)
        && Types.conv c.H [] {} p.ty left == some leftKind && Types.conv c.H [] {} result p.ty == some back), c)
  | .expr _ e => (e.check c none, c)
  | .ret loc none => (c.need §"3.2.2f" loc (c.ret == .void), c)
  | .ret loc (some e) => (e.check c ++ c.need §"3.2.1a" loc (e.to == c.ret && c.ret != .void), c)
  | .pass _ => ([], c)

/-- §3.7.1.1 -/
def checkBody (c : Ctx) : List Stmt → List Breach
  | [] => []
  | s :: rest => (s.check c).1 ++ checkBody (s.check c).2 rest

/-! ## Declarations -/

/-- §3.6.3.1 -/
def Expr.isConstant : Expr → Bool
  | .lit .. | .const .. => true
  | .unary _ _ (.mk e _ _) _ => e.isConstant
  | .binary _ _ (.mk l _ _) (.mk r _ _) _ => l.isConstant && r.isConstant
  | .logic _ _ l r => l.isConstant && r.isConstant
  | .array _ es _ => all es
  | .dict _ es _ => entries es
  | .packed _ _ e _ => e.isConstant
  | _ => false
where
  /-- §3.6.3.1 -/
  all : List Into → Bool
    | [] => true
    | .mk e _ _ :: es => e.isConstant && all es
  /-- §3.6.3.1 -/
  entries : List Entry → Bool
    | [] => true
    | .pair _ (.mk k _ _) (.mk v _ _) :: es => k.isConstant && v.isConstant && entries es
    | .named _ _ _ _ (.mk v _ _) :: es => v.isConstant && entries es

/-- §2.5g §2.5h §2.2.3b §2.2.3c -/
def Ctx.noted (c : Ctx) (names : List Name) (start : When) (reflects : Bool) : List Breach :=
  let has (s : String) := names.any (c.P.text ·.id == s)
  names.flatMap (fun n => c.need §"2.5" n.loc ((names.filter (c.P.text ·.id == c.P.text n.id)).length == 1
      && (c.P.text n.id != "reflect" || reflects) && annotationNames.contains (c.P.text n.id)))
    ++ c.need §"2.2.3b" (names.head?.map (·.loc) |>.getD (.name 0))
      (match start with
        | .first => !has "late" && !has "onready"
        | .late => has "late" && !has "onready"
        | .ready => has "onready" && !has "late")

/-- §2.2.3 §5.1.1 A variable of an object (`self`) or a class, a constant, or a field. -/
def Ctx.variable (c : Ctx) (v : Var) (self : Bool) : List Breach :=
  c.typed v.type v.ty ++ c.need §"2.6.1a" v.head.loc (v.ty != .void)
    ++ c.need §"3.2.2a" v.head.loc (v.type.isSome || v.init.isSome)
    ++ (v.init.map fun (root, e) => { c with root, self }.first v.type.isSome v.ty e).toList.flatten
    ++ c.need §"2.2.3b" v.head.loc (v.start != .late || v.init.isNone)
    ++ c.need §"2.2.3c" v.head.loc (v.start != .ready || (v.init.isSome && self
      && ((c.P.native (.script c.cls.id)).any fun n => (engineChain engineClasses.length n).contains "Node")))

/-- §2.6.3.2a §3.2.2c §3.2.2d The function of a base that one overrides. -/
def Ctx.overridden (c : Ctx) (f : Func) : Option Func :=
  match c.find (c.P.supers c.cls).tail f.head.name with
  | .member _ (.func g) => some g
  | _ => none

/-- §2.2.2b §2.3.2 §2.6.3.2a §3.2.2c §3.2.2d §3.2.2f -/
def Ctx.function (c : Ctx) (f : Func) : List Breach :=
  let name := c.P.text f.head.name
  let init := name == "_init" || name == "_static_init"
  let above := if init then none else c.overridden f
  f.params.flatMap (fun p => c.typed p.type p.ty ++ c.need §"2.6.1a" p.loc (p.ty != .void))
    ++ c.need §"3.2.2c" f.head.loc ((f.params.zipIdx.all fun (p, i) => p.type.isSome ||
        (above.bind (·.params[i]?)).map (·.ty) == some p.ty))
    ++ c.need §"2.3.2" f.head.loc (f.params.map (·.name)).Nodup
    ++ c.typed f.type f.ret
    ++ c.need §"3.2.2d" f.head.loc (f.type.isSome || f.ret == ((above.map (·.ret)).getD .void))
    ++ c.need §"2.2.2b" f.head.loc (match name with
        | "_init" => !f.static && f.ret == .void
        | "_static_init" => f.static && f.ret == .void && f.params.isEmpty
        | "new" => false
        | _ => true)
    ++ (match above with
      | some g =>
        let sig (h : Func) : Types.MethodSig := { sig := { async := false, req := h.params.map (·.ty), opt := [], rest := none, ret := h.ret } }
        c.need §"2.6.3.2a" f.head.loc (!f.static && !g.static && Types.replaces c.H [] (sig f) (sig g))
      | none => [])
    ++ checkBody { c with root := f.root, self := !f.static, ret := f.ret, func := some f.head.name
                          locals := f.params.map fun p => (p.name, p.ty, true) } f.body
    ++ c.need §"3.2.2f" f.head.loc (f.ret == .void || f.body.any fun | .ret .. => true | _ => false)

/-- §1.4.1 Each list has the order of the text, on which the first values depend. -/
def Ctx.inOrder (c : Ctx) : List At → List Breach
  | a :: b :: rest => c.need §"1.4.1" b (placed 0 a < placed 0 b) ++ c.inOrder (b :: rest)
  | _ => []

/-- §2.1.1.3 §2.2.1 §2.2.2a -/
def Ctx.classIs (c : Ctx) : List Breach :=
  let k := c.cls
  let bases := (c.P.supers k).tail
  let around := c.P.around c.P.classes.length k
  let heads := k.vars.map (·.head) ++ k.statics.map (·.head) ++ k.consts.map (·.head) ++ k.funcs.map (·.head)
  let names := heads.map (·.name) ++ (c.P.nested k).map (·.1)
  c.inOrder (k.vars.map (·.head.loc)) ++ c.inOrder (k.statics.map (·.head.loc)) ++ c.inOrder (k.consts.map (·.head.loc))
    ++ c.inOrder (k.funcs.map (·.head.loc))
    ++ (match k.extends_ with
      -- §2.3.3c: the bases are not known yet, so only what stands in the class itself and around it.
      | some e => e.type.check c (k :: around.flatMap c.P.supers) ++ c.need §"2.1.1.3" e.loc (e.type.ty == some (.cls k.base []))
      | none => c.need §"2.1.1.1" k.loc (match k.base with | .engine n => c.P.text n == "RefCounted" | .script _ => false))
    ++ c.need §"2.1.1.3" k.loc ((c.P.supers k).map (·.id)).Nodup
    ++ (match c.P.native (.script k.id) with
      | some n => if (engineClasses.lookup n).isSome then [] else c.leftOut k.loc
      | none => c.need §"2.1.1.3" k.loc false)
    ++ c.need §"2.2.1" k.loc names.Nodup
    ++ (k.vars ++ k.statics ++ k.consts).flatMap (fun v => c.need §"2.2.2a" v.head.loc
        (bases.all fun b => (b.member? v.head.name).isNone))
    ++ k.funcs.flatMap (fun f => c.need §"2.2.2a" f.head.loc (bases.all fun b => match b.member? f.head.name with
        | none | some (.func _) => true
        | some _ => false))
    ++ c.noted k.annotations .first false
    ++ k.vars.flatMap (fun v => c.variable v true ++ c.noted v.head.annotations v.start true)
    ++ k.statics.flatMap (fun v => c.variable v false ++ c.noted v.head.annotations v.start false)
    ++ k.consts.flatMap (fun v => c.variable v false ++ c.noted v.head.annotations v.start false
        ++ c.need §"3.6.3.1" v.head.loc (v.start == .first && v.init.any fun | (_, .mk e _ _) => e.isConstant))
    ++ k.funcs.flatMap (fun f => c.function f ++ c.noted f.head.annotations .first !f.static)

/-- §2.1.2.1 §2.1.2.2 -/
def Ctx.structIs (c : Ctx) (s : Struct) : List Breach :=
  c.inOrder (s.fields.map (·.head.loc)) ++ c.need §"2.1.2.1" s.head.loc (s.fields.map (·.head.name)).Nodup
    ++ c.noted s.head.annotations .first false
    ++ s.fields.flatMap fun f => c.variable f false ++ c.noted f.head.annotations f.start false

/-! ## A program -/

/-- §2.1.1.3 What the relations on types ask of the declarations. -/
def Program.hier (p : Program) : Hier where
  objectId := id "Object"
  refCountedId := id "RefCounted"
  resourceId := id "Resource"
  packedSceneId := id "PackedScene"
  nodeId := id "Node"
  conversionErrorId := ⟨0xFFFFFFFF, 0⟩
  cancelReasonId := ⟨0xFFFFFFFF, 1⟩
  positional i := .ofNat (0xFFFF0000 + i)
  cls?
    | .script d => (p.class? d).map fun c =>
      { base := some ⟨c.base, []⟩, depth := engineClasses.length + 1 + (p.supers c).length }
    | .engine n => (engineClasses.lookup (p.text n)).map fun base =>
      { base := base.map fun b => ⟨.engine (id b), []⟩, depth := (engineChain engineClasses.length (p.text n)).length }
  iface? _ := none
  struct? d := (p.structs.find? (·.id == d)).map fun s =>
    { fields := s.fields.map fun f => { name := f.head.name, hasDefault := f.init.isSome } }
  enum? _ := none
  engineEnum? _ _ := none
  fieldTy? d n := (p.structs.find? (·.id == d)).bind fun s => (s.fields.find? (·.head.name == n)).map (·.ty)
  caseNumber? _ _ := none
  memberNames _ := []
  member? _ _ := none
  declCount _ := p.structs.length
where
  /-- §6.2.1a -/
  id (s : String) : NameId := ((p.names.find? (·.2 == s)).map (·.1)).getD 0xFFFFFFFF

/-- §1.4.1.2a Something in the source that was not compared, and why. -/
structure Left where
  file : Nat
  node : UInt32
  /-- §1.4.1.2a An item without a tree, for a reason of the source, or a node that names or needs one. -/
  why : String
  deriving Repr

/-- §1.4.1.2a The breaches; what lies outside of the slice; and how many items there are, and how many have
nothing outside in them. -/
structure Report where
  breaches : List Breach
  outside : List Left
  items : Nat
  compared : Nat

/-- §1.4.1.2a Without a breach and with nothing outside. -/
def Report.accepted (r : Report) : Bool := r.breaches.isEmpty && r.outside.isEmpty

/-- §2.1.1.4 §2.1.1.1 A file is a tree of classes: the first one is that of the file, and every other thing stands in a
class before it. -/
def File.nests (f : File) : Bool :=
  let ids := f.classes.map (·.id)
  ids.Nodup && (match f.classes with
    | [] => false
    | c :: cs => c.outer.isNone && c.annotations.isEmpty && cs.zipIdx.all fun (d, i) => d.outer.any (ids.take (i + 1)).contains)
    && (f.structs.map (·.id)).Nodup && f.structs.all (ids.contains ·.outer) && f.outside.all (ids.contains ·.outer)

/-- §2.1.1.1 The items of the source by their numbers. -/
def Node.item (s : Node) (id : UInt32) : Option Node := s.items.find? (·.id == id)

/-- §1.4.1 §1.4.2 Whether the trees are those of the sources: every item, every node and every written type, apart
from what is left out for a reason of the source. -/
def Program.compared (p : Program) (sources : List Node) : List Breach :=
  let k := known sources
  if p.files.length != sources.length then [⟨"2.1.1.1", 0, 0⟩] else
  (p.files.zip sources).zipIdx.flatMap fun ((f, s), i) =>
    if !f.nests then [⟨§"2.1.1.4", i, 0⟩] else
    (s.differ (f.node p.text)).map (fun (rule, node) => ⟨rule, i, node⟩)
      ++ f.outside.flatMap fun o => match (s.item (placed 0 o.loc)).map (Node.why k) with
        | some (some _) => []
        | _ => [⟨"left out", i, placed 0 o.loc⟩]

/-- §1.4.1.2a For sources that are nodes already, as they are handed over. -/
def Program.reportOf (p : Program) (sources : List Node) : Report :=
  let k := known sources
  let H := p.hier
  let files := (p.files.zip sources).zipIdx
  let left := files.flatMap fun ((f, s), _) => f.outside.filterMap fun o =>
    ((s.item (placed 0 o.loc)).bind Node.item?).map fun (name, runs) => (o.outer, name, runs)
  let found := p.compared sources ++ files.flatMap fun ((f, _), file) =>
    f.classes.flatMap (fun cls => { P := p, H, file, cls, left : Ctx }.classIs)
      ++ f.structs.flatMap fun s => ((p.class? s.outer).map fun cls => { P := p, H, file, cls, left : Ctx }.structIs s).getD []
  let (outside, breaches) := found.partition (·.rule == "outside")
  let items := sources.zipIdx.flatMap fun (s, i) => s.items.map (i, ·)
  let touched (i : Nat) (item : Node) := outside.any fun b => b.file == i && (item.has b.node)
  { breaches, items := items.length, compared := (items.filter fun (i, item) => !touched i item).length
    outside := outside.map fun b =>
      { file := b.file, node := b.node
        why := ((sources[b.file]?.bind (·.item b.node)).bind (Node.why k)).getD "what it names or makes is outside" } }

/-- §1.4.1.2a -/
def Program.report (p : Program) (sources : List Source) : Report := p.reportOf (sources.map (·.node))

/-- §1.4.1.2a -/
def Program.check (p : Program) (sources : List Source) : List Breach := (p.report sources).breaches

end Meaning
