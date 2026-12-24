/-
Whether a program's trees are the source's, and whether chapters 2 and 3 allow their choices.

`Program.report` gives the breaches and, apart from them, what was not compared as it lies
outside of the slice. A program without breaches is accepted only where that is empty too.

The verifier goes down each tree once and looks at each choice by itself. It never searches:
what it needs to know, the tree says. The relations on types are those of lean/Types, asked
through the functions that are proved to decide them. New here are the tables that they leave
to the checker (Types/Spec.lean): operators, methods of containers, properties, what may be
written, and which names a place sees.

A rule looks at what the tree claims. It never works an answer out to compare it with the claim,
as a program that the language refuses has no answer, and whatever stands for "none" could be
claimed.
-/
import Meaning.Rules
import Meaning.Run
import Types.Dec.Common
import Types.Dec.Wf

namespace Meaning
open Types (Ty Hier NameId DeclId ClassRef ConvKind)
open SyntaxKinds (BinaryOp UnaryOp)

/-- §1.4.2 What is wrong: the rule, the file, and the number of the node in the source's tree of it.
The rule `outside` says of a node that it names or is something left out, which is no breach. An
item that is left out without a reason is the rule `left out`, a wrong name of a class in Core-E
`key`, and a wrong name for the places of errors `piece`. -/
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
  /-- §3.1.1 Whether something says what the function gives: a type behind `->`, or a method that it overrides. -/
  said : Bool := false
  /-- §2.6.3.3a Whether the code is a first value in a struct. -/
  inStruct : Bool := false
  /-- §3.7.1.1 Name, type and whether it has a value, by number. A body of this slice is one
  block without branches, so no paths meet. -/
  locals : List (NameId × Ty × Bool) := []
  /-- §1.4.1.2a What is left out of the classes: the class, the name, and whether an object or a class
  cannot be made without it, as its first value or `_init` runs then. -/
  left : List (DeclId × String × Bool) := []

/-- §1.4.2 §1.5 The node that a breach is reported at. An operator has no number of its own but that of its chain. -/
def Ctx.node (c : Ctx) : At → UInt32
  | .operator id _ => c.root + id
  | loc => placed c.root loc

/-- §3.1.1 -/
def Ctx.need (c : Ctx) (rule : String) (loc : At) (ok : Bool) : List Breach :=
  if ok then [] else [⟨rule, c.file, c.node loc⟩]

/-- §2.4.1a §2.4.1c Whether code of the class can use what the class `of` declares. -/
def Ctx.sees (c : Ctx) (of : DeclId) (pub : Bool) : Bool :=
  pub || of.file == c.cls.id.file || (c.P.supers c.cls).any (·.id == of)

/-- §1.4.1.2a -/
def Ctx.leftOut (c : Ctx) (loc : At) : List Breach := [⟨"outside", c.file, c.node loc⟩]

/-- §1.4.1.2a The rule has to hold, unless the slice has none for what stands there (`beyond`). Every lookup that can find nothing
goes through here, so that no source counts as refused for a form whose rule is not written yet. -/
def Ctx.needUnless (c : Ctx) (beyond : Bool) (rule : String) (loc : At) (ok : Bool) : List Breach :=
  if ok then [] else if beyond then c.leftOut loc else c.need rule loc false

/-! ## Declarations in sight -/

/-- §2.3.3c §2.4.1a A type that a name finds: what it is, and for one in a class, which class has it and whether it is
public. -/
structure TypeDecl where
  means : TypeName
  of : Option DeclId := none
  pub : Bool := true

/-- §2.1.1.4 §2.1.2.1 The types that stand in the class `c`, by name. -/
def Program.nested (p : Program) (c : Class) : List (NameId × TypeDecl) :=
  (p.classes.filter (·.outer == some c.id)).filterMap
      (fun d => d.name.map (·, { means := .cls (.script d.id), of := some c.id, pub := d.pub }))
    ++ (p.structs.filter (·.outer == c.id)).map
      fun s => (s.head.name, { means := .struct_ s.id, of := some c.id, pub := s.head.pub })

/-- §2.3.3c §2.1.1.2 §2.6.1d The types that every place sees: the global classes, and those of the language and the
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
def Program.typeNamed (p : Program) (scopes : List Class) (name : NameId) : Option TypeDecl :=
  match scopes.findSome? fun d => (p.nested d).lookup name with
  | some t => some t
  | none => (p.global (p.text name)).map ({ means := · })

/-- §2.3.4 A type by its name behind a dot: it stands in the class before it or in a base of that. -/
def Program.typeIn (p : Program) (before : TypeName) (name : NameId) : Option TypeDecl :=
  match before with
  | .cls (.script d) => (p.class? d).bind fun c => (p.supers c).findSome? fun d => (p.nested d).lookup name
  | _ => none

/-- §2.4.3 The classes to whose files and heirs the type `d` is confined, by each link that is not public. -/
def Program.limits (p : Program) : Nat → DeclId → Option (List DeclId)
  | 0, _ => none
  | n + 1, d => match p.class? d, p.struct? d with
    | some c, none => match c.outer with
      | none => some []
      | some o => (p.limits n o).map fun ls => if c.pub then ls else o :: ls
    | none, some s => (p.limits n s.outer).map fun ls => if s.head.pub then ls else s.outer :: ls
    | _, _ => none

/-- §2.4.3 Whether each declaration that a type names is one of `ok`. The other types are not of the slice. -/
def within (ok : DeclId → Bool) : Ty → Bool
  | .option t | .array t => within ok t
  | .dict k v => within ok k && within ok v
  | .cls (.script d) [] | .struct_ d [] => ok d
  | .cls (.engine _) [] | .builtin _ | .variant | .void => true
  | _ => false

/-- §2.3.3c -/
def Program.scopes (p : Program) (c : Class) : List Class :=
  (c :: p.around p.classes.length c).flatMap p.supers

/-! ## What the slice has no rule for: names

A name that no source declares can be one of the project, of the engine or of the language that the slice does not have. So a bare
one is never refused for that alone. Behind a dot the class or type before it says what there can be. -/

/-- §2.1.1.3 Whether the class of the engine under a class is one that the slice does not have. -/
def Program.isBeyond (p : Program) (d : DeclId) : Bool := (p.native (.script d)).any fun n => (engineClasses.lookup n).isNone

/-- §2.3.3b §2.2.2a Whether the class of the engine that a class is of has a member of the name. -/
def Program.engineMember (p : Program) (c : Class) (name : NameId) : Bool :=
  (p.native (.script c.id)).any fun n =>
    (engineChain engineClasses.length n).any fun e => engineHas s!"members:{e}" (p.text name)

/-- §2.3.4 §2.3.5b Whether `T.name` can be a type or a static member that the slice does not have. -/
def Program.typeBeyond (p : Program) (before : TypeName) (name : NameId) : Bool :=
  match before with
  | .cls (.script d) => p.isBeyond d || (p.class? d).any (p.engineMember · name)
  | .cls (.engine _) | .builtin _ => true
  | _ => false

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

/-- §2.7.2.1a Whether a class or a struct has type arguments. No declaration of the slice says whether it takes any. -/
def Written.generic : Written → Bool
  | .path _ root members _ => root.generic || Part.anyGeneric members
  | .paren _ of _ => of.generic

/-- §2.7.2.1a -/
def Written.anyGeneric : List Written → Bool
  | [] => false
  | w :: ws => w.generic || Written.anyGeneric ws

/-- §2.7.2.1a -/
def Part.generic : Part → Bool
  | .mk _ _ args means => (!args.isEmpty && (means matches .cls _ | .struct_ _)) || Written.anyGeneric args

/-- §2.7.2.1a -/
def Part.anyGeneric : List Part → Bool
  | [] => false
  | p :: ps => p.generic || Part.anyGeneric ps

end

/-- §2.3.4 §2.4.1a The type `means` is the one that was found, and may be used from here. -/
def Ctx.isType (c : Ctx) (beyond : Bool) (rule : String) (loc : At) (found : Option TypeDecl) (means : TypeName) : List Breach :=
  match found with
  | none => c.needUnless beyond rule loc false
  | some t => c.need rule loc (t.means == means) ++ c.need §"2.4.1a" loc (t.of.all fun o => c.sees o t.pub)

mutual

/-- §2.3.3c §2.3.4 Each name means what it says it means. -/
def Written.check (c : Ctx) (scopes : List Class) : Written → List Breach
  | .path _ (.mk loc name args means) members _ =>
    c.isType true §"2.3.3c" loc (c.P.typeNamed scopes name) means
      ++ Written.checkAll c scopes args ++ Part.check c scopes means members
  | .paren _ of _ => of.check c scopes

/-- §2.3.3c -/
def Written.checkAll (c : Ctx) (scopes : List Class) : List Written → List Breach
  | [] => []
  | w :: ws => w.check c scopes ++ Written.checkAll c scopes ws

/-- §2.3.4 -/
def Part.check (c : Ctx) (scopes : List Class) (before : TypeName) : List Part → List Breach
  | [] => []
  | .mk loc name args means :: ps =>
    c.isType (c.P.typeBeyond before name) §"2.3.4" loc (c.P.typeIn before name) means
      ++ Written.checkAll c scopes args ++ Part.check c scopes means ps

end

/-- §1.4.1.4 -/
def Written.loc : Written → At
  | .path loc .. | .paren loc .. => loc

/-- §3.2.2a §2.3.3c A type that is written, for something of the type `ty`. -/
def Ctx.typed (c : Ctx) (type : Option Written) (ty : Ty) : List Breach :=
  match type with
  | none => []
  | some w => w.check c (c.P.scopes c.cls)
      ++ c.needUnless w.generic §"1.4.1.4" w.loc (w.ty == some ty && (ty == .void || Types.wfTy c.H [] ty))

/-! ## Operators -/

/-- §3.5.1 §3.5.1a §3.5.1c §3.5.1e2 §3.5.1e3 §3.6.1b §3.5.1e5 §3.5.2.2a The one row of an operator for operands of the types `s` and
`t`: what each is converted to, and the type of the result. A comparison leaves its operands
as they are (§4.4.2a), but `==` wraps the one with fewer layers of `T?` in `Some` (§3.5.1e2). -/
def row (H : Hier) (op : BinaryOp) (s t : Ty) : Option (Ty × Ty × Ty) :=
  let int : Ty := .builtin .int
  let float : Ty := .builtin .float
  let compared (ok : Bool) := if ok then some (s, t, .builtin .bool) else none
  let layered (s t : Ty) : Ty := (List.range (t.peel.1 - s.peel.1)).foldl (fun s _ => .option s) s
  match op with
  | .add | .subtract | .multiply | .divide | .modulo | .power =>
    if s.isNumber && t.isNumber then
      if s = float || t = float then if op == .modulo then none else some (float, float, float)
      else some (int, int, int)
    else if op != .add then none
    else if s.isText && t.isText then some (s, t, .builtin .string)
    else if s = t && (s.isArrayLike) then some (s, s, s) else none
  | .bitAnd | .bitOr | .bitXor | .shiftLeft | .shiftRight => if s = int && t = int then some (int, int, int) else none
  | .equal | .notEqual => if Types.eqable H [] {} {} s t then some (layered s t, layered t s, .builtin .bool) else none
  | .less | .lessEqual | .greater | .greaterEqual => compared (Types.orderable H [] s t)
  | .and | .or | .in_ | .notIn => none

/-! ## Methods of containers -/

/-- §3.5.2.2 What a method takes at one position. -/
inductive Takes where
  /-- §3.3.1a The argument is converted to the type. -/
  | to (t : Ty)
  /-- §3.2.4 §3.2.4a §3.2.4b §3.2.4g A value that `==` compares with one of the type, and that stays as it is. -/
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
  | "duplicate_deep" => plain { takes := [], more := [.to int], gives := self }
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
  | "duplicate_deep" => some { takes := [], more := [.to (.builtin .int)], gives := self }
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
  /-- §2.3.4 A type has the name there, so nothing further out is meant. -/
  | type
  /-- §2.3.3b The class of the engine that the class is of has it. -/
  | engine
  | left
  | none

/-- §2.3.4 The nearest class of `scopes` that has the name decides. -/
def Ctx.find (c : Ctx) (scopes : List Class) (name : NameId) : Found :=
  match scopes with
  | [] => .none
  | d :: ds => match d.member? name with
    | some m => .member d.id m
    | none =>
      if c.left.any fun (o, n, _) => o == d.id && n == c.P.text name then .left
      else if ((c.P.nested d).lookup name).isSome then .type
      else c.find ds name

/-- §1.4.1.2a Whether a member is one that is left out. -/
def Ctx.isLeft (c : Ctx) (m : Member) : Bool := c.left.any fun (o, n, _) => o == m.of && n == c.P.text m.name

/-- §2.3.4 The member that a name behind a dot means on a value of the class `d`. -/
def Ctx.on (c : Ctx) (d : DeclId) (name : NameId) : Found :=
  match c.P.class? d with
  | some k => c.find (c.P.supers k) name
  | none => .none

/-- §2.4.4 A method that overrides a public one is public itself. -/
def Ctx.isPub (c : Ctx) (of : DeclId) (what : Declared) : Bool :=
  match what, c.P.class? of with
  | .func f, some k => f.head.pub || ((c.P.supers k).any fun d => (d.func? f.head.name).any (·.head.pub))
  | what, _ => what.pub
/-- §2.3.3b What a bare name means that is no variable of the function: a member of the class or a base of it,
or what a class around it has without an object. -/
def Ctx.bare (c : Ctx) (name : NameId) : Found :=
  if c.locals.any (·.1 == name) then .none
  else match c.find (c.P.supers c.cls) name with
    | .none => if c.P.engineMember c.cls name then .engine else match c.find ((c.P.around c.P.classes.length c.cls).flatMap c.P.supers) name with
      | .member of what => if what.onClass then .member of what else .none
      | found => found
    | .member of what => if what.onClass || c.self then .member of what else .none
    | .type => .type
    | .engine => .engine
    | .left => .left

/-- §2.3.3b Number `x` is there, has the name `n`, and no later variable has it. -/
def Ctx.isLocal (c : Ctx) (x : Local) (n : NameId) : Bool :=
  (c.locals[x]?).any (·.1 == n) && (c.locals.drop (x + 1)).all (·.1 != n)

/-- §2.3.5a2 §2.3.4 §2.4.1c What `Outer.C` means is `means`, and each part of it may be used from here. -/
def Ctx.isPath (c : Ctx) (rule : String) (loc : At) (path : Path) (means : TypeName) : List Breach :=
  match path with
  | [] => c.need rule loc false
  | first :: rest =>
    let isValue := c.locals.any (·.1 == first.id) || !(c.bare first.id matches .none | .type)
    match c.P.typeNamed (c.P.scopes c.cls) first.id with
    | none => c.needUnless (!isValue) rule loc false
    | some t => c.need rule loc (!isValue) ++ c.isType false rule first.loc (some t) t.means ++ behind t.means rest
where
  /-- §2.3.4 -/
  behind (before : TypeName) : Path → List Breach
    | [] => c.need rule loc (before == means)
    | n :: ns => match c.P.typeIn before n.id with
      | none => c.needUnless (c.P.typeBeyond before n.id) rule loc false
      | some t => c.isType false rule n.loc (some t) t.means ++ behind t.means ns

/-- §2.3.4 Whether the slice does not know the type that a path means. -/
def Ctx.pathBeyond (c : Ctx) (path : Path) : Bool :=
  match path with
  | [] => false
  | first :: rest =>
    let isValue := c.locals.any (·.1 == first.id) || !(c.bare first.id matches .none | .type)
    !isValue && match c.P.typeNamed (c.P.scopes c.cls) first.id with
      | none => !presetNames.contains (c.P.text first.id)
      | some t => behind t.means rest
where
  /-- §2.3.4 -/
  behind (before : TypeName) : Path → Bool
    | [] => false
    | n :: ns => match c.P.typeIn before n.id with
      | none => c.P.typeBeyond before n.id
      | some t => behind t.means ns

/-- §2.3.5a §2.3.5a2 The class of a script that a path means, if it means one. `Ctx.isPath` says whether it may. -/
def Program.classNamed (p : Program) (scopes : List Class) (path : Path) : Option DeclId :=
  match path with
  | [] => none
  | first :: rest =>
    let behind (before : Option TypeName) (n : Name) : Option TypeName :=
      (before.bind (p.typeIn · n.id)).map (·.means)
    match rest.foldl behind ((p.typeNamed scopes first.id).map (·.means)) with
    | some (.cls (.script d)) => some d
    | _ => none

/-- §3.5.5.2 -/
def Program.property? (p : Program) (of : Ty) (name : NameId) : Option Ty :=
  match of with
  | .cls c [] => (p.native c).bind fun n =>
    (engineProperties.find? fun (o, x, _) => x == p.text name && (engineChain engineClasses.length n).contains o).map
      fun (_, _, b) => .builtin b
  | _ => none

/-- §2.3.3a §3.5.3 §3.5.3b §3.5.3c A bare call of such a name means the preset function: those of the spec and of the engine. -/
def isPreset (name : String) : Bool :=
  engineHas "functions" name || ["len", "char", "ord", "print_debug", "print_stack", "get_stack", "is_instance_of",
    "range", "preload", "load", "assert"].contains name

/-! ## What the slice has no rule for: values and calls -/

/-- §2.3.3b §2.3.5a2 Whether a bare name that stands for a value can be one that the slice does not have: nothing declares it, or it is a type, a function or a
member of the engine. -/
def Ctx.valueBeyond (c : Ctx) (name : NameId) : Bool :=
  !c.locals.any (·.1 == name) && match c.bare name with
    | .none => !(c.find (c.P.supers c.cls) name matches .member ..)   -- §2.3.4: there it is, and has no object here.
    | .type | .member _ (.func _) => true
    | .engine => (c.P.property? (.cls (.script c.cls.id) []) name).isNone
    | .member .. | .left => false

/-- §2.3.3a §2.3.3b The same for a bare name that is called. A class or a struct is never called with values alone (03 3.1.2a). -/
def Ctx.callBeyond (c : Ctx) (name : NameId) : Bool :=
  !presetNames.contains (c.P.text name) && (isPreset (c.P.text name) || !c.locals.any (·.1 == name) && match c.bare name with
    | .none => !(c.find (c.P.supers c.cls) name matches .member ..)
        && !((c.P.typeNamed (c.P.scopes c.cls) name).any fun t => t.means matches .cls _ | .struct_ _)
    | .engine => true
    | .type | .member .. | .left => false)

/-- §2.3.4 §3.5.2.2 §3.5.5.2 Whether `e.name`, with an `e` of the type `t`, can be a member that the slice does not have. -/
def Program.memberBeyond (p : Program) (t : Ty) (name : NameId) (called : Bool) : Bool :=
  let n := p.text name
  match t with
  | .cls (.script d) [] => n == "new" || p.isBeyond d
      || (p.class? d).any fun k => p.engineMember k name && (called || (p.property? t name).isNone)
  | .cls (.engine c) [] => (engineChain engineClasses.length (p.text c)).any fun e => (engineClasses.lookup e).isNone || engineHas s!"members:{e}" n
  | .array _ | .builtin .bareArray => !called || !containerMethods.contains n
  | .dict .. | .builtin .bareDict => if called then !containerMethods.contains n else engineHas "methods:Dictionary" n
  | .builtin b => match b with
    | .bool | .int | .float => false
    | _ => (elementOf t).isNone || !called || !containerMethods.contains n
  | .struct_ .. => called   -- §2.1.2.3
  | .variant | .void => false   -- §3.5.1
  | _ => true

/-- §2.3.5a2 §2.3.5b §2.3.5d The same for a member that is named without an object. -/
def Ctx.ownerBeyond (c : Ctx) (m : Member) (called : Bool) : Owner → Bool
  | .bare => if called then c.callBeyond m.name else c.valueBeyond m.name
  | .named path => match c.P.classNamed (c.P.scopes c.cls) path with
    | some d => inClass d
    | none => c.pathBeyond path || !(named path matches none | some (.struct_ _))
  | .through e => match e.ty with
    | .cls (.script d) [] => inClass d
    | _ => false
where
  /-- §2.3.4 A member of a class, or a function of it that is no call. -/
  inClass (d : DeclId) : Bool := c.P.memberBeyond (.cls (.script d) []) m.name called || (!called && (c.on d m.name matches .member _ (.func _)))
  /-- §2.3.4 What a path means that means no class of a script. -/
  named : Path → Option TypeName
    | [] => none
    | first :: rest => rest.foldl (fun before n => (before.bind (c.P.typeIn · n.id)).map (·.means)) ((c.P.typeNamed (c.P.scopes c.cls) first.id).map (·.means))

/-- §2.6.3.3b The same for a call. -/
def Ctx.calleeBeyond (c : Ctx) : Callee → Bool
  | .static _ by_ m => c.ownerBeyond m true by_
  | .method _ e m => match e with
    | .here _ => c.callBeyond m.name
    | _ => match e.ty with
      | .cls (.script d) [] => c.P.memberBeyond (.cls (.script d) []) m.name true
      | _ => false
  | .super _ _ m => c.P.isBeyond c.cls.id || c.P.engineMember c.cls m.name

/-- §3.5.2.2d §3.3.2b Whether a call makes a packed array of a literal, which the slice has a tree for. -/
def Ctx.isPacked (c : Ctx) (f : Callee) (args : List Into) : Bool :=
  match f, args with
  | .static _ .bare m, [.mk (.array ..) _ _] => (packedNames.lookup (c.P.text m.name)).isSome
  | _, _ => false

/-- §2.3.3b §3.5.5.2 §4.5.1a The same for what is read or written. -/
def Ctx.slotBeyond (c : Ctx) : Slot → Bool
  | .member _ e m => match e with
    | .here _ => c.valueBeyond m.name
    | _ => match e.ty with
      | .cls (.script d) [] => c.P.memberBeyond e.ty m.name false || (c.on d m.name matches .member _ (.func _))
      | _ => false
  | .static _ by_ m => c.ownerBeyond m false by_
  | .prop _ e name => !(e matches .here _) && c.P.memberBeyond e.ty name false
  | .item _ e _ => e.ty.isText || (e.ty matches .cls ..)
  | .local .. | .entry .. | .key .. => false

/-- §5.1.2.2d2 The statements that run whatever happens. -/
def reached (f : Func) : List Stmt := f.body.takeWhile fun | .ret .. => false | _ => true

/-- §5.1.2.2d1 §5.1.2.2d2 §3.6.1a The variables that `C.new(...)` has to be given: without a first value, a default or an assignment in an
`_init` that runs. -/
def Program.required (P : Program) (H : Hier) (c : Class) : List Member :=
  let supers := P.supers c
  let inits := supers.filterMap fun d => (d.funcs.find? (P.text ·.head.name == "_init")).map (d, ·)
  let given := (running inits).flatMap fun f => (reached f).filterMap fun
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
      let calls := (reached f).any fun | .expr _ (.call _ (.super _ _ m) ..) => P.text m.name == "_init" | _ => false
      f :: if calls then running rest else []

/-! ## Expressions -/

/-- §4.1.3.1a -/
def Expr.loc : Expr → At
  | .lit l .. | .self l _ | .const l .. | .field l .. | .array l .. | .dict l .. | .unary l .. | .binary l ..
  | .logic l .. | .call l .. | .await l .. | .method l .. | .change l .. | .new l .. | .make l .. | .print l .. | .text l ..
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

/-- §3.2.1h §3.2.1h1 §3.2.3 §3.2.3.1 §3.2.3.2 §3.2.3.3 §3.2.3.3a §3.2.3.3b §3.2.3.3c §3.2.3.6 The type `t` of a literal, where `want` is asked for or nothing is. -/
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

/-- §3.2.1h A new array or dictionary, which is built for what is asked. -/
def Into.isNew : Into → Bool
  | .mk (.array ..) _ _ | .mk (.dict ..) _ _ => true
  | _ => false

/-- §3.2.1g1 -/
def Into.isNone : Into → Bool
  | .mk (.lit _ .none _) _ _ | .mk (.lit _ .null _) _ _ => true
  | _ => false

/-- §2.3.4 The member that a slot is, if it is one. -/
def Slot.member? : Slot → Option Member
  | .member _ _ m | .static _ _ m => some m
  | .local .. | .prop .. | .item .. | .entry .. | .key .. => none

/-- §3.1.1 -/
def Into.kind : Into → ConvKind
  | .mk _ k _ => k

/-- §3.5.1a §3.5.1e2 §3.5.1e5 Whether the slice has no rule for an operator with these operands: `in`, a format, and a comparison with `None`. -/
def operatorBeyond (op : BinaryOp) (l r : Into) : Bool :=
  match op with
  | .in_ | .notIn => true
  | .modulo => !l.isNew && !l.isNone && l.from_.isText
  | .equal | .notEqual => l.isNone || r.isNone
  | _ => false

/-- §3.5.1e3 -/
def isOrder : BinaryOp → Bool
  | .less | .lessEqual | .greater | .greaterEqual => true
  | _ => false

/-- §3.5.1 The clause that says which operand an operator takes. -/
def unaryRule : UnaryOp → String
  | .negate | .plus => §"3.5.1a"
  | .bitNot => §"3.5.1c"
  | .not => §"3.5.1d"

/-- §3.5.1 The clause that says which operands an operator takes. -/
def operandsRule : BinaryOp → String
  | .equal | .notEqual => §"3.5.1e2"
  | .less | .lessEqual | .greater | .greaterEqual => §"3.5.1e3"
  | .bitAnd | .bitOr | .bitXor | .shiftLeft | .shiftRight => §"3.5.1c"
  | .and | .or => §"3.5.1d"
  | _ => §"3.5.1a"

/-- §3.5.1e2 Whether an expression compares something with `None`, behind which its type can be another one (03 3.7.1.2a). -/
def Expr.tests : Expr → Bool
  | .binary _ op l r _ => (op == .equal || op == .notEqual) && (l.isNone || r.isNone)
  | .logic _ _ l r => l.tests || r.tests
  | .unary _ .not (.mk e _ _) _ => e.tests
  | _ => false

/-- §3.5.2.2 The arguments of a method, as many as it takes. -/
def Method.fits (H : Hier) (m : Method) (args : List Into) : Bool :=
  m.takes.length ≤ args.length && args.length ≤ m.takes.length + m.more.length
    && ((m.takes ++ m.more).zip args).all fun (t, a) => t.accepts H a.kind a.to

mutual

/-- §3.2.1 `want` is the type that the place asks for, `none` where it asks for none. -/
def Expr.check (c : Ctx) (want : Option Ty) : Expr → List Breach
  | .lit loc v t => match v with
    -- What goes below zero has a minus of its own, and no way to write a number goes past `2^63 - 1`.
    | .int n => c.need §"1.3.2c" loc (t = .builtin .int && 0 ≤ n)
    | .twoTo63 => c.need §"1.3.2c" loc false
    | .float _ => c.need §"1.3.2d" loc (t = .builtin .float)
    | .bool _ => c.need §"1.3.2a" loc (t = .builtin .bool)
    | .string _ => c.need §"1.3.2e" loc (t = .builtin .string)
    | .stringName _ => c.need §"1.3.2e" loc (t = .builtin .stringName)
    | .nodePath _ => c.need §"1.3.2e" loc (t = .builtin .nodePath)
    | .none | .null => c.need §"3.2.1g1" loc (want == some t && (t == .variant || t.peel.1 != 0))
  | .here t => c.need §"2.3.3b" (.name 0) (c.self && t == .cls (.script c.cls.id) [])
  | .self loc t => c.need §"2.3.3b" loc (c.self && t == .cls (.script c.cls.id) [])
  | .read s t => s.check c true ++ c.needUnless (c.slotBeyond s) §"2.2.3" s.loc (s.ty c == some t || s.member?.any c.isLeft)
  | .const loc by_ m t => by_.check c loc m false ++ match (c.P.class? m.of).bind (·.member? m.name) with
    | some (.const v) => c.need §"2.2.3" loc (v.ty == t)
    | _ => c.need §"2.2.3" loc (c.isLeft m)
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
    -- §1.3.2c: `2^63` is a number only right behind a minus.
    (match op, e with
      | .negate, .mk (.lit l .twoTo63 u) kind _ => c.need §"1.3.2c" l (u == .builtin .int && kind == .same)
      | _, _ => e.check c)
      ++ c.need (unaryRule op) loc (ok && e.to == e.from_ && t == e.from_)
  | .binary loc op l r t => if operatorBeyond op l r then l.checkLoose c ++ r.checkLoose c ++ c.leftOut loc else
    -- §3.5.1e2: `None` has no order, whatever it stands beside.
    if isOrder op && (l.isNone || r.isNone) then l.checkLoose c ++ r.checkLoose c ++ c.need §"3.5.1e2" loc false else
    -- §3.2.1b §3.2.1c: a literal is built for the other side, if that one is none.
    let want (e other : Into) := if e.isNew && !other.isNew then some other.from_.peel.2 else none
    l.checkFor c (want l r) ++ r.checkFor c (want r l)
      ++ c.need (operandsRule op) loc (row c.H op l.from_ r.from_ == some (l.to, r.to, t))
  | .logic loc _ l r =>
    l.check c none ++ (if l.tests then c.leftOut loc else r.check c none) ++ c.need §"3.5.1d" loc (l.ty == .builtin .bool && r.ty == .builtin .bool)
  | .call loc f args t => f.check c ++ Into.checkAll c args ++ match (c.P.class? f.func.of).bind (·.member? f.func.name) with
    | some (.func g) => c.need §"3.3.1a" loc (Into.areTo (g.params.map (·.ty)) args && t == g.ret)
    | _ => if c.isPacked f args then c.need §"3.3.2b" loc false else if c.calleeBeyond f then [] else c.need §"3.3.1a" loc (c.isLeft f.func)
  -- Each item is an operand of `==`, and a literal is built for the other side (§3.5.1e1).
  | .method loc (.array at_ items .void) link args t => if items.any (·.isNone) || (args.head?).any (·.isNone) then c.leftOut at_ else
    let known := (items.filter (!·.isNew)).map (·.from_.peel.2)
    let x := args.head?
    let want := x.bind fun x => if x.isNew then none else some x.from_.peel.2
    Into.checkItems c want items ++ (match args with
      | [] => []
      | x :: more => x.checkFor c (if x.isNew then known.head? else none) ++ Into.checkAll c more)
      ++ c.need §"3.2.4h" at_ (itemwise.contains (c.P.text link.id) && items.all (·.kind == .same) && x.any fun x =>
        x.kind == .same && (!x.isNew || known.all (some · == known.head?)) && items.all fun e => Types.eqable c.H [] {} {} x.from_ e.from_)
      ++ c.need §"3.5.2.2" loc ((methodOf c.H (.array .variant) (c.P.text link.id) args.length).any fun m =>
        t == m.gives && args.length ≤ 1 + m.more.length && (m.more.zip args.tail).all fun (p, a) => p.accepts c.H a.kind a.to)
  | .await loc _ args _ => Into.checkAll c args ++ c.leftOut loc
  | .method loc e link args t => e.check c none ++ c.need §"3.2.4h" loc (!(itemwise.contains (c.P.text link.id) && e matches .array ..)) ++
    match methodOf c.H e.ty (c.P.text link.id) args.length with
    | some m => Into.checkFits c (m.takes ++ m.more) args ++ c.need §"3.5.2.2" loc (m.fits c.H args && t == m.gives)
        ++ c.need §"3.5.5.1" loc (!(m.changes && e.fromConst)) ++ c.need §"4.3.2.3b" loc (!(m.changes && e.isCopy))
    -- A bare name has a tree of its own (`Callee.method`).
    | none => c.needUnless (!(e matches .here _) && c.P.memberBeyond e.ty link.id true) §"3.5.2.2" loc false
  | .change loc p link args t => p.check c true ++
    match methodOf c.H p.ty (c.P.text link.id) args.length with
    | some m => Into.checkFits c (m.takes ++ m.more) args ++ c.need §"3.5.2.2" loc (m.fits c.H args && t == m.gives && m.changes)
        ++ c.need §"4.3.2.3b" loc (match p with | .mk (.prop ..) _ [] => true | _ => false)
    | none => c.need §"3.5.2.2" loc false
  | .new loc path link of args config t => Into.checkAll c args ++ Named.checkAll c config
      ++ if c.pathBeyond path then c.leftOut loc else c.isPath §"2.3.5a2" loc path (.cls of) ++ c.need §"2.3.5a2" loc (c.P.text link.id == "new" && t == .cls of [])
      ++ match of with
        | .engine _ => c.needUnless (!config.isEmpty) §"5.1.2.2b1" loc (args.isEmpty && config.isEmpty)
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
            ++ c.needUnless (configured.any fun x => vars.all (·.1.name != x) && c.P.memberBeyond (.cls of []) x false) §"5.1.2.2c" loc (configured.Nodup && Named.all (fun x to => vars.any fun (m, v) =>
                m.name == x && v.ty == to && c.sees m.of v.head.pub) config)
            ++ c.need §"5.1.2.2d2a" loc ((c.P.required c.H k).all fun m => configured.contains m.name)
  | .make loc path d fields t => Named.checkAll c fields
      ++ if c.pathBeyond path then c.leftOut loc else c.isPath §"2.3.5a2" loc path (.struct_ d) ++ c.need §"2.3.5a2" loc (t == .struct_ d [])
      ++ c.need §"2.3.3a" loc (match path with | [name] => !isPreset (c.P.text name.id) | _ => true)
      ++ c.need §"2.1.2.4" loc (Types.finite c.H (fun _ => false) t)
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
  -- §3.1.2d: each item goes into the new array, whose items the type `t` has.
  | .packed loc callee items t => items.check c (some t) ++ match packedNames.lookup (c.P.text callee.id), items with
      | some b, .array .. => c.isPath §"2.3.5a2" loc [callee] (.builtin b)
          ++ c.need §"3.3.2b" loc (items.ty == t && t == .builtin b)
      | _, _ => c.need §"3.3.2b" loc false

/-- §3.5.3b -/
def Expr.types : List Expr → List Ty
  | [] => []
  | e :: es => e.ty :: Expr.types es

/-- §3.5.3b What `print` shows has no type asked for it, and has a value. -/
def Expr.checkAll (c : Ctx) : List Expr → List Breach
  | [] => []
  | e :: es => e.check c none ++ c.need §"3.5.3b" e.loc (e.ty != .void) ++ Expr.checkAll c es

/-- §3.1.1 §3.2.1i §2.6.2 §2.6.2.2 §2.6.2.2a §2.6.2.3 §2.6.2.3a §2.6.2.3b §2.6.2.3d The conversion is there and is the one that `s ⇒ t` says: `Types.conv`, of
which the slice needs the classes and their bases, `T?`, and containers that are the same or nothing. -/
def Into.check (c : Ctx) : Into → List Breach
  | .mk e kind t => e.check c (some t) ++ c.need §"3.1.1" e.loc (Types.conv c.H [] {} e.ty t == some kind)

/-- §3.2.1b §3.2.1c §3.5.1e1 An operand, for which `want` is asked or nothing is. -/
def Into.checkFor (c : Ctx) (want : Option Ty) : Into → List Breach
  | .mk e kind t => e.check c want ++ c.need §"3.1.1" e.loc (Types.conv c.H [] {} e.ty t == some kind)

/-- §3.2.1 An operand of an operator that the slice has no rule for. What is built for its place is not looked at, as nothing says for which. -/
def Into.checkLoose (c : Ctx) : Into → List Breach
  | .mk (.array ..) _ _ | .mk (.dict ..) _ _ | .mk (.lit _ .none _) _ _ | .mk (.lit _ .null _) _ _ => []
  | .mk e _ _ => e.check c none

/-- §3.5.2.2 The arguments of a method. A literal that is looked for is built for the items (§3.2.4b), and one whose
items are taken for itself. -/
def Into.checkFits (c : Ctx) : List Takes → List Into → List Breach
  | t :: ts, e :: es =>
    (match t with
      | .to _ => e.check c
      | .equal t => e.checkFor c (if e.isNew then some t.peel.2 else if e.isNone then some t else none)
      | .items t => e.checkFor c (if e.isNew then some (.array t) else none)
      | .entries k v => e.checkFor c (if e.isNew then some (.dict k v) else none)) ++ Into.checkFits c ts es
  | [], e :: es => e.check c ++ Into.checkFits c [] es
  | _, [] => []

/-- §3.2.4h §3.2.1e Items that are compared one by one, with `want` for those that are built for the other side. -/
def Into.checkItems (c : Ctx) (want : Option Ty) : List Into → List Breach
  | [] => []
  | e :: es => e.checkFor c (if e.isNew then want else none) ++ Into.checkItems c want es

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

/-- §1.4.2b §3.2.1h1 -/
def Entry.checkAll (c : Ctx) : List Entry → List Breach
  | [] => []
  | .pair _ k v :: es => k.check c ++ v.check c ++ Entry.checkAll c es
  | .named loc _ kind to v :: es => v.check c
      ++ c.need §"3.2.1h1" loc (Types.conv c.H [] {} (.builtin .string) to == some kind) ++ Entry.checkAll c es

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
  | .bare => c.found loc m (c.bare m.name) true (c.ownerBeyond m called .bare)
      ++ c.needUnless (c.ownerBeyond m called .bare) §"2.3.3a" loc (!(called && isPreset (c.P.text m.name)))
  | .named path => match c.P.classNamed (c.P.scopes c.cls) path with
    | some d => c.isPath §"2.3.5a2" loc path (.cls (.script d)) ++ c.found loc m (c.on d m.name) true (c.ownerBeyond m called (.named path))
    | none => c.needUnless (c.ownerBeyond m called (.named path)) §"2.3.5a2" loc false
  | .through e => e.check c none ++ match e.ty with
    | .cls (.script d) [] => c.found loc m (c.on d m.name) true (c.ownerBeyond m called (.through e))
    | _ => c.need §"2.3.5d" loc false

/-- §2.6.3.2e A bare name of a static method in another one, where a class below this one declares it again: it could mean either. The first
values of static variables and `_static_init` run for this class alone. -/
def Ctx.oneMeaning (c : Ctx) (loc : At) (m : Member) : List Breach :=
  let inStatic := !c.self && c.func.any (c.P.text · != "_static_init")
  if !inStatic || (c.P.supers c.cls).all (·.id != m.of) then [] else
  let below := c.P.classes.filter fun k => k.id != c.cls.id && (c.P.supers k).any (·.id == c.cls.id)
  (if below.any fun k => c.left.any fun (o, x, _) => o == k.id && x == c.P.text m.name then c.leftOut loc else [])
    ++ c.need §"2.6.3.2e" loc (below.all fun k => (k.func? m.name).isNone)

/-- §2.6.3.2a §2.6.3.2e §2.6.3.3a §2.6.3.3b -/
def Callee.check (c : Ctx) : Callee → List Breach
  | .static loc by_ m => by_.check c loc m true ++ (if by_ matches .bare then c.oneMeaning loc m else [])
  | .method loc e m => e.check c none ++ (match e with
    | .here _ => c.found loc m (c.bare m.name) false (c.callBeyond m.name) ++ c.needUnless (c.callBeyond m.name) §"2.3.3a" loc (!(isPreset (c.P.text m.name)))
    | _ => match e.ty with
      | .cls (.script d) [] => c.found loc m (c.on d m.name) false (c.P.memberBeyond (.cls (.script d) []) m.name true)
      | _ => c.need §"2.3.4" loc false)
      ++ c.need §"2.2.2b" loc (c.P.text m.name != "_init")
  | .super loc link m =>
    let name := if link.isSome then some m.name else c.func
    let found := c.find (c.P.supers c.cls).tail m.name
    let onClass := match found with | .member _ what => what.onClass | _ => false
    c.need §"2.6.3.3a" loc (!c.inStruct && name == some m.name && (c.P.text m.name != "_init" || c.self && c.func.isSome))
      ++ c.need §"2.6.3.3b" loc (c.self || onClass) ++ c.found loc m found onClass (c.P.isBeyond c.cls.id || c.P.engineMember c.cls m.name)

/-- §2.3.4 §2.4.1a What a lookup found is the member, may be used from here, and is or is not one `onClass`. `beyond`: whether it can be something that the
slice does not have where nothing was found. -/
def Ctx.found (c : Ctx) (loc : At) (m : Member) (found : Found) (onClass beyond : Bool) : List Breach :=
  match found with
  | .left => c.leftOut loc
  | .none | .type | .engine => c.needUnless beyond §"2.3.3b" loc false
  | .member of what => c.need §"2.3.4" loc (of == m.of && what.onClass == onClass)
      ++ c.need §"2.4.1a" loc (c.sees of (c.isPub of what))

/-- §2.3.3b §3.7.1.1 §4.5.1a §3.5.2.2b `reads`: the value in the slot is read. -/
def Slot.check (c : Ctx) (reads : Bool) : Slot → List Breach
  | .local loc x n =>
    c.need §"2.3.3b" loc (c.isLocal x n) ++ c.need §"3.7.1.1" loc (!reads || (c.locals[x]?).any (·.2.2))
  | .member loc e m => e.check c none ++ match e with
    | .here _ => c.found loc m (c.bare m.name) false (c.valueBeyond m.name)
    | _ => match e.ty with
      | .cls (.script d) [] => c.found loc m (c.on d m.name) false (c.P.memberBeyond e.ty m.name false)
      | _ => c.need §"2.3.4" loc false
  | .static loc by_ m => by_.check c loc m false
  | .prop loc e name => e.check c none ++ c.needUnless (c.slotBeyond (.prop loc e name)) §"3.5.5.2" loc ((c.P.property? e.ty name).isSome)
      ++ match e with
        | .here _ => c.need §"2.3.3b" loc (!c.locals.any (·.1 == name) && c.bare name matches .engine)
        | _ => []   -- Any other object says by its type alone what it has.
  | .item loc e i => e.check c none ++ i.check c
      ++ c.needUnless (c.slotBeyond (.item loc e i)) §"4.5.1a" loc (i.to == .builtin .int && (elementOf e.ty).isSome)
  | .entry loc e k => e.check c none ++ k.check c
      ++ c.need §"3.5.2.2b" loc ((entryOf e.ty).any (·.1 == k.to))
  | .key loc e name kind to => e.check c none
      ++ c.need §"3.5.2.2b" loc ((entryOf e.ty).any (·.1 == to) && !engineHas "methods:Dictionary" (c.P.text name)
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
  | .mk root t steps => root.check c (reads || !steps.isEmpty)
      ++ c.needUnless (c.slotBeyond root) §"2.2.3" root.loc (root.ty c == some t || root.member?.any c.isLeft)
      ++ (match root with
        | .item loc e _ | .entry loc e _ | .key loc e .. =>
          c.need §"3.5.5.1" loc (!e.fromConst) ++ c.need §"4.3.2.3b" loc (!e.isCopy)
        | .local .. | .member .. | .static .. | .prop .. => [])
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

end

/-! ## Statements -/

/-- §3.2.2a §3.2.1a §2.2.3 A first value or `return`, for a type that is written or taken from it. -/
def Ctx.first (c : Ctx) (typed : Bool) (ty : Ty) : Into → List Breach
  | .mk e kind to =>
    c.need §"3.2.2a" e.loc (to == ty && ty != .void)
      ++ if typed then Into.check c (.mk e kind to) else e.check c none ++ c.need §"3.2.2a" e.loc (kind == .same && e.ty == ty)

/-- §3.7.1.1 §3.2.1d The breaches of a statement, and what the next one sees. -/
def Stmt.check (c : Ctx) : Stmt → List Breach × Ctx
  | .var loc x n type t init =>
    (c.typed type t ++ (init.map (c.first type.isSome t)).toList.flatten
        ++ c.need §"3.2.2a" loc (type.isSome || init.isSome) ++ c.need §"2.6.1a" loc (t != .void)
        ++ c.need §"2.3.2" loc (x == c.locals.length && !c.locals.any (·.1 == n)),
      { c with locals := c.locals ++ [(n, t, init.isSome || Types.has c.H [] .default t)] })
  | .assign loc p e =>
    (p.check c false ++ e.check c ++ c.need §"3.2.1a" loc (e.to == p.ty), match p with
      | .mk (.local _ x _) _ [] => { c with locals := c.locals.modify x fun (n, t, _) => (n, t, true) }
      | _ => c)   -- §3.7.1.1: a part of a variable does not give it a value.
  | .update loc op p leftKind left right result back =>
    -- §3.2.1d: the right side is built for what the operator takes beside the left one.
    (p.check c true ++ if op == .modulo && p.ty.isText then right.checkLoose c ++ c.leftOut loc else right.check c
      ++ c.need §"3.5.5.3" loc (row c.H op p.ty right.from_ == some (left, right.to, result)
        && Types.conv c.H [] {} p.ty left == some leftKind && Types.conv c.H [] {} result p.ty == some back), c)
  | .expr _ e => (e.check c none, c)
  | .ret loc none => (c.need §"3.2.2f" loc (c.ret == .void), c)
  | .ret loc (some e) => (if c.ret == .void then
      -- What gives nothing can stand there where it is said that the function gives nothing.
      match e with | .mk e kind to => e.check c none
          ++ if e.ty == .void then c.need §"3.1.1" e.loc (c.said && kind == .same && to == .void) else c.need §"3.2.2f" loc false
    else e.check c ++ c.need §"3.2.1a" loc (e.to == c.ret), c)
  | .loop loc .. => (c.leftOut loc, c)
  | .pass _ => ([], c)

/-- §3.7.1.1 §3.7.1.5b What stands behind a `return` is checked as any other statement. -/
def checkBody (c : Ctx) : List Stmt → List Breach
  | [] => []
  | s :: rest => (s.check c).1 ++ checkBody (s.check c).2 rest

/-! ## What a piece of code uses, in the order in which it does (§4.1.1) -/

/-- §5.1.1 §3.2.2g -/
inductive Use where
  /-- `own`: the slot of the object itself or a static one, and not that of any object. -/
  | read (loc : At) (m : Member) (own : Bool)
  | write (m : Member)
  | const (m : Member)
  | field (struct_ : DeclId) (name : NameId)
  /-- §5.1.1 Code of the program may run here. -/
  | call

mutual

/-- §4.1.1.1 -/
def Expr.uses : Expr → List Use
  | .lit .. | .here _ | .self .. => []
  | .read s _ => s.uses true
  | .const _ by_ m _ => by_.uses ++ [.const m]
  | .field _ e name _ => e.uses ++ match e.ty with
    | .struct_ d _ => [.field d name]
    | _ => []   -- `Expr.check` refuses it.
  | .array _ es _ => Into.usesAll es
  | .dict _ es _ => Entry.usesAll es
  | .unary _ _ (.mk e _ _) _ => e.uses
  | .binary _ _ (.mk l _ _) (.mk r _ _) _ => l.uses ++ r.uses
  | .logic _ _ l r => l.uses ++ r.uses
  | .call _ f args _ => f.uses ++ Into.usesAll args ++ [.call]
  | .await _ _ args _ => Into.usesAll args ++ [.call]
  | .method _ e _ args _ => e.uses ++ Into.usesAll args ++ [.call]
  | .change _ (.mk s _ _) _ args _ => s.uses true ++ Into.usesAll args ++ [.call]
  | .new _ _ _ _ args config _ => Into.usesAll args ++ Named.usesAll config ++ [.call]
  | .make _ _ _ fields _ => Named.usesAll fields ++ [.call]
  | .print _ _ args | .text _ _ _ args => Expr.usesAll args
  | .packed _ _ e _ => e.uses

/-- §4.1.1.1 -/
def Expr.usesAll : List Expr → List Use
  | [] => []
  | e :: es => e.uses ++ Expr.usesAll es

/-- §4.1.1.1 -/
def Into.usesAll : List Into → List Use
  | [] => []
  | .mk e _ _ :: es => e.uses ++ Into.usesAll es

/-- §4.1.1.1d -/
def Entry.usesAll : List Entry → List Use
  | [] => []
  | .pair _ (.mk k _ _) (.mk v _ _) :: es => k.uses ++ v.uses ++ Entry.usesAll es
  | .named _ _ _ _ (.mk v _ _) :: es => v.uses ++ Entry.usesAll es

/-- §4.1.1.1 -/
def Named.usesAll : List Named → List Use
  | [] => []
  | .mk _ _ (.mk v _ _) :: es => v.uses ++ Named.usesAll es

/-- §4.1.1.1c -/
def Owner.uses : Owner → List Use
  | .bare | .named _ => []
  | .through e => e.uses

/-- §4.1.1.1 -/
def Callee.uses : Callee → List Use
  | .static _ by_ _ => by_.uses
  | .method _ e _ => e.uses
  | .super .. => []

/-- §4.3.2.2a What the way to a slot uses, and the slot itself where it is read. -/
def Slot.uses (reads : Bool) : Slot → List Use
  | .local .. => []
  | .member loc e m => match e with
    | .here _ | .self .. => if reads then [.read loc m true] else []
    | e => e.uses ++ if reads then [.read loc m false] else []
  | .static loc by_ m => by_.uses ++ if reads then [.read loc m true] else []
  | .prop _ e _ | .key _ e .. => e.uses
  | .item _ e (.mk i _ _) | .entry _ e (.mk i _ _) => e.uses ++ i.uses

end

/-- §5.1.1 The slot itself, where it is written. That of another object counts as well: a derived class can call
`super(self)`, so what a parameter names can be the object that is being made. -/
def Slot.written : Slot → List Use
  | .member _ _ m | .static _ _ m => [.write m]
  | .local .. | .prop .. | .item .. | .entry .. | .key .. => []

/-- §4.3.2.1 §4.3.2.2 -/
def Stmt.uses : Stmt → List Use
  | .var _ _ _ _ _ (some (.mk e _ _)) | .expr _ e | .ret _ (some (.mk e _ _)) => e.uses
  -- `Stmt.check` refuses a loop.
  | .var _ _ _ _ _ none | .ret _ none | .loop .. | .pass _ => []
  | .assign _ (.mk s _ steps) (.mk e _ _) => e.uses ++ s.uses (!steps.isEmpty) ++ indexes steps ++ s.written
  | .update _ _ (.mk s _ steps) _ _ (.mk e _ _) _ _ => e.uses ++ s.uses true ++ indexes steps ++ s.written
where
  /-- §4.3.2.2c -/
  indexes : List Step → List Use
    | [] => []
    | .field .. :: ss => indexes ss
    | .index _ (.mk i _ _) _ :: ss => i.uses ++ indexes ss

/-- §5.1.1 The reads of a slot among `own` that is certain to be empty: nothing before it has written the slot, and no code of
the program has run that could have. Gives also what is certain and possible behind it. -/
def early (own : List Member) : List Member × Bool → List Use → List At × (List Member × Bool)
  | state, [] => ([], state)
  | (full, open_), use :: rest =>
    let (now, state) : List At × (List Member × Bool) := match use with
      | .read loc m true => (if own.contains m && !full.contains m && !open_ then [loc] else [], (full, open_))
      -- Which object another way leads to is not certain.
      | .read _ _ false => ([], (full, open_))
      | .write m => ([], (m :: full, open_))
      | .call => ([], (full, true))
      | .const _ | .field .. => ([], (full, open_))
    let (later, state) := early own state rest
    (now ++ later, state)

/-- §3.2.2g §3.6.3.1 What is left of some declarations when each goes whose own uses are all gone. Something is left
exactly where some of them only depend on one another. -/
def circular {α : Type} [BEq α] : Nat → List (α × List α) → List α
  | 0, rest => rest.map (·.1)
  | n + 1, rest => circular n (rest.filter fun (_, uses) => rest.any fun (x, _) => uses.contains x)

/-! ## Declarations -/

/-- §3.6.3.1 Whether a value is made of constants, and no code of the program runs for it. `defaults`: whether this is so of the fields of
a struct that are not among the given ones. A method that stands here is one of a container (`methodOf`). -/
def Expr.isConstant (defaults : DeclId → List NameId → Bool) : Expr → Bool
  | .lit .. => true
  -- An expression before the name of a constant would be worked out at run time.
  | .const _ by_ _ _ => !(by_ matches .through _)
  | .unary _ _ (.mk e _ _) _ | .packed _ _ e _ | .field _ e _ _ => e.isConstant defaults
  | .binary _ _ (.mk l _ _) (.mk r _ _) _ => l.isConstant defaults && r.isConstant defaults
  | .logic _ _ l r => l.isConstant defaults && r.isConstant defaults
  | .array _ es _ => all es
  | .dict _ es _ => entries es
  | .read s _ => match s with
    | .item _ e (.mk i _ _) | .entry _ e (.mk i _ _) => e.isConstant defaults && i.isConstant defaults
    | .key _ e .. => e.isConstant defaults
    | .local .. | .member .. | .static .. | .prop .. => false
  | .text _ _ _ es => exprs es
  | .method _ e _ args _ => e.isConstant defaults && all args
  | .make _ _ d fields _ => defaults d (Named.names fields) && named fields
  | .here _ | .self .. | .call .. | .await .. | .change .. | .new .. | .print .. => false
where
  /-- §3.6.3.1 -/
  all : List Into → Bool
    | [] => true
    | .mk e _ _ :: es => e.isConstant defaults && all es
  /-- §3.6.3.1 -/
  exprs : List Expr → Bool
    | [] => true
    | e :: es => e.isConstant defaults && exprs es
  /-- §3.6.3.1 -/
  entries : List Entry → Bool
    | [] => true
    | .pair _ (.mk k _ _) (.mk v _ _) :: es => k.isConstant defaults && v.isConstant defaults && entries es
    | .named _ _ _ _ (.mk v _ _) :: es => v.isConstant defaults && entries es
  /-- §3.6.3.1 -/
  named : List Named → Bool
    | [] => true
    | .mk _ _ (.mk e _ _) :: es => e.isConstant defaults && named es

/-- §3.6.3.1 The defaults that are used are constant as well. `n` bounds how many structs make one another. -/
def Program.defaultsAreConstant (p : Program) : Nat → DeclId → List NameId → Bool
  | 0, _, _ => false
  | n + 1, d, given => (p.struct? d).any fun s => s.fields.all fun f =>
    given.contains f.head.name || f.init.all fun (_, .mk e _ _) => e.isConstant (p.defaultsAreConstant n)

/-- §3.6.3.1 -/
def Program.isConstant (p : Program) (e : Expr) : Bool :=
  e.isConstant (p.defaultsAreConstant ((p.structs.map (·.fields.length + 1)).sum + 1))

/-- §2.5g §2.5h §2.2.3b §2.2.3c -/
def Ctx.noted (c : Ctx) (loc : At) (names : List Name) (start : When) (reflects : Bool) : List Breach :=
  let has (s : String) := names.any (c.P.text ·.id == s)
  names.flatMap (fun n => if !annotationNames.contains (c.P.text n.id) then c.leftOut n.loc else
      c.need §"2.5" n.loc ((names.filter (c.P.text ·.id == c.P.text n.id)).length == 1 && (c.P.text n.id != "reflect" || reflects)))
    ++ c.need §"2.2.3b" loc
      (match start with
        | .first => !has "late" && !has "onready"
        | .late => has "late" && !has "onready"
        | .ready => has "onready" && !has "late")

/-- §2.5i §6.3.1 §6.3.1.1 §6.1.1 §6.1.1a §6.1.1c §6.1.1d §6.1.1e §3.6.1 §3.6.1c §3.6.1e What a declaration opens to the host crosses to it: `Types.has`
with `native`. What the values do on their way in and out is not here. -/
def Ctx.crosses (c : Ctx) (h : Head) (types : List Ty) : List Breach :=
  if h.annotations.all (c.P.text ·.id != "reflect") then [] else
  c.need §"2.5i" h.loc (types.all fun t => t == .void || Types.has c.H [] .native t)
    -- The engine keeps this name on every object.
    ++ c.need §"6.3.1a" h.loc (c.P.text h.name != "script")

/-- §2.4.3 What is public names no type that is confined to fewer places than its class `of`. -/
def Ctx.closed (c : Ctx) (pub : Bool) (loc : At) (of : DeclId) (types : List Ty) : List Breach :=
  let n := c.P.classes.length + 1
  c.need §"2.4.3" loc (!pub || (c.P.limits n of).any fun ours =>
    types.all (within fun d => (c.P.limits n d).any fun theirs => theirs.all ours.contains))

/-- §2.2.3 §5.1.1 A variable of an object (`self`) or a class, a constant, or a field. -/
def Ctx.variable (c : Ctx) (v : Var) (self : Bool) : List Breach :=
  c.typed v.type v.ty ++ c.need §"2.6.1a" v.head.loc (v.ty != .void && Types.wfTy c.H [] v.ty)
    -- A value that the type has by itself is made as any other one.
    ++ c.need §"3.6.2" v.head.loc (v.init.isSome || !Types.has c.H [] .default v.ty || Types.finite c.H (fun _ => false) v.ty)
    ++ c.need §"3.2.2a" v.head.loc (v.type.isSome || v.init.isSome)
    ++ (v.init.map fun (root, e) => { c with root, self }.first v.type.isSome v.ty e).toList.flatten
    ++ c.need §"2.2.3b" v.head.loc (v.start != .late || v.init.isNone)
    ++ c.needUnless (c.P.isBeyond c.cls.id) §"2.2.3c" v.head.loc (v.start != .ready || (v.init.isSome && self
      && ((c.P.native (.script c.cls.id)).any fun n => (engineChain engineClasses.length n).contains "Node")))

/-- §2.6.3.2a §3.2.2c §3.2.2d The function of a base that one overrides. -/
def Ctx.overridden (c : Ctx) (f : Func) : Found := c.find (c.P.supers c.cls).tail f.head.name

/-- §2.6.3.2a §6.3.2.1c Whether the engine calls a function of this name, or can do so, by itself. What it takes and gives, and when it runs, the slice does not have. -/
def Ctx.engineCalls (c : Ctx) (name : String) : Bool :=
  callbacks.contains name || (c.P.native (.script c.cls.id)).any fun n => (engineChain engineClasses.length n).any fun e => engineHas s!"virtuals:{e}" name

/-- §2.2.2b §2.3.2 §2.6.3.2a §2.6.3.2d §2.6.3.1 §2.6.3.1b §2.6.3.1c §3.1.1 §3.2.2b §3.2.2c §3.2.2d §3.2.2f A signature replaces another one as `Types.replaces` has it.
No parameter of the slice can be left out. -/
def Ctx.function (c : Ctx) (f : Func) : List Breach :=
  let name := c.P.text f.head.name
  let init := name == "_init" || name == "_static_init"
  let found := if init then .none else c.overridden f
  let above := match found with
    | .member _ (.func g) => some g
    | _ => none
  -- §2.2.2a: whatever else has this name in a base is refused with the class (`Ctx.isNew`).
  let beyond := c.engineCalls name || c.P.isBeyond c.cls.id
  (if found matches .left then c.leftOut f.head.loc else []) ++ (if c.engineCalls name then c.leftOut f.head.loc else []) ++
  f.params.flatMap (fun p => c.typed p.type p.ty ++ c.need §"2.6.1a" p.loc (p.ty != .void))
    ++ c.needUnless beyond §"3.2.2c" f.head.loc ((f.params.zipIdx.all fun (p, i) => p.type.isSome ||
        (above.bind (·.params[i]?)).map (·.ty) == some p.ty))
    ++ c.need §"2.3.2" f.head.loc (f.params.map (·.name)).Nodup
    ++ c.typed f.type f.ret
    -- §3.2.2d sets the default: `void` is what the text says of a method that overrides none.
    ++ c.needUnless beyond §"3.2.2d" f.head.loc (f.type.isSome || f.ret == ((above.map (·.ret)).getD .void))
    ++ c.need §"2.2.2b" f.head.loc (match name with
        | "_init" => !f.static && f.ret == .void
        | "_static_init" => f.static && f.ret == .void && f.params.isEmpty
        | "new" => false
        | _ => true)
    ++ (match above with
      | some g =>
        let sig (h : Func) : Types.MethodSig := { sig := { async := false, req := h.params.map (·.ty), opt := [], rest := none, ret := h.ret } }
        c.need §"2.6.3.2a" f.head.loc (f.static == g.static) ++ c.need §"2.6.3.2d" f.head.loc (Types.replaces c.H [] (sig f) (sig g))
      | none => [])
    ++ c.crosses f.head (f.ret :: f.params.map (·.ty))
    ++ checkBody { c with root := f.root, self := !f.static, ret := f.ret, func := some f.head.name, said := f.type.isSome || above.isSome
                          locals := f.params.map fun p => (p.name, p.ty, true) } f.body
    ++ c.need §"3.2.2f" f.head.loc (f.ret == .void || f.body.any fun | .ret .. => true | _ => false)

/-- §1.4.1 Each list has the order of the text, on which the first values depend. -/
def Ctx.inOrder (c : Ctx) : List At → List Breach
  | a :: b :: rest => c.need §"1.4.1" b (placed 0 a < placed 0 b) ++ c.inOrder (b :: rest)
  | _ => []

/-- §2.2.1 §2.1.1.4 All that a class declares by a name, but for its functions. -/
def Program.nouns (p : Program) (c : Class) : List (NameId × At) :=
  (c.vars ++ c.statics ++ c.consts).map (fun v => (v.head.name, v.head.loc))
    ++ (p.structs.filter (·.outer == c.id)).map (fun s => (s.head.name, s.head.loc))
    ++ (p.classes.filter (·.outer == some c.id)).filterMap fun d => d.name.map (·, d.loc)

/-- §2.2.2a §2.2.2a1 §2.2.2a2 §2.2.2a3 §2.2.2a4 What a class declares is new: the bases have nothing by the name, but for a method that is overridden.
An inner class looks at the names of the engine alone. The functions that the engine calls are names of its own, and `_init` is one of them
(6b1d992 core/object/object.cpp:1998). -/
def Ctx.isNew (c : Ctx) : List Breach :=
  let bases := (c.P.supers c.cls).tail
  let native (name : NameId) := c.P.engineMember c.cls name
  let called (name : NameId) := c.engineCalls (c.P.text name) || c.P.text name == "_init"
  let left (name : NameId) := c.left.any fun (o, n, _) => bases.any (·.id == o) && n == c.P.text name
  let inner (loc : At) := c.P.classes.any fun d => d.outer == some c.cls.id && d.loc == loc
  (c.P.nouns c.cls).flatMap (fun (name, loc) => c.need §"2.2.2a" loc (!native name && !called name
      && (inner loc || !left name && bases.all fun b => (b.func? name).isNone && (c.P.nouns b).all (·.1 != name))))
    ++ c.cls.funcs.flatMap fun f => c.need §"2.2.2a" f.head.loc (!native f.head.name && bases.all fun b =>
      (c.P.nouns b).all (·.1 != f.head.name))

/-- §5.1.1 First values and `_init` read no slot that is certain to be empty yet. -/
def Ctx.inTime (c : Ctx) : List Breach :=
  let filled (v : Var) := v.start == .first && (v.init.isSome || Types.has c.H [] .default v.ty)
  let run (of : DeclId) (own : List Member) (state : List Member × Bool) (vars : List Var) :=
    vars.foldl (init := (([] : List Breach), state)) fun (found, state) v =>
      let (reads, (full, open_)) := early own state (match v.init with
        | some (_, .mk e _ _) => if v.start == .first then e.uses else []
        | none => [])
      (found ++ (v.init.map fun (root, _) => reads.flatMap ({ c with root }.need §"5.1.1" · false)).toList.flatten,
        (if filled v then ⟨of, v.head.name⟩ :: full else full, open_))
  let members (d : Class) (vars : List Var) := vars.map fun v => (⟨d.id, v.head.name⟩ : Member)
  let supers := c.P.supers c.cls
  let own := supers.flatMap fun d => members d d.vars
  let (_, bases) := supers.tail.reverse.foldl (init := (([] : List Breach), (([] : List Member), false)))
    fun (_, state) d => run d.id own state d.vars
  let (mine, state) := run c.cls.id own bases c.cls.vars
  let statics := (run c.cls.id (members c.cls c.cls.statics) ([], false) c.cls.statics).1
  mine ++ statics ++ c.cls.funcs.flatMap fun f =>
    if c.P.text f.head.name != "_init" then [] else
      (early own state ((f.body.take ((reached f).length + 1)).flatMap Stmt.uses)).1.flatMap
        ({ c with root := f.root }.need §"5.1.1" · false)

/-- §2.1.1.4 The names of the class and its structs in Core-E are the ways to them from the file. That of a file without
`class_name` comes from its path, which no source says. The rule `key`. -/
def Ctx.isKeyed (c : Ctx) : Bool :=
  let behind (key : String) (name : NameId) := s!"{key}.{c.P.text name}"
  (match c.cls.outer, c.cls.name with
    | none, some n => c.cls.key == behind "script" n
    | none, none => c.cls.key.startsWith "script."
    | some o, some n => (c.P.class? o).any fun o => c.cls.key == behind o.key n
    | some _, none => false)
    && (c.P.structs.filter (·.outer == c.cls.id)).all fun s => s.key == behind c.cls.key s.head.name

/-- §2.1.1.4 The names of the classes from the file's own to `c`, without that one. -/
def Program.way (p : Program) : Nat → Class → Option (List String)
  | 0, _ => none
  | n + 1, c => match c.outer, c.name with
    | none, _ => some []
    | some o, some x => ((p.class? o).bind (p.way n)).map (· ++ [p.text x])
    | some _, none => none

/-- §4.1.3.1a Places of errors count within a piece, which is the way to its declaration from the class of the file. The rule
`piece`. -/
def Ctx.isPiece (c : Ctx) (loc : At) (inner : List String) (name : NameId) (piece : String) : List Breach :=
  c.need "piece" loc (((c.P.way (c.P.classes.length + 1) c.cls).map (· ++ inner ++ [c.P.text name])).any (piece == ".".intercalate ·))

/-- §2.1.1.3 §2.3.3c The `extends` of the class. The class of a file is no item, so the clause itself says that it lies outside. -/
def Ctx.extendsIs (c : Ctx) (around : List Class) (e : Extends) : List Breach :=
  -- §2.3.3c: the bases are not known yet, so only what stands in the class itself and around it.
  let named := e.type.check c (c.cls :: around.flatMap c.P.supers)
  named ++ c.needUnless e.type.generic §"2.1.1.3" e.loc (e.type.ty == some (.cls c.cls.base []))
    ++ if named.isEmpty && c.P.isBeyond c.cls.id then c.leftOut e.loc else []

/-- §2.1.1.3 §2.2.1 -/
def Ctx.classIs (c : Ctx) : List Breach :=
  let k := c.cls
  let around := c.P.around c.P.classes.length k
  let shows (v : Var) := c.closed v.head.pub v.head.loc k.id [v.ty]
  c.inOrder (k.vars.map (·.head.loc)) ++ c.inOrder (k.statics.map (·.head.loc)) ++ c.inOrder (k.consts.map (·.head.loc))
    ++ c.inOrder (k.funcs.map (·.head.loc))
    ++ (match k.extends_ with
      | some e => c.extendsIs around e
      | none => c.need §"2.1.1.1" k.loc (match k.base with | .engine n => c.P.text n == "RefCounted" | .script _ => false))
    ++ c.need §"2.4.2" k.loc (k.outer.isSome || !k.pub) ++ c.need "key" k.loc c.isKeyed
    ++ c.need §"2.1.1.3" k.loc ((c.P.supers k).map (·.id)).Nodup
    ++ c.need §"2.1.1.3" k.loc (c.P.native (.script k.id)).isSome
    ++ c.need §"2.2.1" k.loc ((c.P.nouns k).map (·.1) ++ k.funcs.map (·.head.name)).Nodup
    ++ c.isNew ++ c.inTime
    ++ (k.vars ++ k.statics ++ k.consts).flatMap (fun v => c.isPiece v.head.loc [] v.head.name v.piece)
    ++ k.funcs.flatMap (fun f => c.isPiece f.head.loc [] f.head.name f.piece)
    ++ c.noted k.loc k.annotations .first false
    ++ k.vars.flatMap (fun v => c.variable v true ++ c.noted v.head.loc v.head.annotations v.start true
        ++ c.crosses v.head [v.ty] ++ shows v)
    ++ k.statics.flatMap (fun v => c.variable v false ++ c.noted v.head.loc v.head.annotations v.start false ++ shows v)
    ++ k.consts.flatMap (fun v => c.variable v false ++ c.noted v.head.loc v.head.annotations v.start false ++ shows v ++
        if (c.variable v false).any (·.rule == "outside") then [] else
        c.need §"3.6.3.1" v.head.loc (v.start == .first && v.init.any fun | (_, .mk e _ _) => c.P.isConstant e)
        -- §3.6.3.2: what is certain to fail is refused, so the constant is worked out. A run that ends at a clause has come to one that is not stated.
        ++ match (c.P.alone (goInto (.const k v)) c.P.start).1 with
          | .ok _ => []
          | .error e => c.needUnless (match e with | .later what => what.startsWith "§" | _ => false) §"3.6.3.2" v.head.loc false)
    ++ k.funcs.flatMap fun f => c.function f ++ c.noted f.head.loc f.head.annotations .first (!f.static)
        ++ c.closed (c.isPub k.id (.func f)) f.head.loc k.id (f.ret :: f.params.map (·.ty))

/-- §2.1.2.1 §2.1.2.2 §2.4.2 -/
def Ctx.structIs (c : Ctx) (s : Struct) : List Breach :=
  c.inOrder (s.fields.map (·.head.loc)) ++ c.need §"2.1.2.1" s.head.loc (s.fields.map (·.head.name)).Nodup
    ++ c.noted s.head.loc s.head.annotations .first false
    ++ c.closed s.head.pub s.head.loc c.cls.id (s.fields.map (·.ty))
    ++ s.fields.flatMap fun f => { c with inStruct := true }.variable f false ++ c.noted f.head.loc f.head.annotations f.start false
        ++ c.need §"2.1.2.1" f.head.loc (f.start == .first && f.head.annotations.isEmpty)
        ++ c.need §"2.4.2" f.head.loc (!f.head.pub) ++ c.isPiece f.head.loc [c.P.text s.head.name] f.head.name f.piece

/-! ## A program -/

/-- §2.1.1.3 What the relations on types ask of the declarations. `none` where `names` lacks one that they need. -/
def Program.hier (p : Program) : Option Hier := do
  let id (s : String) : Option NameId := (p.names.find? (·.2 == s)).map (·.1)
  let objectId ← id "Object"
  let refCountedId ← id "RefCounted"
  let resourceId ← id "Resource"
  let packedSceneId ← id "PackedScene"
  let nodeId ← id "Node"
  -- A class of the engine comes with those above it.
  let engine (n : NameId) : Option Types.ClassEntry := do
    let depth := (engineChain engineClasses.length (p.text n)).length
    match ← engineClasses.lookup (p.text n) with
    | none => return { base := none, depth := 0 }
    | some base => return { base := some ⟨.engine (← id base), []⟩, depth }
  return {
    objectId, refCountedId, resourceId, packedSceneId, nodeId
    -- `Program.isWhole` keeps these numbers apart from those of the program.
    conversionErrorId := ⟨0xFFFFFFFF, 0⟩
    cancelReasonId := ⟨0xFFFFFFFF, 1⟩
    positional i := .ofNat (0xFFFF0000 + i)
    cls?
      | .script d => (p.class? d).map fun c =>
        { base := some ⟨c.base, []⟩, depth := engineClasses.length + 1 + (p.supers c).length }
      | .engine n => engine n
    iface? _ := none
    struct? d := (p.struct? d).map fun s =>
      { fields := s.fields.map fun f => { name := f.head.name, hasDefault := f.init.isSome } }
    enum? _ := none
    engineEnum? _ _ := none
    fieldTy? d n := (p.struct? d).bind fun s => (s.fields.find? (·.head.name == n)).map (·.ty)
    caseNumber? _ _ := none
    memberNames _ := []
    member? _ _ := none
    declCount _ := p.structs.length }

/-- §2.1.1.2b §2.1.1.2c §2.1.1.2d The names of the language that no file can give to its class. -/
def reservedNames : List String := ["bool", "int", "float", "void", "Variant", "Result", "Task", "Settled", "ConversionError", "CancelReason",
  "Some", "Ok", "Err", "Finished", "Cancelled", "Default", "Ord", "Native", "ToVariant", "NativeKey"]

/-- §2.1.1.2 §2.1.1.2a §2.1.1.2b §2.1.1.2c §2.1.1.2d The files that give their class a name which is taken, at the line that does. -/
def Program.taken (p : Program) (sources : List Node) : List Breach :=
  let named := (p.files.zip sources).zipIdx.filterMap fun ((f, s), i) => (f.classes.head?.bind (·.name)).map fun n =>
    (p.text n, i, ((s.parts.find? (·.says matches .className _)).map Node.id).getD 0)
  named.zipIdx.flatMap fun ((x, file, node), k) =>
    if ["Result", "Task", "Settled", "ConversionError", "CancelReason"].contains x then [⟨§"2.1.1.2b", file, node⟩]
    else if ["Some", "Ok", "Err", "Finished", "Cancelled"].contains x then [⟨§"2.1.1.2c", file, node⟩]
    else if ["Default", "Ord", "Native", "ToVariant", "NativeKey"].contains x then [⟨§"2.1.1.2d", file, node⟩]
    else if reservedNames.contains x || engineHas "classes" x || engineHas "builtins" x then [⟨§"2.1.1.2a", file, node⟩]
    else if (named.take k).any (·.1 == x) then [⟨§"2.1.1.2", file, node⟩] else []

/-- §1.3.1a §2.1.1.2 §2.1.1.2a §2.1.1.2b §2.1.1.2c §2.1.1.2d §2.1.1.4 The numbers and names that all other rules go by: no two things have one number, nor two numbers
one spelling, and the names that files give to their classes are free. -/
def Program.isWhole (p : Program) : Bool :=
  let ids := p.classes.map (·.id) ++ p.structs.map (·.id)
  let globals := p.files.filterMap fun f => (f.classes.head?.bind (·.name)).map p.text
  (p.names.map (·.1)).Nodup && (p.names.map (·.2)).Nodup && p.names.all (fun (n, s) => n < 0xFFFF0000 && isName s)
    && ids.Nodup && (p.classes.map (·.key) ++ p.structs.map (·.key)).Nodup
    -- The number of a file says which declarations stand in one (§2.4.1a).
    && p.files.all (fun f => (f.classes.map (·.id.file) ++ f.structs.map (·.id.file)).eraseDups.length == 1)
    && (p.files.filterMap fun f => f.classes.head?.map (·.id.file)).Nodup && ids.all (·.file < 0xFFFFFFFF)
    && globals.Nodup && globals.all fun s => !reservedNames.contains s && !engineHas "classes" s && !engineHas "builtins" s

/-- §3.2.2g §3.6.3.1 The declarations whose types, or as constants whose values, only depend on one another. -/
def Program.circles (p : Program) : List Member :=
  let uses (v : Var) := match v.init with
    | some (_, .mk e _ _) => e.uses
    | none => []
  let members (e : Use) : List Member := match e with
    | .read _ m _ | .const m => [m]
    | .field d n => [⟨d, n⟩]
    | .write .. | .call => []
  let vars := p.classes.flatMap (fun c => (c.vars ++ c.statics ++ c.consts).map ((c.id, ·)))
    ++ p.structs.flatMap fun s => s.fields.map ((s.id, ·))
  let inferred := (vars.filter (·.2.type.isNone)).map fun (d, v) => ((⟨d, v.head.name⟩ : Member), (uses v).flatMap members)
  let consts := p.classes.flatMap fun c => c.consts.map fun v =>
    ((⟨c.id, v.head.name⟩ : Member), (uses v).flatMap fun | .const m => [m] | _ => [])
  circular inferred.length inferred ++ circular consts.length consts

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

/-- §1.4.1 §1.4.2 Whether the trees are those of the sources, one for each file: every item, every node and every written type,
apart from what is left out for a reason of the source. -/
def Program.compared (p : Program) (sources : List Node) : List Breach :=
  let k := known sources
  (p.files.zip sources).zipIdx.flatMap fun ((f, s), i) =>
    if !f.nests then [⟨§"2.1.1.4", i, 0⟩] else
    (s.differ (f.node p.text)).map (fun (rule, node) => ⟨rule, i, node⟩)
      ++ f.outside.flatMap fun o => match (s.item (placed 0 o.loc)).map (Node.why k) with
        | some (some _) => []
        | _ => [⟨"left out", i, placed 0 o.loc⟩]

/-- §1.4.1.2a For sources that are nodes already, as they are handed over. -/
def Program.reportOf (p : Program) (sources : List Node) : Report :=
  let k := known sources
  let refuse (rule : String) : Report :=
    { breaches := [⟨rule, 0, 0⟩], outside := [], items := (sources.flatMap (·.items)).length, compared := 0 }
  if p.files.length != sources.length then refuse §"2.1.1.1" else
  if !(p.taken sources).isEmpty then { refuse "" with breaches := p.taken sources } else
  if !p.isWhole then refuse §"1.3.1a" else
  match p.hier with
  | none => refuse §"2.1.1.3"
  | some H =>
  let files := (p.files.zip sources).zipIdx
  let left := files.flatMap fun ((f, s), _) => f.outside.filterMap fun o =>
    ((s.item (placed 0 o.loc)).bind Node.item?).map fun (name, runs) => (o.outer, name, runs)
  let circles := p.circles
  let found := p.compared sources ++ files.flatMap fun ((f, _), file) =>
    f.classes.flatMap (fun cls => { P := p, H, file, cls, left : Ctx }.classIs)
      ++ (f.structs.flatMap fun s => match p.class? s.outer with
        | some cls => { P := p, H, file, cls, left : Ctx }.structIs s
        | none => [⟨§"2.1.1.4", file, placed 0 s.head.loc⟩])
      ++ f.classes.flatMap (fun c => (c.vars ++ c.statics ++ c.consts).flatMap fun v =>
        if circles.contains ⟨c.id, v.head.name⟩ then [⟨§"3.2.2g", file, placed 0 v.head.loc⟩] else [])
      ++ f.structs.flatMap fun s => s.fields.flatMap fun v =>
        if circles.contains ⟨s.id, v.head.name⟩ then [⟨§"3.2.2g", file, placed 0 v.head.loc⟩] else []
  let (outside, breaches) := found.partition (·.rule == "outside")
  let items := sources.zipIdx.flatMap fun (s, i) => s.items.map (i, ·)
  -- An item that names something outside, or stands in a class that is left out.
  let head (b : Breach) : Option Node := (sources[b.file]?.bind Node.head?).filter (·.has b.node)
  let touched (i : Nat) (item : Node) := outside.any fun b => b.file == i && (item.has b.node || (head b).isSome ||
    (sources[i]?.bind (·.item b.node)).any (·.has item.id))
  { breaches, items := items.length, compared := (items.filter fun (i, item) => !touched i item).length
    outside := outside.map fun b =>
      { file := b.file, node := b.node
        why := (((sources[b.file]?.bind (·.item b.node)).bind (Node.why k)).orElse fun _ => (head b).bind (·.reason k false [])).getD
          "what it names or makes is outside" } }

/-- §1.4.1.2a -/
def Program.report (p : Program) (sources : List Source) : Report := p.reportOf (sources.map (·.node))

/-- §1.4.1.2a -/
def Program.check (p : Program) (sources : List Source) : List Breach := (p.report sources).breaches

end Meaning
