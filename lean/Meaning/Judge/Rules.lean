/-
The rules that are functions: what a form of the source means, from its parts that are settled already.

Each gives the one node of the tree that the verifier takes for it, or the clause that every other goes against. They ask the
functions that the verifier asks: `row`, `Types.conv`, `Types.common`, `Ctx.bare`. What they are proved to give stands in
`Meaning.Proof`.
-/
import Meaning.Judge.Answer

namespace Meaning
open Types (Ty NameId DeclId)
open SyntaxKinds (BinaryOp UnaryOp)

/-- §2.3.4 What stands before the next link of a chain. All but a value wait for that link. -/
inductive Before where
  | value (e : Expr)
  | type (path : Path) (means : TypeName)
  | func (of : Callee) (g : Func)
  /-- §3.5.2.2 A method of a container. -/
  | method (e : Expr) (link : Name)
  | new (path : Path) (link : Name) (of : Types.ClassRef)
  | preset (name : Name)
  | super (loc : At)

/-- §3.2.1 An expression of the source as far as its place does not matter: whether it is a new array or dictionary, or `None`;
what it adds to a common type; what it is where a type is asked for or none is; and what it is before a link. -/
structure Term where
  new : Bool := false
  none : Bool := false
  src : Unit → J Types.Src
  build : Option Ty → J Expr
  head : Unit → J Before

/-- §3.2.1 An expression whose type no place changes. -/
def Term.valued (build : Unit → J Expr) : Term where
  src _ := (build ()).map fun e => .val {} e.ty
  build _ := build ()
  head _ := (build ()).map .value

/-- §3.2.1i -/
def Term.settled (e : Expr) : Term := .valued fun _ => .is e

namespace Judge

/-- §1.4.2 The place of a node of the file in the piece of `c`. -/
def at_ (c : Ctx) (id : UInt32) : At := .node (id - c.root)

/-- §1.3.2a §1.3.2b §1.3.2c §1.3.2d §1.3.2e §3.2.1g1 -/
def literal (c : Ctx) (id : UInt32) (v : Syntax.Literal) (want : Option Ty) : J Expr :=
  let own (b : Types.Builtin) : J Expr := .is (.lit (at_ c id) v (.builtin b))
  match v with
  | .int _ => own .int
  | .twoTo63 => .refused §"1.3.2c" id
  | .float _ => own .float
  | .bool _ => own .bool
  | .string _ => own .string
  | .stringName _ => own .stringName
  | .nodePath _ => own .nodePath
  | .none | .null => match want with
    | some t => if t == .variant || t.peel.1 != 0 then .is (.lit (at_ c id) v t) else .refused §"3.2.1g1" id
    | none => .refused §"3.2.1g1" id

/-- §3.1.1 `e` where a `t` is asked for. -/
def into (c : Ctx) (id : UInt32) (t : Ty) (e : Expr) : J Into :=
  match Types.conv c.H [] {} e.ty t with
  | some k => .is (.mk e k t)
  | none => .refused §"3.1.1" id

/-- §3.1.1 §3.2.1 An expression that is built for its place. -/
def fit (c : Ctx) (id : UInt32) (t : Ty) (p : Term) : J Into := (p.build (some t)).bind (Judge.into c id t)

/-- §2.3.3b The last variable of the name. -/
def local? (c : Ctx) (x : String) : Option (Local × NameId × Ty × Bool) :=
  (c.locals.zipIdx.reverse.find? fun (v, _) => c.P.text v.1 == x).map fun (v, i) => (i, v)

/-- §2.3.3b §3.7.1.1 -/
def localValue (id : UInt32) (loc : At) : Local × NameId × Ty × Bool → J Expr
  | (i, n, t, full) => if full then .is (.read (.local loc i n) t) else .refused §"3.7.1.1" id

/-- §3.5.1a §3.5.1d -/
def unary (c : Ctx) (id : UInt32) (op : UnaryOp) (e : Expr) : J Expr :=
  let ok : Bool := match op with
    | .negate | .plus => e.ty.isNumber
    | .bitNot => e.ty == .builtin .int
    | .not => e.ty == .builtin .bool
  if ok then .is (.unary (at_ c id) op (.mk e .same e.ty) e.ty) else .refused (if op == UnaryOp.not then §"3.5.1d" else §"3.5.1a") id

/-- §3.5.1 The clause that says which operands an operator takes. -/
def operandsRule : BinaryOp → String
  | .equal | .notEqual => §"3.5.1e2"
  | .less | .lessEqual | .greater | .greaterEqual => §"3.5.1e3"
  | .bitAnd | .bitOr | .bitXor | .shiftLeft | .shiftRight => §"3.5.1c"
  | .and | .or => §"3.5.1d"
  | _ => §"3.5.1a"

/-- §3.5.1 §3.5.1a §3.5.1c §3.5.1d §3.5.1e2 §3.5.1e3 The operator `i` of the chain `id`, for operands that are settled. -/
def binary (c : Ctx) (id i : UInt32) (op : BinaryOp) (l r : Expr) : J Expr :=
  let loc : At := .operator (id - c.root) i
  match op with
  | .in_ | .notIn => .unsettled "`in`" id
  | .and | .or =>
    if l.ty == .builtin .bool && r.ty == .builtin .bool then .is (.logic loc (op == .or) l r) else .refused §"3.5.1d" id
  | _ =>
    if op == .modulo && l.ty.isText then .unsettled "a format" id else
    match row c.H op l.ty r.ty with
    | none => .refused (operandsRule op) id
    | some (s, t, u) => match Types.conv c.H [] {} l.ty s, Types.conv c.H [] {} r.ty t with
      | some j, some k => .is (.binary loc op (.mk l j s) (.mk r k t) u)
      | _, _ => .unsettled "operands that do not go to the types of their row" id   -- No row of the table is so.

/-- §3.2.1b §3.2.1c §3.5.1e1 §3.5.1e2 Two operands: a new array or dictionary is built for the other side, if that is none. What `None` is
compared with, the slice does not have. -/
def operands (c : Ctx) (id i : UInt32) (op : BinaryOp) (l r : Term) : J Expr :=
  if op == .in_ || op == .notIn then .unsettled "`in`" id
  else if (op == .equal || op == .notEqual) && (l.none || r.none) then .unsettled "a comparison with `None`" id
  -- What the right side can be rests on the left one: §3.7.1.2 on what `and` has found out, §3.5.1e5 on whether it is a text.
  else if op == .and || op == .or || op == .modulo && !l.new then (l.build none).bind fun a =>
    if op == .modulo && a.ty.isText then .unsettled "a format" id
    else (r.build (if op == .modulo && r.new then some a.ty.peel.2 else none)).bind fun b => binary c id i op a b
  else if l.new && !r.new then (r.build none).bind fun b => (l.build (some b.ty.peel.2)).bind fun a => binary c id i op a b
  else if r.new && !l.new then (l.build none).bind fun a => (r.build (some a.ty.peel.2)).bind fun b => binary c id i op a b
  else ((l.build none).both (r.build none)).bind fun (a, b) => binary c id i op a b

/-- §3.2.1h §3.2.1h1 §3.2.3 The type that a new array is built as, and that of its items. `bare`: that of the bare kind. -/
def literalType {β : Type} (c : Ctx) (id : UInt32) (want : Option Ty) (src : Unit → J Types.Src) (bare : Ty) (items : Ty → Option β) : J (Ty × β) :=
  let of (t : Ty) : J (Ty × β) := match items t with
    | some u => .is (t, u)
    | none => .refused §"3.2.1h1" id
  match want with
  | some w => of (if w.peel.2 == .variant then bare else w.peel.2)
  | none => (src ()).bind fun s => match Types.common c.H [] [s] with
    | some t => of t
    | none => .refused §"3.2.3" id

/-- §3.2.3 -/
def sources (items : List (UInt32 × Term)) : J Types.Src := (J.all (items.map (·.2.src ()))).map .array

/-- §3.2.1h1 -/
def array (c : Ctx) (id : UInt32) (items : List (UInt32 × Term)) (want : Option Ty) : J Expr :=
  (literalType c id want (fun _ => sources items) (.builtin .bareArray) elementOf).bind fun (t, u) =>
    (J.all (items.map fun (at_, p) => fit c at_ u p)).map fun es => .array (Judge.at_ c id) es t

/-- §1.4.2b An entry of a dictionary: the key as an expression, or the name of one. -/
inductive EntryTerm where
  | pair (id key value : UInt32) (k v : Term)
  | named (id value : UInt32) (key : String) (v : Term)

/-- §3.2.1h1 §1.4.2b -/
def EntryTerm.into (c : Ctx) (k v : Ty) : EntryTerm → J Entry
  | .pair id kid vid kp vp => ((fit c kid k kp).both (fit c vid v vp)).map fun (a, b) => .pair (at_ c id) a b
  | .named id vid key vp => match Types.conv c.H [] {} (.builtin .string) k with
    | some kind => (fit c vid v vp).map fun b => .named (at_ c id) key kind k b
    | none => .refused §"3.2.1h1" id

/-- §3.2.3 §1.4.2b -/
def EntryTerm.srcs : EntryTerm → J (Types.Src × Types.Src)
  | .pair _ _ _ k v => (k.src ()).both (v.src ())
  | .named _ _ _ v => (v.src ()).map fun s => (.val {} (.builtin .string), s)

/-- §3.2.3 -/
def entrySources (entries : List EntryTerm) : J Types.Src := (J.all (entries.map (·.srcs))).map fun ps => .dict (ps.map (·.1)) (ps.map (·.2))

/-- §3.2.1h1 -/
def dict (c : Ctx) (id : UInt32) (entries : List EntryTerm) (want : Option Ty) : J Expr :=
  (literalType c id want (fun _ => entrySources entries) (.builtin .bareDict) entryOf).bind fun (t, k, v) =>
    (J.all (entries.map (·.into c k v))).map fun es => .dict (at_ c id) es t

/-- §3.3.1a The arguments for the parameters, as many as there are. -/
def arguments (c : Ctx) (id : UInt32) : List Ty → List (UInt32 × Term) → J (List Into)
  | [], [] => .is []
  | t :: ts, (at_, p) :: ps => ((fit c at_ t p).both (arguments c id ts ps)).map fun (e, es) => e :: es
  | _, _ => .refused §"3.3.1a" id

/-- §3.5.3b A value that `print` shows, for which no type is asked. -/
def shown (at_ : UInt32) (p : Term) : J Expr :=
  (p.build none).bind fun e => if e.ty == .void then .refused §"3.5.3b" at_ else .is e

/-- §2.3.3a §3.5.3b -/
def print (c : Ctx) (id name : UInt32) (x : NameId) (args : List (UInt32 × Term)) : J Expr :=
  (J.all (args.map fun (at_, p) => shown at_ p)).map fun es => .print (at_ c id) ⟨at_ c name, x⟩ es

/-- §2.3.3b §2.6.3.2a §3.3.1a A bare name of a function that the class itself declares. -/
def ownCall (c : Ctx) (id name : UInt32) (g : Func) (args : List (UInt32 × Term)) : J Expr :=
  let m : Member := ⟨c.cls.id, g.head.name⟩
  let of := if g.static then .static (at_ c name) .bare m else .method (at_ c name) (.here (.cls (.script c.cls.id) [])) m
  if !(Callee.check c of).isEmpty then .unsettled s!"the name {c.P.text g.head.name} of a function" name else
  (arguments c id (g.params.map (·.ty)) args).map fun es => .call (at_ c id) of es g.ret

/-! ## Statements -/

/-- §3.2.2a §2.2.3 §3.2.1a A first value, for a type that is written or taken from it. -/
def first (c : Ctx) (id : UInt32) (type : Option Ty) (p : Term) : J Into :=
  match type with
  | some t => fit c id t p
  | none => (p.build none).bind fun e => if e.ty == .void then .refused §"3.2.2a" id else .is (.mk e .same e.ty)

/-- §2.3.2 §3.2.2a §2.6.1a A variable, and what the next statement sees. `value`: the first value with its number. -/
def declare (c : Ctx) (id : UInt32) (x : NameId) (type : Option (Written × Ty)) (value : Option (UInt32 × Term)) : J (Stmt × Ctx) :=
  if c.locals.any (·.1 == x) then .refused §"2.3.2" id else
  if type.any (·.2 == .void) then .refused §"2.6.1a" id else
  let made (t : Ty) (e : Option Into) : Stmt × Ctx :=
    (.var (at_ c id) c.locals.length x (type.map (·.1)) t e,
     { c with locals := c.locals ++ [(x, t, e.isSome || Types.has c.H [] .default t)] })
  match type, value with
  | some (_, t), none => .is (made t none)
  | none, none => .refused §"3.2.2a" id
  | type, some (at_, p) => (first c at_ (type.map (·.2)) p).map fun e => made e.to (some e)

/-- §3.2.1a §3.7.1.1 -/
def assign (c : Ctx) (id at_ : UInt32) (p : Place) (value : Term) : J (Stmt × Ctx) :=
  (fit c at_ p.ty value).map fun e => (.assign (Judge.at_ c id) p e, match p with
    | .mk (.local _ x _) _ [] => { c with locals := c.locals.modify x fun (n, t, _) => (n, t, true) }
    | _ => c)

/-- §3.5.5.3 §3.2.1d -/
def update (c : Ctx) (id : UInt32) (op : BinaryOp) (p : Place) (value : Term) : J (Stmt × Ctx) :=
  if op == .modulo && p.ty.isText then .unsettled "a format" id else
  let want := if value.new then some p.ty.peel.2 else none
  (value.build want).bind fun e =>
    match row c.H op p.ty e.ty with
    | none => .refused §"3.5.5.3" id
    | some (s, t, u) => match Types.conv c.H [] {} p.ty s, Types.conv c.H [] {} e.ty t with
      | some j, some k => match Types.conv c.H [] {} u p.ty with
        | some back => .is (.update (at_ c id) op p j s (.mk e k t) u back, c)
        | none => .refused §"3.5.5.3" id
      | _, _ => .unsettled "operands that do not go to the types of their row" id   -- No row of the table is so.

/-- §3.2.1a §3.2.2f §3.1.1 -/
def give (c : Ctx) (id : UInt32) (value : Option (UInt32 × Term)) : J Stmt :=
  match value with
  | none => if c.ret == .void then .is (.ret (at_ c id) none) else .refused §"3.2.2f" id
  | some (at_, p) =>
    if c.ret == .void then (p.build none).bind fun e =>
      if e.ty != .void then .refused §"3.2.2f" id else if c.said then .is (.ret (Judge.at_ c id) (some (.mk e .same .void))) else .refused §"3.1.1" at_
    else (fit c at_ c.ret p).map fun e => .ret (Judge.at_ c id) (some e)

end Judge
end Meaning
