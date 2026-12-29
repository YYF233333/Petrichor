/-
Programs that the language refuses, each with the tree that has the best chance to pass, and
one that is legal beside each. When the verifier accepts, the source is a legal program and
the tree is its meaning, so for these there is no tree that passes.

`mirror` makes the tree of a source with the claims that it is given, and checks nothing. So a
program and its tree differ in no node: only the rules can refuse it.
-/
import Meaning.Trial

namespace Meaning.Refused
open Types (Ty)
open Meaning.Trial (B node)

/-! ## A tree from a source and claims -/

def spelling : List String :=
  Trial.names ++ ["a", "b", "x", "n", "count", "pow", "hash", "d", "String", "Dictionary", "S", "Hidden", "Other", "Sprite2D", "Task", "Some", "Ord", "len",
    "Timer", "Resource2", "reference", "wait_time", "f", "g", "self", "_init", "Base", "Sub", "Inner", "late", "reflect",
    "float", "Account", "T", "Gradient", "Variant", "abs2", "name", "_notification", "what", "D",
    "E", "U", "make", "hp", "tool", "sig", "c", "Node2D", "PackedInt32Array",
    "has", "find", "rfind", "erase", "size", "k", "duplicate", "s",
    "position", "paused", "script", "_ready", "_process", "_get", "_own",
    "Object", "RefCounted", "Resource", "Node", "Color", "get_class", "free", "resource_name", "add_child", "is_stopped", "sample", "origin", "bsearch",
    "Low", "Beside", "make", "other", "by_name", "by_make", "pick", "first", "shared", "_static_init", "v", "w", "StringName"]
def id (s : String) : Types.NameId := .ofNat (spelling.idxOf s)
def text (n : Types.NameId) : String := spelling[n.toNat]?.getD "?"

/-- What a tree claims of names. A place is given where the claim needs one. -/
structure Claims where
  value : String → At → Expr
  call : String → At → Callee × Ty := fun _ l => (.static l .bare ⟨⟨0, 0⟩, 0⟩, .void)
  type : String → TypeName × Ty := fun
    | "float" => (.builtin .float, .builtin .float)
    | "void" => (.void, .void)
    | _ => (.builtin .int, .builtin .int)
  /-- `x.y` behind an expression, and `x[i]`. -/
  member : Expr → String → At → Expr := fun e s l => .field l e (id s) (.builtin .int)
  binary : SyntaxKinds.BinaryOp → Expr → Expr → Ty × Ty := fun _ a _ => (a.ty, a.ty)
  item : Ty := .builtin .int
  /-- `C.new(...)` for the name `C`. -/
  new : String → Option (Types.ClassRef × Ty) := fun _ => none
  /-- What `x.m(...)` gives where `m` is a method of a container. -/
  method : String → Option Ty := fun _ => none
  /-- The type of an array literal. -/
  literal : Ty := .array item
  /-- What `x.m(...)` calls where `m` is a function of a class. -/
  on : String → Option (At → Expr → Callee × Ty) := fun _ => none
  /-- The method that `super(...)` stands for, and the class above. -/
  above : Member := ⟨⟨0, 1⟩, 0⟩
  /-- What a call of `super` gives. -/
  gives : Ty := .builtin .int
  /-- The type of a dictionary literal, and how a name before `=` becomes its key. -/
  table : Ty := .builtin .bareDict
  key : Types.ConvKind × Ty := (.toVariant, .variant)
  /-- The struct that `S(...)` makes for the name `S`. -/
  make : String → Option Types.DeclId := fun _ => none

/-- The numbers of `super` and of the member in `super.m`, with parentheses or without. -/
def superIn : Syntax.Expr → Option (UInt32 × UInt32 × Types.NameId)
  | .postfix _ (.super s) [.member m (some n)] | .paren _ (.postfix _ (.super s) [.member m (some n)]) => some (s.id, m.id, n.name)
  | _ => none

section
variable (k : Claims)

mutual

def expr (r : UInt32) : Syntax.Expr → Expr
  | .literal l v => .lit (.node (l.id - r)) v (match v with
    | .float _ => .builtin .float | .string _ => .builtin .string | .stringName _ => .builtin .stringName | .bool _ => .builtin .bool | _ => .builtin .int)
  | .name l n => k.value (text n) (.node (l.id - r))
  | .self l => .self (.node (l.id - r)) (.cls (.script ⟨0, 0⟩) [])
  | .array l es => .array (.node (l.id - r)) (exprs r es) k.literal
  | .unary l op e => let e := expr r e; .unary (.node (l.id - r)) op (.mk e .same e.ty) e.ty
  | .binary l a rest => operands r l.id 0 (expr r a) rest
  | .paren _ e => expr r e
  | .dict l es => .dict (.node (l.id - r)) (entries r es) k.table
  | .postfix _ (.super s) [.call l _] => .call (.node (l.id - r)) (.super (.node (s.id - r)) none k.above) [] k.gives
  | .postfix _ b ls => match superIn b, ls with
    -- A method without arguments.
    | some (s, m, n), [.call l _] => .call (.node (l.id - r)) (.super (.node (s - r)) (some (.node (m - r))) ⟨k.above.of, n⟩) [] k.gives
    | _, .member m (some x) :: .call l as :: ls =>
      let as := args r as
      links r (match (match b with | .name c n => if text x.name == "new" then (k.new (text n)).map (c, n, ·) else none | _ => none) with
      | some (c, n, ref, t) =>
        .new (.node (l.id - r)) [⟨.node (c.id - r), n⟩] ⟨.node (m.id - r), x.name⟩ ref (as.map fun a => .mk a .same a.ty) [] t
      | none => match k.on (text x.name), k.method (text x.name) with
        | some f, _ => let (f, t) := f (.node (m.id - r)) (expr r b); .call (.node (l.id - r)) f (as.map fun a => .mk a .same a.ty) t
        | none, some t => .method (.node (l.id - r)) (expr r b) ⟨.node (m.id - r), x.name⟩ (as.map fun a => .mk a .same a.ty) t
        | none, none => .here .void) none ls
    | _, ls => links r (expr r b) (match b with | .name l n => some (l.id, text n) | _ => none) ls
  | _ => .here .void

def operands (r l : UInt32) (i : UInt32) (a : Expr) : List (SyntaxKinds.BinaryOp × Syntax.Expr) → Expr
  | [] => a
  | (op, b) :: rest =>
    let b := expr r b
    if op == .and || op == .or then operands r l (i + 1) (.logic (.operator (l - r) i) (op == .or) a b) rest else
    let (t, u) := k.binary op a b
    let as_ (e : Expr) : Into :=
      let n := t.layerCount - e.ty.layerCount
      let to := if op == .equal || op == .notEqual then Ty.options n e.ty else t
      .mk e (if n > 0 then .option else .same) to
    operands r l (i + 1) (.binary (.operator (l - r) i) op (as_ a) (as_ b) u) rest

def exprs (r : UInt32) : List Syntax.Expr → List Into
  | [] => []
  | e :: es => let e := expr r e; .mk e .same e.ty :: exprs r es

def entries (r : UInt32) : List Syntax.DictEntry → List Entry
  | .named l s e :: es => let e := expr r e; .named (.node (l.id - r)) s k.key.1 k.key.2 (.mk e .toVariant .variant) :: entries r es
  | _ => []

def args (r : UInt32) : List Syntax.Arg → List Expr
  | [] => []
  | .value e :: es | .named _ _ e :: es => expr r e :: args r es

def given (r : UInt32) : List Syntax.Arg → List Named
  | [] => []
  | .value _ :: es => given r es
  | .named l n e :: es => let e := expr r e; .mk (.node (l.id - r)) n.name (.mk e .same e.ty) :: given r es

def links (r : UInt32) (e : Expr) (name : Option (UInt32 × String)) : List Syntax.Link → Expr
  | [] => e
  | .member m (some x) :: .call l as :: ls =>
    let as := args r as
    links r (match k.on (text x.name) with
      | some f => let (f, t) := f (.node (m.id - r)) e; .call (.node (l.id - r)) f (as.map fun a => .mk a .same a.ty) t
      | none => .here .void) none ls
  | .member l n :: ls => links r (k.member e ((n.map (text ·.name)).getD "") (.node (l.id - r))) none ls
  | .call l as :: ls =>
    let fields := given r as
    let as := args r as
    links r (match name.bind fun (at_, s) => (k.make s).map (at_, s, ·) with
      | some (at_, s, d) => .make (.node (l.id - r)) [⟨.node (at_ - r), id s⟩] d fields (.struct_ d [])
      | none => match name with
      | some (at_, "print") => .print (.node (l.id - r)) ⟨.node (at_ - r), id "print"⟩ as
      | some (at_, s) => let (f, t) := k.call s (.node (at_ - r)); .call (.node (l.id - r)) f (as.map fun a => .mk a .same a.ty) t
      | none => .here .void) none ls
  | _ :: ls => links r e none ls

end

mutual

def written : Syntax.TypeExpr → Written
  | .path (.mk l root ms _) o => .path (.node l.id) (part root) (parts ms) o.toNat
  | .paren l t o => .paren (.node l.id) (written t) o.toNat
  | _ => .paren (.name 0) (.path (.name 0) (.mk (.name 0) 0 [] .void) [] 0) 0

def writtens : List Syntax.TypeExpr → List Written
  | [] => []
  | t :: ts => written t :: writtens ts

def part : Syntax.TypeSegment → Part
  | .mk l n as => .mk (.node l.id) n (writtens as) (k.type (text n)).1

def parts : List Syntax.TypeSegment → List Part
  | [] => []
  | p :: ps => part p :: parts ps

end

/-- A written type counts from its piece where it stands in a body. -/
def shift (r : UInt32) : Written → Written
  | .path (.node l) (.mk (.node m) n [] t) [] o => .path (.node (l - r)) (.mk (.node (m - r)) n [] t) [] o
  | w => w

def typeOf : Option Syntax.TypeExpr → Option Ty
  | some (.path (.mk _ (.mk _ n _) ms _) layers) =>
    let t := (k.type (text ((ms.getLast?.map fun | .mk _ n _ => n).getD n))).2
    some ((List.range layers.toNat).foldl (fun t _ => .option t) t)
  | _ => none

def stmts (r : UInt32) (x : Local) : List Syntax.Stmt → List Stmt
  | [] => []
  | s :: ss => match s with
    | .var l n t _ e =>
      let e := e.map (expr k r)
      let ty := ((typeOf k t).orElse fun _ => e.map Expr.ty).getD .void
      .var (.node (l.id - r)) x ((n.map (·.name)).getD 0) (t.map fun t => shift r (written k t)) ty (e.map (.mk · .same ty)) :: stmts r (x + 1) ss
    | .assign l .equal p e =>
      let e := expr k r e
      (match expr k r p with
        | .read s t => .assign (.node (l.id - r)) (.mk s t []) (.mk e .same t)
        | _ => .pass (.node (l.id - r))) :: stmts r x ss
    | .expr l e => .expr (.node (l.id - r)) (expr k r e) :: stmts r x ss
    | .return_ l e => .ret (.node (l.id - r)) (e.map fun e => let e := expr k r e; .mk e .same e.ty) :: stmts r x ss
    | _ => .pass (.name 0) :: stmts r x ss

def rootOf : Syntax.Expr → UInt32
  | .postfix l .. | .literal l _ | .name l _ | .array l _ | .binary l .. | .unary l .. | .self l | .paren l _ => l.id
  | _ => 0

def notes (a : Option Syntax.Annotations) : List Name :=
  (a.map (·.items)).getD [] |>.map fun | .mk l n .. => ⟨.node l.id, (n.map (·.name)).getD 0⟩

def variable_ (way : String) (l : Syntax.Loc) (a : Option Syntax.Annotations) (pub : Bool) (n : Option Syntax.Ident) (t : Option Syntax.TypeExpr)
    (e : Option Syntax.Expr) : Var :=
  let first := e.map fun e => (rootOf e, expr k (rootOf e) e)
  let ty := ((typeOf k t).orElse fun _ => first.map (·.2.ty)).getD .void
  let kind (e : Expr) : Types.ConvKind :=
    if e.ty == ty then .same else if ty == .variant then .toVariant
    else if e.ty.layerCount < ty.layerCount || ty.peel.2 == .variant then .option else .upcast
  { head := { loc := .node l.id, name := (n.map (·.name)).getD 0, pub, annotations := notes a }, type := t.map (written k), ty
    piece := way ++ (n.map (text ·.name)).getD ""
    start := if (notes a).any (·.id == id "late") then .late else .first, init := first.map fun (r, e) => (r, .mk e (kind e) ty) }

/-- The way to what stands in a class, by its key: behind `script` and the file. -/
def way (key : String) : String := String.join (((key.splitOn ".").drop 2).map (· ++ "."))

def param : Syntax.Param → Param
  | .mk l _ n t _ _ _ => ⟨.node l.id, (n.map (·.name)).getD 0, t.map (written k), (typeOf k t).getD .void⟩

/-- The members of the class `c`, and the declarations in it, which take the numbers after `next`. -/
def items (file : UInt32) (c : Class) (next : UInt32) : Nat → List Syntax.Item → Class × List Class × List Struct × UInt32
  | 0, _ => (c, [], [], next)
  | _, [] => (c, [], [], next)
  | fuel + 1, i :: is =>
    let go (c : Class) := items file c next fuel is
    match i with
    | .className _ n _ => go { c with name := n.map (·.name), key := "script." ++ ((n.map (text ·.name)).getD "") }
    | .extends_ ⟨l, .path p⟩ =>
      go { c with extends_ := some ⟨.node l.id, written k (.path p 0)⟩, base := (match typeOf k (some (.path p 0)) with
        | some (.cls b []) => b | _ => c.base) }
    | .var l a pub static n t _ e _ =>
      let v := variable_ k (way c.key) l a pub n t e
      go (if static then { c with statics := c.statics ++ [v] } else { c with vars := c.vars ++ [v] })
    | .const l a pub n t _ e => go { c with consts := c.consts ++ [variable_ k (way c.key) l a pub n t (some e)] }
    | .func l a pub static _ n _ (.present _ ps) t (some (.present b body)) =>
      let head : Head := { loc := .node l.id, name := (n.map (·.name)).getD 0, pub, annotations := notes a }
      let ret := (typeOf k t).getD .void
      let f : Func := { head, piece := way c.key ++ text head.name, static, params := ps.map (param k), type := t.map (written k), ret, root := b.id,
                        body := stmts k b.id ps.length body }
      go { c with funcs := c.funcs ++ [f] }
    | .struct l a pub n' _ (.present _ ms) =>
      let fields := ms.filterMap fun
        | .field l a n t _ e => some (variable_ k (way c.key ++ (n'.map (text ·.name)).getD "" ++ ".") l a false n t e)
        | _ => none
      let head : Head := { loc := .node l.id, name := (n'.map (·.name)).getD 0, pub, annotations := notes a }
      let s : Struct := { head, id := ⟨file, next⟩, key := s!"{c.key}.{text head.name}", outer := c.id, fields }
      let (c, cs, ss, next) := items file c (next + 1) fuel is
      (c, cs, s :: ss, next)
    | .class_ l a pub n _ b _ (.block _ inner) =>
      let empty : Class := { loc := .node l.id, name := n.map (·.name), pub, annotations := notes a, id := ⟨file, next⟩,
                             key := s!"{c.key}.{(n.map (text ·.name)).getD ""}", outer := some c.id, base := .engine (id "RefCounted") }
      let empty := match b with
        | some ⟨l, .path p⟩ => { empty with extends_ := some ⟨.node l.id, written k (.path p 0)⟩, base := (match typeOf k (some (.path p 0)) with
            | some (.cls b []) => b | _ => empty.base) }
        | _ => empty
      let (d, ds, ts, next) := items file empty (next + 1) fuel inner
      let (c, cs, ss, next) := items file c next fuel is
      (c, d :: ds ++ cs, ts ++ ss, next)
    | _ => go c

def file (i : UInt32) (root : Syntax.Root) : File :=
  match root with
  | .file l is =>
    let (c, cs, ss, _) := items k i { loc := .node l.id, name := none, id := ⟨i, 0⟩, key := s!"script.{i}", base := .engine (id "RefCounted") } 1 1000 is
    { classes := c :: cs, structs := ss }
  | _ => { classes := [] }

/-- The program of the sources `files`, with the claims `k`. -/
def mirror (files : List Source) : Program where
  files := files.zipIdx.map fun (s, i) => file k (.ofNat i) s.root
  names := spelling.eraseDups.map fun s => (id s, s)

end

/-! ## Sources -/

def ident (s : String) : Option Syntax.Ident := some ⟨id s, 0⟩
def source (items : List (B Syntax.Item)) : Source where
  root := ((do return .file (← node) (← items.mapM fun i => i) : B Syntax.Root).run 0).1
  text := text

def num (v : Int64) : B Syntax.Expr := Trial.number v
def act (e : B Syntax.Expr) : B Syntax.Stmt := Trial.run e
def nm (s : String) : B Syntax.Expr := return .name (← node) (id s)
def ty (s : String) : B Syntax.TypeExpr := do
  let (loc, part) := (← node, ← node)
  return .path (.mk loc (.mk part (id s) []) [] none) 0
def tyIn (s t : String) : B Syntax.TypeExpr := do
  let (loc, first, second) := (← node, ← node, ← node)
  return .path (.mk loc (.mk first (id s) []) [.mk second (id t) []] none) 0
def note (s : Option String) : B (Option Syntax.Annotations) :=
  match s with
  | none => return none
  | some s => do
    let list ← node
    return some ⟨list, [.mk (← node) (ident s) false []]⟩
def maybe {α : Type} (x : Option (B α)) : B (Option α) := match x with | none => return none | some x => return some (← x)
def var (s : String) (t : Option (B Syntax.TypeExpr)) (e : Option (B Syntax.Expr)) (static := true) (pub := false)
    (on : Option String := none) : B Syntax.Item := do
  let loc ← node
  return .var loc (← note on) pub static (ident s) (← maybe t) false (← maybe e) none
def const (s : String) (e : B Syntax.Expr) : B Syntax.Item := do
  return .const (← node) none false (ident s) none false (← e)
def func (s : String) (params : List (String × B Syntax.TypeExpr)) (t : B Syntax.TypeExpr) (body : List (B Syntax.Stmt))
    (static := true) (pub := false) (on : Option String := none) : B Syntax.Item := do
  let loc ← node
  let on ← note on
  let list ← node
  let params ← params.mapM fun (x, t) => return Syntax.Param.mk (← node) false (ident x) (some (← t)) false false none
  let t ← t
  return .func loc on pub static false (ident s) none (.present list params) (some t) (some (.present (← node) (← body.mapM fun s => s)))
def class_ (s : Option String) (items : List (B Syntax.Item)) (base : Option (B Syntax.TypeExpr) := none) (pub := false) :
    B Syntax.Item := do
  let loc ← node
  let base ← match base with
    | none => pure none
    | some b => do
      let l ← node
      match ← b with
      | .path p _ => pure (some (⟨l, .path p⟩ : Syntax.Extends))
      | _ => pure none
  return .class_ loc none pub (s.bind ident) none base none (.block (← node) (← items.mapM fun i => i))
def struct (s : String) (fields : List (String × B Syntax.TypeExpr)) (on : Option String := none) : B Syntax.Item := do
  let (loc, list) := (← node, ← node)
  let fields ← fields.mapM fun (x, t) => do
    let l ← node
    let on ← note on
    return Syntax.StructMember.field l on (ident x) (some (← t)) false none
  return .struct loc none false (ident s) none (.present list fields)
def print (e : B Syntax.Expr) : B Syntax.Stmt := do
  return .expr (← node) (.postfix (← node) (← nm "print") [.call (← node) [.value (← e)]])
def call (s : String) (args : List (B Syntax.Expr) := []) : B Syntax.Expr := do
  return .postfix (← node) (← nm s) [.call (← node) ((← args.mapM fun a => a).map .value)]
def two (op : SyntaxKinds.BinaryOp) (a b : B Syntax.Expr) : B Syntax.Expr := do
  return .binary (← node) (← a) [(op, ← b)]

/-! ## Claims -/

def int : Ty := .builtin .int
def top : Types.DeclId := ⟨0, 0⟩
def local_ (x : Local) (t : Ty := int) : String → At → Expr := fun s l => .read (.local l x (id s)) t
def static (t : Ty := int) : String → At → Expr := fun s l => .read (.static l .bare ⟨top, id s⟩) t
def constant (t : Ty := int) : String → At → Expr := fun s l => .const l .bare ⟨top, id s⟩ t
def own (t : Ty := int) : String → At → Expr := fun s l => .read (.member l (.here (.cls (.script top) [])) ⟨top, id s⟩) t
def script (i : UInt32) (file : UInt32 := 0) : Ty := .cls (.script ⟨file, i⟩) []

/-- Whether a program with the claims `k` breaks nothing, and has something in it that the slice has no rule for. -/
def isOpen (k : Claims) (files : List (List (B Syntax.Item))) : Bool :=
  let files := files.map source
  let r := (mirror k files).report files
  r.breaches.isEmpty && !r.outside.isEmpty

/-- The rules that a program breaks with the claims `k`. -/
def breaks (k : Claims) (files : List (List (B Syntax.Item))) : List String :=
  let files := files.map source
  ((mirror k files).report files).breaches.map (·.rule) |>.eraseDups

def main (body : List (B Syntax.Stmt)) : B Syntax.Item := func "f" [] (ty "void") body
def x : B Syntax.Item := var "x" (some (ty "int")) (some (num 1))

/-! ## What has no rule here breaks none

Each of these is legal, or can be for all that the slice knows, and the tree has nothing better to say of it. Where one of them is a breach, `entry` could call a
legal source illegal. -/

def quoted (s : String) : B Syntax.Expr := Trial.quoted s
def none' : B Syntax.Expr := return .literal (← node) .none
def many (es : List (B Syntax.Expr)) : B Syntax.Expr := return .array (← node) (← es.mapM fun e => e)
def of (e : B Syntax.Expr) (m : String) (args : List (B Syntax.Expr)) : B Syntax.Expr := do
  return .postfix (← node) (← e) [.member (← node) (ident m), .call (← node) (← args.mapM fun a => return .value (← a))]
def bool : Ty := .builtin .bool
-- §3.5.1 `in` with items of several types, a format, and a comparison with `None`.
#guard isOpen { value := static, binary := fun _ _ _ => (int, bool) } [[main [print (two .in_ (num 1) (many [num 1, quoted "a"]))]]]
#guard isOpen { value := static, binary := fun _ _ _ => (int, .builtin .string) } [[main [print (two .modulo (quoted "%s") (many [num 1, quoted "a"]))]]]
#guard isOpen { value := static, binary := fun _ _ _ => (int, bool) } [[x, main [print (two .equal (nm "x") none')]]]
#guard isOpen { value := static, literal := .void, method := fun _ => some bool } [[main [print (of (many [none', num 1]) "has" [num 1])]]]
-- §3.5.1d What stands behind such a comparison can read the variable as another type.
def layered (s : String) : B Syntax.TypeExpr := return match ← ty s with | .path p _ => .path p 1 | t => t
def after (l : B Syntax.Expr) (op : SyntaxKinds.BinaryOp) : List (List (B Syntax.Item)) :=
  [[var "x" (some (layered "int")) none, main [print (two op l (two .greater (nm "x") (num 1)))]]]
def reads : Claims := { value := static (.option int), binary := fun _ _ _ => (int, bool) }
#guard isOpen reads (after (two .notEqual (nm "x") none') .and) && !isOpen reads (after (two .equal (num 1) (num 1)) .and)
-- §2.3.3a A function of the engine, §3.5.2.2 a method of a text and one of an object of the engine.
#guard isOpen { value := static, call := fun s l => (.static l .bare ⟨top, id s⟩, int) } [[main [print (call "abs2" [num 1])]]]
#guard isOpen { value := static, method := fun _ => some int } [[main [print (of (quoted "a") "count" [quoted "a"])]]]
#guard isOpen { value := local_ 0 (.cls (.engine (id "Timer")) []), method := fun _ => some (.builtin .string)
                type := fun | "Timer" => (.cls (.engine (id "Timer")), .cls (.engine (id "Timer")) []) | _ => (.void, .void) }
  [[func "g" [("n", ty "Timer")] (ty "void") [print (of (nm "n") "get_class" [])]]]
-- §2.6.3.2a A function that the engine calls. Of another name it is one like any other.
def onTimer (s : String) : List (List (B Syntax.Item)) := [[class_ (some "Inner") [func s [("a", ty "int")] (ty "void") [] false] (some (ty "Timer"))]]
def timers : Claims := { value := static, type := fun | "Timer" => (.cls (.engine (id "Timer")), .cls (.engine (id "Timer")) []) | "void" => (.void, .void) | _ => (.builtin .int, int) }
#guard isOpen timers (onTimer "_process") && isOpen timers (onTimer "_get") && breaks timers (onTimer "_own") == [] && !isOpen timers (onTimer "_own")

/-! ## What is refused -/

-- §2.3.3b `print(x)` with a variable of the class, and `print(b)` with none. The project can have an autoload `b`, so that is no breach.
#guard breaks { value := static } [[x, main [print (nm "x")]]] == []
#guard (List.range 4).all fun i => (breaks { value := local_ i } [[main [
  return .var (← node) (ident "a") (some (← ty "int")) false none, print (nm "b")]]]).contains "2.3.3b"
#guard isOpen { value := static } [[x, main [print (nm "b")]]]
-- §2.3.3b A function's name is no variable.
#guard breaks { value := local_ 0 } [[main [print (nm "f")]]] == ["2.3.3b", "3.7.1.1", "2.2.3"]
-- §2.2.3 A variable is no constant, and §3.3.1a no function.
#guard breaks { value := constant } [[x, main [print (nm "x")]]] == ["2.2.3"]
#guard breaks { value := static, call := fun _ l => (.static l .bare ⟨top, id "x"⟩, .void) } [[x, main [act (call "x")]]] == ["3.3.1a"]
-- §1.3.1a, ch1/literals.pet: letters and digits of any script, and no other character.
#guard ["größe", "名前", "_2", "a٣"].all isName && ["a→b", "→", "2a", "a b", "a\u00a0b", "٣a", ""].all (!isName ·)
-- §1.3.2c `2^63` only behind a minus, and nothing below zero without one.
#guard breaks { value := static } [[main [print (num (-1))]]] == ["1.3.2c"]
#guard breaks { value := static } [[main [print do return .unary (← node) .negate (.literal (← node) .twoTo63)]]] == []
#guard breaks { value := static } [[main [print do return .literal (← node) .twoTo63]]] == ["1.3.2c"]
#guard breaks { value := static } [[main [print do return .unary (← node) .negate (.paren (← node) (.literal (← node) .twoTo63))]]] == ["1.4.2"]
-- §2.3.3a A bare call of the name of a preset function means that one.
def calls (s : String) (t : Ty := .void) : Claims :=
  { value := static, call := fun _ l => (.static l .bare ⟨top, id s⟩, t) }
#guard breaks (calls "g") [[func "g" [] (ty "void") [], main [act (call "g")]]] == []
-- `pow` is one that the slice does not have. One of the slice has a tree of its own, so the call is refused.
#guard isOpen (calls "pow") [[func "pow" [] (ty "void") [], main [act (call "pow")]]]
#guard breaks (calls "len") [[func "len" [] (ty "void") [], main [act (call "len")]]] == ["2.3.3a"]
-- §2.2.2b `_init` is called by `super` alone.
#guard breaks { value := static, call := fun _ l => (.method l (.here (script 0)) ⟨top, id "_init"⟩, .void) }
  [[func "_init" [] (ty "void") [] false, func "g" [] (ty "void") [act (call "_init")] false]] == ["2.2.2b"]
-- §2.6.3.3a Parentheses may not part `super` from its call.
def supers (parted : Bool) : List (B Syntax.Item) :=
  let hit (body : List (B Syntax.Stmt)) := func "g" [] (ty "int") body false
  [class_ (some "Base") [hit [Trial.give (num 1)]], class_ (some "Sub") [hit [Trial.give do
    let (all, group) := (← node, ← node)
    let first := .postfix (← node) (.super (← node)) [.member (← node) (ident "g")]
    return .postfix all (if parted then .paren group first else first) [.call (← node) []]]] (some (ty "Base"))]
def superOf : Claims := { value := static, type := fun
  | "Base" => (.cls (.script ⟨0, 1⟩), script 1)
  | _ => (.builtin .int, int) }
#guard breaks superOf [supers false] == []
#guard breaks superOf [supers true] == ["1.4.2"]
-- §2.2.2a §2.2.2a1 §2.2.2a4 What the engine's class has, and what a base has.
#guard breaks { value := static } [[var "reference" (some (ty "int")) none]] == ["2.2.2a"]
#guard breaks { value := static } [[func "reference" [] (ty "void") []]] == ["2.2.2a"]
#guard breaks { value := static } [[var "free" (some (ty "int")) none]] == ["2.2.2a"]
/-- A struct whose fields can have defaults. -/
def structure_ (s : String) (fields : List (String × B Syntax.TypeExpr × Option (B Syntax.Expr))) : B Syntax.Item := do
  let (loc, list) := (← node, ← node)
  let fields ← fields.mapM fun (x, t, e) => do
    return Syntax.StructMember.field (← node) none (ident x) (some (← t)) false (← maybe e)
  return .struct loc none false (ident s) none (.present list fields)
/-- `S(x = e, ...)` -/
def made_ (s : String) (fields : List (String × B Syntax.Expr) := []) : B Syntax.Expr := do
  return .postfix (← node) (← nm s) [.call (← node) (← fields.mapM fun (x, e) => return .named (← node) ⟨id x, 0⟩ (← e))]
-- §2.3.3a A struct with the name of a preset function does not take the call from it.
#guard ["pow", "print", "S"].map (fun s => breaks { value := static, make := fun _ => some ⟨0, 1⟩ } [[structure_ s [], main [act (made_ s)]]]) == [["2.3.3a"], ["2.3.3a"], []]
def ofArray (es : List (B Syntax.Expr)) (method : String) (args : List (B Syntax.Expr) := []) : B Syntax.Expr := do
  return .postfix (← node) (.array (← node) (← es.mapM fun e => e)) [.member (← node) (ident method), .call (← node) (← args.mapM fun e => return .value (← e))]
/-- What a constant `x` with this value breaks beside `S(a, b = 1)`, `T(b = f())`, `U(s = S(a = 1))` and `D(t = T())`, where `f` is a function. -/
def asConstant (e : B Syntax.Expr) : List String :=
  let struct_ (i : UInt32) : TypeName × Ty := (.struct_ ⟨0, i⟩, .struct_ ⟨0, i⟩ [])
  let places := [("S", 1), ("T", 2), ("U", 3), ("D", 4)]
  breaks { value := constant, call := fun s l => (.static l .bare ⟨top, id s⟩, int), method := fun | "size" | "bsearch" => some int | _ => none
           make := fun s => (places.lookup s).map (⟨0, ·⟩), type := fun s => ((places.lookup s).map struct_).getD (.builtin .int, int) }
    [[structure_ "S" [("a", ty "int", none), ("b", ty "int", some (num 1))], structure_ "T" [("b", ty "int", some (call "f"))],
      structure_ "U" [("s", ty "S", some (made_ "S" [("a", num 1)]))], structure_ "D" [("k", ty "T", some (made_ "T"))],
      func "f" [] (ty "int") [return .return_ (← node) (some (← num 1))], const "x" e]]
-- §3.6.3.1, ch3/constants.pet: a struct of constants, and the methods of a container. No code of the program runs for it, also not for the
-- defaults that are used.
#guard asConstant (made_ "S" [("a", num 2)]) == [] && asConstant (made_ "U") == [] && asConstant (made_ "T" [("b", num 2)]) == []
#guard asConstant (ofArray [num 1] "size") == [] && asConstant (ofArray [num 1] "bsearch" [num 1]) == []
#guard [made_ "T", made_ "D", made_ "S" [("a", call "f")], ofArray [call "f"] "size", ofArray [num 1] "bsearch" [call "f"]].all fun e => asConstant e == ["3.6.3.1"]
-- A constant that a value stands before, whose class it is of.
def behind_ (through : Bool) : List String :=
  breaks { value := constant, type := fun _ => (.cls (.script ⟨0, 1⟩), script 1), new := fun _ => some (.script ⟨0, 1⟩, script 1)
           member := fun e _ l => if through then .const l (.through e) ⟨⟨0, 1⟩, id "a"⟩ int else .field l e 0 int }
    [[class_ (some "Inner") [const "a" (num 1)], const "x" do
      let object : Syntax.Expr := .postfix (← node) (← nm "Inner") [.member (← node) (ident "new"), .call (← node) []]
      return .postfix (← node) (.paren (← node) object) [.member (← node) (ident "a")]]]
#guard behind_ true == ["3.6.3.1"]
-- A constant that a default needs which the constant itself needs.
#guard breaks { value := constant, type := fun | "S" => (.struct_ ⟨0, 1⟩, .struct_ ⟨0, 1⟩ []) | _ => (.builtin .int, int), make := fun _ => some ⟨0, 1⟩ }
    [[structure_ "S" [("b", ty "int", some (nm "x"))], const "x" do
      return .postfix (← node) (.paren (← node) (← made_ "S")) [.member (← node) (ident "b")]]] == ["3.6.3.2"]
/-- What a class that extends `base` breaks by a function of this name. -/
def alsoHas (base name : String) : List String :=
  breaks { value := static, type := fun s => if s == base then (.cls (.engine (id s)), .cls (.engine (id s)) []) else (.void, .void) }
    [[class_ (some "Inner") [func name [] (ty "void") []] (some (ty base))]]
#guard [("Object", "get_class"), ("Object", "free"), ("RefCounted", "reference"), ("Resource", "resource_name"), ("Node", "add_child"), ("Timer", "is_stopped"),
  ("Gradient", "sample")].all fun (base, name) => alsoHas base name == ["2.2.2a"] && alsoHas base "make" == []
def bases : Claims := { value := static, type := fun
  | "Base" => (.cls (.script ⟨0, 1⟩), script 1)
  | "Timer" => (.cls (.engine (id "Timer")), .cls (.engine (id "Timer")) [])
  | "void" => (.void, .void)
  | _ => (.builtin .int, int) }
#guard breaks bases [[class_ (some "Base") [var "a" (some (ty "int")) none], class_ (some "Sub") [class_ (some "b") []] (some (ty "Base"))]] == []
-- §2.2.2a3 An inner class takes the name of any member of a script above it, and of none of the engine (§2.2.2a4). Nothing else takes a name that is there.
def oneName (a b : B Syntax.Item) (more : List (B Syntax.Item) := []) : List String :=
  breaks { bases with type := fun | "Sub" => (.cls (.script ⟨0, 3⟩), script 3) | s => bases.type s }
    [[class_ (some "Base") [a, class_ (some "Beside") []], class_ (some "Sub") [b] (some (ty "Base"))] ++ more]
#guard [var "a" (some (ty "int")) none, var "a" (some (ty "int")) none false, const "a" (num 1), func "a" [] (ty "void") [], func "a" [] (ty "void") [] false,
  struct "a" [], class_ (some "a") []].all fun a => oneName a (class_ (some "a") []) == []
    && [var "a" (some (ty "int")) none, const "a" (num 1), struct "a" []].all fun b => oneName a b == ["2.2.2a"]
#guard oneName (class_ (some "a") []) (func "a" [] (ty "void") []) == ["2.2.2a"]
-- The class in between has the name now.
#guard oneName (var "a" (some (ty "int")) none) (class_ (some "a") []) [class_ (some "Low") [var "a" (some (ty "int")) none] (some (ty "Sub"))] == ["2.2.2a"]
#guard oneName (var "a" (some (ty "int")) none) (class_ (some "a") []) [class_ (some "Low") [class_ (some "a") []] (some (ty "Sub"))] == []
-- The name means what each class sees.
#guard oneName x (class_ (some "x") []) [func "g" [] (ty "void") []] == []
  && breaks bases [[class_ (some "Base") [x], class_ (some "Sub") [class_ (some "x") [], func "g" [] (ty "void") [print (nm "x")]] (some (ty "Base"))]] == []
-- §2.3.3b The engine's member comes before what stands around the class.
#guard breaks { bases with value := fun s l => .read (.static l .bare ⟨top, id s⟩) int }
  [[var "wait_time" (some (ty "int")) none, class_ (some "Sub") [func "g" [] (ty "void") [print (nm "wait_time")] false] (some (ty "Timer"))]]
  == ["2.3.3b"]
-- §2.3.4 A type in a nearer class hides a variable further out.
#guard breaks { value := static } [[x, class_ (some "Sub") [class_ (some "b") [], func "g" [] (ty "void") [print (nm "x")]]]] == []
#guard isOpen { value := static } [[x, class_ (some "Sub") [class_ (some "x") [], func "g" [] (ty "void") [print (nm "x")]]]]
-- §2.4.1a §2.4.3 Types of another file, and types that a public function names.
def types : Claims := { value := static, type := fun
  | "Account" => (.cls (.script ⟨1, 0⟩), script 0 1)
  | "Hidden" => (.cls (.script ⟨1, 1⟩), script 1 1)
  | "Inner" => (.cls (.script ⟨0, 1⟩), script 1)
  | "S" => (.struct_ ⟨0, 1⟩, .struct_ ⟨0, 1⟩ [])
  | "void" => (.void, .void)
  | _ => (.builtin .int, int) }
def account (pub : Bool) : List (B Syntax.Item) :=
  [return .className (← node) (ident "Account") none, class_ (some "Hidden") [] none pub]
#guard breaks types [[func "f" [("a", tyIn "Account" "Hidden")] (ty "void") []], account true] == []
#guard breaks types [[func "f" [("a", tyIn "Account" "Hidden")] (ty "void") []], account false] == ["2.4.1a"]
#guard breaks types [[class_ (some "Inner") [], func "f" [("a", ty "Inner")] (ty "void") []]] == []
#guard breaks types [[class_ (some "Inner") [], func "f" [("a", ty "Inner")] (ty "void") [] true true]] == ["2.4.3"]
-- §3.5.2.2b What stands behind a dot is a key of a dictionary, if it is no method of one.
def keys : Claims := { value := local_ 0 (.builtin .bareDict), member := fun e s l => .read (.key l e (id s) .toVariant .variant) .variant
                       type := fun | "Dictionary" => (.builtin .bareDict, .builtin .bareDict) | _ => (.void, .void) }
def keyed (s : String) : B Syntax.Item := func "g" [("d", ty "Dictionary")] (ty "void")
  [print do return .postfix (← node) (← nm "d") [.member (← node) (ident s)]]
#guard breaks keys [[keyed "x"]] == [] && breaks keys [[keyed "size"]] == ["3.5.2.2b"]
-- §2.1.1.2 The name of a file's class is new.
def named (s : String) : List (B Syntax.Item) := [return .className (← node) (ident s) none]
#guard breaks types [named "Account", named "Other"] == []
#guard breaks types [named "Account", named "Account"] == ["2.1.1.2"]
-- A class of the engine, a type of the language, and a type of the engine without objects.
#guard ["Sprite2D", "String", "Color", "int"].all fun s => breaks types [named s] == ["2.1.1.2a"]
#guard ["Task", "Some", "Ord"].map (fun s => breaks types [named s]) == [["2.1.1.2b"], ["2.1.1.2c"], ["2.1.1.2d"]]
-- §1.4.1 A class without a name, which the parser reports. The tree has none either.
#guard breaks types [[class_ none []]] == ["1.4.1", "key"]
-- §3.2.2g §3.6.3.1 Two that only depend on each other.
#guard breaks { value := static } [[var "a" (some (ty "int")) (some (nm "b")), var "b" none (some (num 1))]] == ["5.1.1"]
#guard breaks { value := static } [[var "b" none (some (num 1)), var "a" none (some (nm "b"))]] == []
#guard (breaks { value := static } [[var "a" none (some (nm "b")), var "b" none (some (nm "a"))]]).contains "3.2.2g"
#guard (breaks { value := constant } [[const "a" (nm "b"), const "b" (nm "a")]]).contains "3.2.2g"
#guard breaks { value := constant } [[const "a" (nm "b"), const "b" (num 1)]] == []
-- §3.6.3.2 A constant that is certain to fail.
#guard breaks { value := constant } [[const "a" (two .divide (num 1) (num 1))]] == []
#guard breaks { value := constant } [[const "a" (two .divide (num 1) (num 0))]] == ["3.6.3.2"]
-- §5.1.1 A read that is certain to come too early, and one that a call may have made good.
#guard breaks { value := static } [[var "a" none (some (two .add (nm "b") (num 1))), var "b" (some (ty "int")) (some (num 1))]] == ["5.1.1"]
#guard breaks { value := own } [[var "a" none (some (nm "b")) false, var "b" (some (ty "int")) none false]] == ["5.1.1"]
#guard breaks { value := own } [[var "b" (some (ty "int")) none false (on := some "late"),
  func "_init" [] (ty "void") [print (nm "b")] false]] == ["5.1.1"]
#guard breaks { value := own, call := fun _ l => (.static l .bare ⟨top, id "f"⟩, .void) } [[var "b" (some (ty "int")) none false (on := some "late"),
  main [], func "_init" [] (ty "void") [act (call "f"), print (nm "b")] false]] == []
-- The slot of another object is not certain to be empty: `c` is there before the new one.
def thing : Claims where
  value s l := match s with
    | "c" => .read (.local l 0 (id s)) (script 2)
    | "x" => .read (.local l 1 (id s)) (script 1)
    | "a" => .read (.local l 1 (id s)) (script 2)
    | _ => .read (.member l (.here (script 2)) ⟨⟨0, 2⟩, id s⟩) (script 1)
  member e s l := if s == "hp" then .read (.member l e ⟨⟨0, 1⟩, id s⟩) int else .read (.member l e ⟨⟨0, 2⟩, id s⟩) (script 1)
  type := fun
    | "S" => (.cls (.script ⟨0, 1⟩), script 1)
    | "T" => (.cls (.script ⟨0, 2⟩), script 2)
    | "int" => (.builtin .int, int)
    | _ => (.void, .void)
def dot (x m : String) : B Syntax.Expr := do return .postfix (← node) (← nm x) [.member (← node) (ident m)]
def set (p e : B Syntax.Expr) : B Syntax.Stmt := do return .assign (← node) .equal (← p) (← e)
def copies (params : List (String × B Syntax.TypeExpr)) (body : List (B Syntax.Stmt)) : List (B Syntax.Item) := [
  class_ (some "S") [var "hp" (some (ty "int")) (some (num 1)) false],
  class_ (some "T") [var "d" (some (ty "S")) none false, func "_init" params (ty "void") body false]]
#guard breaks thing [copies [("c", ty "T")] [set (nm "d") (dot "c" "d")]] == []
#guard breaks thing [copies [("c", ty "T")] [set (dot "c" "d") (nm "d")]] == ["5.1.1"]
-- A write by another way may be to this object, as `super(self, x)` in a derived class makes it.
#guard breaks thing [copies [("c", ty "T"), ("x", ty "S")] [set (dot "c" "d") (nm "x"), print (dot "d" "hp"), set (nm "d") (nm "x")]] == []
#guard breaks thing [copies [("c", ty "T"), ("x", ty "S")] [print (dot "d" "hp"), set (nm "d") (nm "x")]] == ["5.1.1"]
-- §6.3.1a A reflected member may not have the name that the engine keeps. Another one may.
#guard breaks types [[func "script" [] (ty "void") [] false false (some "reflect")]] == ["6.3.1a"]
#guard breaks types [[var "script" (some (ty "int")) none false false (some "reflect")]] == ["6.3.1a"]
#guard breaks types [[func "script" [] (ty "void") [] false]] == []
-- §3.6.2 A struct whose field gets its first value from a function has a value by itself, but none can be made.
def endless (init : B Syntax.Expr) : List (B Syntax.Item) := [
  (do return .struct (← node) none false (ident "S") none (.present (← node)
    [.field (← node) none (ident "a") (some (← ty "S")) false (some (← init))])),
  func "make" [] (ty "S") [Trial.give (call "make")], var "x" (some (ty "S")) none]
#guard (breaks { types with call := fun s l => (.static l .bare ⟨top, id s⟩, .struct_ ⟨0, 1⟩ []) } [endless (call "make")]).contains "3.6.2"
-- §3.2.4h No array type is made up for a literal whose items are compared one by one.
def looks : Claims := { types with
  literal := .void
  method := fun
    | "has" => some (.builtin .bool)
    | "find" | "rfind" | "count" => some int
    | "erase" => some .void
    | _ => none }
def list (es : List (B Syntax.Expr)) : B Syntax.Expr := do return .array (← node) (← es.mapM fun e => e)
def flt (x : Float) : B Syntax.Expr := do return .literal (← node) (.float x.toBits)
def look (m : String) (es : List (B Syntax.Expr)) (args : List (B Syntax.Expr)) : List (B Syntax.Item) :=
  [main [print do return .postfix (← node) (← list es) [.member (← node) (ident m), .call (← node) ((← args.mapM fun a => a).map .value)]]]
/-- What the tree prints, if the verifier accepts it. -/
def prints (k : Claims) (items : List (B Syntax.Item)) : Option (List String) :=
  let p := mirror k [source items]
  if !(p.report [source items]).accepted then none else match p.step p.start none (.call "f" []) with
  | .ok (w, _) => some (Obs.showsAll w.log.toList)
  | .error _ => none
-- §4.4.2a: 9007199254740993 is not 9007199254740992, and neither is the nearest `float`.
#guard prints looks (look "has" [num 9007199254740993, flt 0] [num 9007199254740992]) == some ["false"]
#guard prints looks (look "has" [num 9007199254740993, flt 0] [num 9007199254740993]) == some ["true"]
#guard prints looks (look "find" [flt 2, num 1, flt 1] [num 1]) == some ["1"]
#guard prints looks (look "rfind" [flt 2, num 1, flt 1] [num 1]) == some ["2"]
#guard prints looks (look "find" [flt 2, num 1, flt 1] [num 1, num 2]) == some ["2"]
#guard prints looks (look "count" [flt 2, num 1, flt 1] [num 1]) == some ["2"]
#guard prints looks (look "has" [Trial.quoted "a"] [do return .literal (← node) (.stringName "a")]) == some ["true"]
#guard prints looks (look "has" [] [num 1]) == some ["false"]
/-- The same with a made-up type: the items are widened to it. -/
def madeUp (t : Ty) : List String :=
  let s := source (look "has" [num 9007199254740993, flt 0] [num 9007199254740992])
  let p := mirror { looks with literal := .array t } [s]
  let into : Into → Into | .mk e _ _ => .mk e (if e.ty == t then .same else if t == .variant then .toVariant else .widen) t
  let stmt : Stmt → Stmt
    | .expr l (.print pl n [.method ml (.array al es ty) link args t]) => .expr l (.print pl n [.method ml (.array al (es.map into) ty) link args t])
    | s => s
  let p := { p with files := p.files.map fun f => { f with classes := f.classes.map fun c =>
    { c with funcs := c.funcs.map fun f => { f with body := f.body.map stmt } } } }
  (Program.report p [s]).breaches.map (·.rule)
#guard madeUp (.builtin .float) == ["3.2.4h"] && (madeUp .variant).contains "3.2.4h"
-- An item that `==` does not compare, another method, and `void` anywhere else.
#guard breaks looks [look "has" [num 1, Trial.quoted "a"] [num 1]] == ["3.2.4h"]
#guard !(breaks { looks with method := fun _ => some int } [look "size" [num 1] []]).isEmpty
#guard !(breaks looks [[var "a" none (some (list [num 1]))]]).isEmpty
#guard breaks { looks with method := fun _ => some .void } [[main [act do
  return .postfix (← node) (← list [num 1]) [.member (← node) (ident "append"), .call (← node) [.value (← num 2)]]]]] == ["3.2.4h"]
-- §2.5i What crosses to the host, and §2.1.2.1 a field without annotations.
#guard breaks types [[struct "S" [("a", ty "int")], func "f" [("a", ty "S")] (ty "void") [] false]] == []
#guard breaks types [[struct "S" [("a", ty "int")], func "f" [("a", ty "S")] (ty "void") [] false false (some "reflect")]] == ["2.5i"]
#guard breaks types [[struct "S" [("a", ty "int")] (some "late")]] == ["2.1.2.1"]
-- §3.2.1b Two literals have the type of their items, whatever they could have.
def compare (t : Ty) : Claims := { value := static, item := t, binary := fun _ a _ => (a.ty, .builtin .bool) }
#guard breaks (compare int) [[main [print (two .equal (do return .array (← node) []) (do return .array (← node) []))]]] == ["3.2.3"]

/-! ## Which function a name means

`Base` is class 1 and `Sub` class 2 of the file, which `f` belongs to. -/

def base : Types.DeclId := ⟨0, 1⟩
def sub : Types.DeclId := ⟨0, 2⟩
/-- `t`: the type of what the functions give. `x`: that of a parameter. -/
def family (t : Ty := int) (x : Ty := t) : Claims where
  value s l :=
    if ["Base", "Sub"].contains s then .read (.static l (.named [⟨l, id s⟩]) ⟨base, id "shared"⟩) .void
    else if s == "x" then .read (.local l 0 (id s)) x
    else if s == "v" then .read (.static l .bare ⟨top, id s⟩) (script 1)
    else .read (.static l .bare ⟨top, id s⟩) t
  call s l := (if s == "by_name" then .method l (.here (script 1)) ⟨base, id s⟩ else .static l .bare ⟨base, id s⟩, t)
  member e s l := match e with
    | .read (.static _ (.named p) _) .void => .read (.static l (.named p) ⟨if s == "shared" then sub else base, id s⟩) t
    | e => .read (.member l e ⟨sub, id s⟩) t
  on s := if s == "new" then none else some fun l e =>
    let of (isSub : Bool) : Member := ⟨if s == "by_make" || isSub && s == "make" then sub else base, id s⟩
    match e with
    | .read (.static _ (.named p) _) .void => (.static l (.named p) (of (p.any (·.id == id "Sub"))), t)
    | e => (if ["by_name", "g"].contains s then .method l e (of false) else .static l (.through e) (of (e.ty == script 2)), t)
  new := fun | "Base" => some (.script base, script 1) | "Sub" => some (.script sub, script 2) | "Low" => some (.script ⟨0, 3⟩, script 3) | _ => none
  type := fun
    | "Base" => (.cls (.script base), script 1)
    | "Sub" => (.cls (.script sub), script 2)
    | "void" => (.void, .void)
    | "String" => (.builtin .string, .builtin .string)
    | _ => (.builtin .int, int)
def gives (s : String) (e : B Syntax.Expr) (static := true) : B Syntax.Item := func s [] (ty "int") [Trial.give e] static
/-- What is behind a name: `C.new().m()`, `C.m()`, `x.m()`, `C.m`. -/
def behind (x : String) (links : List (B Syntax.Link)) : B Syntax.Expr := do return .postfix (← node) (← nm x) (← links.mapM fun l => l)
def calls_ (m : String) (args : List (B Syntax.Expr) := []) : List (B Syntax.Link) :=
  [return .member (← node) (ident m), return .call (← node) (← args.mapM fun a => return .value (← a))]
def new_ (c m : String) : B Syntax.Expr := behind c (calls_ "new" ++ calls_ m)
/-- `super()` and `super.m()` -/
def above : Option String → B Syntax.Expr
  | none => return .postfix (← node) (.super (← node)) [.call (← node) []]
  | some m => do
    let all ← node
    return .postfix all (.postfix (← node) (.super (← node)) [.member (← node) (ident m)]) [.call (← node) []]
def classes (inBase inSub : List (B Syntax.Item)) (body : List (B Syntax.Stmt) := []) (more : List (B Syntax.Item) := []) : List (B Syntax.Item) :=
  [class_ (some "Base") inBase, class_ (some "Sub") inSub (some (ty "Base"))] ++ more ++ [main body]
/-- What the tree prints, without the objects that come and go. -/
def says (k : Claims) (items : List (B Syntax.Item)) : List String :=
  ((prints k items).getD ["refused"]).filter fun l => !l.startsWith "made" && !l.startsWith "gone"
def one : B Syntax.Item := gives "make" (num 1)
def two_ : B Syntax.Item := gives "make" (num 2)
def make_ : B Syntax.Expr := call "make"

-- §2.6.3.2e, ch2/static-runs.pet: in a method the object says which one, and so it does in the first value of a member.
#guard says family (classes [one, gives "by_name" make_ false] [two_] [print (new_ "Base" "by_name"), print (new_ "Sub" "by_name")]) == ["1", "2"]
#guard says { family with member := fun e s l => .read (.member l e ⟨base, id s⟩) int } (classes [one, var "first" (some (ty "int")) (some make_) false] [two_]
  [print (behind "Sub" (calls_ "new" ++ [return .member (← node) (ident "first")]))]) == ["2"]
-- Behind a class it is that of the class, and behind a value that of the object, whatever type the value has.
#guard says family (classes [one] [two_] [print (behind "Base" (calls_ "make")), print (behind "Sub" (calls_ "make")), print (new_ "Sub" "make")]) == ["1", "2", "2"]
/-- A variable of the type `Base` that has an object of `Sub`. -/
def v : B Syntax.Item := var "v" (some (ty "Base")) (some (behind "Sub" (calls_ "new")))
#guard says family (classes [one] [two_] [print (behind "v" (calls_ "make"))] [v]) == ["2"]
-- ch2/static-names.pet: in a static function a bare name could mean two. Without a class below that declares it, and behind the name of the
-- class, it means one.
#guard breaks family [classes [one, gives "other" make_] [two_]] == ["2.6.3.2e"]
#guard says family (classes [one, gives "other" make_] [] [print (behind "Sub" (calls_ "other"))]) == ["1"]
#guard says family (classes [one, gives "other" (behind "Base" (calls_ "make"))] [two_] [print (behind "Sub" (calls_ "other"))]) == ["1"]
-- The class below counts however far it is, and one that stands beside does not.
def far (at_ : String) : List String :=
  breaks { family with type := fun s => if s == "Beside" then (.cls (.script ⟨0, 3⟩), script 3) else family.type s }
    [classes [one] [gives "other" make_] [] [class_ (some "Beside") [] (some (ty at_)), class_ (some "Low") [two_] (some (ty "Beside"))]]
#guard far "Sub" == ["2.6.3.2e"] && far "Base" == []
-- A function of a class around is another one than that of a class below.
#guard breaks { family with call := fun s l => (.static l .bare ⟨top, id s⟩, int) }
  [[class_ (some "Base") [gives "other" make_], class_ (some "Sub") [two_] (some (ty "Base")), one]] == []
-- ch2/static-runs.pet: the first value of a static variable is found for its class alone, and `_static_init` runs for it alone.
#guard says family (classes [var "first" (some (ty "int")) (some make_), one] [two_] [print (behind "Sub" [return .member (← node) (ident "first")])]) == ["1"]
#guard says family (classes [func "_static_init" [] (ty "void") [print make_], one] [two_] [print (behind "Sub" (calls_ "make"))]) == ["1", "2"]
-- §5.2.1a3: the class of the function that the object chooses is set up first, and that has failed here while there is an object already.
#guard
  let p := mirror { family with call := fun s l => (.static l .bare ⟨if s == "make" then base else top, id s⟩, int) } [source (classes [one]
    [two_, var "a" (some (ty "int")) (some (call "other")), var "b" (some (ty "int")) (some (two .divide (num 1) (num 0)))]
    [act (behind "Sub" (calls_ "make"))]
    [var "v" (some (ty "Base")) (some (behind "Base" (calls_ "new"))),
      func "other" [] (ty "int") [set (nm "v") (behind "Sub" (calls_ "new")), Trial.give (num 1)],
      func "g" [] (ty "void") [print (behind "v" (calls_ "make"))]])]
  match p.run p.start none [.call "f" [], .call "g" []] with
  | .ok w => ((Obs.showsAll w.log.toList).filter (·.startsWith "!")).map (fun l => ((l.splitOn " ")[1]?).getD "") == ["IntDivByZero", "StaticFailed"]
  | .error _ => false
-- What a class around declares is no member of the object, also where the object has it from there: `Sub` is of the file's class and declares
-- it again, and the file's class is of `Base`, which stands in it.
def extends_ (base : String) : B Syntax.Item := do
  let l ← node
  match ← ty base with
  | .path p _ => return .extends_ ⟨l, .path p⟩
  | _ => return .skipped l
#guard says { family with
      call := fun s l => (.static l .bare ⟨top, id s⟩, int)
      type := fun s => if s == "Low" then (.cls (.script top), script 0) else family.type s }
    [return .className (← node) (ident "Low") none, extends_ "Base", class_ (some "Base") [gives "by_name" make_ false],
      class_ (some "Sub") [two_] (some (ty "Low")), one, main [print (new_ "Sub" "by_name")]]
  == ["1"]
-- §2.6.3.2a: a static method for a static one, and one of an object for such a one.
#guard breaks family [classes [one] [gives "make" (num 2) false]] == ["2.6.3.2a"] && breaks family [classes [gives "make" (num 1) false] [two_]] == ["2.6.3.2a"]
#guard breaks family [classes [one] [func "make" [] (ty "String") [Trial.give (Trial.quoted "2")]]] == ["2.6.3.2d"]

-- §2.6.3.3a, ch2/super-values.pet: `super` with a name in first values and in static functions. Its class is that above the code.
def withSuper : List (B Syntax.Item) := classes [one, gives "g" (num 5) false]
  [var "shared" (some (ty "int")) (some (above (some "make"))), two_, gives "by_make" (above (some "make")), gives "g" (num 6) false,
    var "first" (some (ty "int")) (some (above (some "g"))) false]
  [print (behind "Sub" [return .member (← node) (ident "shared")]), print (behind "Sub" (calls_ "by_make")),
    print (behind "Sub" (calls_ "new" ++ [return .member (← node) (ident "first")]))]
#guard says family withSuper == ["1", "1", "5"]
-- Without a name it stands for the method around it, so there has to be one.
def superIn_ (item : B Syntax.Item) : List String := breaks { family with above := ⟨base, id "make"⟩ } [classes [one] [item]]
#guard superIn_ (gives "make" (above none)) == [] && superIn_ (var "a" (some (ty "int")) (some (above none))) == ["2.6.3.3a"]
  && superIn_ (gives "other" (above none)) == ["2.6.3.3a"]
#guard breaks { family with type := fun s => if s == "S" then (.struct_ ⟨0, 3⟩, .struct_ ⟨0, 3⟩ []) else family.type s }
  [classes [one] [structure_ "S" [("a", ty "int", some (above (some "make")))]]] == ["2.6.3.3a"]
-- §2.6.3.3b §2.2.2b: in a static function it finds static ones alone, and `_init` can run again from a method of the object.
def reaches (m : String) (static : Bool) : List String :=
  breaks family [classes [one, gives "g" (num 5) false, func "_init" [] (ty "void") [] false] [gives "other" (above (some m)) static]]
#guard reaches "make" true == [] && reaches "make" false == [] && reaches "g" false == [] && reaches "g" true == ["2.6.3.3b"]
#guard !(reaches "_init" false).contains "2.6.3.3a" && (reaches "_init" true).contains "2.6.3.3a"
  && (breaks family [classes [func "_init" [] (ty "void") [] false] [var "a" none (some (above (some "_init"))) false]]).contains "2.6.3.3a"

-- §2.6.3.3b §5.1.2.2d2: `super()` in an `_init` runs the one above, which gives `d` its value, and `super.g()` does not.
def startsAbove (m : Option String) : List String :=
  breaks { thing with
      value := fun _ l => .read (.member l (.here (script 2)) ⟨⟨0, 2⟩, id "d"⟩) (script 1)
      new := fun s => if s == "Low" then some (.script ⟨0, 3⟩, script 3) else some (.script ⟨0, 1⟩, script 1)
      above := ⟨⟨0, 2⟩, id "_init"⟩, gives := .void }
    [[class_ (some "S") [], class_ (some "T") [var "d" (some (ty "S")) none false,
        func "_init" [] (ty "void") [set (nm "d") (behind "S" (calls_ "new"))] false, func "g" [] (ty "void") [] false],
      class_ (some "Low") [func "_init" [] (ty "void") [act (above m)] false] (some (ty "T")), main [act (behind "Low" (calls_ "new"))]]]
#guard startsAbove none == [] && startsAbove (some "g") == ["5.1.2.2d2a"]

-- §2.6.3.2d §4.1.1.1b1, ch2/override.pet: a method can take and give what the host sees as the same. The call gives and gets what `Base` says.
def maybeInt : B Syntax.TypeExpr := return match ← ty "int" with | .path p _ => .path p 1 | t => t
def g (x t : B Syntax.TypeExpr) (body : List (B Syntax.Stmt)) : B Syntax.Item := func "g" [("x", x)] t body false
#guard says (family (x := .option int)) (classes [g (ty "int") (ty "int") [Trial.give (num 1)]] [g maybeInt (ty "int") [print (nm "x"), Trial.give (num 7)]]
  [print (behind "v" (calls_ "g" [num 3]))] [v]) == ["Some(3)", "7"]
#guard says (family (.option int)) (classes [func "g" [] maybeInt [Trial.give (nm "w")] false] [func "g" [] (ty "int") [Trial.give (num 7)] false]
  [print (behind "v" (calls_ "g"))] [v, var "w" (some maybeInt) (some (num 1))]) == ["Some(7)"]
#guard breaks family [classes [g maybeInt (ty "int") [Trial.give (num 1)]] [g (ty "int") (ty "int") [Trial.give (num 1)]]] == ["2.6.3.2d"]

-- §3.1.1, ch3/returns.pet and ch3/returns-refused.pet: what gives nothing can stand behind `return` where it is said that nothing is given.
def tells : Claims := { value := local_ 0, call := fun s l => (.static l .bare ⟨top, id s⟩, .void), type := types.type }
def untyped (s : String) (body : List (B Syntax.Stmt)) (static := true) : B Syntax.Item := do
  return .func (← node) none false static false (ident s) none (.present (← node) []) none (some (.present (← node) (← body.mapM fun s => s)))
def g_ (static := true) : B Syntax.Item := func "g" [] (ty "void") [print (num 1)] static
#guard says tells [g_, func "a" [] (ty "void") [Trial.give (call "g"), print (num 2)], main [act (call "a"), print (num 3)]] == ["1", "3"]
#guard breaks tells [[g_, untyped "a" [Trial.give (call "g")]]] == ["3.1.1"] && !(breaks tells [[g_, func "a" [] (ty "int") [Trial.give (call "g")]]]).isEmpty
#guard breaks tells [[g_, func "a" [] (ty "void") [Trial.give (num 1)]]] == ["3.2.2f"]
-- §3.2.1a A tree for a function that returns `float` must show the conversion of `1` to `float`.
def givesOne (t : String) := breaks { value := static } [[func "a" [] (ty t) [Trial.give (num 1)]]]
#guard givesOne "float" == ["3.2.1a"] && givesOne "int" == []
#guard breaks { tells with type := family.type } [[class_ (some "Base") [g_ false], class_ (some "Sub") [untyped "g" [Trial.give (call "a")] false] (some (ty "Base")),
  func "a" [] (ty "void") []]] == []

-- §4.1.1.1 Each operand is evaluated once, and they are in the order of the text.
def loud (s : String) (n : Int64) : B Syntax.Item := func s [] (ty "int") [print (num n), Trial.give (num n)]
#guard says { value := static, call := fun s l => (.static l .bare ⟨top, id s⟩, .builtin .int) }
  [loud "a" 1, loud "b" 2, main [print (two .subtract (call "a") (call "b"))]] == ["1", "2", "-1"]
-- §2.2.3a §2.2.3a2 A variable without a first value has that of its type.
#guard says { value := static } [var "x" (some (ty "int")) none, main [print (nm "x")]] == ["0"]

-- §2.2.2a2 §2.2.2a4, ch2/override.pet: the functions that the engine calls are its own names too. `_static_init` is none of them.
def ofNode (name : String) : List String :=   -- `Timer` is a Node.
  breaks bases [[class_ (some "Inner") [var name (some (ty "int")) (some (num 0)) false] (some (ty "Timer"))]]
#guard ["_init", "_ready", "_process", "_get", "_notification"].all (ofNode · == ["2.2.2a"]) && ofNode "_static_init" == [] && ofNode "make" == []
-- Of a class that is no Node, only what the engine calls on every object.
def ofPlain (name : String) : List String := breaks bases [[class_ (some "Inner") [var name (some (ty "int")) (some (num 0)) false]]]
#guard ofPlain "_ready" == [] && ofPlain "_process" == [] && ["_init", "_notification", "_get"].all (ofPlain · == ["2.2.2a"])
def classOfNode (name : String) : List String :=
  breaks bases [[class_ (some "Inner") [class_ (some name) []] (some (ty "Timer"))]]
#guard ["add_child", "is_stopped", "free", "paused", "_ready", "_notification", "_init"].all (classOfNode · == ["2.2.2a"]) && classOfNode "make" == []
-- §3.1.1.2e A truth value is no number, whatever conversion is claimed, and a number goes to one by none.
/-- What `var x: int = e` breaks with each conversion that there is. -/
def byEach (e : B Syntax.Expr) : List (List String) :=
  let files := [source [var "x" (some (ty "int")) (some e)]]
  [.same, .upcast, .widen, .option, .result, .settled, .toVariant, .toBare].map fun (kind : Types.ConvKind) =>
    let p : Program := mirror { value := static } files
    let claimed (v : Var) : Var := { v with init := v.init.map fun | (root, .mk e _ t) => (root, .mk e kind t) }
    let p := { p with files := p.files.map fun (f : File) => { f with classes := f.classes.map fun (c : Class) => { c with statics := c.statics.map claimed, vars := c.vars.map claimed } } }
    (p.report files).breaches.map (·.rule)
#guard byEach (do return .literal (← node) (.bool true)) == List.replicate 8 ["3.1.1"]
#guard byEach (num 1) == [] :: List.replicate 7 ["3.1.1"]

-- §3.5.1e2 §4.4.2b §6.1.2.1a3, ch4/compare.pet: two numbers in Variants by their values. Two NAN are not equal, and what is within is compared by kind.
def held (x y : B Syntax.Expr) (op : SyntaxKinds.BinaryOp := .equal) : List String :=
  says { looks with value := static .variant, binary := fun _ _ _ => (.variant, .builtin .bool), type := fun | "void" => (.void, .void) | _ => (.variant, .variant) }
    [var "v" (some (ty "Variant")) (some x), var "w" (some (ty "Variant")) (some y), main [print (two op (nm "v") (nm "w"))]]
#guard held (num 2) (flt 2) == ["true"] && held (flt 2) (num 2) == ["true"] && held (num 2) (flt 2) .notEqual == ["false"] && held (num 2) (flt 2.5) == ["false"]
#guard held (num 9007199254740993) (flt 9007199254740992) == ["false"] && held (num 1) (do return .literal (← node) (.bool true)) == ["false"]
#guard held (num 1) (Trial.quoted "1") == ["false"] && held (flt (0.0 / 0.0)) (flt (0.0 / 0.0)) == ["false"]
-- §3.1.1.3b §3.5.1e2 The empty int? equals its Variant and goes inside the outer Some of a Variant?.
#guard says { looks with value := fun s => static (if s == "x" then .option int else if s == "v" then .variant else .option .variant) s
                         binary := fun _ _ _ => (.variant, .builtin .bool)
                         type := fun | "Variant" => (.variant, .variant) | s => looks.type s }
  [var "x" (some (layered "int")) none, var "v" (some (ty "Variant")) none, var "w" (some (layered "Variant")) (some (nm "x")),
   main [print (two .equal (nm "x") (nm "v")), print (nm "w")]] == ["true", "Some(<null>)"]
-- §3.2.4: written items are told apart by the kind of what a Variant has. Those of an array of numbers are not.
def seeks (m : String) (es : List (B Syntax.Expr)) (x : B Syntax.Expr) : List String :=
  says { looks with value := static .variant, type := fun | "void" => (.void, .void) | _ => (.variant, .variant) }
    (var "v" (some (ty "Variant")) (some x) :: look m es [nm "v"])
#guard seeks "has" [num 1, num 2] (flt 1) == ["false"] && seeks "has" [num 1, num 2] (num 1) == ["true"] && seeks "find" [flt 2, num 1, flt 1] (flt 1) == ["2"]
  && seeks "count" [num 1, Trial.quoted "a", flt 1] (num 1) == ["1"]
def inFloats (x : B Syntax.Expr) : List String :=
  says { looks with value := fun s l => static (if s == "k" then .array (.builtin .float) else .variant) s l, literal := .array (.builtin .float)
                    type := fun | "void" => (.void, .void) | _ => (.variant, .variant) }
    [var "k" none (some (list [flt 1])), var "v" (some (ty "Variant")) (some x), main [print (behind "k" (calls_ "has" [nm "v"]))]]
#guard inFloats (num 1) == ["true"] && inFloats (num 2) == ["false"]

-- §3.2.1h1 §1.4.2b, ch3/keys.pet: `{a = 1}` for a bare dictionary has a StringName, and for keys that are texts these.
def keyedBy (key : Types.ConvKind × Ty) (table : Ty) (args : List String) : List String :=
  let d : B Syntax.Expr := do return .dict (← node) [.named (← node) "a" (← num 1)]
  says { value := static table, table, key, type := fun
      | "Dictionary" => (.builtin .bareDict, table)
      | "String" => (.builtin .string, .builtin .string)
      | "StringName" => (.builtin .stringName, .builtin .stringName)
      | "Variant" => (.variant, .variant)
      | _ => (.void, .void) }
    [var "d" (some do
        let (loc, part) := (← node, ← node)
        return .path (.mk loc (.mk part (id "Dictionary") (← args.mapM fun s => ty s)) [] none) 0) (some d), main [print (nm "d")]]
#guard keyedBy (.toVariant, .variant) (.builtin .bareDict) [] == ["{ &\"a\": 1 }"]
#guard keyedBy (.same, .builtin .string) (.dict (.builtin .string) .variant) ["String", "Variant"] == ["{ \"a\": 1 }"]
#guard keyedBy (.widen, .builtin .stringName) (.dict (.builtin .stringName) .variant) ["StringName", "Variant"] == ["{ &\"a\": 1 }"]
#guard keyedBy (.same, .builtin .stringName) (.dict (.builtin .stringName) .variant) ["StringName", "Variant"] == ["refused"]

/-! ## Numbers and names -/

/-- What a program breaks whose tree has a class or a struct changed. -/
def changed (files : List (List (B Syntax.Item))) (f : Class → Class) (g : Struct → Struct) : List String :=
  let files := files.map source
  let p := mirror types files
  ((({ p with files := p.files.map fun x => { x with classes := x.classes.map f, structs := x.structs.map g } } : Program).report files).breaches.map
    (·.rule)).eraseDups
def several : List (List (B Syntax.Item)) := [named "Other" ++ [class_ (some "Inner") [], struct "S" [("a", ty "int")]]]
#guard changed several (fun c => c) (fun s => s) == []
#guard changed several (fun c => { c with pub := c.outer.isNone }) (fun s => s) == ["2.4.2"]
#guard changed several (fun c => { c with key := if c.outer.isSome then "script.Inner" else c.key }) (fun s => s) == ["key"]
#guard changed several (fun c => { c with key := "script.Hidden" }) (fun s => s) == ["1.3.1a"]
#guard changed several (fun c => c) (fun s => { s with key := "script.S" }) == ["key"]
#guard changed several (fun c => c) (fun s => { s with fields := s.fields.map fun f => { f with piece := "a" } }) == ["piece"]
def nested : List (List (B Syntax.Item)) := [[class_ (some "Inner") [func "g" [] (ty "void") [], var "a" (some (ty "int")) none]]]
#guard changed nested (fun c => c) (fun s => s) == []
#guard changed nested (fun c => { c with funcs := c.funcs.map fun f => { f with piece := "g" } }) (fun s => s) == ["piece"]
#guard changed nested (fun c => { c with statics := c.statics.map fun f => { f with piece := "" } }) (fun s => s) == ["piece"]
#guard changed several (fun c => c) (fun s => { s with fields := s.fields.map fun f => { f with head := { f.head with pub := true } } }) == ["2.4.2"]

def plain : Program := mirror { value := static } [source [x, main [print (nm "x")]]]
def told (p : Program) : List String := (p.report [source [x, main [print (nm "x")]]]).breaches.map (·.rule) |>.eraseDups
#guard told plain == []
#guard told { plain with names := (id "x", "count2") :: plain.names } == ["1.3.1a"]
#guard told { plain with names := (0xFFFE0000, "x") :: plain.names } == ["1.3.1a"]
#guard told { plain with names := plain.names.filter (·.2 != "Node") } == ["2.1.1.3"]
#guard told { plain with names := plain.names.filter (·.2 != "x") } == ["1.4.1", "1.4.2", "piece"]

end Meaning.Refused
