/-
Whether chapters 2 and 3 allow the choices of a tree. It goes down the tree once and looks
at each choice by itself. It never searches: what it needs to know, the tree says, and where
it does not, the tree is to say more.

The relations on types are those of lean/Types, asked through the functions that are proved
to decide them. New here are the tables that they leave to the checker (Types/Spec.lean):
operators, methods of containers, properties, what may be written, and which names a place
sees.

This is the form with some of its cases: the others give the breach `later`, so no tree with
one of them passes.
-/
import Meaning.Rules
import Meaning.Source
import Types.Dec.Common

namespace Meaning
open Types (Ty Hier NameId DeclId)
open SyntaxKinds (BinaryOp)

/-- §3.1.1 A choice that a rule does not allow, or `later` for a form without its rule yet. -/
structure Breach where
  rule : String
  loc : At
  deriving DecidableEq, Repr

/-- §2.3.3b What the code sees. -/
structure Ctx where
  H : Hier
  file : File
  /-- §2.3.3b The class that the code is in, and whether there is a `self`. -/
  cls : DeclId
  self : Bool
  ret : Ty
  /-- §3.7.1.1 Name, type and whether it has a value, by number. A body of this slice is one
  block without branches, so no paths meet. -/
  locals : List (NameId × Ty × Bool) := []

/-- §3.1.1 -/
def need (rule : String) (loc : At) (ok : Bool) : List Breach := if ok then [] else [⟨rule, loc⟩]

/-- §3.1.1 -/
def unstated (loc : At) : List Breach := [⟨"later", loc⟩]

/-- §3.5.1a §3.5.1e2 §3.5.1e3 §3.5.1e5 §3.5.2.2a The one row of an operator for operands of the types
`s` and `t`: what each is converted to, and the type of the result. A comparison leaves its
operands as they are (§4.4.2a). -/
def row (H : Hier) (op : BinaryOp) (s t : Ty) : Option (Ty × Ty × Ty) :=
  let int : Ty := .builtin .int
  let float : Ty := .builtin .float
  let compared (ok : Bool) := if ok then some (s, t, .builtin .bool) else none
  match op with
  | .add | .subtract | .multiply | .divide | .modulo | .power =>
    if H.isNumeric s && H.isNumeric t then
      if s = float || t = float then if op == .modulo then none else some (float, float, float)
      else some (int, int, int)
    else if op == .add && s.isText && t.isText then some (s, t, .builtin .string)
    else match op, s with
      | .add, .array _ => if s = t then some (s, s, s) else none
      | _, _ => none
  | .equal | .notEqual => compared (Types.eqable H [] {} {} s t)
  | .less | .lessEqual | .greater | .greaterEqual => compared (Types.orderable H [] s t)
  | _ => none

mutual

/-- §3.2.3 What the common type of a literal's items is worked out from. -/
def Expr.src : Expr → Types.Src
  | .array _ es _ => .array (Into.srcs es)
  | .lit _ .none _ | .lit _ .null _ => .none
  | e => .val {} e.ty

/-- §3.2.3 -/
def Into.srcs : List Into → List Types.Src
  | [] => []
  | .mk e _ _ :: es => e.src :: Into.srcs es

end

/-- §4.1.3.1a -/
def Expr.loc : Expr → At
  | .lit l .. | .self l _ | .const l .. | .field l .. | .array l .. | .dict l .. | .unary l .. | .binary l ..
  | .logic l .. | .call l .. | .method l .. | .change l .. | .new l .. | .make l .. | .print l .. => l
  | .read s _ => s.loc
  | .here _ => .node 0

mutual

/-- §3.2.1 `want` is the type that the place asks for, `none` where it asks for none. -/
def Expr.check (c : Ctx) (want : Option Ty) : Expr → List Breach
  | .lit loc v t => match v with
    | .int _ | .twoTo63 => need §"1.3.2c" loc (t = .builtin .int)
    | .float _ => need §"1.3.2d" loc (t = .builtin .float)
    | .bool _ => need §"1.3.2a" loc (t = .builtin .bool)
    | .string _ => need §"1.3.2e" loc (t = .builtin .string)
    | .stringName _ => need §"1.3.2e" loc (t = .builtin .stringName)
    | .nodePath _ => need §"1.3.2e" loc (t = .builtin .nodePath)
    | .none | .null => need §"3.2.1g1" loc (want == some t && (t == .variant || t.peel.1 != 0))
  | .read s t => s.check c ++ need §"4.1.1.1" s.loc (s.ty c == some t)
  | .array loc items t => match t with
    | .array u =>
      Into.checkAll c items ++ need §"3.2.1h1" loc (Into.allTo u items)
        ++ (match want with
          | some w => need §"3.2.1h" loc (w.peel.2 == t)
          | none => need §"3.2.3" loc (Types.common c.H [] [.array (Into.srcs items)] == some t))
    | _ => unstated loc
  | .binary loc op l r t =>
    l.check c ++ r.check c ++ need §"3.5.1a" loc (row c.H op l.from_ r.from_ == some (l.to, r.to, t))
  | .call loc (.static name .bare f) args t =>
    Into.checkAll c args
      ++ (match (c.file.classes.find? (·.id == f.of)).bind (·.funcs.find? (·.name == f.name)) with
        | some g => need §"3.3.1a" loc (g.static && Into.areTo (g.params.map (·.2)) args && t == g.ret)
        | none => need §"2.3.3b" name false)
  | .print _ _ args => Expr.checkAll c args
  | .here _ => unstated (.node 0)
  | .self l _ | .const l .. | .field l .. | .dict l .. | .unary l .. | .logic l .. | .call l .. | .method l ..
  | .change l .. | .new l .. | .make l .. => unstated l

/-- §3.5.3b What `print` shows has no type asked for it, and has a value. -/
def Expr.checkAll (c : Ctx) : List Expr → List Breach
  | [] => []
  | e :: es => e.check c none ++ need §"3.5.3b" e.loc (e.ty != .void) ++ Expr.checkAll c es

/-- §3.1.1 The conversion is there and is the one that `s ⇒ t` says. -/
def Into.check (c : Ctx) : Into → List Breach
  | .mk e kind t => e.check c (some t) ++ need §"3.1.1" e.loc (Types.conv c.H [] {} e.ty t == some kind)

/-- §3.1.1 -/
def Into.checkAll (c : Ctx) : List Into → List Breach
  | [] => []
  | e :: es => e.check c ++ Into.checkAll c es

/-- §3.1.1 -/
def Into.from_ : Into → Ty
  | .mk e _ _ => e.ty

/-- §3.2.1h1 -/
def Into.allTo (t : Ty) : List Into → Bool
  | [] => true
  | .mk _ _ u :: es => u == t && Into.allTo t es

/-- §3.3.1a -/
def Into.areTo : List Ty → List Into → Bool
  | [], [] => true
  | t :: ts, .mk _ _ u :: es => u == t && Into.areTo ts es
  | _, _ => false

/-- §2.3.3b §3.7.1.1 §4.5.1a -/
def Slot.check (c : Ctx) : Slot → List Breach
  | .local loc x n =>
    -- The last variable of that name is the one that the name means, and it has a value.
    need §"2.3.3b" loc (c.locals.length - 1 - (c.locals.reverse.findIdx (·.1 == n)) == x && x < c.locals.length)
      ++ need §"3.7.1.1" loc ((c.locals[x]?.map (·.2.2)).getD false)
  | .item _ e i => e.check c none ++ i.check c ++ need §"4.5.1a" e.loc (i.to == .builtin .int)
  | .member l .. | .static l .. | .prop l .. | .entry l .. | .key l .. => unstated l

/-- §2.2.3 §3.5.2.2a The type of what the slot holds, by its declaration or its container. -/
def Slot.ty (c : Ctx) : Slot → Option Ty
  | .local _ x _ => c.locals[x]?.map (·.2.1)
  | .item _ e _ => match e.ty with
    | .array t => some t
    | _ => none
  | _ => none

end

/-- §3.5.5.1 -/
def Place.check (c : Ctx) : Place → List Breach
  | .mk root t [] => root.check c ++ need §"3.5.5.1" root.loc (root.ty c == some t)
  | .mk root .. => unstated root.loc

/-- §3.7.1.1 The breaches of a statement, and what the next one sees. -/
def Stmt.check (c : Ctx) : Stmt → List Breach × Ctx
  | .var loc x n _ t init =>
    (((init.map (Into.check c)).getD []) ++ need §"3.2.2a" loc (init.all (·.to == t))
        ++ need §"2.3.2" loc (x == c.locals.length),
      { c with locals := c.locals ++ [(n, t, init.isSome)] })
  | .assign loc p e => (p.check c ++ e.check c ++ need §"3.2.1a" loc (e.to == p.ty), c)
  | .update loc op p leftKind left right result back =>
    (p.check c ++ right.check c
      ++ need §"3.5.5.3" loc (row c.H op p.ty right.from_ == some (left, right.to, result)
        && Types.conv c.H [] {} p.ty left == some leftKind && Types.conv c.H [] {} result p.ty == some back), c)
  | .expr _ e => (e.check c none, c)
  | .ret loc none => (need §"3.2.2f" loc (c.ret == .void), c)
  | .ret loc (some e) => (e.check c ++ need §"3.2.1a" loc (e.to == c.ret && c.ret != .void), c)
  | .pass _ => ([], c)

/-- §3.7.1.1 -/
def checkBody (c : Ctx) : List Stmt → List Breach
  | [] => []
  | s :: rest => (s.check c).1 ++ checkBody (s.check c).2 rest

/-- §2.3.2 A tree of a function is accepted where this is empty: its choices are allowed, and
its body is the source's. -/
def Func.check (H : Hier) (file : File) (cls : DeclId) (f : Func) (source : List Syntax.Stmt) : List Breach :=
  checkBody { H, file, cls, self := !f.static, ret := f.ret, locals := f.params.map fun (n, t) => (n, t, true) } f.body
    ++ need §"1.4.2" (.node 0) (bodyIs f.body source)

end Meaning
