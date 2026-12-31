import TestKit.Project
import Meaning.Tree

namespace TestKit.Candidate
open Types (Ty NameId)
open Meaning

structure Body where
  state : Check.St
  root : UInt32
  index : UInt32 → UInt32

def Body.node (b : Body) (l : Syntax.Loc) := b.index l.id - b.index b.root

def Body.at_ (b : Body) (l : Syntax.Loc) : At := .node (l.id - b.root)

def Body.slot (b : Body) (l : Syntax.Loc) := b.state.slot (b.node l)

def Body.operation (b : Body) (l : Syntax.Loc) (i := 0) : Option (List Ty × Ty) := do
  let .ok ⟨_, t, .whole r⟩ := b.state.at_ (.chosen (b.node l) i) | none
  return (r.op.wants, t.ty)

def into (e : Expr) (t : Ty) : Option Into := do
  if e.ty == t then return .mk e .same t
  match e.ty, t with
  | .builtin .int, .builtin .float => return .mk e .widen t
  | _, .variant => return .mk e .toVariant t
  | _, .option _ => return .mk e .option t
  | _, _ => none

def arguments (es : List Expr) (ts : List Ty) : Option (List Into) := do
  guard (es.length == ts.length)
  (es.zip ts).mapM fun (e, t) => into e t

mutual

def expr (b : Body) : Syntax.Expr → Option Expr
  | .literal l v => do
    let t ← (b.slot l).got.own
    return .lit (b.at_ l) v t.ty
  | .name l n => do
    let .ok (.local x) := (b.slot l).thing | none
    let t ← (b.slot l).got.own
    return .read (.local (b.at_ l) x n) t.ty
  | .array l es => do
    let .ok t := (b.slot l).got.type | none
    let .array elem := t.ty | none
    let values ← exprs b es
    return .array (b.at_ l) (← arguments values (List.replicate values.length elem)) t.ty
  | .paren _ e => expr b e
  | .unary l op e => do
    let ([s], t) ← b.operation l | none
    return .unary (b.at_ l) op (← into (← expr b e) s) t
  | .binary l e rest => do chain b l 0 (← expr b e) rest
  | .postfix _ (.name n name) [.call l args] => do
    let .ok (.language Front.Word.print) := (b.slot n).thing | none
    let .ok { target := .oneOf _ .unused, .. } := (b.slot l).callee | none
    return .print (b.at_ l) ⟨b.at_ n, name⟩ (← values b args)
  | .postfix _ obj [.member m (some name), .call l args] => do
    let .ok (.language _) := (b.slot m).thing | none
    let .ok { target := .oneOf _ .read, .. } := (b.slot l).callee | none
    let (receiver :: ts, t) ← b.operation l | none
    let e ← expr b obj
    guard (e.ty == receiver && (receiver matches .array _))
    return .method (b.at_ l) e ⟨b.at_ m, name.name⟩ (← arguments (← values b args) ts) t
  | .postfix _ obj [.subscript l key] => do
    let ([receiver, index], result) ← b.operation l | none
    let e ← expr b obj
    guard (e.ty == receiver && (receiver matches .array _))
    return .read (.item (b.at_ l) e (← into (← expr b key) index)) result
  | _ => none

def chain (b : Body) (l : Syntax.Loc) (i : Nat) (left : Expr) : List (SyntaxKinds.BinaryOp × Syntax.Expr) → Option Expr
  | [] => some left
  | (op, e) :: more => do
    let ([s, u], t) ← b.operation l i | none
    let (s, u) := match s, u with
      | .builtin x, .builtin y => if (Check.Builtin.mixed op x y).isSome then (t, t) else (s, u)
      | _, _ => (s, u)
    let loc := CoreK.Spot.operator (l.id - b.root) i.toUInt32
    chain b l (i+1) (.binary loc op (← into left s) (← into (← expr b e) u) t) more

def exprs (b : Body) : List Syntax.Expr → Option (List Expr)
  | [] => some []
  | e :: es => return (← expr b e) :: (← exprs b es)

def values (b : Body) : List Syntax.Arg → Option (List Expr)
  | [] => some []
  | .value e :: es => return (← expr b e) :: (← values b es)
  | _ => none

end

def written (base : UInt32) (ty : Ty) : Syntax.TypeExpr → Option Written
  | .path (.mk l (.mk m n args) [] none) layers => do
    let loc := fun (x : Syntax.Loc) => CoreK.Spot.node (x.id - base)
    let (means, params) : TypeName × List Written ← match ty.peel.2, args with
      | .void, [] => some (.void, [])
      | .variant, [] => some (.variant, [])
      | .builtin k, [] => some (.builtin k, [])
      | .array t, [x] => (written base t x).map fun w => (.builtin .bareArray, [w])
      | _, _ => none
    return .path (loc l) (.mk (loc m) n params means) [] layers.toNat
  | _ => none

def statement (b : Body) (ret : Ty) : Syntax.Stmt → Option Stmt
  | .var l (some name) type _ init => do
    let x ← b.state.locals.findIdx? (·.decl.node == b.node l)
    let .ok ty := (b.state.local x).type | none
    let w ← type.mapM (written b.root ty.ty)
    let v ← init.mapM fun e => do into (← expr b e) ty.ty
    return .var (b.at_ l) x name.name w ty.ty v
  | .expr l e => return .expr (b.at_ l) (← expr b e)
  | .return_ l v => return .ret (b.at_ l) (← v.mapM fun e => do into (← expr b e) ret)
  | .pass l => some (.pass (b.at_ l))
  | _ => none

def function (p : Front.Check.Program.Project) (file : Front.Check.Program.File)
    (text : NameId → String) (index : UInt32 → UInt32) : Syntax.Item → Option Func
  | .func l notes pub static false (some name) none (.present _ ps) result (some (.present root stmts)) => do
    let f ← file.cls.funcs.find? (·.name == text name.name)
    guard (ps.length == f.req.length)
    let annotations ← ((notes.map (·.items)).getD []).mapM fun
      | .mk a (some n) false [] => some (⟨.node a.id, n.name⟩ : Name)
      | _ => none
    let params ← (ps.zip f.req).mapM fun
      | (.mk x false (some n) w false false none, t) => do
        return (⟨.node x.id, n.name, ← w.mapM (written 0 t), t⟩ : Param)
      | _ => none
    let id : Front.BodyId := ⟨f.decl, .func⟩
    let ⟨k, t⟩ ← file.bodies.find? (·.1 == id)
    let .ready _ _ _ _ state reports := p.inspect k t | none
    guard (!reports.any Out.Diag.isError)
    let b : Body := { state, root := root.id, index }
    return { head := { loc := .node l.id, name := name.name, pub, annotations }, piece := f.name,
             static, params, ret := f.ret, type := ← result.mapM (written 0 f.ret),
             root := root.id, body := ← stmts.mapM (statement b f.ret) }
  | _ => none

structure Proposal where
  program : Program
  whole : Bool
  byte : CoreK.Loc → Option Nat

def propose (path : String) (bytes : ByteArray) (raw : Grammar.Source) : Except String Proposal := do
  let .file l items := raw.root | throw "no file"
  let input := items.filter fun i => !(i matches .comment .. | .pass ..)
  unless input.all (fun i => i matches .func .. | .enum .. | .struct .. | .class_ ..) do
    throw "other declarations"
  let ns := Project.names raw.names.toList
  let p := Front.Check.Program.project (Project.host ns) { debug := true, scripts := [{ path, bytes }] }
  let [.ok file] := p.files | throw "no class"
  let cls := file.cls
  if !file.problems.isEmpty || cls.initializer.isSome || cls.startup.isSome then throw "class setup or unavailable class"
  let nodes := raw.root.raw.nodes.toArray
  let order := Array.replicate raw.firsts.size (0 : UInt32)
  let order := nodes.zipIdx.foldl (init := order) fun a (r,i) => a.setIfInBounds r.loc.id.toNat i.toUInt32
  let index := fun (n : UInt32) => order[n.toNat]?.getD 0
  let names := (raw.names.toList ++ ["Object", "RefCounted", "Resource", "PackedScene", "Node"]).eraseDups
  let text := fun (n : NameId) => names[n.toNat]?.getD ""
  let funcs := input.filterMap (function p.toProject file text index)
  if funcs.isEmpty then throw "no supported function"
  let some (.engine base) := cls.parent | throw "other base"
  let c : Class := { id := cls.decl, name := none, loc := .node l.id, key := (Front.Sym.of cls.name .self).text,
                     base := .engine (names.idxOf (ns.text base)).toUInt32, funcs }
  let program : Program := { files := [{ classes := [c] }], names := names.zipIdx.map fun (s,i) => (i.toUInt32, s) }
  let byte (loc : CoreK.Loc) : Option Nat := do
    let .code name (some .func) spot := loc | none
    let f ← funcs.find? (·.piece == name)
    let word ← Front.Check.Program.Scripts.word nodes 0 (match spot with
      | .node i => .node (index (f.root + i))
      | .name i => .name (index (f.root + i))
      | .operator i j => .operator (index (f.root + i)) j)
    return (← raw.words[word.toNat]?).place
  return { program, whole := funcs.length == input.length, byte }

end TestKit.Candidate
