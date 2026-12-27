module

public import Front.Check.Program.Context
public import Front.Check.Program.Given
public import Front.Check.Body
public import Front.TreeDecode

public section

/-
The classes that the code of a file goes by, though its program may have nothing of them.

A constant leaves only its value in the program, and another name for a type only that type. Both change with the
declaration of a class that no row of the program would name. So each name in the code counts for what it stands for
before that is looked through: the class that it is, or the one that declares it. A name behind a dot is looked for from
that class upwards, and its row brings all that stands above it (`Emit.scriptClass`). What a name leads to in the end is
in the fingerprint of the class that declares it (`Class.surface`).
-/

namespace Front.Check.Program
open Types Out Syntax

namespace Uses
variable (v : DeclView)

/-- The class or interface that `d` is, or else the one that it stands in. -/
def home (d : DeclId) : List DeclId := ((v.around d).find? fun a => (v.decl? a).any (·.kind matches .cls | .iface)).toList

def ofNamed : Named → List DeclId
  | .decl d _ | .type (.cls (.script d) _) | .type (.iface d _) | .type (.struct_ d _) | .type (.enum_ (.script d) _) => home v d
  | _ => []

def ofSymbol : Symbol → List DeclId
  | .decl d => home v d
  | .file f => home v ⟨f, 0⟩
  | _ => []

def ofThing : Check.Thing → List DeclId
  | .decl d _ | .new { cls := .script d, .. } => home v d
  | .type n => ofNamed v n
  | _ => []

/-- Those by which a written type is found: of each step of its path, and of its arguments. -/
def ofWritten (sc : Front.Scope) (find : Front.Find) (w : Front.Written) : List DeclId :=
  (Check.typesIn w).flatMap fun w =>
    (match v.symbol sc find w with | .ok (some s) => ofSymbol v s | _ => []) ++
    (match v.resolve sc find w with | .ok n => ofNamed v n | _ => [])

/-- The nodes in front of which the local `x` has been declared: those behind its declaration, up to the end of the block that
it stands in (`Check.Step.scope`). `nodes` are those of the body, in preorder. -/
def reach (nodes : List Raw) (x : Check.LocalDecl) : List UInt32 :=
  let inside (n : UInt32) : List UInt32 := ((nodes.find? (·.loc.id == n)).map fun r => r.nodes.map (·.loc.id)).getD []
  ((inside x.block).dropWhile (· != x.node)).drop (inside x.node).length

/-- Those of the body `b`, by what its check has left in `s`. `t` is the tree whose nodes that speaks of (`Check.runIn`). -/
def ofBody (b : BodyId) (t : b.role.Tree) (s : Check.St) : List DeclId :=
  let nodes := (b.role.raws t).flatMap (·.nodes)
  -- Other names for types, the nearest first: that is the last one declared of those that reach a node.
  let aliases := s.locals.toList.reverse.filterMap fun x => match x.alias with
    | .ok (some t) => some (x.decl.name, t, reach nodes x.decl)
    | _ => none
  let scope (n : UInt32) : Front.Scope :=
    { decl := b.owner, locals := aliases.filterMap fun (name, t, nodes) => if nodes.contains n then some (name, t) else none }
  let known (n : UInt32) : Bool := (s.slot n).thing.toOption.isSome
  let written := nodes.flatMap fun r => match r.kind with
    | .typeName => ((TypeExpr.ofRaw? r).map fun t => ofWritten v (scope r.loc.id) .types (.ofType t)).getD []
    -- Where an expression has been taken for a type, the state says nothing of the names in it.
    | .name | .postfixChain => match Expr.ofRaw? r with
      | some e@(.name l _) | some e@(.postfix _ (.name l _) _) =>
        if known l.id then [] else ofWritten v (scope r.loc.id) .all (.ofExpr Front.Word.preload e)
      | _ => []
    | _ => []
  (s.slots.toList.flatMap (fun x => (x.thing.toOption.map (ofThing v)).getD []) ++ written).eraseDups

/-- Those of the arguments of an annotation, by the very steps that find what these are worth (`arguments`). -/
def ofAnnotation (b : BodyId) (t : b.role.Tree) : List DeclId :=
  let args : List Expr := match b, t with
    | ⟨_, .annotation _⟩, .mk _ _ _ args => args
    | _, _ => []
  match (Check.scopeEnv (σ := Unit) b.owner).run v () with
  | (.ok Δ, _) => ofBody v b t ((working args (.ofBody v b Δ)).run v {})
  | _ => []

/-- Those that the types in the head of the declaration `d` go by. -/
def ofHead (d : DeclId) (h : Head) : List DeclId :=
  ((v.decl? d).map fun e => (Check.written d e h Front.Word.preload false).flatMap fun (at_, w) => ofWritten v at_.scope at_.find w).getD []

end Uses

/-- The classes and interfaces of other files that `f` goes by, whose code is `bodies`, each once. -/
def File.uses (v : DeclView) (f : File) (bodies : List BodyResult) : List DeclId :=
  let heads := f.heads.flatMap fun (d, h) => Uses.ofHead v d h
  let related := f.related.flatMap fun t => Uses.ofWritten v { decl := f.cls.decl } .types (.ofType t)
  -- What these are worth is in the rows of the class (`Class.properties`).
  let exports := f.exports.flatMap fun b => Uses.ofAnnotation v b.1 b.2
  ((heads ++ related ++ exports ++ bodies.flatMap (·.uses)).filter fun d => d.file != f.id && d.file != 0).eraseDups

end Front.Check.Program
