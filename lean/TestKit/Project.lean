import Front.Check.Program

namespace TestKit.Project
open Front Types

structure EngineClass where
  name : String
  base : Option String
  virtuals : List (String × List (String × Builtin)) := []
  methods : List String := []

def classes : List EngineClass := [
  { name := "Object", base := none, methods := ["free"] },
  { name := "RefCounted", base := "Object" },
  { name := "Resource", base := "RefCounted" },
  { name := "Node", base := "Object"
    virtuals := [("_ready", []), ("_enter_tree", []), ("_exit_tree", []), ("_process", [("delta", .float)]), ("_physics_process", [("delta", .float)])] },
  { name := "CanvasItem", base := "Node", virtuals := [("_draw", [])] },
  { name := "Node2D", base := "CanvasItem" }]

structure Names where
  texts   : Array String
  numbers : Std.HashMap String NameId

def Names.of (texts : List String) : Names :=
  texts.foldl (init := ⟨#[], {}⟩) fun all s =>
    if all.numbers.contains s then all else ⟨all.texts.push s, all.numbers.insert s all.texts.size.toUInt32⟩

def Names.number (ns : Names) (s : String) : NameId := (ns.numbers[s]?).getD 0xFFFFFFFF
def Names.text (ns : Names) (n : NameId) : String := (ns.texts[n.toNat]?).getD ""

def classOf (ns : Names) (c : ClassRef) : Option EngineClass :=
  match c with
  | .engine n => classes.find? (·.name == ns.text n)
  | .script _ => none

def upward (c : EngineClass) : Nat → List EngineClass
  | 0 => []
  | n + 1 => c :: ((c.base.bind fun b => classes.find? (·.name == b)).elim [] (upward · n))

def chain (c : EngineClass) : List EngineClass := upward c classes.length

def EngineClass.method? (c : EngineClass) (ns : Names) (m : String) : Option HostMember :=
  match c.virtuals.lookup m with
  | some params => some (.method { params := params.map fun (x, t) => { name := ns.number x, type := .builtin t }, result := .void, virtual := true })
  | none => if c.methods.contains m then some (.method { params := [], result := .void }) else none

def host (ns : Names) : (q : Question) → q.Ans
  | .text n => ns.text n
  | .name s => ns.number s
  | .global n => ((classes.find? (·.name == ns.text n)).map fun _ => Global.host (.engine n)).toList
  | .hostClass c => (classOf ns c).map fun e =>
      { base := e.base.map fun b => .engine (ns.number b), depth := (chain e).length - 1, create := none }
  | .hostNames c => (classOf ns c).elim [] fun e => (e.virtuals.map (·.1) ++ e.methods).map ns.number
  | .hostMember (.cls c) n => (classOf ns c).bind fun e =>
      (chain e).findSome? fun up => (up.method? ns (ns.text n)).map (some (.engine (ns.number up.name)), ·)
  | _ => default

def names (written : List String) : Names :=
  Names.of (words.toList ++ classes.flatMap (fun c => c.name :: c.methods ++ c.virtuals.flatMap fun m => m.1 :: m.2.map (·.1)) ++ written ++
    (List.range 16).map (s!"_{·}") ++ ["message", "REQUESTED", "OWNER_FREED", "AWAITED_FREED"])

end TestKit.Project
