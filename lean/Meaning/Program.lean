/-
What the declarations of a program say, for the verifier and the evaluation alike: classes with
their bases, and what a type is made of.
-/
import Meaning.Slice
import Meaning.World

namespace Meaning
open Types (Ty NameId DeclId ClassRef)

/-- §2.1.1.4 -/
def Program.class? (p : Program) (id : DeclId) : Option Class := p.classes.find? (·.id == id)

/-- §2.1.1.3 `c` and the classes of scripts above it, the nearest first. It ends where a base is none of the program's: then
the class is of no class of the engine (`Program.native`), and is refused. -/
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

/-- §2.1.1.3 The class of the engine that a class is of. -/
def Program.native (p : Program) : ClassRef → Option String
  | .engine n => some (p.text n)
  | .script d => (p.class? d).bind fun c => (p.supers c).getLast?.bind fun top => match top.base with
    | .engine n => some (p.text n)
    | .script _ => none

/-- §2.1.1.3 A class of the engine and those above it. One that the slice does not have is alone, and is refused. -/
def engineChain : Nat → String → List String
  | 0, n => [n]
  | fuel + 1, n => n :: match engineClasses.lookup n with
    | some (some b) => engineChain fuel b
    | _ => []

/-- §4.2.2.1 -/
def Program.counted (p : Program) (c : ClassRef) : Bool :=
  (p.native c).any fun n => (engineChain engineClasses.length n).contains "RefCounted"

/-- §2.1.2.1 -/
def Program.struct? (p : Program) (d : DeclId) : Option Struct := p.structs.find? (·.id == d)

/-- §2.3.4 -/
def Class.func? (c : Class) (name : NameId) : Option Func := c.funcs.find? (·.head.name == name)

/-- §2.2.1 A member by the name of its class in Core-E and its own. The verifier has seen that the class is there. -/
def Program.key (p : Program) (m : Member) : String × String := (((p.class? m.of).map (·.key)).getD "?", p.text m.name)

/-- §6.4.2c -/
def Program.shape (p : Program) : Ty → Shape
  | .option t => .option (p.shape t)
  | .array t => .array (p.shape t)
  | .dict k v => .dict (p.shape k) (p.shape v)
  | .struct_ d _ => .struct_ (((p.struct? d).map (·.key)).getD "?")
  | _ => .plain

/-- §6.4.2c -/
def Program.shapes (p : Program) : List (String × List (String × Shape)) :=
  p.structs.map fun s => (s.key, s.fields.map fun f => (p.text f.head.name, p.shape f.ty))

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

/-- §3.5.2.2 The types of the arguments of a method. -/
def Into.types : List Into → List Ty
  | [] => []
  | e :: es => e.to :: Into.types es

/-- §2.3.4 -/
def Callee.func : Callee → Member
  | .static _ _ m | .method _ _ m | .super _ _ m => m

end Meaning
