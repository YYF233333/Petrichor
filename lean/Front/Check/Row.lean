import Front.BuiltinNames
import CoreK.Prims

/- An operation available to constant evaluation. The type indices constrain its uses
in methods.txt and in the signatures read from the host. -/

namespace Check
open Types CoreK

structure Row (ps : List Ty) (r : Ty) where
  name : Lean.Name

/-- A task with any result, as taken by the operations on groups of tasks. -/
def anyTask : Ty := .task (.record [] [])

/-- What a signal with these parameters delivers: nothing, one value, or a tuple of several,
whose names are no part of its type (§3.4.3). In Core-E it is what the record is that a program
gets of it. -/
def payload : List Ty → Ty
  | [] => .void
  | [t] => t
  | ts => .record [] ts

/-- The type of the language that the kind of a primitive's operand is. -/
def kindTy : CoreK.Kind → Ty
  | .bool => .builtin .bool
  | _ => .builtin .int

def core (p : Prim) : Row (p.sig.args.map kindTy) (kindTy p.sig.res) := ⟨.mkSimple p.name⟩

variable {t a e : Ty}
def makeSome : Row [t] (.option t) := ⟨`Some⟩
def makeNone : Row [] (.option t) := ⟨`None⟩
def makeOk : Row [a] (.result a e) := ⟨`Ok⟩
def makeErr : Row [e] (.result a e) := ⟨`Err⟩

namespace Builtin.Host

/-- How many items `v[i]` can reach. -/
def items : Builtin → Option Nat
  | .vector2 | .vector2i => some 2
  | .vector3 | .vector3i | .transform2D | .basis => some 3
  | .vector4 | .vector4i | .quaternion | .color | .transform3D | .projection => some 4
  | _ => none

def isObject (t : Ty) : Bool := t matches .cls .. | .iface .. | .packedScene _

def call (c m : NameId) : Lean.Name := .num (.num `engine.call c.toNat) m.toNat

end Builtin.Host

end Check
