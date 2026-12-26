import Front.BuiltinNames
import CoreK.Prims
import Language.HostRows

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

namespace Builtin

/-- When the items have a numeric type, a Variant search key of the
other numeric kind compares by exact value. With Variant items the
two kinds stay distinct (§3.2.4). -/
def otherNumber : Ty → Option Ty
  | .builtin .float => some (.builtin .int)
  | .builtin .int | .enum_ (.engine ..) [] => some (.builtin .float)
  | _ => none

/-- Vector families shared by overloads, constant evaluation and operand checks. -/
def floats : List Builtin := [.vector2, .vector3, .vector4]
def ints : List Builtin := [.vector2i, .vector3i, .vector4i]

namespace Host

/-- The integer operations that require a nonzero divisor (§4.4.1). -/
def needsDivisor (op : String) : Bool := op == "div" || op == "mod"

def isObject (t : Ty) : Bool := t matches .cls .. | .iface .. | .packedScene _

def call (c m : NameId) : Lean.Name := .num (.num `engine.call c.toNat) m.toNat

end Host
end Builtin

end Check
