module

public import Front.BuiltinNames
public import CoreK.Prims
public import Language.HostRows

public section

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
@[expose] def kindTy : CoreK.Kind → Ty
  | .bool => .builtin .bool
  | _ => .builtin .int

def core (p : Prim) : Row (p.sig.args.map kindTy) (kindTy p.sig.res) := ⟨.mkSimple p.name⟩

variable {t a e : Ty}
def makeSome : Row [t] (.option t) := ⟨`Some⟩
def makeNone : Row [] (.option t) := ⟨`None⟩
def makeOk : Row [a] (.result a e) := ⟨`Ok⟩
def makeErr : Row [e] (.result a e) := ⟨`Err⟩

namespace Builtin

/-- Vector families shared by overloads, constant evaluation and operand checks. -/
def floats : List Builtin := [.vector2, .vector3, .vector4]
def ints : List Builtin := [.vector2i, .vector3i, .vector4i]

/-- Packed storage can be behind any number of value fields. An ordinary
container retains its identity and protects its own reads (§4.4.4). -/
def mayPack : Ty → Bool
  | .variant | .param _ | .struct_ .. | .enum_ (.script _) _ | .record .. => true
  | .option t | .settled t => mayPack t
  | .result t u => mayPack t || mayPack u
  | .builtin b => b.elem?.isSome
  | _ => false

namespace Host

/-- `T.word.A.B`. -/
def named (t : Builtin) (word : String) (types : List Ty := []) : Lean.Name :=
  types.foldl (fun n t => .str n (match t with | .builtin b => Front.builtinText b | .variant => "Variant" | _ => "Object"))
    (.str (.mkSimple (Front.builtinText t)) word)

/-- The integer operations that require a nonzero divisor (§4.4.1). -/
def needsDivisor (op : String) : Bool := op == "div" || op == "mod"

def boundItem (t : Ty) : Bool :=
  let item := match t with | .option x => x | x => x
  item matches .cls (.script _) _ | .iface .. | .param _

def isObject (t : Ty) : Bool := t matches .cls .. | .iface .. | .packedScene _

def call (c m : NameId) (way : Lean.Name := `engine.call) : Lean.Name := .num (.num way c.toNat) m.toNat

end Host
end Builtin

end Check
