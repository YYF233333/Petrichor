module

public import Front.Check.Form

public section

namespace Front.Check.Program
open Types

/-- A property of the engine as its class declares it, with the methods by which the engine reaches it. -/
structure HostProp where
  /-- The class of the engine that declares it. -/
  owner : NameId
  name  : NameId
  read  : Ty
  /-- The type of what is written. None if nothing can be. -/
  write : Option Ty
  get   : Option NameId
  set   : Option NameId
  index : Option Int32
  deriving DecidableEq

namespace HostProp

/-- A property with an index passes that index immediately after the receiver.
All reads, including those used to write a copy back, use the same operation. -/
def getter {Γ : List Ty} (p : HostProp) (on : Check.Form Γ (.cls (.engine p.owner) [])) :
    Option (Check.Form Γ p.read) := do
  guard p.get.isSome
  let call := Check.Builtin.Host.call p.owner p.name `engine.get
  return match p.index with
    | none => .row ⟨call⟩ (.cons on .nil)
    | some i => .row ⟨call⟩ (.cons on (.cons (.int i.toInt64) .nil))

def setter {Γ : List Ty} {t : Ty} (p : HostProp) (on : Check.Form Γ (.cls (.engine p.owner) [])) (v : Check.Form Γ t) :
    Option (Check.Form Γ .void) := do
  guard (p.write == some t && p.set.isSome)
  let call := Check.Builtin.Host.call p.owner p.name `engine.set
  return match p.index with
    | none => .row ⟨call⟩ (.cons on (.cons v .nil))
    | some i => .row ⟨call⟩ (.cons on (.cons (.int i.toInt64) (.cons v .nil)))

end HostProp

/-- The field and its two access paths, selected together for updates such as
`speed += delta`. A first value or a reference inside the accessor itself goes
directly to storage. The read and the write can otherwise differ (§2.2 point 4). -/
structure ScriptField where
  owner : DeclId
  decl : DeclId
  /-- The type arguments of the owner. -/
  ownerArgs : List Ty := []
  callsGet : Bool := false
  callsSet : Bool := false
  deriving DecidableEq

def ScriptField.outside {α : Type} (owner d : DeclId) (getter setter : Option α) (ownerArgs : List Ty := []) : ScriptField :=
  { owner, decl := d, ownerArgs, callsGet := getter.isSome, callsSet := setter.isSome }

/-- What an object has under a name, where a value is read and written. -/
inductive Slot where
  | member (field : ScriptField)
  /-- The property `d` that the interface `owner` asks for. What does it, the class of the object says. -/
  | asked (owner d : DeclId)
  | prop (p : HostProp)
  deriving DecidableEq

/-- What a function is, where its entry does not say it: each place that takes it makes an entry of its own, and all of
them give one function (§4.2.3). -/
inductive Identity where
  /-- A method of the engine, whose receiver, the one capture, is not held (§4.2.3 point 1). -/
  | method (cls name : NameId)
  /-- A static method of the engine, of a class or of a built-in type. -/
  | static (cls name : NameId)
  | ofBuiltin (type : Builtin) (name : NameId)
  /-- `C.new`. -/
  | new (cls : ClassRef) (args : List Ty := [])

end Front.Check.Program
