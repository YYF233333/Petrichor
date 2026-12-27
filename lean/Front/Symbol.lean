module

public import Front.Decls

public section

/-! What a name in the sources stands for (§2.3), for tools and for the right to it (§2.4). -/

namespace Out
open Types
open Front (HostRef)

inductive Symbol where
/-- A declaration of a script of this language. -/
  | decl (d : DeclId)
  /-- A parameter in the header of a function or signal. -/
  | param (d : DeclId) (i : UInt32)
  | typeParam (p : TypeParamId)
  /-- What a node of the same piece declares: a local, a loop's variable, a
  name that a pattern binds, a lambda or a parameter of one or of a setter. -/
  | local (node : UInt32)
  /-- A class of the engine or of an external script. -/
  | hostClass (c : ClassRef)
  /-- A member that `owner` itself declares. -/
  | hostMember (owner : HostRef) (name : NameId)
  /-- A meaning outside every class that no script of this language declares: an
  autoload, or an enum, constant or function of the engine. -/
  | global (name : NameId)
  /-- What the language itself names: `Some`, `len`, `unwrap`. -/
  | language (name : NameId)
  /-- A key of a dictionary, written as a name: `d.hp`, `{hp = 1}`. -/
  | key
  /-- The file that a string names, which is there. -/
  | file (path : UInt32)
  /-- What a node path leads to from the nodes that run the class `c`. -/
  | nodes (c : ClassRef) (path : String)
  deriving DecidableEq, Repr, Inhabited

end Out
