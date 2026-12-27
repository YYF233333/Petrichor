module

public import Types

public section

namespace Types

def callResult {N : Type} (async : Bool) (completion : TyN N) : TyN N :=
  if async then .task completion else completion

def FuncSig.params (s : FuncSig) : List Ty := s.req ++ s.opt

def FuncSig.gives (s : FuncSig) : Ty := callResult s.async s.ret

end Types

namespace Front
open Types

/-- A script function as selected at a use. The arguments of enclosing scopes come first. -/
structure FuncUse where
  decl : DeclId
  typeArgs : List Ty
  sig : FuncSig
  deriving Inhabited

end Front
