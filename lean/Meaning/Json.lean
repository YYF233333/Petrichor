/-
The tree as JSON, as Lean derives it. A module of its own, as deriving it takes a while.
-/
import Lean.Data.Json
import Meaning.Source

namespace Meaning

instance : Lean.ToJson UInt32 := ⟨fun n => Lean.toJson n.toNat⟩
instance : Lean.FromJson UInt32 := ⟨fun j => return .ofNat (← Lean.fromJson? j)⟩
instance : Lean.ToJson Int64 := ⟨fun n => Lean.toJson n.toInt⟩
instance : Lean.FromJson Int64 := ⟨fun j => return .ofInt (← Lean.fromJson? j)⟩

deriving instance Lean.ToJson, Lean.FromJson for Types.Builtin, Types.DeclId, Types.ClassRef, Types.EnumRef,
  Types.TypeParamId, Types.ConvKind
deriving instance Lean.ToJson, Lean.FromJson for Types.TyN
deriving instance Lean.ToJson, Lean.FromJson for CoreK.Role, CoreK.Spot, CoreK.Loc, Syntax.Literal, SyntaxKinds.BinaryOp,
  SyntaxKinds.UnaryOp
deriving instance Lean.ToJson, Lean.FromJson for Member, Name, When, TypeName, Says
deriving instance Lean.ToJson, Lean.FromJson for Node
deriving instance Lean.ToJson, Lean.FromJson for Written, Part
deriving instance Lean.ToJson, Lean.FromJson for Expr, Into, Slot, Owner, Callee, Entry, Named, Place, Step
deriving instance Lean.ToJson, Lean.FromJson for Stmt, Head, Var, Param, Func, Struct, Extends, Class, Outside, File, Program

end Meaning
