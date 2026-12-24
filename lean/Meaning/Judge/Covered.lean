/-
The sources of which `Meaning.Proof` shows that a refusal is one of the source: no program at all is a reading of them that the verifier
takes. Of any other source `entry` says no more than that its own candidate is refused.
-/
import Meaning.Judge.File

namespace Meaning.Judge
open SyntaxKinds (BinaryOp)

mutual

/-- §1.4.2 -/
def covered : Syntax.Expr → Bool
  | .literal .. => true
  | .paren _ e | .unary _ _ e => covered e
  | .binary _ e es => covered e && coveredOps es
  | .postfix _ (.name ..) [.call _ args] => coveredArgs args
  | _ => false

/-- §1.5 -/
def coveredOps : List (BinaryOp × Syntax.Expr) → Bool
  | [] => true
  | (_, e) :: es => covered e && coveredOps es

/-- §1.4.2e -/
def coveredArgs : List Syntax.Arg → Bool
  | [] => true
  | .value e :: es | .named _ _ e :: es => covered e && coveredArgs es

end

/-- §1.4.2 -/
def coveredStmt : Syntax.Stmt → Bool
  | .expr _ e | .return_ _ (some e) => covered e
  | .return_ _ none | .pass _ => true
  | _ => false

/-- §1.4.1.2 A function without annotations. -/
def coveredItem : Syntax.Item → Bool
  | .func _ none _ _ _ _ _ _ _ (some (.present _ ss)) => ss.all coveredStmt
  | .func _ none .. => true
  | _ => false

/-- §2.1.1.1 One file of such functions, without a reading. The rest is what the proofs ask of the lists of names. -/
def coveredFile (n : Names) : List Input → Bool
  | [{ said := none, root := .file _ items, .. }] => items.all coveredItem && n.all.length < 2 ^ 32 && isPreset "print" && isPreset "str"
  | _ => false

end Meaning.Judge
