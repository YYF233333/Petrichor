/-
The sources of which `Meaning.Proof` shows that a refusal is one of the source: every tree of them has a breach. Of any other source
`entry` says no more than that its own candidate is refused.
-/
import Meaning.Judge.File

namespace Meaning.Judge
open SyntaxKinds (BinaryOp)

/-- §1.4.2 The last number that there is stands for no node (`placed`), so no node may have it. No file has as many. -/
def numberedNode (l : Syntax.Loc) : Bool := l.id != 0xFFFFFFFF

mutual

/-- §1.4.1.4 -/
def coveredType : Syntax.TypeExpr → Bool
  | .path (.mk l root [] none) _ => numberedNode l && coveredPart root
  | .paren l t _ => numberedNode l && coveredType t
  | _ => false

/-- §1.4.1.4 -/
def coveredTypes : List Syntax.TypeExpr → Bool
  | [] => true
  | t :: ts => coveredType t && coveredTypes ts

/-- §1.4.1.4c -/
def coveredPart : Syntax.TypeSegment → Bool
  | .mk l _ args => numberedNode l && coveredTypes args

end

mutual

/-- §1.4.2 -/
def covered : Syntax.Expr → Bool
  | .literal l _ | .name l _ => numberedNode l
  | .paren _ e => covered e
  | .unary l _ e => numberedNode l && covered e
  | .binary _ e es => es.length < 2 ^ 32 && covered e && coveredOps es
  | .array l es => numberedNode l && coveredItems es
  | .dict l es => numberedNode l && coveredEntries es
  | .postfix _ (.name k _) [.call i args] => numberedNode k && numberedNode i && coveredArgs args
  | _ => false

/-- §1.5 -/
def coveredOps : List (BinaryOp × Syntax.Expr) → Bool
  | [] => true
  | (_, e) :: es => covered e && coveredOps es

/-- §1.4.2 -/
def coveredItems : List Syntax.Expr → Bool
  | [] => true
  | e :: es => covered e && coveredItems es

/-- §1.4.2b -/
def coveredEntries : List Syntax.DictEntry → Bool
  | [] => true
  | .entry l k v :: es => numberedNode l && covered k && covered v && coveredEntries es
  | .named l _ v :: es => numberedNode l && covered v && coveredEntries es
  | .missing _ :: _ => false

/-- §1.4.2e -/
def coveredArgs : List Syntax.Arg → Bool
  | [] => true
  | .value e :: es | .named _ _ e :: es => covered e && coveredArgs es

end

/-- §1.4.2 `has`: whether the program has a number for a name of the source. -/
def coveredStmt (has : Types.NameId → Bool) : Syntax.Stmt → Bool
  | .expr l e | .return_ l (some e) => numberedNode l && covered e
  | .return_ l none | .pass l => numberedNode l
  | .var l (some x) type _ init => numberedNode l && has x.name && type.all coveredType && init.all covered
  | .assign l _ (.name k _) e => numberedNode l && numberedNode k && covered e
  | _ => false

/-- §1.4.1.3 A parameter that no call can leave out. -/
def coveredParam (has : Types.NameId → Bool) : Syntax.Param → Bool
  | .mk l false (some x) type false false none => numberedNode l && has x.name && type.all coveredType
  | _ => false

/-- §2.5 An annotation without arguments. -/
def coveredNote (has : Types.NameId → Bool) : Syntax.Annotation → Bool
  | .mk l (some x) false [] => numberedNode l && has x.name
  | _ => false

/-- §1.4.1.2 A function with a body, without type parameters. -/
def coveredItem (has : Types.NameId → Bool) : Syntax.Item → Bool
  | .func l notes _ _ false (some x) none (.present _ ps) ret (some (.present _ ss)) =>
    numberedNode l && has x.name && notes.all (·.items.all (coveredNote has)) && ps.all (coveredParam has) && ret.all coveredType && ss.all (coveredStmt has)
  | _ => false

/-- §2.1.1.1 One file of such functions, without a reading. The rest is what the proofs ask of the lists of names. -/
def coveredFile (n : Names) : List Input → Bool
  | [{ said := none, root := .file l items, text, .. }] =>
    l.id == 0 && items.all (coveredItem fun x => n.all.contains (text x)) && n.all.length < 2 ^ 32 && n.all.contains "RefCounted" && isPreset "print" && isPreset "str" && isPreset "len"
  | _ => false

end Meaning.Judge
