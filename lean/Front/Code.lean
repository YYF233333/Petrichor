import Front.Place
import CoreE.Syntax

/-
Steps of the checker build code even in the presence of errors. A gap carries
the reason that the corresponding part of the body could not be written.
-/

namespace Out
open CoreK (TyId Atom)
open CoreE (EVar Label JParam Op)

inductive Code where
  | atom (a : Atom)
  | values (es : List Code)
  | let_ (xs : List EVar) (e body : Code)
  | seq (a b : Code)
  | scope (name : String) (e : Code)
  | op (o : Op) (es : List Code) (loc : CoreK.Loc)
  | await (e : Code) (loc : CoreK.Loc)
  | case (e : Code) (arms : List (String × List EVar × Code))
  | join (defs : List (Label × List JParam × Code)) (e : Code)
  | jump (h : Label) (es : List Code)
  | ret (es : List Code)
  | fail (loc : CoreK.Loc) (e : Code)
  | replace (x : EVar) (e : Code)
  /-- Nothing is known of what stands here but `parts`, which run first, in
  order. It may do anything that code can do: assign, leave, not end. -/
  | gap (why : Reason) (parts : List Code)
  deriving Inhabited

/-! ## Without gaps -/

mutual

/-- The Core-E that it is, if it has no gap. -/
def Code.expr? : Code → Option CoreE.Expr
  | .atom a => some (.atom a)
  | .values es => return .values (← Code.exprs? es)
  | .let_ xs e body => return .let_ xs (← e.expr?) (← body.expr?)
  | .seq a b => return .seq (← a.expr?) (← b.expr?)
  | .scope name e => return .scope name (← e.expr?)
  | .op o es loc => return .op o (← Code.exprs? es) loc
  | .await e loc => return .await (← e.expr?) loc
  | .case e arms => return .case (← e.expr?) (← Code.arms? arms)
  | .join defs e => return .join (← Code.defs? defs) (← e.expr?)
  | .jump h es => return .jump h (← Code.exprs? es)
  | .ret es => return .ret (← Code.exprs? es)
  | .fail loc e => return .fail loc (← e.expr?)
  | .replace x e => return .replace x (← e.expr?)
  | .gap .. => none

def Code.exprs? : List Code → Option (List CoreE.Expr)
  | [] => some []
  | e :: es => return (← e.expr?) :: (← Code.exprs? es)

def Code.arms? : List (String × List EVar × Code) → Option (List (String × List EVar × CoreE.Expr))
  | [] => some []
  | (tag, xs, e) :: rest => return (tag, xs, ← e.expr?) :: (← Code.arms? rest)

def Code.defs? : List (Label × List JParam × Code) → Option (List (Label × List JParam × CoreE.Expr))
  | [] => some []
  | (h, ps, e) :: rest => return (h, ps, ← e.expr?) :: (← Code.defs? rest)

end

structure DraftEntry where
  name    : String
  params  : List (EVar × TyId)
  outputs : List TyId
  body    : Code
  vars    : Array String
  labels  : Array String
  deriving Inhabited

def DraftEntry.entry? (e : DraftEntry) : Option CoreE.EEntry :=
  e.body.expr?.map fun body =>
    { name := e.name, params := e.params, outputs := e.outputs, body, vars := e.vars, labels := e.labels }

end Out
