import Types.Ty

/-
The parameter names of signals (03:205-207): what an awaited signal gives, and
which names a type keeps when several sources form it. These are the
definitions themselves; there is nothing to decide.
-/

namespace Types

/-- What `await s` gives for a signal with these names and parameters
(03:206): nothing, the one parameter, or a record of all. -/
def Hier.awaited (H : Hier) (names : SigNames) (params : List View) : View :=
  match params with
  | [] => .void
  | [p] => p
  | ps => .record (names.getD (ps.zipIdx.map fun p => H.positional p.2)) ps

/-- The types a type is made of, in order: for a function its result, its
parameters and its variadic tail. -/
def TyN.children {N : Type} : TyN N → List (TyN N)
  | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => ts
  | .packedScene t | .option t | .task t | .settled t | .array t => [t]
  | .result s t | .dict s t => [s, t]
  | .func _ ps qs r t => t :: (ps ++ qs ++ r.toList)
  | .void | .variant | .builtin _ | .param _ => []

/-- The names of a signal type `s` formed by the sources `vs`: the names they
all give, and otherwise the positional ones (03:207). -/
def agreedNames (vs : List View) (s : Ty) : SigNames :=
  match vs with
  | .signal n _ :: _ =>
    if vs.all fun v => v.ty == s && (match v with | .signal m _ => m == n | _ => false) then n
    else none
  | _ => none

def nthChild (vs : List View) (i : Nat) : List View := vs.map fun v => v.children.getD i .void

mutual
/-- The view of a type `t` that the sources `vs` form together. Every signal
in `t` gets the names that all sources give it at that place. -/
def Ty.named (vs : List View) : Ty → View
  | .void => .void
  | .variant => .variant
  | .builtin b => .builtin b
  | .cls c ts => .cls c (Ty.nameds vs 0 ts)
  | .iface i ts => .iface i (Ty.nameds vs 0 ts)
  | .struct_ s ts => .struct_ s (Ty.nameds vs 0 ts)
  | .enum_ e ts => .enum_ e (Ty.nameds vs 0 ts)
  | .packedScene t => .packedScene (Ty.named (nthChild vs 0) t)
  | .option t => .option (Ty.named (nthChild vs 0) t)
  | .result s t => .result (Ty.named (nthChild vs 0) s) (Ty.named (nthChild vs 1) t)
  | .task t => .task (Ty.named (nthChild vs 0) t)
  | .settled t => .settled (Ty.named (nthChild vs 0) t)
  | .array t => .array (Ty.named (nthChild vs 0) t)
  | .dict s t => .dict (Ty.named (nthChild vs 0) s) (Ty.named (nthChild vs 1) t)
  | .func a ps qs r t =>
    .func a (Ty.nameds vs 1 ps) (Ty.nameds vs (1 + ps.length) qs)
      (Ty.named? (nthChild vs (1 + ps.length + qs.length)) r) (Ty.named (nthChild vs 0) t)
  | .signal _ ts => .signal (agreedNames vs (.signal () ts)) (Ty.nameds vs 0 ts)
  | .record ns ts => .record ns (Ty.nameds vs 0 ts)
  | .param p => .param p

/-- The types `ts` are the children of the sources from the `i`-th on. -/
def Ty.nameds (vs : List View) (i : Nat) : List Ty → List View
  | [] => []
  | t :: ts => Ty.named (nthChild vs i) t :: Ty.nameds vs (i + 1) ts

def Ty.named? (vs : List View) : Option Ty → Option View
  | none => none
  | some t => some (Ty.named vs t)
end

end Types
