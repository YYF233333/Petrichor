import Types.Ty

/-
The parameter names of signals (03:205-207): what an awaited signal gives, and
which names a type keeps when several sources form it. These are the
definitions themselves; there is nothing to decide.

`Hier.named` is for every place where a value gets a type: with one source it
gives the view of the value after `s ⊑ t` or a conversion, and with several the
view of their common type.
-/

namespace Types

/-- What `await s` gives for a signal with these names and parameters
(03:206): nothing, the one parameter, or a record of all. -/
def Hier.awaited (H : Hier) (names : SigNames) (params : List View) : View :=
  match params with
  | [] => .void
  | [p] => p
  | ps => .record (names.getD (ps.zipIdx.map fun p => H.positional p.2)) ps

mutual
/-- A type as a declaration writes it. No source spells a signal with a
signature (02:181), so there are no names to keep. -/
def Ty.unnamed : Ty → View
  | .void => .void
  | .variant => .variant
  | .builtin b => .builtin b
  | .cls c ts => .cls c (Ty.unnameds ts)
  | .iface i ts => .iface i (Ty.unnameds ts)
  | .struct_ s ts => .struct_ s (Ty.unnameds ts)
  | .enum_ e ts => .enum_ e (Ty.unnameds ts)
  | .packedScene t => .packedScene (Ty.unnamed t)
  | .option t => .option (Ty.unnamed t)
  | .result s t => .result (Ty.unnamed s) (Ty.unnamed t)
  | .task t => .task (Ty.unnamed t)
  | .settled t => .settled (Ty.unnamed t)
  | .array t => .array (Ty.unnamed t)
  | .dict s t => .dict (Ty.unnamed s) (Ty.unnamed t)
  | .func a ps qs r t => .func a (Ty.unnameds ps) (Ty.unnameds qs) (Ty.unnamed? r) (Ty.unnamed t)
  | .signal _ ts => .signal none (Ty.unnameds ts)
  | .record ns ts => .record ns (Ty.unnameds ts)
  | .param p => .param p

def Ty.unnameds : List Ty → List View
  | [] => []
  | t :: ts => Ty.unnamed t :: Ty.unnameds ts

def Ty.unnamed? : Option Ty → Option View
  | none => none
  | some t => some (Ty.unnamed t)
end

/-! ## Up to a class or an interface -/

/-- One step up (02:191). The type arguments bring the names of their signals to
the places where the base has them, which need not be in the same order. -/
def Hier.viewsUp (H : Hier) (v : View) : List View :=
  match v with
  | .cls c args =>
    match H.cls? c with
    | some e =>
      let up (t : Ty) := (Ty.unnamed t).subst (.of e.typeParams args)
      e.base.toList.map (up ·.ty) ++ e.implements.map (up ·.ty)
    | none => []
  | .iface i args =>
    match H.iface? i with
    | some e => e.parents.map fun j => (Ty.unnamed j.ty).subst (.of e.typeParams args)
    | none => []
  | _ => []

/-- Everything within `n` steps above the views `vs`. -/
def Hier.viewsAbove (H : Hier) : Nat → List View → List View
  | 0, vs => vs
  | n + 1, vs => vs ++ H.viewsAbove n (vs.flatMap H.viewsUp).eraseDups

def Hier.stepsUp (H : Hier) : View → Nat
  | .cls c _ => ((H.cls? c).map (·.depth)).getD 0
  | .iface i _ => ((H.iface? i).map (·.depth)).getD 0
  | _ => 0

/-! ## The names of a formed type -/

/-- The names of a signal type `s` formed by the sources `vs`: the names they
all give, and otherwise the positional ones (03:207). -/
def agreedNames (vs : List View) (s : Ty) : SigNames :=
  match vs with
  | .signal n _ :: _ =>
    if vs.all fun v => v.ty == s && (match v with | .signal m _ => m == n | _ => false) then n
    else none
  | _ => none

/-- The source `v` as something of the form of `t`, which it converts to: under
one more layer of `Option`, or as the base that `t` names. -/
def Hier.shapeAs (H : Hier) (t : Ty) (v : View) : List View :=
  match t, v with
  | .option _, .option _ => [v]
  | .option _, _ => [.option v]
  | .cls .., _ | .iface .., _ => (H.viewsAbove (H.stepsUp v) [v]).filter (·.ty == t)
  | _, _ => [v]

def nthChild (vs : List View) (i : Nat) : List View := vs.filterMap (·.children[i]?)

/-- What the functions among `vs` have at the `i`-th position, where it is `t`. A
function that takes something above `t` there says nothing of the names. -/
def atPosition (vs : List View) (i : Nat) (t : Ty) : List View :=
  vs.filterMap fun
    | .func _ ps qs r _ => ((ps ++ qs)[i]?.or r).filter (·.ty == t)
    | _ => none

def atRest (vs : List View) (t : Ty) : List View :=
  vs.filterMap fun
    | .func _ _ _ r _ => r.filter (·.ty == t)
    | _ => none

mutual
/-- The view of the type `t` that the sources `vs` form together. Every signal
in `t` gets the names that all sources give it at that place. -/
def Hier.named (H : Hier) (vs : List View) (t : Ty) : View :=
  let us := vs.flatMap (H.shapeAs t)
  match t with
  | .void => .void
  | .variant => .variant
  | .builtin b => .builtin b
  | .cls c ts => .cls c (H.nameds us 0 ts)
  | .iface i ts => .iface i (H.nameds us 0 ts)
  | .struct_ s ts => .struct_ s (H.nameds us 0 ts)
  | .enum_ e ts => .enum_ e (H.nameds us 0 ts)
  | .packedScene t => .packedScene (H.named (nthChild us 0) t)
  | .option t => .option (H.named (nthChild us 0) t)
  | .result s t => .result (H.named (nthChild us 0) s) (H.named (nthChild us 1) t)
  | .task t => .task (H.named (nthChild us 0) t)
  | .settled t => .settled (H.named (nthChild us 0) t)
  | .array t => .array (H.named (nthChild us 0) t)
  | .dict s t => .dict (H.named (nthChild us 0) s) (H.named (nthChild us 1) t)
  | .func a ps qs r t =>
    .func a (H.namedAt us 0 ps) (H.namedAt us ps.length qs) (H.namedRest us r)
      (H.named (nthChild us 0) t)
  | .signal _ ts => .signal (agreedNames us (.signal () ts)) (H.nameds us 0 ts)
  | .record ns ts => .record ns (H.nameds us 0 ts)
  | .param p => .param p

/-- The types `ts` are the children of the sources from the `i`-th on. -/
def Hier.nameds (H : Hier) (vs : List View) (i : Nat) : List Ty → List View
  | [] => []
  | t :: ts => H.named (nthChild vs i) t :: H.nameds vs (i + 1) ts

/-- The types `ts` are parameters from the `i`-th on. -/
def Hier.namedAt (H : Hier) (vs : List View) (i : Nat) : List Ty → List View
  | [] => []
  | t :: ts => H.named (atPosition vs i t) t :: H.namedAt vs (i + 1) ts

def Hier.namedRest (H : Hier) (vs : List View) : Option Ty → Option View
  | none => none
  | some t => some (H.named (atRest vs t) t)
end

end Types
