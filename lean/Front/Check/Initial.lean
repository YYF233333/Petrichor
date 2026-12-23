import Front.Check.Walk
import Front.Check.Decl.Items

/-
What an initial value tells before its body is checked: the type of a declaration that writes
none (§3.2.2), and the value of a constant or a case (§3.6.3).

**Who reports what.** An expression is worked out by more than one call: for the type of its
declaration, for the value of the constant, and for the code of the body. Each error in it has
to be reported once. So the calls stand in an order, and each asks for the one before it first,
whose failure then is its own reason:

1. the type, where none is written: it reports all that is wrong with the expression;
2. the value of a constant: that it is no constant, or fails, and all the rest if the type is
   written;
3. the body: all that is left, which is what is wrong with the value of a variable that has its
   type written.
-/

namespace Check
open Types CoreK Out
open Syntax (Expr)
open Front (DeclView Decl Item ConstVal ConstAns)

/-! ## Where the code of a declaration stands -/

/-- The type of `self` in the code of `d`: the nearest class, struct or interface, at its own type
parameters. -/
def selfOf (v : DeclView) (d : DeclId) : View :=
  match (v.around d).findSome? fun x => (v.decl? x).bind fun e => match e.kind with
      | .cls => some (x, fun as => (.cls (.script x) as : View))
      | .struct_ => some (x, fun as => .struct_ x as)
      | .iface => some (x, fun as => .iface x as)
      | _ => none with
  | some (x, make) => make ((v.scopeIds x).map .param)
  | none => .void

/-- There is a `self`: not in static code, in the value of a constant or of a case, or in the default
of a struct's field (§2.3). -/
def hasSelf (v : DeclView) (d : DeclId) : Bool :=
  match v.decl? d with
  | some e => !(e.static || e.kind matches .const | .case | .enum_) &&
    !(e.kind == .field) && selfOf v d != .void
  | none => false

def Cx.of (v : DeclView) (N : Names) (piece : Piece) (d : DeclId) (Δ : Env) : Cx :=
  { N, here := Check.here v { piece, decl := d, self := hasSelf v d }, decl := N.own `decl d, view := selfOf v d, Δ }

/-- `m` on a new state, in the code of `d`, and what `k` then finds. A type parameter around it whose
constraints have an error leaves nothing to say. -/
def inside {α : Type} (v : DeclView) (N : Names) (piece : Piece) (d : DeclId) (m : Cx → Step) (k : Cx → Judge St α) :
    Except Reason α × List Diag :=
  match (scopeEnv (σ := Unit) d).run v () with
  | (.error r, ds) => (.error r, ds)
  | (.ok Δ, ds) =>
    let c := Cx.of v N piece d Δ
    let s := (m c).run v {}
    let (a, es) := (k c).run v s
    (a, ds ++ s.reports.reverse ++ es)

/-! ## The answers -/

/-- The type of the value `e`, which nothing around it says. -/
def valueType (v : DeclView) (N : Names) (piece : Piece) (d : DeclId) (e : Expr) : Except Reason View × List Diag :=
  inside v N piece d (fun c => c.valueFor e.id (pure none) (Walk.expr c e)) fun _ => look (.type e.id)

/-- The value of the constant `d`, or the number of the case `d`. -/
def constantValue (v : DeclView) (N : Names) (d : DeclId) (e : Expr) : Except Reason ConstAns × List Diag :=
  let goal : Judge St View := do
    let some decl ← decl? d | .stop (.syntax 0)
    if decl.kind == .case then return .builtin .int
    match ← .item (.type d .value) with
    | some t => return t
    | none => .stop (.item (.type d .value))
  -- What is wrong with the type is said there, and then nothing is looked at here.
  match goal.run v {} with
  | (.error r, ds) => (.error r, ds)
  | (.ok t, _) =>
    inside v N (.body ⟨d, .init⟩) d
      (fun c => (c.valueFor e.id (pure (some t)) (Walk.expr c e)).seq (.worth e.id (Constant.worth c e (some t)))) fun c => do
        -- Until each row is computed (`Front.Check.FoldRow`), nobody knows whether it is one.
        if (← look (.worth e.id)) matches .uncomputed .. then Check.unwritten "constants" (c.at_ e.id)
        -- A default can run any code. Only a constant that needs it wants more of it.
        if (← decl? d).any (·.kind == .field) then
          if (← look (.worth e.id)) matches .not _ | .fails .. then return .loose
        let x ← constant c.site.piece e.id
        -- The number of a case has to be known now (§3.6.3 point 2).
        if t = .builtin .int && x matches .later then
          if (← decl? d).any (·.kind == .case) then .refuse .notConst (c.at_ e.id)
        return .value x

/-- The items that rest on values. -/
def valueItem (v : DeclView) (N : Names) : (i : Item) → i.Source → Option (Answer i)
  | .type d (.param i), .inferred e => some (answerOf none some (valueType v N (.body ⟨d, .default i⟩) d e))
  | .type d _, .inferred e => some (answerOf none some (valueType v N (.body ⟨d, .init⟩) d e))
  | .const d, some e => some (answerOf .failed id (constantValue v N d e))
  | _, _ => none

end Check
