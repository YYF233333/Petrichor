import Front.Check.Program.Body.Iterate

/- The operations of one pattern, in evaluation order (§4.5.3). Each
attempt starts over from the subject, including every element read. -/

namespace Front.Check.Program.Selected.Match
open Types Out Syntax _root_.Check

def value (c : At) (subject : Exp) (n : UInt32) (e : Expr) : Judge St Trial := do
  let p := c.at_ n
  match ← look (.pattern n) with
  | .equal op => return [.test (.op p { form := op } [subject, ← taken c e.id (← expr c e)])]
  | .empty op => return [.test (.op p { form := op } [subject])]
  | _ => noCode "a task result pattern" p

def pattern (c : At) (v : Exp) : Pattern → Making Trial
  | .wildcard _ => return []
  | .bind l _ => do
    let .local x ← look (.thing l.id) | lost c l.id
    return [.bind x v true]
  | .value l e => value c v l.id e
  | .constructor l _ _ _ => noCode "a constructor pattern" (c.at_ l.id)
  | .array l .. => noCode "a sequence pattern" (c.at_ l.id)
  | .dict l .. => noCode "a dictionary pattern" (c.at_ l.id)
  | .hole l _ => lost c l.id

def trials (c : At) (subject : Exp) : Syntax.Part (List Pattern) → Making (List Trial)
  | .present _ ps => ps.mapM (pattern c subject)
  | .missing l => lost c l.id

def holds (ts : Trial) : Bool := ts.all fun
  | .test e => e.type == .builtin .bool && Exp.holds e
  | .bind _ e _ => Exp.holds e

end Front.Check.Program.Selected.Match
