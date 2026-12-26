import Front.Check.Program.Body.Iterate

/- The operations of one pattern, in evaluation order (§4.5.3). Each
attempt starts over from the subject, including every element read. -/

namespace Front.Check.Program.Selected.Match
open Types Out Syntax _root_.Check

open _root_.Check.Builtin (of1 of2 int)
open Iterate (op)

/-- Keep the result of a lookup for this attempt. A missing value here is
a miss, even when the value on success can itself be None. -/
def present (c : At) (n : UInt32) (v : Exp) : Making (Trial × Exp) := do
  let .option t := v.type | lost c n
  let (steps, saved) ← match v with
    | .var .. => pure ([], v)
    | _ => do
      let x ← fresh v.type
      pure ([TrialStep.bind x v false], Exp.var x v.type)
  return (steps ++ [.test (isThere (c.at_ n) t true saved)], .shown t saved)

/-- Keep only the payload of the selected constructor. -/
def tagged (c : At) (n : UInt32) (v : Exp) (tag : Types.Match.Tag) : Making (Trial × Exp) := do
  let p := c.at_ n
  match v.type, tag with
  | .option _, .some => present c n v
  | .result a b, .ok =>
    let f : Form [.result a b] (.option a) :=
      .case (.arg 0) .result (.cons (of1 makeSome (.arg 1)) (.cons (.row makeNone .nil) .nil))
    present c n (op p f [v])
  | .result a b, .err =>
    let f : Form [.result a b] (.option b) :=
      .case (.arg 0) .result (.cons (.row makeNone .nil) (.cons (of1 makeSome (.arg 1)) .nil))
    present c n (op p f [v])
  | .settled _, _ => noCode "a task result pattern" p
  | _, _ => lost c n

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
  | .constructor l _ parts call => do
    match ← look (.pattern l.id) with
    | .equal _ =>
      let some e := call | lost c l.id
      value c v l.id e
    | .tag tag _ =>
      let .present _ ([.pattern sub], _) := parts | lost c l.id
      let (test, inner) ← tagged c l.id v tag
      return test ++ (← pattern c inner sub)
    | _ => lost c l.id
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
