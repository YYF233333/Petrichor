/-
Bodies: spec 01 §1.2 items 2 to 4, and the ends of statements of §1.1 item 4.

What the chapter says by `INDENT` and `DEDENT` is said here of the lines: those of
a block stand equally far in, and further than the line that opened it.
-/
module

public import Grammar.Read

public section

namespace Grammar
open Syntax

/-- [1.2.1] How far in the next line stands. The lines that count are all indented
with spaces or all with tabs. -/
def lineWidth : Read Nat := do
  let left ← get
  match left.here.start with
  | none => refuse "1.2.2b" "no line begins here"
  | some ⟨0, 0⟩ => return 0
  | some ⟨spaces, tabs⟩ =>
    if spaces > 0 && tabs > 0 then refuseLine "1.2.1" "spaces and tabs before one line"
    if left.tabs.any (· != (tabs > 0)) then refuseLine "1.2.1" "spaces before one line and tabs before another"
    set { left with tabs := some (tabs > 0) }
    return spaces + tabs

/-- Goes on in the next line. -/
def enterLine : Read Unit :=
  modify fun left => { left with here := { left.here with start := none } }

/-- [1.2.4a], [1.2.4c] Whether a comma or a bracket of what stands around the lambda is
next, which ends its body, also at the begin of a line. -/
def atOuter : Read Bool := do
  return (← read).enclosed && [.sign ",", .sign ")", .sign "]", .sign "}"].contains (← get).here.token

/-- [1.1.4] Takes `;`, or several, which are the same as one, and says whether there was any. -/
def semicolon : Read Bool := do
  return !(← many do if ← takes (.sign ";") then return some () else return none).isEmpty

/-- [1.1.4] Where a statement ends: before `;`, with the line, and with the body. -/
def atEnd : Read Bool := do
  return (← atLine) || (← isNext (.sign ";")) || (← atOuter)

/-- [1.4.1.1e], [1.4.2] Where a block or a body ends, there is no annotation left without what it is about. -/
def nothingOwed : Read Unit := do
  if !(← get).owed.isEmpty then refuse "1.4.1.1e" "nothing follows that the annotation is about"

/-- [1.2.2b2] The lines of a block that stands `width` far in, from the first one on.
It ends with a line that stands less far in; where that is a depth of no block
around, the source is refused. -/
def linesAt {α : Type} (width : Nat) (line : Read (List α)) : Read (List α) := do
  let outer := (← read).width
  let blocks ← withReader ({ · with inBrackets := false, width, openIf := false }) <| many do
    if (← get).here.token == .end_ || (← atOuter) then return none
    if !(← atLine) then refuse "1.1.4" "something follows in the same line"
    let next ← lineWidth
    if next > width then refuseLine "1.2.2b1" "deeper without a `:` before it"
    if next < width then
      if next > outer then refuseLine "1.2.2b2" "a depth that no line around has"
      return none
    enterLine
    return some (← line)
  nothingOwed
  modify ({ · with afterBlock := true })
  return blocks.flatten

/-- [1.2.3a], [1.2.3d] A block below a line that ends in `:`. -/
def block {α : Type} (line : Read (List α)) : Read (List α) := do
  if !(← atLine) then refuse "1.2.3d" "a block begins in a line of its own"
  let width ← lineWidth
  if width ≤ (← read).width then refuse "1.2.3a" "the block is empty"
  linesAt width line

/-- [1.2.3c] What stands behind the `:` of a class, a struct or an interface: a block, or in the
same line a single member. -/
def blockOrOne {α : Type} (line : (one : Bool) → Read (List α)) : Read (List α) := do
  if ← atLine then block (line false) else line true

/-- [1.4.1.1d], [1.4.2] A statement, a declaration or a branch stands behind the annotation, in
the same line or the next one. -/
def nextLine : Read Unit := do
  if (← atLine) && (← get).here.token != .end_ then
    if (← lineWidth) != (← read).width then refuseLine "1.2.2b" "the lines stand at different depths"
    enterLine

/-- [1.2.3a] `suite`: what stands behind the `:` in the same line, or a block. -/
def suite (deeper : Deeper) : Read Block := placed do
  let body ← if ← atLine then block (deeper.statements true) else deeper.statements false
  nothingOwed
  return (.present · body)

/-- [1.2.4] The body of a lambda. It goes on to the end of the line, or to the comma or the bracket
behind the lambda ([1.2.4a]), but not to one that is part of a statement ([1.2.4a1], [1.2.4d]); a line that
goes on behind a `\` is one line here already ([1.2.4a2]). Its lines count again, and a block in it, also the
one of its last statement, stands in the line of the statement around the lambda ([1.2.4b], [1.2.4a3]). An
`if` around it in the same line ends with it, but not in brackets ([1.2.4a4]). Behind it the brackets around
it hold again, so the value can go on in the next line ([1.2.4e]). -/
def lambdaBody (deeper : Deeper) : Read Block :=
  withReader (fun around => { around with
      inBrackets := false
      enclosed := around.enclosed || around.inBrackets
      openIf := around.openIf && !around.inBrackets }) do
    let body ← suite deeper
    if !(← atLine) && !(← atOuter) then refuse "1.2.4a" "the rest of the line belongs to the lambda"
    return body

/-- [1.2.3b] Whether an `if` that ends here goes on with `word` in the next line. -/
def goesOn (word : String) : Read Bool := do
  if !(← atLine) || (← get).here.token != .word word then return false
  if (← lineWidth) != (← read).width then return false
  if (← read).openIf then refuseLine "1.2.3b" "more than one `if` could take it"
  enterLine
  return true

end Grammar
