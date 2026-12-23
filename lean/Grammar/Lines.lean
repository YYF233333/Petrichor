/-
The lines of a source file: spec 01 §1.1 items 1 to 3 and §1.2 item 1.

The file becomes a list of words. A word that begins a line says how far in the
line stands. Blanks, comments, empty lines, and line breaks behind a `\` are gone
after this; whether the begin of a line counts, as it does not in brackets, is
for `Grammar.Read` and `Grammar.Blocks`.
-/
import Grammar.Words

namespace Grammar

/-- Why a source is no program: where it shows, in bytes, the clause that it goes
against, and what is wrong. -/
structure Refusal where
  place : Nat
  clause : String
  what : String
  deriving Repr, Inhabited

/-- The blanks in front of a line. -/
structure Indent where
  spaces : Nat
  tabs : Nat
  deriving DecidableEq, Repr, Inhabited

structure Word where
  token : Token
  /-- For a word that begins a line: how far in the line stands. -/
  start : Option Indent
  /-- Where it stands in the file, in bytes. -/
  place : Nat
  stop : Nat
  deriving Inhabited

/-- What stands between the last word and the next one. -/
inductive Before where
  /-- Only these blanks since the line began. -/
  | blanks (indent : Indent)
  /-- Words of the same line. -/
  | words
  /-- A `\` at the end of a line, which stands at `place`. That line began with the
  next word if `start` has its blanks. -/
  | joined (place : Nat) (start : Option Indent)

/-- What a word there says of its line. -/
def Before.start : Before → Option Indent
  | .blanks indent => some indent
  | .words => none
  | .joined _ start => start

def Before.space : Before → Before
  | .blanks indent => .blanks { indent with spaces := indent.spaces + 1 }
  | before => before

def Before.tab : Before → Before
  | .blanks indent => .blanks { indent with tabs := indent.tabs + 1 }
  | before => before

/-- [1.1.3b] Behind a `\` a line break begins no line, however many there are. -/
def Before.lineBreak : Before → Before
  | .joined place start => .joined place start
  | _ => .blanks ⟨0, 0⟩

def bytes (cs : List Char) : Nat := cs.foldl (fun size c => size + c.utf8Size) 0

/-- [1.1.1], [1.1.2], [1.1.3b], [1.3] The words of the characters. -/
def lines (cs : List Char) (place : Nat) (before : Before) (found : List Word) : Except Refusal (List Word × Word) :=
  match cs with
  | [] => match before with
    | .joined place _ => throw ⟨place, "1.1.3b", "no line follows the `\\`"⟩
    -- [1.2.2b3] The end of the file ends the last line and every block.
    | _ => return (found.reverse, ⟨.end_, some ⟨0, 0⟩, place, place⟩)
  | ' ' :: rest => lines rest (place + 1) before.space found
  | '\t' :: rest => lines rest (place + 1) before.tab found
  | '\n' :: rest => lines rest (place + 1) before.lineBreak found
  | '\r' :: '\n' :: rest => lines rest (place + 2) before.lineBreak found
  | '\\' :: '\n' :: rest => lines rest (place + 2) (.joined place before.start) found
  | '\\' :: '\r' :: '\n' :: rest => lines rest (place + 3) (.joined place before.start) found
  | '\\' :: _ => throw ⟨place, "1.1.3b", "something else than a line break follows the `\\`"⟩
  | '\r' :: _ => throw ⟨place, "1.1.1", "a carriage return without a line feed"⟩
  | '#' :: rest =>
    let comment := rest.takeWhile (· != '\n')
    lines (rest.drop comment.length) (place + 1 + bytes comment) before found
  | c :: rest => match word (c :: rest) with
    | .error (clause, what) => throw ⟨place, clause, what⟩
    | .ok (_, 0) => throw ⟨place, "1.3", "a word of no characters"⟩
    | .ok (token, size + 1) =>
      let stop := place + bytes (c :: rest.take size)
      lines (rest.drop size) stop .words (⟨token, before.start, place, stop⟩ :: found)
termination_by cs.length
decreasing_by all_goals simp_wf; try omega

/-- [1.1.1] The words of a file, and what stands behind them. -/
def wordsOf (file : ByteArray) : Except Refusal (List Word × Word) :=
  -- The tree counts words in 32 bits.
  if file.size ≥ 2 ^ 32 - 1 then throw ⟨0, "1.1.1", "a file of 4 GB"⟩ else
  match String.fromUTF8? file with
  | none => throw ⟨0, "1.1.1", "not in UTF-8"⟩
  | some text => match text.toList with
    | '\uFEFF' :: cs => lines cs 3 (.blanks ⟨0, 0⟩) []
    | cs => lines cs 0 (.blanks ⟨0, 0⟩) []

end Grammar
