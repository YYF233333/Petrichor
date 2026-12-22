import Front.Wire

/-
What was asked and answered about a project, for tests. The bytes are by the rules
of Front.Wire.

`front-test` writes the transcripts of the sample projects (tests/front/projects),
whose answers are worked out by hand. The tests of C++ read the same projects from
their files, play the calls back, and give the same answers to the same questions.
The other way round, C++ writes what it answers about a project, and `front-check`
holds that to what Lean expects of it (Front.Facts).

The two sides number names, files and declarations differently, so a transcript
says what its numbers stand for. Whoever reads it for a project of its own puts its
numbers in their place.
-/

namespace Front
open Types

/-- What the numbers stand for. -/
structure Numbers where
  names : List (NameId × String)
  /-- By their `res://` path. The prelude has the empty one. -/
  files : List (UInt32 × String)
  /-- The declarations of each file, each one before those in it, in the order of
  the source. So the `i`-th of a file is the same one on both sides. -/
  decls : List (UInt32 × List DeclId)
  deriving Inhabited

abbrev Question := Fact ⊕ Item

@[reducible] def Question.Ans : Question → Type
  | .inl f => f.Ans
  | .inr i => i.Ans

abbrev Answered := (q : Question) × q.Ans

/-- A call that works out an item. -/
structure Call where
  item : Item
  /-- What it asks, in order, with the answers. -/
  asked : List Answered
  /-- What it gives. None if it ends at an item that is not worked out, which
  happens for good only on a cycle: `waits` is that item. -/
  gives : Option Answered
  waits : Option Item

structure Transcript where
  numbers : Numbers
  calls   : List Call
  /-- Each in the order of the waiting: every item waits for the next one, and the
  last for the first. -/
  cycles  : List (List Item)
  /-- Further answers, to questions that no call here asks. -/
  more    : List Answered

namespace Wire
open Codec

def numbers : Codec Numbers :=
  ((list (word.pair string)).pair ((list (word.pair string)).pair (list (word.pair (list declId))))).iso
    (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.names, x.files, x.decls)) (fun _ => rfl)

def answerTo : (q : Question) → Codec q.Ans
  | .inl f => answer f
  | .inr i => result i

/-- The answer is `sized`, so that it can be compared as it stands. -/
def answered : Codec Answered := question.dependent fun q => sized (answerTo q)

def call : Codec Call :=
  (item.pair ((list answered).pair ((option answered).pair (option item)))).iso
    (fun (a, b, c, d) => ⟨a, b, c, d⟩) (fun x => (x.item, x.asked, x.gives, x.waits)) (fun _ => rfl)

def transcript : Codec Transcript :=
  (numbers.pair ((list call).pair ((list (list item)).pair (list answered)))).iso
    (fun (a, b, c, d) => ⟨a, b, c, d⟩) (fun x => (x.numbers, x.calls, x.cycles, x.more)) (fun _ => rfl)

end Wire
end Front
