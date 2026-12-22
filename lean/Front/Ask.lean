import Front.Wire

/-
The view that C++ answers for (src/admit/front.h). This is the one place where
Lean calls C++, and the one `extern` that the gate on the exported entries lets
through (CheckTotal.lean): it is a function because the host gives one answer to
one question for as long as a call lasts.
-/

namespace Front
open Codec

/-- The host's answer to a question, both as `Front.Wire` writes them. It is
empty where an item is not worked out yet. -/
@[extern "petrichor_front_ask"]
opaque askHost (host : USize) (question : @& ByteArray) : ByteArray

/-- The view of the host whose call this is. What is empty, or no answer to the
question, reads as the placeholder of `Item.Ans` or as "nothing there"; the
host sees to it that the result of such a call is not used. -/
def DeclView.ofHost (host : USize) : DeclView where
  fact f := ((Wire.answer f).decode (askHost host (Wire.question.encode (.inl f)))).getD default
  item i := ((Wire.result i).decode (askHost host (Wire.question.encode (.inr i)))).getD default

namespace DeclView

/-- That the call for `i` may ask each of `asked`, the questions that C++ has
recorded for it. A debug build asks this after every call, so the order stands
in one place. -/
def inOrder (v : DeclView) (i : Item) (asked : List (Fact ⊕ Item)) : Bool :=
  asked.all fun
    | .inl f => v.mayAskFact i f
    | .inr j => v.mayAsk i j

end DeclView

/-- Whether an answer is one that the question can have, written as Lean writes
it. The tests of C++ ask this for each kind of answer that it writes. -/
def wellWritten (question answer : ByteArray) : Bool :=
  match Wire.question.decode question with
  | some (.inl f) => ((Wire.answer f).decode answer).any fun a => (Wire.answer f).encode a == answer
  | some (.inr i) => ((Wire.result i).decode answer).any fun a => (Wire.result i).encode a == answer
  | none => false

end Front
