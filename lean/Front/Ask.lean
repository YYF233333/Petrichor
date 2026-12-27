module

public import Front.Wire

public section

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

end Front
