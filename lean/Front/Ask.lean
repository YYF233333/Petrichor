module

public import Front.Wire

public section

/-
The host as C++ answers for it (src/admit/front.h). This is the one place where
Lean calls C++, and the one `extern` that the gate on the exported entries lets
through (CheckTotal.lean): it is a function because the host gives one answer to
one question for as long as a call lasts.
-/

namespace Front
open Codec

/-- The host's answer to a question, both as `Front.Wire` writes them. It is
empty once the host does not need the call any more. -/
@[extern "petrichor_front_ask"]
opaque askHost (host : USize) (question : @& ByteArray) : ByteArray

/-- What the host says whose call this is. An empty answer reads as "nothing there", and the host does not use the
result of such a call. Nor may it use one that rests on bytes which are no answer to the question: it learns of
them by the empty question, which no codec writes and which it has to refuse. -/
def HostFacts.of (host : USize) : HostFacts := fun q =>
  let bytes := askHost host (Wire.question.encode q)
  match (Wire.answer q).decode bytes with
  | some a => a
  | none => if bytes.size = 0 then default else ((Wire.answer q).decode (askHost host .empty)).getD default

end Front
