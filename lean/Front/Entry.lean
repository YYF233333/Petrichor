module

public import Front.Ask
public import Front.Build
public import Front.ProgramWire
public import Front.Check.Program

public section

/-
One call of the front end (src/admit/front.h): from the bytes of its input to those of
its answer. src/admit/front.cpp calls it.
-/

namespace Front

/-- None if the input is not what the job takes. The numbers are those of PetrichorFrontJob. -/
@[export petrichor_front_lean]
def front (job : UInt8) (input : ByteArray) (host : USize) : Option ByteArray :=
  match job with
  | 6 => (ProgramWire.snapshot.decode input).map fun s =>
    let p := Check.Program.check (HostFacts.of host) s
    ProgramWire.answer (Build.assemble p) p.scenes
  | 7 => (ProgramWire.snapshot.decode input).map fun s => ProgramWire.analysis (Check.Program.check (HostFacts.of host) s)
  | _ => none

end Front
