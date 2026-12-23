/-
What the runner of the cases counts, on the trial program and on what is nearly that.

A run on a program that is not accepted must never be counted as the same, whatever it shows. So
each program here gives the lines that the case asks for, and only the first may count.
-/
import Meaning.Cases
import Meaning.Trial

namespace Meaning.Counted
open Meaning.Trial (B)

/-- The class of the file, which the trial's Core-E does not make. -/
def made : String := "type script.A = class extends RefCounted bound
request object.new[script.A](Type[script.A]) yields { made(script.A) failed(Fault) fault }
request object.deliver[script.A](script.A) take [0] yields { done(script.A) failed(Fault) fault }
request value.drop[script.A](script.A) take [0] yields releases { done() }
contract script.A.class.new(Ctx) -> (script.A) delta 0 { ok fault stop }
"
def new : String := "
script.A.class.new(ctx: Ctx) -> (script.A) {
    let (made_0) = op[ask object.new[script.A]](op[type script.A]() @ℓ) @ℓ in
    let (made_1) = op[ask object.deliver[script.A]](made_0) @ℓ in
    made_1
}
"

def case_ : String := "#> 4.3.2.1: the right side, then the index
#> call go()
#>   right
#>   index
#>   [1, 2, 15]
"

def right : String := Trial.right ++ Trial.index ++ Trial.size ++ Trial.write

def handed (p : Program) (s : Source) (update : String := right) : Handed :=
  { name := "t", program := p, files := [HandedFile.make "t.pet" s [] (.text (made ++ Trial.coreText (-1) update Trial.copied ++ new))] }

/-- §2.1.1.1 The file with `signal xs()` as its last item, a form outside of the slice, and the tree that leaves it out. -/
def signalled : Source :=
  Trial.source (Trial.items (-1) ++ [return .signal (← Trial.node) none false (Trial.ident "xs") none])
def withSignal : Program :=
  let last := (signalled.node.items.getLast?.map (·.id)).getD 0
  { Trial.program (-1) with files := (Trial.program (-1)).files.map ({ · with outside := [⟨.node last, Trial.cls, "a signal"⟩] }) }

def count (h : Handed) (text : String := case_) : Cases.Total := ({} : Cases.Total).add (Cases.judge h text)

-- Accepted: the case and the comparison are the same.
def whole := count (handed (Trial.program (-1)) Trial.ours)
#guard whole.accepted == 1 && whole.cases.same == 1 && whole.core.same == 1 && whole.good
-- The same runs beside a signal: nothing is the same, and it is no success.
def beside := count (handed withSignal signalled)
#guard (withSignal.report [signalled]).breaches.isEmpty && !(withSignal.report [signalled]).accepted
#guard beside.accepted == 0 && beside.outside == 1 && beside.left == [("a signal", 1)]
#guard beside.cases.same == 0 && beside.core.same == 0 && beside.cases.partSame == 1 && beside.core.partSame == 1 && !beside.good
-- A difference stays one, under its own name.
def besideWrong := count (handed withSignal signalled (Trial.index ++ Trial.right ++ Trial.size ++ Trial.write))
#guard besideWrong.core.partDiffers == 1 && besideWrong.core.differs == 0 && !besideWrong.good
#guard (count (handed (Trial.program (-1)) Trial.ours (Trial.index ++ Trial.right ++ Trial.size ++ Trial.write))).core.differs == 1
-- A tree that breaks a rule is not run, though its run would show the same: the source has the signal, and the tree is silent.
def silent := count (handed (Trial.program (-1)) signalled)
#guard silent.breach == 1 && silent.cases.notRun == 1 && silent.core.notRun == 1 && silent.cases.same + silent.cases.partSame == 0 && !silent.good
-- Every case is counted, also one that nothing can run.
def missing := count (handed (Trial.program (-1)) Trial.ours) (case_ ++ "\n#> 4.3.2.1: not there\n#> call gone()\n#>   1\n")
#guard missing.cases.runs == 2 && missing.core.runs == 2 && missing.cases.notRun == 1 && missing.core.notRun == 1 && missing.cases.same == 1
-- Nothing to look at is no success.
#guard !({} : Cases.Total).good && !(({} : Cases.Total).add { name := "", standing := .unread "" }).good

end Meaning.Counted
