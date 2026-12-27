module

public import Front.Reads
public import Front.Sample
import all Front.Decls
import all Front.Resolve
import all Front.Issue
import all Types.Dec.Shape
import all Front.Reads
import all Front.Sample

public section

namespace Out.Trial
open Types
open Front.Sample (legal nameOf)

def place : Place := ⟨.body code, .node 0⟩
where code : Front.BodyId := ⟨Front.Sample.dGet, .func⟩

def nodeTy : Ty := .cls (.engine (nameOf "Node")) []

/-- That a type is ordered and can be built, as `sort` and `S()` demand it. -/
def demands (t : Ty) : Judge Unit Unit := do
  Judge.demand (Front.mayHave [] .ord t) (.lacks t .ord) place
  Judge.demand (Front.mayBuild [] (fun _ => true) t) (.lacks t .finite) place

#guard ((demands (.struct_ Front.Sample.s [])).run legal ()).2 = []
#guard ((demands nodeTy).run legal ()).2.map (·.issue) = [.lacks nodeTy .ord]

/-! ## Two types of objects -/

section
open Front.Sample (base child d broken main app)

private def obj (d : DeclId) : Ty := .cls (.script d) []

/-- `[T: A & B]` -/
private def below (a b : DeclId) : Env := [⟨⟨main, 0⟩, { uppers := [.cls (app (.script a)), .cls (app (.script b))] }⟩]

#guard Front.meetOpen [] (obj d) (obj base) legal
#guard Front.mayMeet [] (obj d) (obj base) legal
#guard !Front.mayMeet [] (obj child) (obj base) legal
-- Nothing is said of `Broken`, whose base is not found.
#guard !Front.meetOpen [] (obj broken) (obj base) legal
#guard legal.known [] (.prop (obj d) none) matches .prop ..
#guard legal.known [] (.prop (obj broken) none) matches .unknown
-- `D extends Base`, but no object is a `Base` and a `Child`, so inside
-- `func f[T: Base & Child](x: T)` nothing is said of `x is D`.
#guard Front.meetOpen (below base d) (.param ⟨main, 0⟩) (obj d) legal
#guard !Front.meetOpen (below base child) (.param ⟨main, 0⟩) (obj d) legal

end

end Out.Trial
