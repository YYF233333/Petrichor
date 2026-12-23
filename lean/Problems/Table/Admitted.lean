import Problems.Table.Flow
import CoreE.Lower
import CoreE.Types

/-
What Core-E's check and Core-K's admission say of the functions that the checker writes (docs/spec
08 §8.1), for bodies in the project of Problems/Table/Calls.lean: `admitted`, or the first thing
that stops one. A change that lets more of them through changes its line here.
-/

namespace Problems.Table.Admitted
open Check Out Types Syntax Problems.Table.Walk Problems.Table.Calls Problems.Table.Tests Problems.Table.Flow

/-- The lines of the project's classes and of the engine's above them. Like `drops`, these are what
puts a unit together has to add to what the checker writes. -/
def classes : Array CoreK.TypeDecl :=
  let cls (n : String) (base : Option String) (bound : Bool) : CoreK.TypeDecl := .cls n base #[] bound #[] #[]
  #[cls "Object" none false, cls "RefCounted" (some "Object") false, cls "Node" (some "Object") false,
    cls "Script2_0" (some "RefCounted") true, cls "Script1_0" (some "Node") true, cls "Script3_0" (some "Script1_0") true]

/-- The requests that let a value of each type go. -/
def drops (p : CoreK.Program) : Array CoreK.Request :=
  (Array.range p.types.size).filterMap fun i =>
    let t : CoreK.TyId := .ofNat i
    if !p.plainTy t || !p.owns t then none else
      some { name := "value.drop", targs := #[t], params := #[t], take := #[0], borrows := #[], yields := true, releases := true
             replies := #[{ tag := "done", payload := #[] }] }

def program (ts : List View) (t : View) (ss : List Stmt) : CoreE.EProgram :=
  let p := (written ts t (body t ss)).1
  let sigma := { p.sigma with typeDecls := p.sigma.typeDecls ++ classes }
  { p with sigma := { sigma with requests := sigma.requests ++ drops sigma } }

/-- What becomes of the function with parameters of the types `ts` that gives a `t`. -/
def says (ts : List View) (t : View) (ss : List Stmt) : String :=
  match (func ts t ss).1 with
  | .a _ => match CoreE.lowerChecked (program ts t ss).complete with
    | .error e => e
    | .ok k => match CoreK.check k with
      | .error v => v.show
      | .ok () => "admitted"
  | _ => "the checker does not take it"

def plus (n : Nat) (a b : Expr) : Expr := bin n a .add b
def member (n : Nat) (e : Expr) (s : String) : Expr := .postfix (l n) e [dot (n + 1) s]

-- return x
#guard says [intT] intT [ret 1 (x 2)] = "admitted"
-- var a = x + y; a = a + 1; return a
#guard says [intT, intT] intT [var_ 1 "a" (plus 2 (x 3) (y 4)), set_ 5 "a" (plus 7 (a 8) (int 9)), ret 10 (a 11)] = "admitted"
-- if y: return x
-- return 1
#guard says [intT, boolT] intT [if_ 10 (y 13) [ret 14 (x 15)], ret 16 (int 17)] = "admitted"
-- if x < y: return x
-- else: return y
#guard says [intT, intT] intT [if_ 10 (bin 13 (x 14) .less (y 15)) [ret 16 (x 17)] (some [ret 18 (y 19)])] = "admitted"
-- if x == None: return 1
-- return x
#guard says [opt intT] intT [if_ 10 (isNone 13 (x 15)) [ret 16 (int 17)], ret 18 (x 19)] = "admitted"
-- var a = x; return a, of an object that no reference counts
#guard says [base] base [var_ 1 "a" (x 2), ret 3 (a 4)] = "admitted"
-- var a = x; a = y; return a, of a counted one
#guard says [main, main] main [var_ 1 "a" (x 2), set_ 3 "a" (y 5), ret 6 (a 7)] = "admitted"
-- var a = Main.new(1); return a
#guard says [] main [var_ 1 "a" (new 2), ret 10 (a 11)] =
  "a call through a slot or of another unit's entry has no lowering yet"
-- return other; return name; return maybe: members of `self`
#guard says [] base [ret 1 (nm 2 "other")] = "admitted"
#guard says [] strT [ret 1 (nm 2 "name")] = "admitted"
#guard says [] (opt intT) [ret 1 (nm 2 "maybe")] = "admitted"
-- return x.hp
#guard says [base] intT [ret 1 (member 2 (x 4) "hp")] = "admitted"
-- maybe = x
#guard says [intT] .void [set_ 1 "maybe" (x 3)] = "admitted"
-- return x + y, of floats
#guard says [fltT, fltT] fltT [ret 1 (plus 2 (x 3) (y 4))] = "subset/pending in : prim addFloat: not implemented yet"
#guard says [strT] strT [ret 1 (x 2)] = "admitted"
-- greet("a")
#guard says [] .void [do_ (Lives.greet 10)] =
  "subset/pending in : slot call.Script2_3: not implemented yet"

end Problems.Table.Admitted
