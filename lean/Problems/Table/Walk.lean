import Front.Check.Walk
import Front.Check.Sample
import Front.Sample

/-
Examples that go through the tree of an expression, for the parts that `Front.Check.Walk`
puts together: the type that comes out, or the errors, and code that `Check.Fit` accepts.
-/

namespace Problems.Table.Walk
open Check Out Types Syntax
open Front.Sample (legal)

def l (n : Nat) : Loc := { id := .ofNat n, first := 0, stop := 0, damaged := false }

inductive Is where
  | a (t : View)
  | err (es : List (String × UInt32))
  /-- What is missing in the checker, by part. -/
  | unwritten (parts : List String)
  | unfit (why : String)
  deriving DecidableEq

def cx : Cx :=
  { N := Sample.names, here := here legal { piece := .body ⟨⟨2, 0⟩, .func⟩, decl := ⟨2, 0⟩, self := false }, decl := "f" }

/-- What `e` gives where a `goal` is wanted. -/
def go (e : Expr) (goal : Option View := none) : Is :=
  let step := cx.valueFor e.id (pure goal) (Walk.expr cx e)
  let s := step.run legal {}
  let missing := s.reports.filterMap fun d => match d.issue with | .internal m => (m.splitOn ": not written yet").head? | _ => none
  if !missing.isEmpty then .unwritten missing.reverse
  else if !s.reports.isEmpty then
    -- As the front end does it, in the order of the source.
    .err <| (s.reports.map fun d => (d.issue.code, match d.at_ with | .code ⟨_, .node n⟩ => n | _ => 999)).mergeSort (·.2 ≤ ·.2)
  else match (s.slot e.id).got with
    | .val t =>
      let code : Vals [] → W (Val t.ty) := fun _ w =>
        let s := step.run legal { code := w }
        match s.slot e.id with
        | { got := .val _, made := some v, .. } => ((v.checked t.ty).getD (nothing t.ty), s.code)
        | _ => (nothing t.ty, s.code)
      match (Sample.written code).2 with
      | none => .a t
      | some why => .unfit why
    | _ => .unfit "no type"

def int (n : Nat) (v : Int64 := 1) : Expr := .literal (l n) (.int v)
def flt (n : Nat) : Expr := .literal (l n) (.float 0x3FF8000000000000)
def str (n : Nat) : Expr := .literal (l n) (.string "a")
def bool (n : Nat) : Expr := .literal (l n) (.bool true)
def null (n : Nat) : Expr := .literal (l n) .none
def intT : View := .builtin .int
def fltT : View := .builtin .float
def strT : View := .builtin .string

#guard go (int 0) = .a intT
#guard go (int 0) (some fltT) = .a fltT
#guard go (str 0) (some intT) = .err [("mismatch", 0)]
#guard go (.array (l 0) [int 1, flt 2]) = .a (.array fltT)
#guard go (.array (l 0) [int 1, null 2]) = .a (.array (.option intT))
#guard go (.array (l 0) []) = .err [("untyped", 0)]
#guard go (.array (l 0) [str 1, int 2, str 3]) (some (.array intT)) = .err [("mismatch", 1), ("mismatch", 3)]
#guard go (.dict (l 0) [.entry (l 9) (str 1) (int 2), .named (l 3) "b" (flt 4)]) = .a (.dict strT fltT)
#guard go (.dict (l 0) [.entry (l 9) (str 1) (.array (l 2) [])]) (some (.dict strT (.array intT))) = .a (.dict strT (.array intT))
-- `1 if true else 1.5 if true else None`
#guard go (.ternary (l 0) [(int 1, bool 2), (flt 3, bool 4)] (null 5)) = .a (.option fltT)
#guard go (.ternary (l 0) [(int 1, bool 2), (str 3, bool 4)] (int 5)) (some fltT) = .err [("mismatch", 3)]
#guard go (.ternary (l 0) [(int 1, int 2)] (int 3)) = .err [("mismatch", 2)]
#guard go (.paren (l 0) (.array (l 1) [int 2])) (some (.array fltT)) = .a (.array fltT)
#guard go (.array (l 0) [.ternary (l 1) [(int 2, bool 3)] (flt 4), null 5]) = .a (.array (.option fltT))
-- A part that is missing is said, and what stands beside it is checked.
#guard go (.array (l 0) [.unary (l 1) .not (bool 4), .await (l 2) (int 3)]) = .unwritten ["tests", "tasks"]
-- The parser has reported a hole, so nothing else does.
#guard go (.array (l 0) [.hole (l 1) .missing]) = .unfit "no type"

end Problems.Table.Walk
