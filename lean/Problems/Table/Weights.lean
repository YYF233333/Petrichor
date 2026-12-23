import Problems.Table.Calls
import Front.Check.Project

/-
Examples for what the values of a struct hold (docs/spec 08 §8.2.1), and for how many types
`Project.weigh` looks at to find that. The structs stand in one file, with the fields
`f0`, `f1` and so on.
-/

namespace Problems.Table.Weights
open Check Types Problems.Table.Walk
open Front (Decl DeclView)

/-- A struct with its type parameters and the types of its fields. -/
structure Struct where
  params : Nat := 0
  fields : List View

def s (i : Nat) (args : List View := []) : View := .struct_ ⟨1, .ofNat (100 * i)⟩ args
def param (i : Nat) : View := .param ⟨⟨1, .ofNat (100 * i)⟩, 0⟩

/-- The project with these structs, the first at the path 100. -/
def view (ss : List Struct) : DeclView where
  fact
    | .counts => ⟨ss.length * 100 + 200, 1⟩
    | .decl ⟨1, d⟩ =>
      let (i, k) := (d.toNat / 100, d.toNat % 100)
      match i, ss[i - 1]? with
      | 0, _ => if k = 0 then some { kind := .cls, parent := none, name := none } else none
      | _, none => none
      | _, some x =>
        if k = 0 then some { kind := .struct_, parent := some ⟨1, 0⟩, name := some 1, typeParams := (List.range x.params).map fun _ => 2 }
        else if k ≤ x.fields.length then some { kind := .field, parent := some ⟨1, .ofNat (100 * i)⟩, name := some 3, typed := true } else none
    | .members ⟨1, d⟩ =>
      if d.toNat % 100 = 0 then ((ss[d.toNat / 100 - 1]?).elim [] (·.fields)).zipIdx.map fun (_, k) => ⟨1, d + .ofNat (k + 1)⟩ else []
    | f => (inferInstance : Inhabited f.Ans).default
  item
    | .type ⟨1, d⟩ .value => ((ss[d.toNat / 100 - 1]?).bind (·.fields[d.toNat % 100 - 1]?))
    | i => (inferInstance : Inhabited i.Ans).default

/-- What the first struct holds, if at most `steps` types are looked at for it. -/
def holds (ss : List Struct) (args : List View := []) (steps : Nat := 60) : Emit.Weight :=
  Project.weighing (view ss) steps (Project.start (s 1 args).ty)

def plain : Emit.Weight := {}
def owns : Emit.Weight := { owns := true }
def deep : Emit.Weight := { owns := true, seen := true }

#guard holds [⟨0, [intT, fltT]⟩] = plain
#guard holds [⟨0, [intT, strT]⟩] = owns
#guard holds [⟨0, [.variant]⟩] = .handle
-- What stands in a container is only seen to go.
#guard holds [⟨0, [.array .variant]⟩] = deep && holds [⟨0, [.array intT]⟩] = owns
#guard holds [⟨0, [s 2]⟩, ⟨0, [.option strT]⟩] = owns

-- Of a type argument counts what the struct has of its parameter.
#guard holds [⟨1, [intT]⟩] [.variant] = plain && holds [⟨1, [param 1]⟩] [.variant] = .handle
#guard holds [⟨1, [.array (param 1)]⟩] [.variant] = deep && holds [⟨1, [.array (param 1)]⟩] [strT] = owns
#guard holds [⟨1, [s 2 [.array (param 1)]]⟩, ⟨1, [param 2]⟩] [.variant] = deep
#guard holds [⟨0, [s 2 [intT], .array (s 2 [.variant])]⟩, ⟨1, [param 2]⟩] = deep
-- A parameter of the code itself can be anything.
#guard holds [⟨1, [param 1]⟩] [param 1] = .handle

/-! ## Structs in themselves

`struct Ends: var again: Ends?; var more: Array[Ends]` has two ways to itself, and in
`Chain[X]` with `var tail: Chain[Array[X]]?` the type arguments grow. In a row of structs that
each hold the next one twice, there are 2^30 ways to the last. -/

#guard holds [⟨0, [.option (s 1), .array (s 1)]⟩] = owns
#guard holds [⟨1, [param 1, .option (s 1 [.array (param 1)])]⟩] [intT] = owns
#guard holds [⟨1, [param 1, .option (s 1 [.array (param 1)])]⟩] [.variant] = .handle

def twice (n : Nat) (last : View) : List Struct :=
  (List.range n).map fun i => ⟨0, if i + 1 = n then [last] else [s (i + 2), s (i + 2)]⟩

#guard holds (twice 30 intT) (steps := 62) = plain && holds (twice 30 strT) (steps := 62) = owns
-- With fewer steps nothing is known, and it can hold anything.
#guard holds (twice 30 intT) (steps := 30) = Project.object

end Problems.Table.Weights
