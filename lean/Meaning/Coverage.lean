/-
What a set of programs tests, counted from their trees.

- `forms`: how often each constructor of the tree occurs, by the names in the JSON form.
- `pairs`: statements about a place in which something runs that changes this place, by the kind
  of the place and the kind of the change. The order of things in a statement matters there.

A form or a pair without a count is one that a green run says nothing about.
-/
import Meaning.Hand
import Meaning.Verify

namespace Meaning.Coverage

abbrev Counts := List (String × Nat)

def Counts.add (c : Counts) (x : String) (n : Nat := 1) : Counts :=
  if (c.lookup x).isSome then c.map fun (y, m) => (y, if y == x then m + n else m) else c ++ [(x, n)]

/-! ## Forms -/

/-- The constructors of expressions, slots, callees, steps and statements, by their names in the derived JSON, and a field that
the constructor has and nothing else of the same name: types and the fields of records share some of the names. -/
def constructors : List (String × String) :=
  (["lit", "self", "read", "const", "field", "array", "dict", "unary", "binary", "logic", "call", "method", "change", "new", "make",
    "print", "text", "packed", "local", "member", "static", "prop", "item", "entry", "key", "super", "pair", "index", "var", "assign",
    "update", "expr", "ret", "pass"].map fun x => (x, if x == "read" then "slot" else "loc"))
    ++ [("here", "ty"), ("named", "path"), ("through", "e")]

partial def forms (j : Lean.Json) (c : Counts) : Counts :=
  match j with
  | .arr xs => xs.foldl (fun c x => forms x c) c
  | .obj o => o.toList.foldl (init := c) fun c (k, v) =>
    let is := match constructors.lookup k, v with
      | some x, .obj fields => fields.toList.any (·.1 == x)
      | _, _ => false
    forms v (if is then c.add k else c)
  | _ => c

/-! ## Places and what changes them -/

/-- A member or static variable that a statement is about, or a parameter by its number. -/
abbrev Thing := String × String

section
variable (p : Program)

/-- What kind of place a slot is, and the member at its root. -/
def rootOf : Nat → Slot → Option (String × Thing)
  | 0, _ => none
  | n + 1, s => match s with
    | .local .. => none
    | .member _ _ m => some ("member", p.key m)
    | .static _ _ m => some ("static", p.key m)
    | .prop _ e x => some ("property", ((p.native (match e.ty with | .cls c _ => c | _ => .engine 0)).getD "?", p.text x))
    | .item _ e _ => (through n e).map fun (_, t) => ("a[i]", t)
    | .entry _ e _ => (through n e).map fun (_, t) => ("d[k]", t)
    | .key _ e .. => (through n e).map fun (_, t) => ("d.k", t)
where
  through : Nat → Expr → Option (String × Thing)
    | 0, _ => none
    | n + 1, e => match e with
      | .read s _ => rootOf n s
      | .field _ e _ _ => through n e
      | _ => none

/-- What a statement changes: by an assignment to a slot, or by a method of a container that is read from one. -/
def changes (s : Stmt) : List (String × Thing) :=
  let place (how : String) (s : Slot) := (rootOf p 16 s).toList.map fun (kind, t) => (if kind == "member" || kind == "static" then how else s!"{how} {kind}", t)
  let method (e : Expr) := match e with
    | .method _ (.read s _) link .. => (rootOf p 16 s).toList.map fun (_, t) => (p.text link.id, t)
    | _ => []
  match s with
  | .assign _ (.mk s _ ss) _ => place (if ss.isEmpty then "=" else "field =") s
  | .update _ _ (.mk s _ _) .. => place "op=" s
  | .expr _ e | .ret _ (some (.mk e _ _)) | .var _ _ _ _ _ (some (.mk e _ _)) => method e
  | _ => []

/-- The functions that a statement calls. -/
def calls (s : Stmt) : List Member := (Lean.toJson s |> go []).eraseDups
where
  go (found : List Member) (j : Lean.Json) : List Member :=
    -- The JSON of a callee has the member under these names.
    (collect 64 j).foldl (init := found) fun found j =>
      match (Lean.fromJson? j : Except String Callee) with
      | .ok f => f.func :: found
      | .error _ => found
  collect : Nat → Lean.Json → List Lean.Json
    | 0, _ => []
    | n + 1, j => match j with
      | .arr xs => xs.toList.flatMap (collect n)
      | .obj o => (if o.toList.any fun (k, _) => k == "static" || k == "method" || k == "super" then [j] else [])
          ++ o.toList.flatMap fun (_, v) => collect n v
      | _ => []

/-- What a function changes, with the functions that it calls. -/
def effects : Nat → Member → List (String × Thing)
  | 0, _ => []
  | n + 1, m => match (p.class? m.of).bind (·.func? m.name) with
    | none => []
    | some f => f.body.flatMap fun s => changes p s ++ (calls s).flatMap (effects n)

/-- For each statement about a place: the kind of the place and the kinds of what changes it meanwhile. -/
def pairsOf (s : Stmt) : List String :=
  let about : List (String × Thing) := match s with
    | .assign _ (.mk s _ ss) _ => (rootOf p 16 s).toList.map fun (k, t) => (k ++ (if ss.isEmpty then "" else ".x") ++ " =", t)
    | .update _ _ (.mk s _ ss) .. => (rootOf p 16 s).toList.map fun (k, t) => (k ++ (if ss.isEmpty then "" else ".x") ++ " op=", t)
    | .expr _ (.method _ (.read s _) _ _ _) => (rootOf p 16 s).toList.map fun (k, t) => (k ++ ".method()", t)
    | _ => []
  let meanwhile := (calls s).flatMap (effects p 4)
  (about.flatMap fun (kind, t) => (meanwhile.filter (·.2 == t)).map fun (how, _) => s!"{kind} while {how}").eraseDups

def pairs (c : Counts) : Counts :=
  (p.classes.flatMap (·.funcs)).foldl (init := c) fun c f =>
    f.body.foldl (init := c) fun c s => (pairsOf p s).foldl (fun c x => c.add x) c

end

structure Report where
  forms : Counts := []
  pairs : Counts := []

def Report.add (r : Report) (h : Handed) : Report :=
  { forms := h.program.files.foldl (fun c f => Coverage.forms (Lean.toJson f) c) r.forms
    pairs := Coverage.pairs h.program r.pairs }

def Report.lines (r : Report) : List String :=
  let sorted (c : Counts) := (c.mergeSort fun a b => a.2 ≥ b.2).map fun (x, n) => s!"  {n} {x}"
  [s!"forms ({r.forms.length} of {constructors.length}):"] ++ sorted r.forms
    ++ [s!"  never: {(constructors.map (·.1)).filter fun x => (r.forms.lookup x).isNone}"]
    ++ [s!"places that change in their own statement ({r.pairs.length} kinds):"] ++ sorted r.pairs

end Meaning.Coverage
