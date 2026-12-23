import Front.Check.Goal
import Front.Check.Sample
import Front.Sample

/-
Examples for values that are built for a type, and for the type that sources have in common:
docs/spec 03 §3.2.1 and §3.2.3, most of them its own. The codes of errors are those of
tests/front/diagnostics.txt. Each value comes out of a call, so the code has to put what
becomes of it behind that call, and it is held to `Check.Fit`.
-/

namespace Problems.Table.Goals
open Check Out Types
open Front.Sample (legal)

/-- An expression, for the examples. A `val` is what a call gives that has this type. -/
inductive Ex where
  | val (t : Ty)
  | none
  | some (e : Ex)
  | ok (e : Ex)
  | err (e : Ex)
  | array (es : List Ex)
  | dict (ks vs : List Ex)
  | cond (a b : Ex)

mutual

/-- Its shape, with nodes counted from the left, and its values as they would run. -/
def Ex.make (n : UInt32) : Ex → W (((s : Shape) × Parts s) × UInt32)
  | .val t => do
    let v ← (Library.value_default Sample.names t).run Sample.names .nil .none
    let spot ← mark
    let u := t.unnamed
    if h : t = u.ty then return (⟨.val n u {}, .val (h ▸ v) spot⟩, n + 1) else return (⟨.none n, .none⟩, n + 1)
  | .none => return (⟨.none n, .none⟩, n + 1)
  | .some e => do let (⟨s, p⟩, m) ← e.make (n + 1); return (⟨.some n s, .some p⟩, m)
  | .ok e => do let (⟨s, p⟩, m) ← e.make (n + 1); return (⟨.ok n s, .ok p⟩, m)
  | .err e => do let (⟨s, p⟩, m) ← e.make (n + 1); return (⟨.err n s, .err p⟩, m)
  | .array es => do let (⟨ss, ps⟩, m) ← Ex.makeAll (n + 1) es; return (⟨.array n ss, .array ps⟩, m)
  | .dict ks vs => do
    let (⟨ss, ps⟩, m) ← Ex.makeAll (n + 1) ks
    let (⟨ts, qs⟩, m) ← Ex.makeAll m vs
    return (⟨.dict n ss ts, .dict ps qs⟩, m)
  | .cond a b => do
    let c ← (Library.value_default Sample.names (.builtin .bool)).run Sample.names .nil .none
    let start := (← get).epoch
    let outer ← modifyGet (·.start)
    let (⟨s, p⟩, m) ← a.make (n + 1)
    let yes ← openArm outer start
    let outer ← modifyGet (·.start)
    let (⟨t, q⟩, m) ← b.make m
    let no ← openArm outer start
    let spot ← mark
    return (⟨.cond n s t, .cond (.value c) yes p no q spot⟩, m)

def Ex.makeAll (n : UInt32) : List Ex → W (((ss : List Shape) × PartsAll ss) × UInt32)
  | [] => return (⟨[], .nil⟩, n)
  | e :: es => do
    let (⟨s, p⟩, m) ← e.make n
    let (⟨ss, ps⟩, m) ← Ex.makeAll m es
    return (⟨s :: ss, .cons p ps⟩, m)

end

inductive Is where
  /-- A value of this type. -/
  | a (t : Ty)
  /-- Errors, each with its code and the node at which it stands. -/
  | err (es : List (String × UInt32))
  | unfit (why : String)
  deriving DecidableEq

def errors (ds : List Diag) : Is := .err <| ds.map fun d => (d.issue.code, match d.at_ with | .code ⟨_, .node n⟩ => n | _ => 999)

def w : Where := { piece := .body ⟨⟨2, 0⟩, .func⟩ }

/-- `e` where a `t` is wanted, or where nobody wants anything. -/
def go (e : Ex) (goal : Option Ty := none) : Is :=
  let (⟨s, _⟩, _) := (e.make 0 {}).1
  let want := match goal with
    | some t => (pure t : Judge St Ty)
    | none => together w 0 [s]
  match want.run legal {} with
  | (.error _, ds) => errors ds
  | (.ok t, _) =>
    match (fit w s t).run legal {} with
    | (.error _, ds) => errors ds
    | (.ok _, d :: ds) => errors (d :: ds)
    | (.ok _, []) =>
      let code : Vals [] → W (Val t) := fun _ => do
        let (⟨s, p⟩, _) ← e.make 0
        match ((fit w s t).run legal {}).1 with
        | .ok b => b.run Sample.names (fun _ => .none) p
        | .error _ => return nothing t
      match (Sample.written code).2 with
      | none => .a t
      | some why => .unfit why

def int : Ty := .builtin .int
def float : Ty := .builtin .float
def str : Ty := .builtin .string
def bool : Ty := .builtin .bool
def one : Ex := .val int
def text : Ex := .val str
def D : Ty := .cls (.script Front.Sample.d) []
def Base : Ty := .cls (.script Front.Sample.base) []

/-! ## Without a target (§3.2.3) -/

#guard go (.array [one, one]) = .a (.array int)
#guard go (.array [one, .val float]) = .a (.array float)
-- Point 1: the deepest source decides how many layers there are.
#guard go (.array [.none, .some .none, one]) = .a (.array (.option (.option int)))
#guard go (.array [.none]) = .err [("untyped", 0)]
#guard go (.array []) = .err [("untyped", 0)]
-- Point 2: new literals are taken apart, and a container that is there says what they are.
#guard go (.array [.array [], .array [one]]) = .a (.array (.array int))
#guard go (.array [.val (.array float), .array [one]]) = .a (.array (.array float))
#guard go (.array [.val (.array int), .val (.array float)]) = .err [("no_common_type", 0)]
#guard go (.array [.ok one, .err text]) = .a (.array (.result int str))
-- Points 3, 4 and 6.
#guard go (.array [text, .val (.builtin .stringName)]) = .a (.array str)
#guard go (.array [.val D, .val Base]) = .a (.array Base)
#guard go (.array [.val (.option .variant), one]) = .a (.array (.option .variant))
#guard go (.array [one, text]) = .err [("no_common_type", 0)]
#guard go (.dict [one, one] [text, .none]) = .a (.dict int (.option str))
-- Both arms count, and `Some` of a conditional has one source for each.
#guard go (.cond .none (.val .variant)) = .a (.option .variant)
#guard go (.cond one (.val float)) = .a float
#guard go (.some (.cond one .none)) = .a (.option (.option int))
#guard go (.array [.cond one (.val float), .none]) = .a (.array (.option float))

/-! ## With a target (§3.2.1) -/

-- The shape is inside the layers, which go around it.
#guard go (.array [one]) (some (.option (.option (.array int)))) = .a (.option (.option (.array int)))
#guard go (.array [one, .val float]) (some (.array float)) = .a (.array float)
#guard go (.array []) (some (.array str)) = .a (.array str)
#guard go (.array [one]) (some (.builtin .packedFloat32Array)) = .a (.builtin .packedFloat32Array)
#guard go (.array [one, .array [text]]) (some .variant) = .a .variant
#guard go (.array [one]) (some (.builtin .bareArray)) = .a (.builtin .bareArray)
#guard go (.dict [] []) (some .variant) = .a .variant
#guard go (.dict [text] [one]) (some (.dict (.builtin .stringName) float)) = .a (.dict (.builtin .stringName) float)
-- Each arm takes the whole target: the outer `None`, also where it is nullable.
#guard go (.cond .none one) (some (.option .variant)) = .a (.option .variant)
#guard go (.some (.cond one .none)) (some (.option (.option float))) = .a (.option (.option float))
#guard go (.ok one) (some (.option (.result float str))) = .a (.option (.result float str))
#guard go (.err (.array [])) (some (.result int (.array int))) = .a (.result int (.array int))
#guard go .none (some .variant) = .a .variant
#guard go .none (some (.option (.option int))) = .a (.option (.option int))
-- What does not fit is said where it stands, each by itself.
#guard go (.array [one, text]) (some (.array float)) = .err [("mismatch", 2)]
#guard go (.array [text, one, text]) (some (.array int)) = .err [("mismatch", 1), ("mismatch", 3)]
#guard go (.cond text one) (some int) = .err [("mismatch", 1)]
#guard go (.dict [one] [text]) (some (.dict str int)) = .err [("mismatch", 1), ("mismatch", 2)]
#guard go (.some one) (some int) = .err [("mismatch", 0)]
#guard go (.array [one]) (some int) = .err [("mismatch", 0)]
#guard go (.array []) (some int) = .err [("untyped", 0)]
#guard go .none (some int) = .err [("mismatch", 0)]
#guard go (.ok one) (some int) = .err [("mismatch", 0)]

-- Into a `Variant`, `Some(e)` first gets its type alone, each arm by itself.
#guard go (.some one) (some .variant) = .a .variant
-- An `int??` has no form for the engine (§3.1.1 point 5).
#guard go (.some (.some one)) (some .variant) = .err [("mismatch", 0)]
#guard go (.some (.array [one])) (some .variant) = .a .variant
#guard go (.some (.cond one text)) (some .variant) = .a .variant
#guard go (.some (.cond (.array []) (.array [one]))) (some .variant) = .err [("untyped", 2)]
#guard go (.some .none) (some .variant) = .err [("untyped", 1)]
#guard go (.some (.ok one)) (some .variant) = .err [("untyped", 1)]
#guard go (.array [.ok one, .ok one]) = .err [("untyped", 0)]
#guard go (.array [.ok one, .ok text]) = .err [("no_common_type", 0)]
#guard go (.array [.array [one], one]) = .err [("no_common_type", 0)]

/-! ## Against the type layer

`Types.fits` decides `Fits` and is proved to (`Types.fits_iff`). On all small expressions,
`fit` finds a way exactly where each source of the expression fits. -/

def leaves : List Ex := [one, .val float, text, .val .variant, .val (.option int), .val D, .none, .array [], .dict [] []]
def around (es : List Ex) : List Ex :=
  es.flatMap (fun e => [.some e, .ok e, .err e, .array [e]]) ++ es.flatMap fun a => es.map fun b => .cond a b
def small : List Ex := leaves ++ around leaves ++ (around [one, text, .none, .array [], .ok one, .cond one .none]).flatMap fun e => [.some e, .array [e, one], .cond e one]
def targets : List Ty :=
  [int, float, .variant, .option int, .option (.option float), .option .variant, .array float, .option (.array .variant), .builtin .bareArray,
   .builtin .packedFloat32Array, .result float .variant, .option (.result str int), .builtin .bareDict, Base, .option Base, .array (.option int)]

def agrees (e : Ex) (t : Ty) : Bool :=
  let (⟨s, _⟩, _) := (e.make 0 {}).1
  let found := match (fit w s t).run legal {} with | (.ok _, []) => true | _ => false
  found == s.srcs.all fun g => Types.fits legal.hier [] g t

#guard small.length > 300 && small.all fun e => targets.all (agrees e)

/-! ## The names of signals (§3.2.4) -/

/-- A signal of one parameter with this name. -/
def left (name : Nat) : View := .signal (some [.ofNat name]) [.builtin .int]
def sig (name : Nat) (at_ : UInt32 := 0) : Shape := .val at_ (left name) {}

def viewed (s : Shape) : Option View := match (decide w s none).run legal {} with | (.ok r, []) => some r.1 | _ => none
def anon : View := .signal none [.builtin .int]

#guard viewed (.array 0 [sig 7, sig 7]) = some (.array (left 7))
#guard viewed (.array 0 [sig 7, sig 8]) = some (.array anon)
#guard viewed (.array 0 [.none 1, sig 7]) = some (.array (.option (left 7)))
#guard viewed (.cond 0 (.ok 1 (sig 7)) (.err 2 (sig 8))) = some (.result (left 7) (left 8))
#guard viewed (.dict 0 [.val 1 (.builtin .int) {}] [sig 7]) = some (.dict (.builtin .int) (left 7))
#guard viewed (.some 0 (.cond 1 (sig 7) (sig 7))) = some (.option (left 7))
#guard viewed (.array 0 [.val 1 (.array (left 7)) {}, .array 2 [sig 7]]) = some (.array (.array (left 7)))
-- The place has names of its own, or none.
#guard ((decide w (sig 7) (some anon)).run legal {}).1.toOption.map (·.1) = some anon

/-! ## No value -/

#guard go (.array [one, .val .void]) = .err [("no_value", 2)]
#guard go (.val .void) (some int) = .err [("no_value", 0)]

end Problems.Table.Goals
