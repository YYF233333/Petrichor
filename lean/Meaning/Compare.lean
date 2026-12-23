/-
Whether a run of a program's tree and one of its Core-E show the same, in the same steps of the
host. The answer has parts, each asked only where the one before agrees:

1. what is seen: lines, kinds of errors, objects made and gone, properties of the engine
   written and read, in the same order. Where the text leaves an order open (`Obs.anyOrder`), the
   Core-E may have each one that is open to the tree, and may leave open no more;
2. the world that is left: every object with its holds, and the values of all variables that
   can still be reached, down to which containers are the same;
3. the places of the errors, by the node and not by a line.

What both sides take from `World`, `Meaning.Value` and `Meaning.Method` cannot differ here: a
mistake there shows in the cases.
-/
import Meaning.Hand
import Meaning.Host
import Meaning.Verify

namespace Meaning.Compare
open CoreK (Value)
open Types (Ty)

/-! ## Core-E of a program -/

/-- The words that begin a declaration, in the order in which a program has them. -/
def heads : List String := ["type", "prim", "storage", "request", "call", "contract", "impl", "inst"]

/-- The units of a program as one. Each declares what it uses of the others by the same line. -/
def link (units : List String) : String :=
  let lines := units.flatMap fun u => (u.replace "\r" "").splitOn "\n"
  let head (l : String) := (l.splitOn " ").headD ""
  let declared := (lines.filter fun l => heads.contains (head l)).eraseDups
  let entries := lines.filter fun l => !heads.contains (head l) && head l != "unit"
  "\n".intercalate (heads.flatMap (fun h => declared.filter (head · == h)) ++ entries)

/-! ## The world that is left -/

/-- What a walk through a world has met: each container and object is written once and then named. -/
structure Seen where
  boxes : List Nat := []
  objects : List Nat := []
  text : List String := []

/-- §6.1.2.2c What a container of the type `t` takes, as the engine would say it: of an object not which class, as each side numbers the
classes in its own way. -/
def kept (t : Ty) : String :=
  let one (t : Ty) : String := match mark t with
    | none => "own"
    | some (.cls ..) => "object"
    | some t => reprStr t
  match t, elementOf t, entryOf t with
  | .array _, some t, _ | .builtin .bareArray, some t, _ => s!"of {one t}"
  | _, _, some (k, v) => s!"of {one k}, {one v}"
  | t, _, _ => reprStr t

/-- A value as text, with the containers behind it by the order in which the walk meets them. -/
def write (w : World) : Nat → Seen → Value → Seen × String
  | 0, s, _ => (s, "...")
  | fuel + 1, s, v => match bare v with
    | .handle n => match s.boxes.idxOf? n, w.boxes[n]? with
      | some i, _ => (s, s!"box{i}")
      | none, none => (s, "no box")
      | none, some b =>
        let name := s!"box{s.boxes.length}"
        let s := { s with boxes := s.boxes ++ [n] }
        let one := fun ((s, ts) : Seen × List String) v => let (s, t) := write w fuel s v; (s, ts ++ [t])
        let (s, items) := match b.items with
          | .array xs => xs.toList.foldl one (s, [])
          | .dict es => es.toList.foldl (fun st (k, x) => one (one st k) x) (s, ["keys"])
        (s, s!"{name}({kept b.ty}, holds {b.holds}, {if b.readOnly then "read-only " else ""}{items})")
    | .pair a b =>
      let (s, x) := write w fuel s a
      let (s, y) := write w fuel s b
      (s, s!"({x}, {y})")
    | .arm t a => let (s, x) := write w fuel s a; (s, s!"{t}{x}")
    | v => match World.object? v with
      | some n => (s, s!"object{n}")
      | none => (s, reprStr v)

/-- §4.2.2.1 All that a world has left: its objects by number, and its static variables by name. -/
def left (w : World) : List String :=
  let slots (s : Seen) (slots : List ((String × String) × Option Value)) : Seen :=
    slots.foldl (init := s) fun s ((c, x), v) => match v with
      | none => s
      | some v => let (s, t) := write w w.deep s v; { s with text := s.text ++ [s!"  {c}.{x} = {t}"] }
  let s := w.objects.toList.zipIdx.foldl (init := ({} : Seen)) fun s (o, n) =>
    let s := { s with text := s.text ++ [s!"object{n}: {o.cls}, holds {o.holds}{if o.alive then "" else ", gone"}"] }
    if o.alive then slots s o.slots else s
  let byName := w.statics.mergeSort fun a b => a.1.1 ++ "." ++ a.1.2 ≤ b.1.1 ++ "." ++ b.1.2
  (slots s byName).text

/-- §3.6.3.1 The tree's world with those constants among the static variables that the Core-E keeps there: it has slots for
them, which it fills as a class is loaded. When that is done, nobody can see. -/
def filled (w v : World) : World :=
  { w with statics := w.statics ++ v.statics.filterMap fun (key, _) =>
      if (w.statics.lookup key).isSome then none else (w.consts.lookup key).map fun x => (key, some x) }

/-! ## The comparison -/

inductive Answer where
  | same
  /-- What is seen, in the step with this number, or what is left after it. -/
  | differs (what : String) (step : Nat) (tree core : List String)
  /-- All is the same but for the places of errors. -/
  | places (step : Nat) (tree core : List String)
  /-- One side has something that nothing here models. -/
  | notRun (why : String)
  deriving Repr

mutual

/-- An observation without the places of errors. -/
def bald : Obs → Obs
  | .fault k _ => .fault k .none
  | .anyOrder ps => .anyOrder (baldParts ps)
  | o => o

def baldAll : List Obs → List Obs
  | [] => []
  | o :: os => bald o :: baldAll os

def baldParts : List (List Obs) → List (List Obs)
  | [] => []
  | p :: ps => baldAll p :: baldParts ps

end

/-- What is seen, with the places of errors or without. -/
def seen (places : Bool) (w : World) : List String :=
  Obs.showsAll (if places then w.log.toList else baldAll w.log.toList)

mutual

/-- §4.3.1.4 What is left of the Core-E's observations behind the tree's, in each way in which they agree. The parts of an open
order come one after the other, each of them whole. -/
def behind : Nat → List Obs → List Obs → List (List Obs)
  | 0, _, _ => []
  | _, [], ls => [ls]
  | fuel + 1, .anyOrder parts :: rest, ls =>
    let parts := parts.filter (!·.isEmpty)
    if parts.isEmpty then behind fuel rest ls else
    (match ls with
      | .anyOrder others :: more => if paired fuel parts (others.filter (!·.isEmpty)) then behind fuel rest more else []
      | _ => []) ++ (List.range parts.length).flatMap fun i =>
        (behind fuel (parts[i]?.getD []) ls).flatMap fun ls => behind fuel (.anyOrder (parts.eraseIdx i) :: rest) ls
  | fuel + 1, o :: rest, l :: ls => if Obs.showsAll [o] == Obs.showsAll [l] then behind fuel rest ls else []
  | _, _ :: _, [] => []

/-- §4.3.1.4 Whether an order that is open on both sides has the same parts. -/
def paired : Nat → List (List Obs) → List (List Obs) → Bool
  | 0, _, _ => false
  | _, [], others => others.isEmpty
  | fuel + 1, p :: ps, others => (List.range others.length).any fun j =>
    (behind fuel p (others[j]?.getD [])).any (·.isEmpty) && paired fuel ps (others.eraseIdx j)

end

/-- §4.3.1.4 Whether what is seen of the Core-E is something that the tree allows, with the places of errors or without. -/
def agrees (places : Bool) (tree core : World) : Bool :=
  let log (w : World) := if places then w.log.toList else baldAll w.log.toList
  (behind 100000 (log tree) (log core)).any (·.isEmpty)

/-- §4.1.3.1d The entry that a step of the host enters, and its operands behind the context. -/
def entry (p : Program) (root : Option Value) : HostStep → Option (String × List Value)
  | .new => p.classes.head?.map fun c => (c.key ++ ".class.new", [])
  | .call name args => do
    let c ← p.classes.head?
    let (d, f) ← (p.supers c).findSome? fun d => (d.funcs.find? (p.text ·.head.name == name)).map (d, ·)
    return (s!"{d.key}.func.{name}", (if f.static then [] else root.toList) ++ args)

/-- §5.1.2.2d1 §3.6.3.1 What the artifact has beside a program, by its trees. -/
def tables (p : Program) (H : Types.Hier) (w : World) : Host.Tables where
  layout key := match p.classes.find? (·.key == key) with
    | none => []
    | some c => (p.supers c).reverse.flatMap fun d => d.vars.map fun v =>
      ((d.key, p.text v.head.name), v.start == .first && v.init.isNone && !Types.has H [] .default v.ty)
  consts := w.consts

/-- Every constant of the program, worked out before the run, as the artifact has them. -/
def withConstants (p : Program) (w : World) : Except String World :=
  p.classes.foldlM (init := w) fun w c => c.consts.foldlM (init := w) fun w v =>
    match p.alone (goInto (.const c v)) w with
    | (.ok _, s) => .ok s.world
    | (.error _, _) => .error "a constant"

/-- The steps, one after the other on both sides, up to the first that differs. -/
def steps (p : Program) (core : CoreE.EProgram) (t : Host.Tables) : Nat → World → World → Option Value → Option Value → List HostStep → Answer
  | _, _, _, _, _, [] => .same
  | n, w, v, root, root', s :: rest =>
    let clear (w : World) : World := { w with log := #[] }
    match p.step (clear w) root s, entry p root' s with
    | .error (.later what), _ => .notRun s!"the tree: {what}"
    | .error _, _ | _, none => .notRun "the tree"
    | .ok (w, root), some (name, args) =>
      match Host.enter core t 64 0 (clear v) name (.ctx .sync 0 :: args) with
      | .error what => .notRun s!"Core-E: {what}"
      | .ok (v, r) =>
        let (v, root') := match s, r with
          | .new, some [object] => (v, some object)
          | _, some vs => (vs.foldl World.letGo v, root')
          | _, none => (v, root')
        if !agrees false w v then .differs "seen" n (seen false w) (seen false v)
        else if left (filled w v) != left v then .differs "left" n (left (filled w v)) (left v)
        else if !agrees true w v then .places n (seen true w) (seen true v)
        else steps p core t (n + 1) w v root root' rest

/-- A program that the verifier has accepted, against the Core-E of its files. -/
def compare (p : Program) (units : List String) (hosts : List HostStep) : Answer :=
  match p.hier, CoreE.parse (link units) with
  | none, _ => .notRun "the names"
  | _, .error e => .notRun s!"Core-E does not parse: {e}"
  | some H, .ok core => match withConstants p p.start with
    | .error e => .notRun e
    | .ok w => steps p core (tables p H w) 0 w w none none hosts

/-- The same for what is handed over. -/
def Handed.compare (h : Handed) (hosts : List HostStep) : Answer :=
  let texts := h.files.filterMap fun f => match f.core with | .text t => some t | .missing _ => none
  if texts.length != h.files.length then .notRun "a file has no Core-E" else Compare.compare h.program texts hosts

end Meaning.Compare
