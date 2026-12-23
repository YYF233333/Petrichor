/-
The outside of a program: what it can reach, what it may do while it has control, and what it sees.

This is the one definition of what is seen (`Seen`). Two programs, or two ways to run one, are the same where they show the
same in every course that the outside can take (`Same`). A course is a list of moves: an entry into the program, or the
answer to a request, each with what the outside has made of the things that it can reach. So "whatever the host does" is
written once, as "for every legal course" (`Course`), and what is legal once as well (`Program.legal`).

Things have names here: the first object that comes to the outside is 0, and the first container. The numbers of a world,
its temporaries and how many holds there are stand in nothing that is seen.

Control goes out wherever a run asks (`Ask`): at a wait, and with everything that the outside is told of. It comes back with the
answer. Until then the outside can also begin entries of its own, one within the other (principle A6.2).
-/
import Meaning.Steps

namespace Meaning
open CoreK (Value)
open Types (Ty)

/-! ## Names -/

/-- §4.2.1b §4.2.2.1 The things that have come to the outside, in this order, by their numbers in the world. -/
structure Names where
  objects : List Nat := []
  boxes : List Nat := []
  deriving Repr

/-- §4.2.1b §4.2.2.2 A value with names for numbers. Which script an object had when the reference was taken is not seen either. -/
def Names.out (ns : Names) : Value → Value := mapThings fun
  | .handle n => .handle (ns.boxes.idxOf n)
  | v => match World.object? v with
    | some n => (World.ref (ns.objects.idxOf n) (v.tokens != [])).unbind
    | none => v

/-- §4.2.1b -/
def Names.in_ (ns : Names) : Value → Value := mapThings fun
  | .handle n => .handle (ns.boxes.getD n 0)
  | v => match World.object? v with
    | some n => World.ref (ns.objects.getD n 0) (v.tokens != [])
    | none => v

/-- §4.2.1b What is new comes last. -/
def Names.with (ns : Names) (v : Value) : Names := match v with
  | .handle n => if ns.boxes.contains n then ns else { ns with boxes := ns.boxes ++ [n] }
  | v => match World.object? v with
    | some n => if ns.objects.contains n then ns else { ns with objects := ns.objects ++ [n] }
    | none => ns

/-- §4.2.1b -/
def Items.map (f : Value → Value) : Items → Items
  | .array xs => .array (xs.map f)
  | .dict es => .dict (es.map fun (k, v) => (f k, f v))

/-- §4.1.3.1a An observation by names. An object that is told of for the first time gets its name here. -/
def Names.tell (ns : Names) (o : Obs) : Names × Obs :=
  let named (n : Nat) : Names × Nat := let ns := ns.with (World.ref n true); (ns, ns.objects.idxOf n)
  match o with
  | .made n c => ((named n).1, .made (named n).2 c)
  | .gone n => ((named n).1, .gone (named n).2)
  | .prop n x v => ((named n).1, .prop (named n).2 x v)
  | .line _ | .fault .. => (ns, o)

/-! ## What the outside can reach -/

/-- §4.2.1b §4.2.2.1 §6.3.1 What the outside holds itself, and the things that it can come to from there, by their names: `none` for
one that it cannot reach now. Of an object it has the class and the properties of the engine. The variables of a script are not
open to it, but for those that are marked, which the slice does not have. -/
structure Reach where
  holds : List Value := []
  objects : List (Option Object) := []
  boxes : List (Option Box) := []
  deriving DecidableEq, Repr, Inhabited

/-- §4.2.1b §4.2.2.1 The things that a thing leads to. -/
def World.behind (w : World) : Value → List Value
  | .handle n => ((w.boxes[n]?.map (·.items.values)).getD []).flatMap things
  | v => match World.object? v with
    | some n => ((w.objects[n]?.map (·.props)).getD []).flatMap fun (_, v) => things v
    | none => []

/-- §4.2.1b `todo` in this order, each with what is behind it. -/
def World.walk (w : World) : Nat → List Value → Names → Names
  | 0, _, found | _, [], found => found
  | n + 1, v :: todo, found =>
    let more := found.with v
    if more.objects.length + more.boxes.length == found.objects.length + found.boxes.length then w.walk n todo found
    else w.walk n (w.behind v ++ todo) more

/-- §4.2.1b §4.2.2.1 -/
def World.reach (w : World) (ns : Names) : Names × Reach :=
  let all := (List.range w.boxes.size).map Value.handle ++ (List.range w.objects.size).map (World.ref · true)
  let found := w.walk ((all.map fun v => (w.behind v).length).sum + (w.theirs.flatMap things).length + 1) (w.theirs.flatMap things) {}
  let ns := (found.boxes.map Value.handle ++ found.objects.map (World.ref · true)).foldl Names.with ns
  (ns,
    { holds := w.theirs.map ns.out
      objects := ns.objects.map fun n => if !found.objects.contains n then none else w.objects[n]?.map fun o =>
        { o with holds := 0, slots := [], binding := 0, scripts := 0, isA := none, props := o.props.map fun (x, v) => (x, ns.out v) }
      boxes := ns.boxes.map fun n => if !found.boxes.contains n then none else w.boxes[n]?.map fun b =>
        { b with holds := 0, items := b.items.map ns.out } })

/-- §4.2.2.1 §4.3.1.4 What was in a container, in the order in which the outside lets go of it. -/
def Items.going : Items → List Value
  | .array xs => xs.toList
  | .dict es => es.toList.reverse.flatMap fun (k, x) => [x, k]

/-- §4.1.2.1 The world after the outside had control: it makes things, holds them and writes as any code does. Also what it does not
hold any more, or wrote over. That goes by the rules of a run (`HostEntry.release`), as code can run by it. -/
def World.after (w : World) (ns : Names) (r : Reach) : World × Names × List Value :=
  let new (w : World × Names) (v : World × Value) : World × Names := (v.1, w.2.with v.2)
  let (w, ns) := (r.objects.drop ns.objects.length).foldl (init := (w, ns)) fun s o =>
    let (w, v) := s.1.newObject ((o.map (·.cls)).getD "?") ((o.map (·.counted)).getD false) []
    new s ({ w with objects := w.objects.modify (w.objects.size - 1) ({ · with isA := some [] }) }, v)
  let (w, ns) := (r.boxes.drop ns.boxes.length).foldl (init := (w, ns)) fun s b =>
    new s (s.1.newBox (.array #[]) ((b.map (·.ty)).getD .void))
  let theirs := r.holds.map ns.in_
  let (w, gone) := if theirs == w.theirs then (w, []) else ({ theirs.foldl World.hold w with theirs }, w.theirs)
  let (w, gone) := (r.boxes.zip ns.boxes).foldl (init := (w, gone)) fun (w, gone) (b, n) => match b, w.boxes[n]? with
    | some b, some was =>
      let items := b.items.map ns.in_
      if items == was.items && b.readOnly == was.readOnly then (w, gone) else
      ({ items.values.foldl World.hold w with boxes := w.boxes.modify n ({ · with items, readOnly := b.readOnly }) },
        was.items.going ++ gone)
    | _, _ => (w, gone)
  let (w, gone) := (r.objects.zip ns.objects).foldl (init := (w, gone)) fun (w, gone) (o, n) => match o, w.objects[n]? with
    | some o, some was =>
      let props := o.props.map fun (x, v) => (x, ns.in_ v)
      if props == was.props then (w, gone) else
      let w := props.foldl (fun w (_, v) => w.hold v) w
      ({ w with objects := w.objects.modify n ({ · with props }) }, was.props.map (·.2) ++ gone)
    | _, _ => (w, gone)
  (w, ns, gone.filter fun v => !(World.held v).isEmpty)

/-! ## What is legal

The outside may do what no rule of the engine or of this language keeps from it (principle A6.2). -/

section
variable (p : Program) (r : Reach)

/-- §2.6.1a §2.6.1b §2.6.1c §2.6.1d §2.6.1e §2.6.1f1 §2.6.1g §6.1.2.2c A value of the type `t`, in what the outside can reach. `n`: how deep it looks. -/
def Program.fits : Nat → Ty → Value → Bool
  | 0, _, _ => false
  | n + 1, t, v =>
    let box (v : Value) : Option Box := match v with | .handle b => (r.boxes[b]?).join | _ => none
    match t, v with
    | .variant, .variant _ | .void, .unit => true
    | .builtin .int, .int _ | .builtin .float, .float _ | .builtin .bool, .bool _ | .builtin .string, .text .string _
    | .builtin .stringName, .text .name _ => true
    | .builtin .nodePath, .text .path s => pathText s == s
    | .builtin .vector2i, .engine "Vector2i" xs => xs.length == 2 && xs.all fun x => Ops.wrapInt32 x.toInt64 == x.toInt64
    | .option _, .arm "None" .unit => true
    | .option t, .arm "Some" (.pair v .unit) => Program.fits n t v
    | .struct_ d _, v => match p.struct? d with
      | some s => v.items.length == s.fields.length && (s.fields.zip v.items).all fun (f, v) => Program.fits n f.ty v
      | none => false
    | .cls c _, v => match (World.object? v).bind fun n => (r.objects[n]?).join with
      | some o => match c, p.classes.find? (·.key == o.cls) with
        | .script d, some k => (p.supers k).any (·.id == d)
        | .script _, none => false
        | .engine x, k => (engineChain engineClasses.length ((k.bind fun k => p.native (.script k.id)).getD o.cls)).contains (p.text x)
      | none => false
    | .builtin .bareArray, v => (box v).any fun b => b.packed.isNone && (elementOf b.ty).isSome
    | .builtin .bareDict, v => (box v).any fun b => (entryOf b.ty).isSome
    | t, v => (box v).any (·.ty == t)

/-- §6.1.2.2c §6.1.2.2f What the outside has written into a container is of the type that this was made with. Where that is a class, it
can have put nothing there. What was in it before stays as it is (`old`), also an object that has lost its script. -/
def Program.sound (old : List Value) (b : Box) : Bool :=
  let fits (t : Ty) (v : Value) : Bool := old.contains v || (t matches .cls ..) && v == .unit || p.fits r 100 t (seenAs t v)
  match b.items, elementOf b.ty, entryOf b.ty with
  | .array xs, some t, _ => xs.all fun x => fits t x && narrow b.packed x == x
  | .dict es, _, some (k, t) => es.all fun (j, x) => fits k j && fits t x
  | _, _, _ => false

/-- §4.2.1b Whether all that a value leads to is there. -/
def Reach.has (v : Value) : Bool := (things v).all fun
  | .handle n => ((r.boxes[n]?).join).isSome
  | v => ((World.object? v).bind fun n => (r.objects[n]?).join).isSome

end

/-- §4.1.2.1 §6.1.2.2c §6.1.2.2e What the outside can make of `old`: it writes what it can reach, makes new things, and holds or lets go of
what it likes. A container keeps its type (6b1d992 core/variant/array.cpp:915), and one that is read-only stays as it is
(6b1d992 core/variant/array.cpp:960). What is out of its reach stays out. An object is freed and gets another script by an entry
(`HostEntry`), and by nothing else. -/
def Program.reaches (p : Program) (old new : Reach) : Bool :=
  old.objects.length ≤ new.objects.length && old.boxes.length ≤ new.boxes.length
  && new.holds.all new.has
  && (new.objects.zipIdx.all fun (o, n) =>
    let props (o : Object) := o.props.all fun (x, v) => new.has v && engineProperties.any fun (_, y, t) => x == y && p.fits new 100 (.builtin t) v
    match old.objects[n]?, o with
    -- One of a class of the program is made by an entry.
    | none, some o => o.alive && p.classes.all (·.key != o.cls) && { cls := o.cls, counted := o.counted, props := o.props } == o && props o
    | some (some a), some b => { b with props := a.props } == a && b.props.map (·.1) == a.props.map (·.1) && props b
    | some none, none => true
    | _, _ => false)
  && (new.boxes.zipIdx.all fun (b, n) =>
    let good (old : List Value) (b : Box) := b.items.values.all new.has && p.sound new old b
    match old.boxes[n]?, b with
    | none, some b => !b.frozen && good [] b
    | some (some a), some b => a.ty == b.ty && a.frozen == b.frozen && (if a.readOnly then a == b else good a.items.values b)
    | some none, none => true
    | _, _ => false)

/-! ## Moves, and what is seen -/

/-- §4.1.3.1d -/
inductive What where
  /-- An entry of its own, also while others wait or are in their middle. -/
  | enter (e : HostEntry)
  /-- The answer to the request that is the `n`-th of all ends and requests so far. -/
  | answer (n : Nat) (a : Answer)
  deriving Repr

/-- §4.1.2.1 -/
structure Move where
  what : What
  reach : Reach
  deriving Repr

/-- §4.1.3.1a §4.1.3.1b §4.3.1.4 **All that is seen**: each request, among them a line, an error with its kind and its place, an object that
is made or gone and a property that is read or was written, and the end of each entry. A release is seen where an object ends, and by
what is out of reach. A write is seen by what is in reach when control goes out, and not by itself. -/
inductive Seen where
  | asks (q : Ask) (reach : Reach)
  /-- An entry is over, with its value, or because of an error that was reported before. -/
  | ends (r : Except Out Value) (reach : Reach)
  deriving Repr

/-- §4.1.2.1 What a program means: for each number of steps and each course what is seen, in turn. -/
abbrev Meaning := Nat → List Move → List Seen

/-- §4.1.2.1 Whether control is outside: each move has come to a request or an end. If not, the run was cut in the last one. -/
def handed (h : List Move) (seen : List Seen) : Bool := seen.length == h.length

/-- §4.1.3.1 The requests without an answer, by their numbers, the newest first. -/
def pending (h : List Move) (seen : List Seen) : List (Nat × Ask) :=
  let answered := h.filterMap fun m => match m.what with | .answer n _ => some n | .enter _ => none
  seen.zipIdx.reverse.filterMap fun (s, n) => match s with
    | .asks q _ => if answered.contains n then none else some (n, q)
    | .ends .. => none

/-- §4.1.2.1 -/
def reachNow (start : Reach) (seen : List Seen) : Reach :=
  (seen.getLast?.map fun | .asks _ r | .ends _ r => r).getD start

/-- §4.1.3.1d §4.2.2.1 §4.2.2.2a An entry that the outside can begin, with what it can reach. `busy`: the requests that a run is in the middle of. -/
def Program.enters (p : Program) (r : Reach) (busy : List Ask) : HostEntry → Bool
  | .step self .new => self.isNone
  | .step self (.call name args) => (p.classes.head?.bind fun c => (p.supers c).findSome? fun d =>
      (d.funcs.find? (p.text ·.head.name == name)).map (c, ·)).any fun (c, f) =>
    (args ++ self.toList).all r.has && args.length == f.params.length
      && ((f.params.zip args).all fun (x, v) => p.fits r 100 x.ty v)
      && (match self with | none => f.static | some v => !f.static && p.fits r 100 (.cls (.script c.id) []) v)
  -- What the engine is just calling is not freed (§6.2.3), and an object that ends does not get a script.
  | .free v => ((World.object? v).bind fun n => (r.objects[n]?).join.map (n, ·)).any fun (n, o) =>
    o.alive && !o.ending && !o.counted && !busy.any fun | .tells (.prop m ..) => m == n | _ => false
  | .script v c => ((World.object? v).bind fun n => (r.objects[n]?).join).any fun o =>
    o.alive && !o.ending && (c.all fun d => (p.class? d).any fun k =>
      let native := ((p.classes.find? (·.key == o.cls)).bind fun k => p.native (.script k.id)).getD o.cls
      ((p.native (.script k.id)).any fun n => (engineChain engineClasses.length native).contains n)
        && ((p.supers k).findSome? fun s => s.funcs.find? (p.text ·.head.name == "_init")).all (·.params.isEmpty))
  -- That it lets go is said by what it holds and writes.
  | .release _ => false

/-- §4.1.2.1 §4.1.2.2 §4.1.3.1 §4.1.3.1d **What is legal**: the move `m` behind the course `h`, by what was seen in it. -/
def Program.legal (p : Program) (start : Reach) (h : List Move) (seen : List Seen) (m : Move) : Bool :=
  let open_ := pending h seen
  -- What was called last on the stack is answered first. A wait is on no stack.
  let stack := open_.filter fun (_, q) => !(q matches .wait ..)
  handed h seen && match stack.head? with
  -- §4.3.1.4: where a dictionary goes, the host decides which entry is next, and does nothing else.
  | some (n, .next left) => m.reach == reachNow start seen && match m.what with | .answer k (.nth i) => k == n && i < left | _ => false
  -- §4.1.2.4a: nor where a slot is read. It can only make a container of its own for the answer. The old value is in nobody's reach.
  | some (n, .slot t) =>
    let now := reachNow start seen
    p.reaches now m.reach && now.holds == m.reach.holds && now.objects == m.reach.objects && now.boxes.isPrefixOf m.reach.boxes
      && match m.what with
        | .answer k .done => k == n
        | .answer k (.value v) => k == n && m.reach.has v && p.fits m.reach 100 t v
        | _ => false
  | top => p.reaches (reachNow start seen) m.reach && match m.what with
    | .enter e => p.enters m.reach (stack.map (·.2)) e
    | .answer n .done => top.any (·.1 == n)
    | .answer n a => open_.any fun (i, q) => i == n && match q, a with
      | .wait f _, .value v => ((p.class? f.of).bind (·.func? f.name)).any fun f => m.reach.has v && p.fits m.reach 100 f.ret v
      | .wait .., .failed | .wait .., .cancelled => true
      -- §4.5.1d: a copy is of the same class, and is new.
      | .copy _ cls _, .value v => top.any (·.1 == n) && (World.object? v).any fun k =>
        (reachNow start seen).objects.length ≤ k && ((m.reach.objects[k]?).join).any (·.cls == cls)
      | _, _ => false

/-- §4.1.2.1 **For all that the outside may do**: each move of `h` is legal behind those before it. Where a run is cut in the last
move, no other one follows. -/
def Program.Course (p : Program) (start : Reach) (m : Meaning) (h : List Move) : Prop :=
  ∀ i, (_ : i < h.length) → ∃ n, p.legal start (h.take i) (m n (h.take i)) h[i] = true

/-- §4.1.2.1 **The one sameness**: in every legal course, what the one shows in some number of steps is the beginning of what the
other one shows in some number. So neither shows anything that the other does not, and a loop without an end counts. -/
def Program.Same (p : Program) (start : Reach) (m m' : Meaning) : Prop :=
  ∀ h, (p.Course start m h → ∀ n, ∃ k, m n h <+: m' k h) ∧ (p.Course start m' h → ∀ n, ∃ k, m' n h <+: m k h)

/-! ## A program among its courses -/

/-- §4.1.3.1 -/
structure Session where
  world : World
  names : Names
  /-- The runs that wait or are in their middle, by the number of their request. -/
  waiting : List (Nat × (Answer → World → Run (Except Out Value × State))) := []
  cut : Bool := false
  seen : List Seen := []

/-- §4.1.3.1a A request by names. -/
def Names.ask (ns : Names) : Ask → Names × Ask
  | .wait f args => (ns, .wait f (args.map ns.out))
  | .next left => (ns, .next left)
  | .slot t => (ns, .slot t)
  | .copy r cls mode => ((ns.with r), .copy ((ns.with r).out r) cls mode)
  | .tells o => let (ns, o) := ns.tell o; (ns, .tells o)

/-- §4.1.3.1 A run goes as far as it can. Then control is outside, unless the run was cut. -/
def Session.goOn (s : Session) : Run (Except Out Value × State) → Session
  | .asks q w go =>
    let named := s.names.ask q
    let out := w.reach named.1
    { s with world := w, names := out.1, waiting := (s.seen.length, go) :: s.waiting, seen := s.seen ++ [.asks named.2 out.2] }
  | .done (r, t) =>
    -- §4.3.1.2d: the value comes with a hold, which the outside takes over.
    let w := match r with | .ok v => { t.world with theirs := t.world.theirs ++ things v } | .error _ => t.world
    let out := w.reach s.names
    { s with world := w, names := out.1, seen := s.seen ++ [.ends (r.map out.1.out) out.2] }
  | .enters .. | .cut => { s with cut := true }

/-- §4.1.3.1d A way to run entries: what an entry does in `n` steps, from a world, with the object if it has one. All that is said
below is said of every way to run a program. -/
abbrev Form := Nat → World → HostEntry → Run (Except Out Value × State)

/-- §4.1.3.1d What this statement says that a program does. -/
def Program.form (p : Program) : Form := fun n w e => p.act n (p.entry e) { world := w, frame := { place := fun _ => .none } }

/-- §4.1.2.1 -/
def Session.after (s : Session) (r : Reach) : Session × List Value :=
  let out := s.world.after s.names r
  ({ s with world := out.1, names := out.2.1 }, out.2.2)

/-- §4.1.3.1d -/
def Names.entry (ns : Names) : HostEntry → HostEntry
  | .step self .new => .step (self.map ns.in_) .new
  | .step self (.call name args) => .step (self.map ns.in_) (.call name (args.map ns.in_))
  | .free v => .free (ns.in_ v)
  | .script v c => .script (ns.in_ v) c
  | .release vs => .release (vs.map ns.in_)

/-- §4.3.1.4 What the outside gives up goes first, and then the run goes on. -/
def Form.behind (F : Form) (n : Nat) (gone : List Value) (w : World) (go : World → Run (Except Out Value × State)) :
    Run (Except Out Value × State) :=
  if gone.isEmpty then go w else (F n w (.release gone)).bind fun r => go r.2.world

/-- §4.1.3.1d -/
def Form.take (F : Form) (n : Nat) (s : Session) (gone : List Value) : What → Session
  | .enter e => s.goOn (F.behind n gone s.world fun w => F n w (s.names.entry e))
  | .answer i a => match s.waiting.lookup i with
    | some go =>
      let a := match a with | .value v => .value (s.names.in_ v) | a => a
      { s with waiting := s.waiting.filter (·.1 != i) }.goOn (F.behind n gone s.world (go a))
    | none => s

/-- §4.1.2.1 -/
def Form.move (F : Form) (n : Nat) (s : Session) (m : Move) : Session :=
  if s.cut then s else F.take n (s.after m.reach).1 (s.after m.reach).2 m.what

/-- §4.1.2.1 What it means in a world of which the outside knows these things. -/
def Form.meaning (F : Form) (w : World) (names : Names) : Meaning := fun n h =>
  (h.foldl (F.move n) { world := w, names }).seen

/-- §4.1.2.1 Whether a course is legal for what `n` steps show of it. -/
def Program.courseIn (p : Program) (start : Reach) (m : Meaning) (n : Nat) (h : List Move) : Bool :=
  (List.range h.length).all fun i => (h[i]?).all (p.legal start (h.take i) (m n (h.take i)))

theorem Program.Course.of {p : Program} {start : Reach} {m : Meaning} {n : Nat} {h : List Move} (c : p.courseIn start m n h = true) :
    p.Course start m h := fun i lt => ⟨n, by
  have := List.all_eq_true.mp c i (List.mem_range.mpr lt)
  simpa [List.getElem?_eq_getElem lt] using this⟩

/-! ## With more steps more of the same is seen -/

/-- §4.1.3.1 What waits in the two, one beside the other. -/
inductive Waiting : List (Nat × (Answer → World → Run (Except Out Value × State))) → List (Nat × (Answer → World → Run (Except Out Value × State))) → Prop
  | nil : Waiting [] []
  | cons {n : Nat} {go go' : Answer → World → Run (Except Out Value × State)} {as bs : List _} : (∀ a w, (go a w).Begins (go' a w)) →
      Waiting as bs → Waiting ((n, go) :: as) ((n, go') :: bs)

theorem Waiting.filter {as bs : List _} (h : Waiting as bs) (i : Nat) : Waiting (as.filter (·.1 != i)) (bs.filter (·.1 != i)) := by
  induction h with
  | nil => exact .nil
  | @cons n _ _ _ _ g _ ih => by_cases e : n = i <;> simp [e, ih, Waiting.cons g ih]

theorem Waiting.lookup {as bs : List _} (h : Waiting as bs) (i : Nat) : (as.lookup i = none ∧ bs.lookup i = none) ∨
    ∃ go go', as.lookup i = some go ∧ bs.lookup i = some go' ∧ ∀ a w, (go a w).Begins (go' a w) := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons n go go' _ _ g _ ih =>
    by_cases e : i = n
    · subst e; exact .inr ⟨go, go', by simp [List.lookup], by simp [List.lookup], g⟩
    · have : (i == n) = false := by simpa using e
      simpa [List.lookup, this] using ih

/-- §4.1.3.1 The first session is cut and shows a beginning, or the two have come to the same. -/
inductive Session.Begins (s t : Session) : Prop
  | cut : s.cut = true → s.seen <+: t.seen → Begins s t
  | alike : Waiting s.waiting t.waiting → t = { s with waiting := t.waiting } → Begins s t

theorem Session.goOn_more (s : Session) (r : Run (Except Out Value × State)) : s.seen <+: (s.goOn r).seen := by
  cases r with
  | enters | cut => exact List.prefix_rfl
  | asks | done => exact List.prefix_append ..

theorem Form.move_more (F : Form) (n : Nat) (s : Session) (m : Move) : s.seen <+: (F.move n s m).seen := by
  unfold Form.move
  split
  · exact List.prefix_rfl
  · show (s.after m.reach).1.seen <+: _
    generalize s.after m.reach = s
    obtain ⟨s, gone⟩ := s
    cases m.what with
    | enter => exact s.goOn_more _
    | answer i a =>
      simp only [Form.take]
      split
      · exact Session.goOn_more { s with waiting := s.waiting.filter (·.1 != i) } _
      · exact List.prefix_rfl

theorem Session.Begins.goOn {s : Session} {waiting : List _} {r r' : Run (Except Out Value × State)} (h : Waiting s.waiting waiting)
    (k : r.Begins r') : (s.goOn r).Begins ({ s with waiting }.goOn r') := by
  cases k with
  | cut => exact .cut rfl (Session.goOn_more { s with waiting } r')
  | done => exact .alike h rfl
  | asks g => exact .alike (.cons g h) rfl
  | enters => exact .cut rfl List.prefix_rfl

/-- §4.1.2.1 With more steps an entry does the same, up to where the shorter run was cut. -/
def Form.Steady (F : Form) : Prop := ∀ {n k : Nat}, n ≤ k → ∀ w e, (F n w e).Begins (F k w e)

theorem Program.steady (p : Program) : p.form.Steady := fun le _ _ => p.act_more le _ _

theorem Form.Steady.behind {F : Form} (steady : F.Steady) {n k : Nat} (le : n ≤ k) (gone : List Value) (w : World)
    {go go' : World → Run (Except Out Value × State)} (h : ∀ w, (go w).Begins (go' w)) : (F.behind n gone w go).Begins (F.behind k gone w go') := by
  unfold Form.behind
  split
  · exact h w
  · exact (steady le _ _).bind fun _ => h _

theorem Session.Begins.move {F : Form} (steady : F.Steady) {n k : Nat} (le : n ≤ k) {s t : Session} (h : s.Begins t) (m : Move) :
    (F.move n s m).Begins (F.move k t m) := by
  cases h with
  | cut c seen => exact .cut (by simp [Form.move, c]) (by simpa [Form.move, c] using seen.trans (F.move_more k t m))
  | alike w e =>
    generalize t.waiting = waiting at w e
    subst e
    unfold Form.move
    by_cases c : s.cut = true
    · rw [ite_eq_left c, ite_eq_left c]; exact .alike w rfl
    · rw [ite_eq_right c, ite_eq_right c]
      show (F.take n (s.after m.reach).1 (s.after m.reach).2 m.what).Begins
        (F.take k { (s.after m.reach).1 with waiting } (s.after m.reach).2 m.what)
      have w : Waiting (s.after m.reach).1.waiting waiting := w
      generalize s.after m.reach = both at w ⊢
      obtain ⟨s, gone⟩ := both
      cases m.what with
      | enter e => exact Session.Begins.goOn w (steady.behind le _ _ fun _ => steady le _ _)
      | answer i a =>
        rcases w.lookup i with ⟨e, f⟩ | ⟨go, go', e, f, g⟩
        · simp only [Form.take, e, f]; exact .alike w rfl
        · simp only [Form.take, e, f]
          exact Session.Begins.goOn (s := { s with waiting := s.waiting.filter (·.1 != i) }) (w.filter i) (steady.behind le _ _ (g _))

/-- §4.1.2.1 For every program and every course, also one that is not legal: what is seen in `n` steps is the beginning of what is
seen in more. -/
theorem Form.meaning_more {F : Form} (steady : F.Steady) (w : World) (names : Names) {n k : Nat} (le : n ≤ k) (h : List Move) :
    F.meaning w names n h <+: F.meaning w names k h := by
  suffices ∀ (h : List Move) (s t : Session), s.Begins t → (h.foldl (F.move n) s).Begins (h.foldl (F.move k) t) by
    let s : Session := { world := w, names }
    rcases this h s s (.alike .nil rfl) with ⟨_, seen⟩ | ⟨_, e⟩
    · exact seen
    · show (h.foldl (F.move n) s).seen <+: (h.foldl (F.move k) s).seen
      rw [e]; exact List.prefix_rfl
  intro h
  induction h with
  | nil => exact fun _ _ h => h
  | cons m ms ih => exact fun _ _ h => ih _ _ (h.move steady le m)

theorem Program.Same.symm {p : Program} {start : Reach} {m m' : Meaning} (h : p.Same start m m') : p.Same start m' m :=
  fun c => ⟨(h c).2, (h c).1⟩

/-- §4.1.2.1 What is seen says nothing of the number of steps: a program is the same as itself with more of them. -/
theorem Program.same_steps (p : Program) (start : Reach) (w : World) (names : Names) (more : Nat) :
    p.Same start (p.form.meaning w names) (fun n => p.form.meaning w names (n + more)) := fun h =>
  ⟨fun _ n => ⟨n, Form.meaning_more p.steady w names (by omega) h⟩, fun _ n => ⟨n + more, List.prefix_rfl⟩⟩

/-! ## Sameness goes on from one to the next

A tree, its Core-E and its Core-K are the same if each is the same as the one before. This does not hold of any three functions
from courses to records. One that comes to a second stop by itself, whatever the number of steps, has given control away twice for
one move. No course is legal for it behind that, so it is the same as anything there, while its neighbours still differ. A `Form`
goes on by a move alone (`Form.orderly`), and that is all that the one in the middle needs. -/

/-- §4.1.3.1 At most one stop for each move. -/
def Meaning.Orderly (m : Meaning) : Prop := ∀ n h, (m n h).length ≤ h.length

theorem Session.goOn_one (s : Session) (r : Run (Except Out Value × State)) : (s.goOn r).seen.length ≤ s.seen.length + 1 := by
  cases r <;> simp [Session.goOn]

theorem Form.move_one (F : Form) (n : Nat) (s : Session) (m : Move) : (F.move n s m).seen.length ≤ s.seen.length + 1 := by
  unfold Form.move
  split
  · omega
  · show _ ≤ (s.after m.reach).1.seen.length + 1
    generalize s.after m.reach = s
    obtain ⟨s, gone⟩ := s
    cases m.what with
    | enter => exact s.goOn_one _
    | answer i a =>
      simp only [Form.take]
      split
      · exact Session.goOn_one { s with waiting := s.waiting.filter (·.1 != i) } _
      · omega

/-- §4.1.3.1 -/
theorem Form.orderly (F : Form) (w : World) (names : Names) : (F.meaning w names).Orderly := by
  intro n h
  suffices ∀ (h : List Move) (s : Session), (h.foldl (F.move n) s).seen.length ≤ s.seen.length + h.length by
    exact Nat.le_trans (this h { world := w, names }) (by simp)
  intro h
  induction h with
  | nil => exact fun _ => Nat.le_refl _
  | cons m ms ih =>
    intro s
    have := ih (F.move n s m)
    have := F.move_one n s m
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- §4.1.2.1 A course that is legal for the one is legal for the other, as this shows the same up to each move. -/
theorem Program.Course.same {p : Program} {start : Reach} {m m' : Meaning} {h : List Move} (c : p.Course start m h) (e : p.Same start m m')
    (o : m'.Orderly) : p.Course start m' h := by
  intro i lt
  obtain ⟨n, legal⟩ := c i lt
  have before : p.Course start m (h.take i) := by
    intro j lt'
    have : j < i ∧ j < h.length := by simp only [List.length_take] at lt'; omega
    obtain ⟨n, l⟩ := c j this.2
    exact ⟨n, by simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt this.1)] using l⟩
  obtain ⟨k, begins⟩ := (e (h.take i)).1 before n
  have at_ : (m n (h.take i)).length = i := by
    have : handed (h.take i) (m n (h.take i)) = true := (Bool.and_eq_true_iff.mp legal).1
    simpa [handed, Nat.min_eq_left (Nat.le_of_lt lt)] using this
  have same : m n (h.take i) = m' k (h.take i) := begins.eq_of_length_le (by
    have := o k (h.take i)
    simp only [List.length_take] at this
    omega)
  exact ⟨k, by rw [← same]; exact legal⟩

/-- §4.1.2.1 From the tree to Core-E and from there to Core-K. Only the one in the middle has to be orderly, as every `Form` is. -/
theorem Program.Same.trans {p : Program} {start : Reach} {a b c : Meaning} (e : p.Same start a b) (f : p.Same start b c) (o : b.Orderly) :
    p.Same start a c := by
  intro h
  constructor
  · intro legal n
    obtain ⟨j, one⟩ := (e h).1 legal n
    obtain ⟨k, two⟩ := (f h).1 (legal.same e o) j
    exact ⟨k, one.trans two⟩
  · intro legal n
    obtain ⟨j, one⟩ := (f h).2 legal n
    obtain ⟨k, two⟩ := (e h).2 (legal.same f.symm o) j
    exact ⟨k, one.trans two⟩

end Meaning
