/-
The outside of a program: what it can reach, what it may do while it has control, and what it sees.

This is the one definition of what is seen (`Seen`). Two programs, or two ways to run one, are the same where they show the
same in every course that the outside can take (`Same`). A course is a list of moves: an entry into the program, or the
answer to a request, each with what the outside has made of the things that it can reach. So "whatever the host does" is
written once, as "for every legal course" (`Course`), and what is legal once as well (`Program.legal`).

Things have names here: the first object that comes to the outside is 0, and the first container. The numbers of a world,
its temporaries and how many holds there are stand in nothing that is seen.

Control goes out at a wait and between two entries, and nowhere else as yet. Printing, a property of the engine, an object that is
made and one that goes give it away too (principle 7.32). Until their rules ask (`Ask`), the outside is only told of them.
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

/-- §4.1.3.1a -/
def Names.tellAll (ns : Names) : List Obs → Names × List Obs
  | [] => (ns, [])
  | o :: os => let (ns, o) := ns.tell o; let (ns, os) := ns.tellAll os; (ns, o :: os)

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
  | .handle n => ((w.boxes[n]?.map (·.items.values)).getD []).flatMap World.held
  | v => match World.object? v with
    | some n => ((w.objects[n]?.map (·.props)).getD []).flatMap fun (_, v) => World.held v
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
  let things := (List.range w.boxes.size).map Value.handle ++ (List.range w.objects.size).map (World.ref · true)
  let found := w.walk ((things.map fun v => (w.behind v).length).sum + (w.theirs.flatMap World.held).length + 1) (w.theirs.flatMap World.held) {}
  let ns := (found.boxes.map Value.handle ++ found.objects.map (World.ref · true)).foldl Names.with ns
  (ns,
    { holds := w.theirs.map ns.out
      objects := ns.objects.map fun n => if !found.objects.contains n then none else w.objects[n]?.map fun o =>
        { o with holds := 0, slots := [], binding := 0, props := o.props.map fun (x, v) => (x, ns.out v) }
      boxes := ns.boxes.map fun n => if !found.boxes.contains n then none else w.boxes[n]?.map fun b =>
        { b with holds := 0, items := b.items.map ns.out } })

/-- §4.1.2.1 The world after the outside had control. It makes things, holds them, writes and lets go as any code does. -/
def World.after (w : World) (ns : Names) (r : Reach) : World × Names :=
  let made (w : World × Names) (v : World × Value) : World × Names := (v.1, w.2.with v.2)
  let (w, ns) := (r.objects.drop ns.objects.length).foldl (init := (w, ns)) fun s o =>
    made s (s.1.newObject ((o.map (·.cls)).getD "?") ((o.map (·.counted)).getD false) [])
  let (w, ns) := (r.boxes.drop ns.boxes.length).foldl (init := (w, ns)) fun s b =>
    made s (s.1.newBox (.array #[]) ((b.map (·.ty)).getD .void))
  let old := w.theirs
  let theirs := r.holds.map ns.in_
  let w := { theirs.foldl World.hold w with theirs }
  let w := (r.boxes.zip ns.boxes).foldl (init := w) fun w (b, n) => match b, w.boxes[n]? with
    | some b, some was =>
      let items := b.items.map ns.in_
      if items == was.items && b.readOnly == was.readOnly then w else
      { (items.values.foldl World.hold w) with
        boxes := w.boxes.modify n ({ · with items, readOnly := b.readOnly }) }.letAllGo was.items.values
    | _, _ => w
  let w := (r.objects.zip ns.objects).foldl (init := w) fun w (o, n) => match o, w.objects[n]? with
    | some o, some was =>
      let props := o.props.map fun (x, v) => (x, ns.in_ v)
      if props == was.props then w else
      let w := props.foldl (fun w (_, v) => w.hold v) w
      was.props.foldl (fun w (_, v) => w.letGo v) { w with objects := w.objects.modify n ({ · with props }) }
    | _, _ => w
  (old.foldl World.letGo w, ns)

/-! ## What is legal

The outside may do what no rule of the engine or of this language keeps from it (principle 7.32). -/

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
    | .builtin .stringName, .text .name _ | .builtin .nodePath, .text .path _ => true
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

/-- §6.1.2.2c §6.1.2.2f What is in a container is of the type that it was made with. Where that is a class, the outside can have
put nothing there. -/
def Program.sound (b : Box) : Bool :=
  let fits (t : Ty) (v : Value) : Bool := (t matches .cls ..) && v == .unit || p.fits r 100 t (seenAs t v)
  match b.items, elementOf b.ty, entryOf b.ty with
  | .array xs, some t, _ => xs.all fun x => fits t x && narrow b.packed x == x
  | .dict es, _, some (k, t) => es.all fun (j, x) => fits k j && fits t x
  | _, _, _ => false

/-- §4.2.1b Whether all that a value leads to is there. -/
def Reach.has (v : Value) : Bool := (World.held v).all fun
  | .handle n => ((r.boxes[n]?).join).isSome
  | v => ((World.object? v).bind fun n => (r.objects[n]?).join).isSome

end

/-- §4.1.2.1 §6.1.2.2c §6.1.2.2e What the outside can make of `old`: it writes what it can reach, makes new things, and holds or lets go of
what it likes. A container keeps its type (6b1d992 core/variant/array.cpp:915), and one that is read-only stays as it is
(6b1d992 core/variant/array.cpp:960). What is out of its reach stays out. It can do more, which stands in no rule here yet: free
an object, and put another script on one. -/
def Program.reaches (p : Program) (old new : Reach) : Bool :=
  old.objects.length ≤ new.objects.length && old.boxes.length ≤ new.boxes.length
  && new.holds.all new.has
  && (new.objects.zipIdx.all fun (o, n) =>
    let props (o : Object) := o.props.all fun (x, v) => new.has v && engineProperties.any fun (_, y, t) => x == y && p.fits new 100 (.builtin t) v
    match old.objects[n]?, o with
    | none, some o => o.alive && o.slots.isEmpty && props o
    | some (some a), some b => { b with props := a.props } == a && b.props.map (·.1) == a.props.map (·.1) && props b
    | some none, none => true
    | _, _ => false)
  && (new.boxes.zipIdx.all fun (b, n) =>
    let good (b : Box) := b.items.values.all new.has && p.sound new b
    match old.boxes[n]?, b with
    | none, some b => !b.frozen && good b
    | some (some a), some b => a.ty == b.ty && a.frozen == b.frozen && (if a.readOnly then a == b else good b)
    | some none, none => true
    | _, _ => false)

/-! ## Moves, and what is seen -/

/-- §4.1.3.1d -/
inductive What where
  /-- An entry of its own, also while others wait. `self`: the object, if the function has one. -/
  | enter (self : Option Value) (step : HostStep)
  /-- The answer to the request that is the `n`-th of all ends and requests so far. -/
  | answer (n : Nat) (a : Answer)
  deriving Repr

/-- §4.1.2.1 -/
structure Move where
  what : What
  reach : Reach
  deriving Repr

/-- §4.1.3.1a §4.1.3.1b §4.3.1.4 **All that is seen.** A release is seen where the object is told of (`Obs.gone`), or by what can be
reached no more. A write is seen by what is in reach when control goes out, and not by itself. -/
inductive Seen where
  /-- The outside is told something and asked nothing: a line, an error with its kind and its place, an object that is made
  or gone, a property that is read or written. -/
  | told (o : Obs)
  | asks (q : Ask) (reach : Reach)
  /-- An entry is over, with its value, or because of an error that was told before. -/
  | ends (r : Except Out Value) (reach : Reach)
  deriving Repr

/-- §4.1.2.1 What a program means: for each number of steps and each course what is seen, in turn. -/
abbrev Meaning := Nat → List Move → List Seen

/-- §4.1.2.1 Whether control is outside: each move has come to a request or an end. If not, the run was cut in the last one. -/
def handed (h : List Move) (seen : List Seen) : Bool :=
  (seen.filter fun s => !(s matches .told _)).length == h.length

/-- §4.1.3.1 The requests without an answer, by their numbers. -/
def pending (h : List Move) (seen : List Seen) : List (Nat × Ask) :=
  let answered := h.filterMap fun m => match m.what with | .answer n _ => some n | .enter .. => none
  (seen.filter fun s => !(s matches .told _)).zipIdx.filterMap fun (s, n) => match s with
    | .asks q _ => if answered.contains n then none else some (n, q)
    | _ => none

/-- §4.1.2.1 -/
def reachNow (start : Reach) (seen : List Seen) : Reach :=
  (seen.reverse.findSome? fun | .asks _ r | .ends _ r => some r | .told _ => none).getD start

/-- §4.1.2.1 §4.1.3.1 §4.1.3.1d **What is legal**: the move `m` behind the course `h`, by what was seen in it. -/
def Program.legal (p : Program) (start : Reach) (h : List Move) (seen : List Seen) (m : Move) : Bool :=
  -- §4.3.1.4: where a dictionary goes, the host decides which entry is next, and does nothing else.
  let order := (pending h seen).findSome? fun | (n, .next left) => some (n, left) | _ => none
  if let some (n, left) := order then
    handed h seen && m.reach == reachNow start seen && match m.what with | .answer k (.nth i) => k == n && i < left | _ => false
  else handed h seen && p.reaches (reachNow start seen) m.reach && match m.what with
  | .enter self .new => self.isNone
  | .enter self (.call name args) => (p.classes.head?.bind fun c => (p.supers c).findSome? fun d =>
      (d.funcs.find? (p.text ·.head.name == name)).map (c, ·)).any fun (c, f) =>
    (args ++ self.toList).all m.reach.has && args.length == f.params.length
      && ((f.params.zip args).all fun (x, v) => p.fits m.reach 100 x.ty v)
      && (match self with | none => f.static | some v => !f.static && p.fits m.reach 100 (.cls (.script c.id) []) v)
  | .answer n a => (pending h seen).any fun (i, q) => i == n && match q, a with
    | .wait f _, .value v => ((p.class? f.of).bind (·.func? f.name)).any fun f => m.reach.has v && p.fits m.reach 100 f.ret v
    | .wait .., .failed | .wait .., .cancelled => true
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

/-- §4.1.3.1 Where a run stops. -/
inductive Stop where
  | asks (q : Ask) (w : World) (go : Answer → World → Run (Except Out Value × State))
  | ends (r : Except Out Value) (w : World)
  | cut

/-- §4.1.3.1b The log is read on from where the reader was. -/
def readOn (lines : List Obs) (w : World) : List Obs := lines ++ w.log.toList.drop lines.length

/-- §4.1.3.1 A run up to where it stops, with all that it has told. -/
def Run.stop : Run (Except Out Value × State) → List Obs → Stop × List Obs
  | .done (r, s), ls => (.ends r s.world, readOn ls s.world)
  | .asks q w go, ls => (.asks q w go, readOn ls w)
  | .passes w r, ls => r.stop (readOn ls w)
  | .enters .., ls | .cut, ls => (.cut, ls)

/-- §4.1.3.1 -/
structure Session where
  world : World
  names : Names
  /-- What was told, by the numbers of the world. -/
  lines : List Obs := []
  /-- The runs that wait, by the number of their request. -/
  waiting : List (Nat × (Answer → World → Run (Except Out Value × State))) := []
  stops : Nat := 0
  cut : Bool := false
  seen : List Seen := []

/-- §4.1.3.1b The outside is told what is new in `lines`. -/
def Session.told (s : Session) (lines : List Obs) : Session :=
  let new := s.names.tellAll (lines.drop s.lines.length)
  { s with lines, names := new.1, seen := s.seen ++ new.2.map Seen.told }

/-- §4.1.3.1 Control goes out, unless the run was cut. -/
def Session.at_ (s : Session) : Stop → Session
  | .cut => { s with cut := true }
  | .asks q w go =>
    let out := w.reach s.names
    let q : Ask := match q with | .wait f args => .wait f (args.map out.1.out) | .next left => .next left
    { s with world := w, names := out.1, waiting := (s.stops, go) :: s.waiting, stops := s.stops + 1, seen := s.seen ++ [Seen.asks q out.2] }
  | .ends r w =>
    -- §4.3.1.2d: the value comes with a hold, which the outside takes over.
    let w := match r with | .ok v => { w with theirs := w.theirs ++ World.held v } | .error _ => w
    let out := w.reach s.names
    { s with world := w, names := out.1, stops := s.stops + 1, seen := s.seen ++ [Seen.ends (r.map out.1.out) out.2] }

/-- §4.1.3.1 A run goes as far as it can. -/
def Session.goOn (s : Session) (r : Run (Except Out Value × State)) : Session := (s.told (r.stop s.lines).2).at_ (r.stop s.lines).1

/-- §4.1.3.1d A way to run entries: what an entry does in `n` steps, from a world, with the object if it has one. All that is said
below is said of every way to run a program. -/
abbrev Form := Nat → World → Option Value → HostStep → Run (Except Out Value × State)

/-- §4.1.3.1d What this statement says that a program does. -/
def Program.form (p : Program) : Form := fun n w self step => p.act n (p.takes self step) { world := w, frame := { place := fun _ => .none } }

/-- §4.1.2.1 -/
def Session.after (s : Session) (r : Reach) : Session :=
  { s with world := (s.world.after s.names r).1, names := (s.world.after s.names r).2 }

/-- §4.1.3.1d -/
def Form.take (F : Form) (n : Nat) (s : Session) : What → Session
  | .enter self step => s.goOn (F n s.world (self.map s.names.in_) (match step with
    | .new => .new
    | .call name args => .call name (args.map s.names.in_)))
  | .answer i a => match s.waiting.lookup i with
    | some go =>
      let a := match a with | .value v => .value (s.names.in_ v) | a => a
      { s with waiting := s.waiting.filter (·.1 != i) }.goOn (go a s.world)
    | none => s

/-- §4.1.2.1 -/
def Form.move (F : Form) (n : Nat) (s : Session) (m : Move) : Session :=
  if s.cut then s else F.take n (s.after m.reach) m.what

/-- §4.1.2.1 What it means in a world of which the outside knows these things. -/
def Form.meaning (F : Form) (w : World) (names : Names) : Meaning := fun n h =>
  (h.foldl (F.move n) { world := w, names, lines := w.log.toList }).seen

/-- §4.1.2.1 Whether a course is legal for what `n` steps show of it. -/
def Program.courseIn (p : Program) (start : Reach) (m : Meaning) (n : Nat) (h : List Move) : Bool :=
  (List.range h.length).all fun i => (h[i]?).all (p.legal start (h.take i) (m n (h.take i)))

theorem Program.Course.of {p : Program} {start : Reach} {m : Meaning} {n : Nat} {h : List Move} (c : p.courseIn start m n h = true) :
    p.Course start m h := fun i lt => ⟨n, by
  have := List.all_eq_true.mp c i (List.mem_range.mpr lt)
  simpa [List.getElem?_eq_getElem lt] using this⟩

/-! ## With more steps more of the same is seen -/

/-- §4.1.3.1 The two stop alike, and what waits goes on alike. -/
inductive Stop.Alike : Stop → Stop → Prop
  | ends (r : Except Out Value) (w : World) : Alike (.ends r w) (.ends r w)
  | asks {q : Ask} {w : World} {go go' : Answer → World → Run (Except Out Value × State)} : (∀ a w, (go a w).Begins (go' a w)) →
      Alike (.asks q w go) (.asks q w go')

theorem Run.stop_more (r : Run (Except Out Value × State)) (ls : List Obs) : ls <+: (r.stop ls).2 := by
  induction r generalizing ls with
  | done | asks => exact List.prefix_append ..
  | passes w r ih => exact (List.prefix_append ..).trans (ih _)
  | enters | cut => exact List.prefix_rfl

theorem Run.Begins.stop {r r' : Run (Except Out Value × State)} (h : r.Begins r') (ls : List Obs) :
    ((r.stop ls).1 = .cut ∧ (r.stop ls).2 <+: (r'.stop ls).2) ∨ ((r.stop ls).1.Alike (r'.stop ls).1 ∧ (r.stop ls).2 = (r'.stop ls).2) := by
  induction h generalizing ls with
  | cut r => exact .inl ⟨rfl, r.stop_more ls⟩
  | done x => exact .inr ⟨.ends _ _, rfl⟩
  | asks h => exact .inr ⟨.asks h, rfl⟩
  | enters => exact .inl ⟨rfl, List.prefix_rfl⟩
  | passes _ ih => exact ih _

theorem Names.tellAll_append (ns : Names) (a b : List Obs) : (ns.tellAll a).2 <+: (ns.tellAll (a ++ b)).2 := by
  induction a generalizing ns with
  | nil => simp [Names.tellAll]
  | cons o a ih => simp only [List.cons_append, Names.tellAll]; exact List.cons_prefix_cons.mpr ⟨rfl, ih _⟩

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

theorem Session.at_more (s : Session) (stop : Stop) : s.seen <+: (s.at_ stop).seen := by
  cases stop with
  | cut => exact List.prefix_rfl
  | asks | ends => exact List.prefix_append ..

theorem Session.goOn_more (s : Session) (r : Run (Except Out Value × State)) : s.seen <+: (s.goOn r).seen :=
  (List.prefix_append ..).trans ((s.told _).at_more _)

theorem Form.move_more (F : Form) (n : Nat) (s : Session) (m : Move) : s.seen <+: (F.move n s m).seen := by
  unfold Form.move
  split
  · exact List.prefix_rfl
  · show (s.after m.reach).seen <+: _
    generalize s.after m.reach = s
    cases m.what with
    | enter => exact s.goOn_more _
    | answer i a =>
      simp only [Form.take]
      split
      · next go _ => exact Session.goOn_more { s with waiting := s.waiting.filter (·.1 != i) } _
      · exact List.prefix_rfl

theorem Session.Begins.goOn {s : Session} {waiting : List _} {r r' : Run (Except Out Value × State)} (h : Waiting s.waiting waiting)
    (k : r.Begins r') : (s.goOn r).Begins ({ s with waiting }.goOn r') := by
  unfold Session.goOn
  rcases k.stop s.lines with ⟨cut, more⟩ | ⟨alike, same⟩
  · refine .cut (by rw [cut]; rfl) (List.IsPrefix.trans ?_ (Session.at_more _ _))
    obtain ⟨t, e⟩ := more
    rw [cut]
    refine (List.prefix_append_right_inj _).mpr (List.IsPrefix.map _ ?_)
    simp only [← e, List.drop_append_of_le_length (r.stop_more s.lines).length_le]
    exact Names.tellAll_append _ _ _
  · simp only [← same]
    generalize (r.stop s.lines).1 = a at alike ⊢
    generalize (r'.stop s.lines).1 = b at alike ⊢
    cases alike with
    | ends => exact .alike h rfl
    | asks g => exact .alike (.cons g h) rfl

/-- §4.1.2.1 With more steps an entry does the same, up to where the shorter run was cut. -/
def Form.Steady (F : Form) : Prop := ∀ {n k : Nat}, n ≤ k → ∀ w self step, (F n w self step).Begins (F k w self step)

theorem Program.steady (p : Program) : p.form.Steady := fun le _ _ _ => p.act_more le _ _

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
      show (F.take n (s.after m.reach) m.what).Begins (F.take k { s.after m.reach with waiting } m.what)
      have w : Waiting (s.after m.reach).waiting waiting := w
      generalize s.after m.reach = s at w ⊢
      cases m.what with
      | enter self step => exact Session.Begins.goOn w (steady le _ _ _)
      | answer i a =>
        rcases w.lookup i with ⟨e, f⟩ | ⟨go, go', e, f, g⟩
        · simp only [Form.take, e, f]; exact .alike w rfl
        · simp only [Form.take, e, f]
          exact Session.Begins.goOn (s := { s with waiting := s.waiting.filter (·.1 != i) }) (w.filter i) (g _ _)

/-- §4.1.2.1 For every program and every course, also one that is not legal: what is seen in `n` steps is the beginning of what is
seen in more. -/
theorem Form.meaning_more {F : Form} (steady : F.Steady) (w : World) (names : Names) {n k : Nat} (le : n ≤ k) (h : List Move) :
    F.meaning w names n h <+: F.meaning w names k h := by
  suffices ∀ (h : List Move) (s t : Session), s.Begins t → (h.foldl (F.move n) s).Begins (h.foldl (F.move k) t) by
    let s : Session := { world := w, names, lines := w.log.toList }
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

/-- §4.1.3.1 -/
def stopsIn (seen : List Seen) : Nat := (seen.filter fun s => !(s matches .told _)).length

/-- §4.1.3.1 One stop for each move, and nothing is told behind the last one. -/
def InOrder (moves : Nat) (seen : List Seen) : Prop :=
  stopsIn seen ≤ moves ∧ (stopsIn seen = moves → seen = [] ∨ ∃ before s, seen = before ++ [s] ∧ stopsIn [s] = 1)

theorem stopsIn_append (a b : List Seen) : stopsIn (a ++ b) = stopsIn a + stopsIn b := by simp [stopsIn]

/-- §4.1.3.1 What has come to its last stop is the whole. -/
theorem InOrder.whole {n : Nat} {r r' : List Seen} (o : InOrder n r') (h : r <+: r') (e : stopsIn r = n) : r' = r := by
  obtain ⟨t, rfl⟩ := h
  have none_ : stopsIn t = 0 := by have := o.1; rw [stopsIn_append] at this; omega
  rcases o.2 (by rw [stopsIn_append]; omega) with h | ⟨before, s, h, one⟩
  · simp_all
  · rcases List.eq_nil_or_concat t with rfl | ⟨t', s', rfl⟩
    · simp
    · rw [List.concat_eq_append] at none_ h
      rw [← List.append_assoc] at h
      obtain ⟨_, h⟩ := List.append_inj' h rfl
      injection h with h
      subst h
      rw [stopsIn_append, one] at none_
      omega

/-- §4.1.3.1 -/
def Meaning.Orderly (m : Meaning) : Prop := ∀ n h, InOrder h.length (m n h)

/-- §4.1.3.1 The session behind some moves: it is cut, and shows one stop less, or it is at a stop. -/
def Session.Fine (moves : Nat) (s : Session) : Prop := InOrder moves s.seen

theorem Session.goOn_fine {k : Nat} {s : Session} (h : stopsIn s.seen ≤ k) (r : Run (Except Out Value × State)) : (s.goOn r).Fine (k + 1) := by
  have told (new : List Obs) : stopsIn (s.seen ++ new.map Seen.told) = stopsIn s.seen := by
    rw [stopsIn_append]; simp [stopsIn]
  unfold Session.goOn
  cases (r.stop s.lines).1 with
  | cut =>
    have : stopsIn ((s.told (r.stop s.lines).2).at_ .cut).seen = stopsIn s.seen := told _
    exact ⟨by omega, fun e => by omega⟩
  | asks q w go | ends q w =>
    refine ⟨?_, fun _ => .inr ⟨_, _, rfl, rfl⟩⟩
    show stopsIn ((s.seen ++ _) ++ [_]) ≤ k + 1
    rw [stopsIn_append]
    refine Nat.add_le_add ?_ (Nat.le_refl 1)
    show stopsIn (s.seen ++ List.map Seen.told _) ≤ k
    rw [told]; exact h

theorem Form.move_fine (F : Form) (n : Nat) {k : Nat} {s : Session} (h : s.Fine k) (m : Move) : (F.move n s m).Fine (k + 1) := by
  have le : stopsIn s.seen ≤ k := h.1
  have stay : s.Fine (k + 1) := ⟨by omega, fun e => by omega⟩
  unfold Form.move
  split
  · exact stay
  · have le : stopsIn (s.after m.reach).seen ≤ k := le
    have stay : (s.after m.reach).Fine (k + 1) := stay
    generalize s.after m.reach = s at le stay ⊢
    cases m.what with
    | enter => exact Session.goOn_fine le _
    | answer i a =>
      simp only [Form.take]
      split
      · exact Session.goOn_fine (s := { s with waiting := s.waiting.filter (·.1 != i) }) le _
      · exact stay

/-- §4.1.3.1 -/
theorem Form.orderly (F : Form) (w : World) (names : Names) : (F.meaning w names).Orderly := by
  intro n h
  suffices ∀ (h : List Move) (k : Nat) (s : Session), s.Fine k → (h.foldl (F.move n) s).Fine (k + h.length) by
    have := this h 0 { world := w, names, lines := w.log.toList } ⟨Nat.le_refl 0, fun _ => .inl rfl⟩
    rw [Nat.zero_add] at this
    exact this
  intro h
  induction h with
  | nil => exact fun _ _ h => h
  | cons m ms ih => intro k s h; have := ih _ _ (F.move_fine n h m); simpa [Nat.add_assoc, Nat.add_comm 1] using this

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
  have at_ : stopsIn (m n (h.take i)) = i := by
    have : handed (h.take i) (m n (h.take i)) = true := by
      unfold Program.legal at legal
      simp only at legal
      split at legal <;> simp_all
    simpa [handed, stopsIn, Nat.min_eq_left (Nat.le_of_lt lt)] using this
  have same : m' k (h.take i) = m n (h.take i) :=
    (o k (h.take i)).whole begins (by simpa [Nat.min_eq_left (Nat.le_of_lt lt)] using at_)
  exact ⟨k, by rw [same]; exact legal⟩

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
