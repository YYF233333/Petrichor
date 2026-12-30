module

public import Front.Check.Program.Context
public import Front.Check.Fold
import Front.Check.Scene

public section

/-
Reads of a variable that is certain to have no value yet (§5.1.1): in the first values of the variables of an object, in the
code of `_init`, and in the first values of static variables.

This goes through the selected bodies (`Front.Check.Program.Body`) in the order in which they run, from the first values of the
furthest base on. A read is an error if on no way to it the slot can have been filled:

- An assignment that has run can have filled it, also one by way of another object, which can be the new one.
- Code of the program that has run can have filled any. So nothing is said behind a call, any method included, a `new`, an
  accessor, or an operation that is not pure (`Check.Row.isPure`). Writing a property of the engine is one of these: it is a
  call of the engine, which can call the object itself, by `_notification`.
- Reading a property of the engine, printing, and letting go of a value are none, though a hook or a `Logger` of the program
  can hear of them: nobody has the new object yet who could write to it.

What only a method reads is not looked at, since a class below can override it. Neither is what a class below does: the first
values of a class and its `_init` are judged by that class and those above it.
-/

namespace Front.Check.Program
open Types Out

namespace Early

/-! ## What lets code of the program run -/

/-- No value of the type has an object in it. -/
def plain : Ty → Bool
  | .builtin b => !(b matches .bareArray | .bareDict | .bareCallable | .bareSignal)
  | .option t | .array t => plain t
  | .dict k t => plain k && plain t
  | .enum_ (.engine ..) _ => true
  | _ => false

def rowRuns {ps : List Ty} {t : Ty} (r : Check.Row ps t) : Bool :=
  let name := r.name
  -- An object can say itself what its text is (`_to_string`).
  if name == `value.text then !ps.all plain else
  let op := Check.Folding.hostOp name
  !(r.isPure || (name matches .num (.num `class.script _) _) || op.startsWith "print" || op.startsWith "push_error" || op.startsWith "push_warning")

section
variable (initial : DeclId → Bool)

mutual

def formRuns {Γ : List Ty} {t : Ty} : Check.Form Γ t → Bool
  | .arg .. | .closedEnum .. | .int _ | .bool _ | .float _ | .text .. | .unit => false
  | .row r es => rowRuns r || formsRun es
  | .initial d _ => initial d
  | .call .. => true
  | .case e _ arms => formRuns e || armsRun arms
  | .seq a b | .keep a b => formRuns a || formRuns b
  | .scope a => formRuns a
  | .loop start more next result => formsRun start || formRuns more || formsRun next || formRuns result
  | .on es f => formsRun es || formRuns f
  | .number e | .openEnum e => formRuns e

def formsRun {Γ ts : List Ty} : Check.Forms Γ ts → Bool
  | .nil => false
  | .cons e es => formRuns e || formsRun es

def armsRun {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : Check.FormArms Γ tags t → Bool
  | .nil => false
  | .cons e more => formRuns e || armsRun more
  | .raise _ more => armsRun more
  | .raiseWith _ text more => formRuns text || armsRun more

end

end

/-! ## On the way through the code -/

/-- What can have happened on some way to a point. -/
structure State where
  /-- These slots can have a value. -/
  full : List DeclId := []
  /-- Code has run that can have filled any. -/
  ran  : Bool := false

def State.join (a b : State) : State := { full := a.full ++ b.full.filter (!a.full.contains ·), ran := a.ran || b.ran }

/-- Where ways meet. `none` is a point that nothing gets to. -/
def meet : Option State → Option State → Option State
  | none, s | s, none => s
  | some a, some b => some (a.join b)

/-- The points at which code goes on: behind it, behind the loop around it, and at the next round. -/
structure After where
  next   : Option State := none
  break_ : Option State := none
  again  : Option State := none

def After.join (a b : After) : After :=
  { next := meet a.next b.next, break_ := meet a.break_ b.break_, again := meet a.again b.again }

structure Cx where
  v    : DeclView
  /-- The slots that are empty at first. -/
  own  : List DeclId
  /-- To use a static variable of this class sets up no class that could fill one of them. -/
  calm : DeclId → Bool
  initial : DeclId → Bool

structure Now where
  state : State
  /-- This is the first round of a loop. What a later one finds is not in `state`. -/
  first : Bool := false
  /-- And the code here need not run in it. So the first time that it does, it can find more, and nothing is said. -/
  later : Bool := false
  /-- The last one first. -/
  found : List Diag := []

abbrev M := ReaderT Cx (StateM Now)

def ran : M Unit := modify fun n => { n with state := { n.state with ran := true } }
def filled (d : DeclId) : M Unit := modify fun n => { n with state := { n.state with full := d :: n.state.full } }
def state : M State := return (← get).state
def goOn (s : State) : M Unit := modify ({ · with state := s })

/-- `m` runs on some ways only. `sure`: where it does not, the loop ends. -/
def onSome {α : Type} (sure : Bool) (m : M α) : M α := do
  let later := (← get).later
  modify fun n => { n with later := later || n.first && !sure }
  let a ← m
  modify ({ · with later })
  return a

/-- One of the two runs. -/
def either (a b : M Unit) : M Unit := do
  let s ← state
  onSome false a
  let behind ← state
  goOn s
  onSome false b
  goOn (behind.join (← state))

/-- The slot of `d` is read, at the name in `at_`. -/
def look (at_ : Place) (d : DeclId) : M Unit := do
  let c ← read
  let n ← get
  if n.later || n.state.ran || n.state.full.contains d || !c.own.contains d then return
  let some x := (c.v.decl? d).bind (·.name) | return
  let spot : CoreK.Spot := match at_.spot with | .node n => .name n | spot => spot
  let early : Diag := ⟨.emptySlot x, .code { at_ with spot }, [.code (declPlace c.v d)]⟩
  if !n.found.contains early then set { n with found := early :: n.found }

/-- The class `k` is used, which sets it up the first time (§5.2.1). -/
def touch (k : DeclId) : M Unit := do if !(← read).calm k then ran

def isSelf : Recv → Bool
  | .self | .on (.self ..) => true
  | .on _ => false

/-- The value in `x` is read, whose object is there. -/
def loads (at_ : Place) : Cell → M Unit
  | .of on (.member f) => do if f.callsGet then ran else if isSelf on then look at_ f.decl
  | .of _ (.asked ..) => ran
  | .of _ (.prop _) | .autoload _ | .singleton _ => pure ()
  | .static f => do
    touch f.owner
    if f.callsGet then ran else look at_ f.decl

def stores : Cell → M Unit
  | .of _ (.member f) => if f.callsSet then ran else filled f.decl
  | .of _ (.asked ..) | .of _ (.prop _) => ran
  | .autoload _ | .singleton _ => pure ()
  | .static f => do
    touch f.owner
    if f.callsSet then ran else filled f.decl

mutual

def exp : Exp → M Unit
  | .const .. | .var .. | .self .. => pure ()
  | .read at_ x _ => do cell x; loads at_ x
  | .closure _ _ es => exps es
  | .function _ none .. => pure ()
  | .function _ (some on) .. | .signal _ on .. => recv on
  | .op _ o es => do exps es; if o.method || formRuns (← read).initial o.form then ran
  | .filled _ f es => do exps es; if !es.isEmpty && formRuns (← read).initial f.put then ran
  | .call _ to es => do target to; exps es; ran
  | .new _ _ es xs _ => do exps es; givens xs; ran
  | .pick c a b .. => do exp c; either (exp a) (exp b)
  | .shown _ e => exp e
  | .after a b => do exp a; exp b
  | .started _ owner _ e => do touch owner; exp e
  | .shared _ _ e => exp e
  | .try_ _ e _ _ _ => exp e

def recv : Recv → M Unit
  | .self => pure ()
  | .on e => exp e

def target : Target → M Unit
  | .dispatch on .. | .chosen on .. | .structMethod _ (some on) => recv on
  | .super .. | .static .. | .structMethod _ none => pure ()

/-- What stands before the value that `x` holds. -/
def cell : Cell → M Unit
  | .of on _ => recv on
  | .static .. | .autoload _ | .singleton _ => pure ()

def given : Given → M Unit
  | .mk _ _ e => exp e

def exps : List Exp → M Unit
  | [] => pure ()
  | e :: es => do exp e; exps es

def givens : List Given → M Unit
  | [] => pure ()
  | x :: xs => do given x; givens xs

end

def trial : Trial → M Unit
  | [] => pure ()
  | .bind _ e _ :: ts => do exp e; trial ts
  | .test e :: ts | .split e _ _ :: ts => do exp e; onSome false (trial ts)

mutual

/-- What it gives says where the code goes on. The state is then of no use. -/
def stm : Stm → M After
  | .run e | .bind _ e | .set _ e => do exp e; return { next := some (← state) }
  | .store _ x e => do exp e; cell x; stores x; return { next := some (← state) }
  | .block ss => stms ss
  | .scope head body => do
    for (_, e) in head do exp e
    stms body
  | .if_ c known yes no => do
    exp c
    let s ← state
    let a ← if known == some false then pure {} else onSome (known == some true || endsLoop no) (stms yes)
    goOn s
    let b ← if known == some true then pure {} else onSome (known == some false || endsLoop yes) (stms no)
    return a.join b
  | .match_ _ e bs => do exp e; arms bs
  | .while_ c known ss => do
    if known == some false then
      exp c
      return { next := some (← state) }
    let before ← get
    -- The first round finds what is there before the loop. Within that of a loop around this one, it need not come.
    set { before with first := true }
    exp c
    modify ({ · with later := before.first })
    let once ← stms ss
    -- Any round can find done what the one before it does. A slot once filled stays so, so one round tells all.
    let head := (meet once.next once.again).elim before.state before.state.join
    modify fun n => { n with state := head, first := before.first, later := before.first }
    exp c
    let out ← state
    let round ← stms ss
    modify ({ · with later := before.later })
    return { next := meet round.break_ (if known == some true then none else some out) }
  | .break_ => return { break_ := some (← state) }
  | .continue_ => return { again := some (← state) }
  | .return_ e => do
    if let some e := e then exp e
    return {}

def arms : List (MatchArm Stm) → M After
  | [] => return { next := some (← state) }
  | a :: as => do
    for (ts, i) in a.trials.zipIdx do onSome (i == 0) (trial ts)
    let on ← onSome (a.full || (leavesInArms as && !continuesInArms as)) do
      discard (stms a.setup)
      if let some (g, _) := a.guard then exp g
      let before ← state
      let yes ← if a.off then pure {} else stms a.body
      goOn before
      pure yes
    if a.full then return on
    return on.join (← onSome (a.off || endsLoop a.body) (arms as))

def stms : List Stm → M After
  | [] => return { next := some (← state) }
  | s :: ss => do
    let now ← stm s
    let some on := now.next | return now
    goOn on
    -- Where the first round has gone on to the next one, that can be the first to come here.
    if now.again.isSome then modify fun n => { n with later := n.later || n.first }
    return { now with next := none }.join (← stms ss)

end

/-! ## A class -/

section
variable (bodies : BodyId → Option Body)

/-- A missing body might run arbitrary code. -/
def body (b : BodyId) : M Unit := match bodies b with
  | none => ran
  | some b => match b.code with
    | .value e => exp e
    | .block _ ss => discard (stms ss)

def quietFields (p : Project) : Std.HashSet DeclId :=
  let fields := p.classes.values.values.flatMap fun (_, v) => v.initials.map (·.decl)
  let rec settle : Nat → List DeclId → Std.HashSet DeclId → Std.HashSet DeclId
    | 0, _, known => known
    | n + 1, pending, known =>
      let ctx : Cx := { v := p.view, own := [], calm := fun _ => false, initial := fun d => !known.contains d }
      let (rest, quiet) := pending.partition fun d =>
        (((body bodies ⟨d, .init⟩).run ctx).run { state := {} }).2.state.ran
      if quiet.isEmpty then known else settle n rest (known.insertMany quiet)
  settle fields.length fields {}

def firsts (cs : Classes) (ms : List Member) : M Unit := ms.forM fun m => do
  match m.first with
  | .written => body bodies ⟨m.decl, .init⟩; filled m.decl
  | .default =>
    if (initialFor (some cs) m.type).all (formRuns (← read).initial) then ran
    filled m.decl
  | .constant _ | .loaded => filled m.decl
  | .empty =>
    if m.assemble && !m.computed && Check.isGiven (← read).v [] m.name m.type.unnamed then
      if m.setter.isSome then ran else filled m.decl
  | .ready => pure ()

/-- Check the initializer in its declaring class. A caller may supply an argument in place of a default. -/
def init (c : Class) : M Unit := do
  let some d := c.initializer | return
  let some f := c.funcs.find? (·.decl == d) | return
  for i in [f.req.length:f.params.length] do
    either (body bodies ⟨d, .default i⟩) (pure ())
  body bodies ⟨d, .func⟩

/-- Use the same initialization order, accessors and field values that emission receives. -/
def ofClass (p : Project) (initial : DeclId → Bool) (c : Class) : List Diag :=
  if c.isIface then [] else
  let line := p.classes.line c
  let run (own : List DeclId) (calm : DeclId → Bool) (s : State) (m : M Unit) : Now :=
    ((m.run { v := p.view, own, calm, initial }).run { state := s }).2
  let object := run (line.flatMap fun k => k.members.map (·.decl)) fun _ => true
  let above := object {} ((line.drop 1).reverse.forM fun k => firsts bodies p.classes k.members)
  let own := object above.state do
    firsts bodies p.classes c.members
    init bodies c
  let statics := run (c.statics.map (·.decl)) (fun d => line.any (·.decl == d)) {} (firsts bodies p.classes c.statics)
  own.found.reverse ++ statics.found.reverse

end

end Early

/-- A base in another file can fill a slot before an initializer reads it (§5.1.1). -/
def Project.early (p : Project) (files : List (File × List BodyResult)) : Std.HashMap UInt32 (List Problem) :=
  let of : Std.HashMap DeclId (List Body) := (files.flatMap Prod.snd).foldl (init := {}) fun of b =>
    of.insert b.id.owner (b.toBody :: of.getD b.id.owner [])
  let body (b : BodyId) := (of.getD b.owner []).find? (·.id == b)
  let quiet := Early.quietFields body p
  let check := Early.ofClass body p (fun d => !quiet.contains d)
  files.foldl (init := {}) fun errors (f, _) =>
    errors.insert f.id (((f.cls :: f.inner).flatMap check).map p.problem)

end Front.Check.Program
