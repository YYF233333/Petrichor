import Front.Check.Program.Contract
import Front.Check.Fold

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

def rowRuns (name : Lean.Name) (ps : List Ty) : Bool :=
  -- An object can say itself what its text is (`_to_string`).
  if name == `value.text then !ps.all plain else
  let op := Check.Folding.hostOp name
  !(Check.Row.isPure name || op.startsWith "print" || op.startsWith "push_error" || op.startsWith "push_warning")

mutual

def formRuns {Γ : List Ty} {t : Ty} : Check.Form Γ t → Bool
  | .arg .. | .int _ | .bool _ | .float _ | .text .. | .unit => false
  | .row (ps := ps) r es => rowRuns r.name ps || formsRun es
  | .call .. => true
  | .case e _ arms => formRuns e || armsRun arms
  | .seq a b | .keep a b => formRuns a || formRuns b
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

/-- The calls in a body of what stands behind a dot, by their nodes. -/
def methodCalls (b : BodyId) (t : b.role.Tree) : List UInt32 :=
  ((b.role.raws t).flatMap (·.nodes)).flatMap fun r => if r.kind != .postfixChain then [] else
    -- First stands what the links are behind, and one that calls that calls a function by its name.
    ((r.items.drop 2).filter (·.kind == .callLink)).map (·.loc.id)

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
  /-- `methodCalls` of the body. -/
  methods : List UInt32 := []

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

def accessor (which : Decl → Option Accessor) (d : DeclId) : M Bool := return ((← read).v.decl? d).any fun e => (which e).isSome

/-- The class `k` is used, which sets it up the first time (§5.2.1). -/
def touch (k : DeclId) : M Unit := do if !(← read).calm k then ran

/-- The operation at this place is a method. -/
def callsMethod (at_ : Place) : M Bool := do
  let c ← read
  return match at_.spot with
    | .node n => c.methods.contains n
    | _ => false

def isSelf : Recv → Bool
  | .self | .on (.self ..) => true
  | .on _ => false

/-- The value in `x` is read, whose object is there. -/
def loads (at_ : Place) : Cell → M Unit
  | .of on (.member _ d) => do if ← accessor (·.getter) d then ran else if isSelf on then look at_ d
  | .of on (.backing _ d) => if isSelf on then look at_ d else pure ()
  | .of _ (.asked ..) => ran
  | .of _ (.prop _) | .autoload _ | .singleton _ => pure ()
  | .static k d => do
    touch k
    if ← accessor (·.getter) d then ran else look at_ d
  | .backing k d => do touch k; look at_ d

def stores : Cell → M Unit
  | .of _ (.member _ d) => do if ← accessor (·.setter) d then ran else filled d
  | .of _ (.backing _ d) => filled d
  | .of _ (.asked ..) | .of _ (.prop _) => ran
  | .autoload _ | .singleton _ => pure ()
  | .static k d => do
    touch k
    if ← accessor (·.setter) d then ran else filled d
  | .backing k d => do touch k; filled d

mutual

def exp : Exp → M Unit
  | .const .. | .var .. | .self .. => pure ()
  | .read at_ x _ => do cell x; loads at_ x
  | .op at_ o es => do exps es; if (← callsMethod at_) || formRuns o.form then ran
  | .call _ to es _ => do target to; exps es; ran
  | .new _ _ es xs _ => do exps es; givens xs; ran
  | .pick c a b _ => do exp c; either (exp a) (exp b)
  | .shown _ e => exp e
  | .after a b => do exp a; exp b

def recv : Recv → M Unit
  | .self => pure ()
  | .on e => exp e

def target : Target → M Unit
  | .dispatch on .. | .chosen on .. => recv on
  | .super .. | .static .. => pure ()

/-- What stands before the value that `x` holds. -/
def cell : Cell → M Unit
  | .of on _ => recv on
  | .static .. | .backing .. | .autoload _ | .singleton _ => pure ()

def given : Given → M Unit
  | .mk _ _ e => exp e

def exps : List Exp → M Unit
  | [] => pure ()
  | e :: es => do exp e; exps es

def givens : List Given → M Unit
  | [] => pure ()
  | x :: xs => do given x; givens xs

end

mutual

/-- It can lead to the next round of the loop around it. -/
def continues : Stm → Bool
  | .continue_ => true
  | .block ss => continuesIn ss
  | .if_ _ _ yes no => continuesIn yes || continuesIn no
  | _ => false

def continuesIn : List Stm → Bool
  | [] => false
  | s :: ss => continues s || continuesIn ss

end

/-- Behind it there is no other round of the loop around it. -/
def endsLoop (ss : List Stm) : Bool := leavesIn ss && !continuesIn ss

mutual

/-- What it gives says where the code goes on. The state is then of no use. -/
def stm : Stm → M After
  | .run e | .bind _ e | .set _ e => do exp e; return { next := some (← state) }
  | .store _ x e => do exp e; cell x; stores x; return { next := some (← state) }
  | .block ss => stms ss
  | .if_ c known yes no => do
    exp c
    let s ← state
    let a ← if known == some false then pure {} else onSome (known == some true || endsLoop no) (stms yes)
    goOn s
    let b ← if known == some true then pure {} else onSome (known == some false || endsLoop yes) (stms no)
    return a.join b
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
-- What has been selected of all files, each with its `methodCalls`. Of one that is not there nobody knows what it does.
variable (v : DeclView) (bodies : BodyId → Option (Body × List UInt32))

def body (b : BodyId) : M Unit := match bodies b with
  | none => ran
  | some ({ code, .. }, methods) => withReader ({ · with methods }) <| match code with
    | .value e => exp e
    | .block _ ss => discard (stms ss)

/-- The variables that the class `k` itself declares, in the order of the source. -/
def varsOf (static : Bool) (k : DeclId) : List DeclId :=
  (v.fact (.members k)).filter fun d => (v.decl? d).any fun e => e.kind == .var && e.static == static

/-- The variables `ds` get their first values. -/
def firsts (ds : List DeclId) : M Unit := ds.forM fun d => do
  match Check.firstValue v d with
  | .ok .written => body bodies ⟨d, .init⟩; filled d
  -- What has an error can be one with a value.
  | .ok .default | .error _ => filled d
  | .ok .missing | .ok .late | .ok .ready => pure ()

/-- The `_init` that the class `k` itself declares runs, if there is one. -/
def init (k : DeclId) : M Unit := do
  let some d := (v.fact (.named k Word._init)).find? fun d => (v.decl? d).any (·.isInit) | return
  for (p, i) in ((v.decl? d).elim [] (·.params)).zipIdx do
    if p.default then either (body bodies ⟨d, .default i⟩) (pure ())
  body bodies ⟨d, .func⟩

/-- The errors in the code of the class `c`. -/
def ofClass (c : DeclId) : List Diag :=
  if !(v.decl? c).any (·.kind == .cls) then [] else
  let (line, why) := Check.classesFrom v v.walkBound c []
  let run (own : List DeclId) (calm : DeclId → Bool) (s : State) (m : M Unit) : Now := ((m.run { v, own, calm }).run { state := s }).2
  -- Each class is set up before its first object is there.
  let object := run (line.flatMap (varsOf v false)) fun _ => true
  let above := object { ran := !why.isEmpty } ((line.drop 1).reverse.forM fun k => firsts v bodies (varsOf v false k))
  let own := object above.state do
    firsts v bodies (varsOf v false c)
    init v bodies c
  let statics := varsOf v true c
  own.found.reverse ++ (run statics line.contains {} (firsts v bodies statics)).found.reverse

end

end Early

/-- §5.1.1: the reads in a file that are certain to come too early. `all` has the selected bodies of every file, as a class
begins with the first values of those above it. -/
def Project.early (p : Project) (all : List Body) : File → List Problem :=
  let of : Std.HashMap DeclId (List Body) := all.foldl (init := {}) fun of b => of.insert b.id.owner (b :: of.getD b.id.owner [])
  let trees : Std.HashMap UInt32 File := .ofList (p.files.filterMap fun f => f.toOption.map fun f => (f.id, f))
  let bodies (b : BodyId) : Option (Body × List UInt32) := do
    let made ← (of.getD b.owner []).find? (·.id == b)
    let ⟨id, t⟩ ← (← trees.get? b.owner.file).bodies.find? (·.1 == b)
    return (made, Early.methodCalls id t)
  fun f => (f.cls :: f.inner).flatMap fun c => (Early.ofClass p.view bodies c.decl).map p.problem

end Front.Check.Program
