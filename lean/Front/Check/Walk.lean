module

public import Front.Check.Literal
public import Front.Check.Call
public import Front.Check.Brackets
public import Front.Check.Flow
public import Front.Check.Function
public import Front.Check.Place
public import Front.Check.Loop
public import Front.Check.Each
public import Front.Check.Pattern

public section

/-
The way through a body: one line for each form of the syntax, which gives the parts of the
checker the steps of what is inside. A form whose part is not there yet says so with
`Cx.unwritten`, after what is inside it.

The tree is one that `Front.Check.Group` gives: the base of a chain stands in no parentheses.
-/

namespace Check.Walk
open Syntax Out
open Test (Exits exits)

/-- One after the other. -/
local infixr:60 " ≫ " => Step.seq

/-- What a link stands behind. -/
structure Base where
  node  : UInt32
  /-- It is a name or a member, and stands for something (`Key.thing`). Else it has a value. -/
  thing : Bool
  /-- The node before its own dot. -/
  on    : Option UInt32
  /-- It stands behind `super`. -/
  super : Bool

/-- `super(...)`, whose `super` stands at `n`: what stands above under the name of the function around (§2.6.3 point 3). -/
def aboveOwn (c : Cx) (n : UInt32) : Step := Step.means n do
  match ← decl? c.site.decl with
  | some { kind := .func, name := some x, .. } => above c.site n x
  | _ => .refuse .superPlace (c.at_ n)

/-- What the name or member `g` gives, with the links behind it. -/
def read (c : Cx) (g : Place.Seg) (next : List Link) : Step :=
  Read.step c g.node g.on next

def typeOperand (c : Cx) (n : UInt32) (t : TypeExpr) : Step :=
  .means n do return .type (.type (← c.written t).ty)

/-- The member `x` of `self`, which stands at `n`. -/
def ofSelf (c : Cx) (self n : UInt32) (x : Types.NameId) (next : List Link) : Step :=
  Step.means n (if c.site.self then member c.site n c.view x else .refuse .noSelf (c.at_ self)) ≫ read c { node := n } next

def literal? : Expr → Option Literal
  | .literal _ v => some v
  | .paren _ e => literal? e
  | _ => none

/-- A lambda, `f.bind(x)`, or what can name a generic function. -/
def isPartly : Expr → Bool
  | .lambda .. | .name .. => true
  | .paren _ e => isPartly e
  | .postfix _ _ ls => match ls.reverse with
    | .call .. :: .member _ (some x) :: _ => x.name == Front.Word.bind
    | .member .. :: _ => true
    | _ => false
  | _ => false

/-- Only the constant value may inform the earlier argument. Check the actual arguments
in source order (§4.1.1). Godot 6b1d992, core/object/object.h:360. -/
def appendSource (c : Cx) (flags : Expr) (check : Step) (v : Front.DeclView) (s : St) : Option Bool := do
  guard !s.readingFlags
  let preview := check.run v { s with readingFlags := true }
  let (.ok (.is (.int k)), _) := (Test.worthOf c flags).run v preview | none
  return k &&& 16 != 0

def callback (c : Cx) (n : UInt32) (op : Connection) (ps : List Types.Ty) (f : UInt32)
    (append : Option Bool) (m : Step) : Step :=
  let r := Infer.opened n 0
  let goal := match append with
    | some true => Types.Ty.mkFunc false (ps ++ [Builtin.object]) [] none r
    | some false => Types.Ty.mkFunc false ps [] none r
    | none => Types.Ty.mkFunc false ps [Builtin.object] none r
  Step.want f (pure (some goal.unnamed)) (prefixOnly := op != .connect) ≫
    m ≫ .record f do
      let s ← Step.shape f
      let ⟨t, b⟩ ← Builtin.callback c.where_ ps op append s
      return .made ⟨s, t, b⟩

def paramsOf : Params → List Param
  | .present _ ps => ps
  | .missing _ => []

def lambda? : Expr → Option Call.Lambda
  | .lambda _ _ _ ps ret b =>
    let returns := lambdaExits ps b
    some { params := (paramsOf ps).map fun | .mk k rest _ t _ _ _ => (k.id, t.isSome, rest)
           by_ := if ret.isSome || returns.isEmpty then .result (root b) else .returns returns }
  | .paren _ e => lambda? e
  | _ => none

/-- Of a lambda, the types that its parameters have written. -/
def written? (c : Cx) : Expr → Option Step
  | .lambda _ _ _ ps _ _ => some <| .each <| (paramsOf ps).map fun
    | .mk k rest _ (some t) _ _ _ => .want k.id do
        let u ← c.written t
        if rest && !(u.ty matches .array _ | .builtin .bareArray) then
          .refuse (.mismatch u.ty (.builtin .bareArray)) (c.at_ (Front.Written.ofType t).at_)
        return some u
    | _ => .stay
  | .paren _ e => written? c e
  | _ => none

/-- The last call can take a parameter type for a lambda from the place of its result. -/
def takesLambda : Expr → Bool
  | .paren _ e => takesLambda e
  | .postfix _ _ ls => match ls.getLast? with
    | some (.call _ args) => args.any fun
      | .value e | .named _ _ e => (lambda? e).any fun l => l.params.any (!·.2.1)
    | _ => false
  | _ => false

/-- An argument, before anything is known of it. -/
def given (a : Arg) : Call.Given :=
  let (e, name) := match a with
    | .value e => (e, none)
    | .named l x e => (e, some (x.name, l.id))
  { node := e.id, literal := literal? e, partly := isPartly e, lambda := lambda? e, nested := takesLambda e, name }

/-- The call at `l` of what `b` stands for, a method `x` if it stands behind a dot. `args` works its arguments
out. `on` is the name or member before that dot. -/
def call (c : Cx) (l : Loc) (b : Base) (as : List Arg) (args : Step) (x : Option Types.NameId := none) (on : Option Place.Seg := none)
    (items : Bool := false) : Step :=
  let given := as.map given
  if b.thing then
    Call.callee c l.id b.node b.on b.super l.damaged given items ≫ args
      ≫ Call.finish c l.id b.on given
      ≫ (match on, x with | some g, some _ => Place.back c l.id g | _, _ => .stay)
      ≫ (match as with
        | [_, _, .value step] => .report do
          if (← look (.thing b.node)) matches .language Front.Word.range then Each.steps c step
        | _ => .stay)
  else args ≫ .refused l.id (do .refuse (.notCallable (← look (.type b.node)).ty) (c.at_ b.node))

/-- Look again at the lambdas that wait for each other and have a `return` without a type, as long as each round tells
something new of the types `sccVars`. -/
def refineSCC (c : Cx) (n : UInt32) (sccVars : List Nat) (reArgs : List Call.Work)
    (prevSig : List (Nat × Option Types.Ty × List (Option Types.Ty) × List Types.Ty)) : Nat → Step
  | 0 => .stay
  | left + 1 =>
    { run := fun v s =>
        let nowSig := ((Infer.sccSignature c.where_ n sccVars).run v s).1.toOption.getD prevSig
        if nowSig == prevSig then s else
        match (s.slot n).callee with
        | .error _ => s
        | .ok k =>
          let todo := reArgs.filter fun a =>
            match k.told.find? fun t => !(t.by_ matches .param ..) && t.arg == a.node with
            | some t => ((Infer.hasUnsettledReturn t).run v s).1.toOption.getD false
            | none => false
          if todo.isEmpty then s
          else (.each (todo.map (·.step)) ≫ refineSCC c n sccVars reArgs nowSig left).run v s }

/-- Look at the remaining lambdas and calls of `n`. Non-cyclic arguments go first; cycles are
glanced by source SCC and solved together before continuing (§3.5.4 points 2–3). -/
def lookAt (c : Cx) (n : UInt32) (reArgs : List Call.Work) : (most : Nat) → (done : List UInt32) → (args : List Call.Work) → Step
  | 0, _, _ => .stay
  | most + 1, done, args =>
    if args.isEmpty then .calls n (Infer.settle c.where_ n done false) else
    .calls n (Infer.settle c.where_ n done true) ≫ .on (fun s => (s.slot n).callee) fun
      | .error _ => .stay
      | .ok k => match Call.nextReady n k.told done args with
        | some a =>
          a.step ≫ .calls n (do let k ← look (.callee n); return { k with glanced := a.node :: k.glanced })
            ≫ lookAt c n reArgs most (a.node :: done) (args.filter (·.node != a.node))
        | none =>
          let (sccVars, sccArgs) := Call.nextSCC n k.told args
          let sccNodes := sccArgs.map (·.node)
          let sccRe := reArgs.filter fun a => sccNodes.contains a.node
          let rest := args.filter fun a => !sccNodes.contains a.node
          { run := fun v s =>
              let before := ((Infer.sccSignature c.where_ n sccVars).run v s).1.toOption.getD []
              (.each (sccArgs.map (·.step))
                ≫ .calls n (do let k ← look (.callee n); return { k with glanced := sccNodes ++ k.glanced, circular := sccNodes ++ k.circular })
                ≫ refineSCC c n sccVars sccRe before sccVars.length
                ≫ .calls n (Infer.solveOpens c.where_ n sccVars sccNodes)
                ≫ lookAt c n reArgs most (sccNodes ++ done) rest).run v s }

/-- The arguments `args` of the call `n`. If a lambda among them can hang on another one or on itself, all are looked at first. -/
def arguments (c : Cx) (n : UInt32) (args : Cx → List Call.Work) : Step :=
  .on (fun s => match (s.slot n).callee with | .ok k => k.told | .error _ => []) fun told =>
    let once := args c
    let nodes := once.map (·.node)
    let selfLoop := told.any fun t => !t.after.isEmpty && (t.after.flatMap (Infer.opens ·.ty)).any (Infer.opens t.place.ty).contains
    let hangs := selfLoop || (once.length > 1 && told.any fun t => (t.by_ matches .returns _ | .nested) || !t.after.isEmpty)
    if !hangs then .each (once.map (·.step))
    else
      .on id fun s =>
        let reuse := c.inside.seen && !((s.slot n).got matches .no _) && !Operator.gotHasOpen (s.slot n).got && (s.slot n).solved.isSome
        if reuse then
          let restore := match (s.slot n).solved with
            | some (ex, sv, cf, bl) =>
              .calls n do
                let k ← look (.callee n)
                return { (k.put ex).putSolved sv with conflicts := cf, blocked := bl, frozen := true }
            | none => .calls n (Infer.settle c.where_ n nodes)
          restore ≫ (if c.inside.gives.isNone then .stay else .each (once.map (·.step)))
        else
          let glancedCx := { c with inside := { c.inside with gives := none, seen := false } }
          let reGlancedCx := { c with inside := { c.inside with gives := none, seen := true } }
          let (lambdas, others) := (args glancedCx).partition (·.written.isSome)
          let (calls, values) := others.partition fun a => told.any fun t => t.arg == a.node && (t.by_ matches .nested)
          let later := lambdas ++ calls
          let reArgs := args reGlancedCx
          let valueNodes := values.map (·.node)
          -- Give the calls still waiting on one another the same inputs. A default
          -- used here cannot decide a parameter in the next one (§3.5.4 point 4).
          let defaults := Step.on id fun s =>
            let waiting := (calls.filter fun a => (s.slot a.node).got matches .no _).map (·.node)
            match (s.slot n).callee, waiting with
            | .ok k, _ :: _ :: _ =>
              Step.calls n (pure { k with told := k.told.filter (!waiting.contains ·.arg) })
                ≫ .each ((reArgs.filter (waiting.contains ·.node)).map (·.step))
                ≫ .calls n (pure k) ≫ .calls n (Infer.settle c.where_ n nodes)
            | _, _ => .stay
          let freeze : Step :=
            Step.calls n (Infer.freeze c.where_ n) ≫
            { run := fun _ s => match (s.slot n).callee with
                | .ok k => s.put n { s.slot n with solved := some (k.exact, k.solved, k.conflicts, k.blocked) }
                | .error _ => s }
          .glance (.each (lambdas.filterMap (·.written)) ≫ .each (values.map (·.step))
              ≫ .calls n (do return { ← look (.callee n) with glanced := valueNodes })
              ≫ lookAt c n reArgs (later.length + 1) valueNodes later ≫ defaults ≫ freeze)
            ≫ .on (fun s => (s.slot n).callee.toOption) fun k =>
              -- In a look at the code around it, a lambda whose parameters are still open has nothing more to tell.
              let waits (a : Call.Work) : Bool := c.inside.gives.isNone && k.any fun k =>
                k.circular.contains a.node && k.told.any fun t => t.arg == a.node && !Infer.allSettled (t.after.map (·.ty))
              .each (((args { c with inside := { c.inside with seen := true } }).filter (!waits ·)).map (·.step))

/-- The call of the method `x`, where `written` are the items of the only argument if that is an array, and what works them out. `callv`
of a function with a signature takes each of them as `call` does (§3.3 point 1). -/
def callOf (c : Cx) (l : Loc) (b : Base) (as : List Arg) (args : Step) (written : Option (List Expr × Step)) (x : Option Types.NameId)
    (on : Option Place.Seg := none) : Step :=
  match x, written with
  | some Front.Word.callv, some (es, each) => .on (Call.takesItems · b.node b.on) fun
    | true => call c l b (es.map .value) each x on (items := true)
    | false => call c l b as args x on
  | _, _ => call c l b as args x on

/-- The result of the call `n`, on which the links `ls` stand. They have no wish for a type, so a new `Some(x)` gets its own
there (§3.2.1). -/
def standsOn (c : Cx) (n : UInt32) (ls : List Link) : Step := if ls.isEmpty then .stay else c.settle n

/-- `None` or `null`. -/
def isNull : Expr → Bool
  | .literal _ .none | .literal _ .null => true
  | .paren _ e => isNull e
  | _ => false

/-- The other side of a comparison with `None`. -/
inductive Null where
  | left | right | both

/-- The operators compare with `None`. -/
def nullIn (first : Expr) : List (SyntaxKinds.BinaryOp × Expr) → Option (SyntaxKinds.BinaryOp × Null)
  | [(op, e)] =>
    if !(op matches .equal | .notEqual) then none else
    match isNull first, isNull e with
    | true, true => some (op, .both)
    | true, false => some (op, .left)
    | false, true => some (op, .right)
    | _, _ => none
  | _ => none

mutual

/-- Whether only one jump leads to where `e` holds, or to where it does not, and the code ends with
it. Then it can go on there without a join. -/
def oneWay : Expr → (holds : Bool) → Bool
  | .paren _ e, b => oneWay e b
  | .unary _ .not e, b => oneWay e !b
  | .binary _ _ rest, b => match rest with
    | (.and, _) :: _ => b && lastWay rest b
    | (.or, _) :: _ => !b && lastWay rest b
    | _ => true
  | .typeTest _ negated _ _, b => b != negated
  | .postfix _ (.name _ Front.Word.is_instance_of) [.call _ [.value _, .value _]], b => b
  | .ternary .., _ => false
  | _, _ => true

def lastWay : List (SyntaxKinds.BinaryOp × Expr) → Bool → Bool
  | [], _ => false
  | [(_, e)], b => oneWay e b
  | _ :: es, b => lastWay es b

end

/-- §2.3 point 5: `preload("path")` of a script, with something behind it, is the name of its class
at the node `n`. `named` goes on from there, and `other` is the way for every other file. -/
def ofScript (c : Cx) (path : String) (n : UInt32) (named other : Step) : Step :=
  .byFact (.resource (some c.site.decl.file) path) fun file =>
    -- Then `Engine.preload` says what the compiler lacks.
    if file = .unsupplied then other else match file with
    | .script k => Step.means n (return .type (← ofFacts (·.classNamed k) fun _ _ f => Front.classNamed_same f k)) ≫ named
    | _ => other

/-- The same for a path that any constant gives. `m` works out `arg`. -/
def atPath (c : Cx) (arg : Expr) (m : Step) (n : UInt32) (named other : Step) : Step :=
  c.valueFor arg.id (pure (some (.builtin .string))) m ≫ .worth arg.id (Test.worthOf c arg) ≫ .on (fun s => (s.slot arg.id).worth) fun
    | .ok (.is (.string path)) => ofScript c path n named other
    | _ => other

/-- Whether `e` can name a type at all. -/
def canName : Expr → Bool
  | .name .. => true
  | .postfix _ (.name _ Front.Word.preload) (.call _ [.value (.literal _ (.string _))] :: ls) => ls.all notCall
  | .postfix _ (.name ..) ls => ls.all notCall
  | _ => false
where
  notCall : Link → Bool
    | .call .. => false
    | _ => true

/-- `target op= rhs` at `n`. What stands on the right runs first (§4.3.2): `value` works it out, and
`left_` what stands on the left. -/
def assigns (c : Cx) (n : UInt32) (op : SyntaxKinds.AssignOp) (target rhs : Expr) (left_ value flowValue : Step) : Step :=
  match Test.names target with
  | some (x, fields) => .on (·.names.getD x []) fun ys =>
    to (ys.head?.map fun y => { local_ := y, fields })
  | none => to none
where
  /-- `root` is the local that it is a part of, or is. -/
  to (root : Option Path) : Step :=
    let gs := Place.segs target
    let last := gs.getLast?.getD {node := target.id}
    match Place.operator op with
    | none =>
      let first := Step.want rhs.id (pure none) ≫ flowValue
      -- What the right side has shown decides what the left one is, and so the type that the right side has to have.
      if c.flowOnly && !rhs.exits.isEmpty then first ≫ left_ ≫ Place.store c target.id rhs.id gs root else
      { run := fun v s =>
          let sL := left_.run v (if rhs.exits.isEmpty then s else s.withFlow (first.run v s).flow)
          let sV := (c.valueFor rhs.id (some <$> Place.wants c last target.id) value).run v (sL.withFlow s.flow)
          (Place.store c target.id rhs.id gs root).run v (sV.withFlow sL.flow) }
    | some op =>
      value ≫ left_ ≫ .want n (some <$> Place.wants c last target.id) ≫ Operator.binary c n last.node rhs.id op 0
        ≫ Place.result c n rhs.id ≫ Place.store c target.id n gs root

/-! ## Postfix `?` (§1.4.2, §3.4.4) -/

def extend (e : Expr) (k : Link) : Expr :=
  let loc : Loc := match k with
    | .member l _ | .call l _ | .subscript l _ | .typeArgs l _ | .try_ l => l
  match e with
  | .postfix _ base ls => .postfix loc base (ls ++ [k])
  | _ => .postfix loc e [k]

def tryAllows (c : Cx) : Bool :=
  !c.inAssert && !c.inConst &&
    (c.inside.lambda || (c.site.piece matches .body { role := .func, .. } | .body { role := .default _, .. } |
      .body { role := .getter, .. } | .body { role := .setter, .. }))

def tryGives (c : Cx) : Option (Judge St Types.View) :=
  if !c.inside.lambda && (c.site.piece matches .body { role := .default _, .. }) then
    some do
      match ← .item (.type c.site.decl .result) with
      | some t => return t
      | none => .stop (.item (.type c.site.decl .result))
  else c.inside.gives

def tryConvert (f : From) (s t : Types.Ty) : Judge St (Option (How s t)) where
  run v st := match (convert f s t).run v st with
    | (.ok h, ds) => (.ok h, ds)
    | (.error (.here _), _) => (.ok none, [])
    | (.error r, ds) => (.error r, ds)

def wrapErr (c : Cx) (n : UInt32) (e : Types.Ty) : (r : Types.Ty) → Judge St (Option (Form [e] r))
  | .option r => do
    let some f ← wrapErr c n e r | return none
    return some (.row (makeSome (t := r)) (.cons f .nil))
  | .result u f => do
    let some h ← tryConvert { at_ := c.at_ n, Δ := c.Δ, is := e, wants := f } e f | return none
    return some (.row (makeErr (a := u) (e := f)) (.cons h.unary .nil))
  | _ => return none

def tryTag (c : Cx) (e : Expr) : Judge St (Option Bool) where
  run v s := match (Test.worthOf c e).run v s with
    | (.ok (.is .none), _) | (.ok (.is (.err _)), _) => (.ok (some true), [])
    | (.ok (.is (.some _)), _) | (.ok (.is (.ok _)), _) => (.ok (some false), [])
    | _ => (.ok none, [])

def tryValue (c : Cx) (n base : UInt32) (pre : Expr) : Step :=
  Step.maybe n (do
    unless tryAllows c do .refuse .tryPlace (c.at_ n)
    match ← look (.type base) with
    | .option t | .result t _ => return some (t, {})
    | t => .refuse (.notTryable t.ty) (c.at_ n))
  ≫ Step.tried n (do
    let _ ← look (.type n)
    let src ← look (.type base)
    let tag ← tryTag c pre
    match tryGives c with
    | none =>
      if (← look .live) && tag != some false then
        match src with
        | .option _ => return some (.shape (.none n))
        | .result _ err => return some (.shape (.err n (.val n err {})))
        | _ => return none
      else return none
    | some getR =>
      let r ← getR
      match src with
      | .option _ => match r.ty with
        | .option u => return some (.plan (ps := []) (.row (makeNone (t := u)) .nil) (tag == some true))
        | _ => .refuse (.tryResult src.ty r.ty) (c.at_ n)
      | .result _ err => match ← wrapErr c n err.ty r.ty with
        | some exit => return some (.plan exit (tag == some true))
        | none => .refuse (.tryResult src.ty r.ty) (c.at_ n)
      | _ => return none)
  ≫ { run := fun v s =>
        if (s.slot n).got.type.isOk && ((tryTag c pre).run v s).1 matches .ok (some true) then
          (Step.leave ⟨c.inside.fn, .out⟩).run v s
        else s }

def tryLink (c : Cx) (l : Loc) (b : Base) (pre : Expr) (ls : List Link) (orType : Bool) (next : Base → Step) : Step :=
  Step.means l.id (do
    if b.thing then
      if let .type t ← look (.thing b.node) then
        let u ← Written.put c.site.piece l.id t []
        return .type (.type (.option u))
    return .value)
  ≫ Step.on (fun s => (s.slot l.id).thing) fun
    | .ok (.type _) => (if ls.isEmpty then Brackets.last c l.id orType else .stay) ≫ next ⟨l.id, true, b.on, b.super⟩
    | .ok .value => tryValue c l.id b.node pre ≫ next ⟨l.id, false, none, false⟩
    | _ => .refused l.id (do let _ ← look (.thing l.id); .stop (.syntax l.id)) ≫ next ⟨l.id, false, none, false⟩

/-! ## Loops -/

def rootName? : Expr → Option Types.NameId
  | .paren _ e | .postfix _ e _ => rootName? e
  | .name _ x => some x
  | _ => none

/-- What `target` assigns to, if that can stand in a local. -/
def assigned : Expr → List Loop.Assigned
  | .paren _ e => assigned e
  | e => (rootName? e).toList.map fun x => { name := x, node := e.id }

mutual

/-- The assignments in `s`, for the head of a loop around it. -/
def assignedIn : Stmt → List Loop.Assigned
  | .assign _ _ target _ => assigned target
  | .if_ _ bs last => assignedBranches bs ++ (match last with | some (.mk _ b) => assignedBlock b | none => [])
  | .while_ _ _ b | .for_ _ _ _ _ b => assignedBlock b
  | .match_ _ _ bs => match bs with | .present _ bs => assignedCases bs | .missing _ => []
  | _ => []

def assignedBranches : List IfBranch → List Loop.Assigned
  | [] => []
  | .mk _ _ b :: bs => assignedBlock b ++ assignedBranches bs

def assignedCases : List MatchBranch → List Loop.Assigned
  | [] => []
  | .mk _ _ _ b :: bs => assignedBlock b ++ assignedCases bs

def assignedBlock : Syntax.Block → List Loop.Assigned
  | .present _ ss => assignedAll ss
  | .missing _ => []

def assignedAll : List Stmt → List Loop.Assigned
  | [] => []
  | s :: ss => assignedIn s ++ assignedAll ss

end

/-- The code of a loop at `n`. -/
def _root_.Check.Cx.inLoop (c : Cx) (n : UInt32) : Cx :=
  { c with inside := { c.inside with loop := some n } }

mutual

/-- Works out `e`. What is known of it then stands at `e.id` (`Got`). With `to`, it is a condition:
then it has no value, and its two results lead there. -/
def expr (c : Cx) (e : Expr) (to : Option Exits := none) : Step :=
  -- A form that has a value and no exits of its own.
  let value (m : Step) : Step := match to with
    | none => m
    | some to => c.decides e m to
  -- One that has exits.
  let test (m : Exits → Step) : Step := match to with
    | none => c.asValue e m
    | some to => m to
  match e with
  | .literal l v => value (Literal.literal c l.id v)
  | .array l es => value (items c l.id es ≫ .array l.id (es.map (·.id)))
  | .dict l es => value (entries c l.id es ≫ .dict l.id (es.filterMap keyId) (es.filterMap valueId))
  | .ternary l bs last => match to with
    | none => Literal.chain c l.id (last.id, expr c last) (branches c bs)
    | some to => either c to bs ≫ expr c last (some to)
  | .paren l e => match to with
    | none => .inheritGoal e.id l.id ≫ expr c e ≫ .same l.id e.id
    | some to => expr c e (some to)
  | .name l x => value (Read.name c l.id x ≫ Read.step c l.id none [] ≫ c.see l.id)
  | .self l => value (Read.self c l.id)
  | .super l => value (.refused l.id (.refuse .superValue (c.at_ l.id)))
  | .type l t => value (typeOperand c l.id t ≫ Brackets.last c l.id false)
  | .getNode l p => value (Read.path c l.id p)
  | .lambda l async name ps ret b => value (c.lambdaOf l async name ps ret b (defaultSteps ps) fun c => block c b)
  -- A function of the language goes before what is declared (§2.3).
  | .postfix _ (.name _ Front.Word.is_instance_of) [.call k [.value e, .value t]] =>
    test fun to => c.testInstance e k.id t (expr c e)
      (expr c t ≫ Call.among c k.id [e.id, t.id] Builtin.isInstance) to
  | .postfix l (.name _ Front.Word.is_instance_of) [.call k as@(_ :: .value _ :: _ :: _)] =>
    value (.typed l.id do return (← Call.ofEntries c k.id (.node k.id) Builtin.isInstance none as.length).result)
  | .postfix l base ls => value <|
    -- What the place wants is for the last link, which can go by it.
    (match ls.getLast? with | some last => .inheritGoal last.id l.id | none => .stay) ≫ (match base with
      | .name b x =>
        let behind (n : UInt32) (ls : List Link) (links : Base → Option Place.Seg → Step) : Step :=
          let g : Place.Seg := { node := n }
          read c g ls ≫ c.see n ≫ links ⟨n, true, none, false⟩ (if (Place.calls ls).isSome then some g else none)
        let named := Read.name c b.id x (ls matches .call .. :: _) ≫ behind b.id ls fun base' g => links c base' (.name b x) ls none g
        match x, ls with
        | Front.Word.preload, k@(.call l [.value arg]) :: ls =>
          let load := Read.name c b.id x true ≫ call c l ⟨b.id, true, none, false⟩ [.value arg] .stay
            ≫ standsOn c l.id ls ≫ links c ⟨l.id, false, none, false⟩ (extend base k) ls
          atPath c arg (expr c arg) l.id (behind l.id ls fun b g => links c b (extend base k) ls none g) load
        | _, _ => named
      | .type b t => typeOperand c b.id t ≫ links c ⟨b.id, true, none, false⟩ base ls
      | .self b => match ls with
        -- A member of `self` is one without anything before it, so no reference is counted for
        -- it (§4.3.1 point 3).
        | .member l (some x) :: ls =>
          ofSelf c b.id l.id x.name ls ≫ links c ⟨l.id, true, none, false⟩ (extend (.self b) (.member l (some x))) ls none (if (Place.calls ls).isSome then some { node := l.id } else none)
        | ls => Read.self c b.id ≫ links c ⟨b.id, false, none, false⟩ (.self b) ls
      -- Alone it is no value.
      | .super b => match ls with
        | .member l (some x) :: .call k as :: ls =>
          Step.means l.id (above c.site b.id x.name) ≫ call c k ⟨l.id, true, none, true⟩ as (arguments c k.id fun c => args c k.id 0 as)
            ≫ links c ⟨k.id, false, none, false⟩ (.super b) ls
        | .member l (some x) :: .subscript m e :: .call k as :: ls =>
          Step.means l.id (above c.site b.id x.name) ≫ Step.means m.id (Brackets.applied c m.id l.id [.ofArg Front.Word.preload e])
            ≫ call c k ⟨m.id, true, none, true⟩ as (arguments c k.id fun c => args c k.id 0 as) ≫ links c ⟨k.id, false, none, false⟩ (.super b) ls
        | .call l as :: ls => aboveOwn c b.id ≫ call c l ⟨b.id, true, none, true⟩ as (arguments c l.id fun c => args c l.id 0 as)
            ≫ links c ⟨l.id, false, none, false⟩ (.super b) ls
        | ls => .refused b.id (.refuse .superValue (c.at_ b.id)) ≫ links c ⟨b.id, false, none, false⟩ (.super b) ls
      | base =>
        let array := expr c base
        let other := array ≫ c.value base.id ≫ links c ⟨base.id, false, none, false⟩ base ls
        match ls with
        | .member m (some x) :: .call k [.value e] :: ls => match Operator.search? x.name false base with
          | some s => array ≫ expr c e ≫ Operator.searches c k.id base.id e.id [] s ≫ links c ⟨k.id, false, none, false⟩ (extend (extend base (.member m (some x))) (.call k [.value e])) ls
          | none => other
        | .member m (some x) :: .call k [.value e, .value i] :: ls => match Operator.search? x.name true base with
          | some s => array ≫ expr c e ≫ c.valueFor i.id (pure (some (.builtin .int))) (expr c i)
              ≫ Operator.searches c k.id base.id e.id [i.id] s ≫ links c ⟨k.id, false, none, false⟩ (extend (extend base (.member m (some x))) (.call k [.value e, .value i])) ls
          | none => other
        | _ => other)
    ≫ .same l.id ((ls.getLast?.map Link.id).getD base.id)
  | .binary l first rest => match rest with
    | (.and, _) :: _ => test fun to => connect c true to first.id (oneWay first true) (fun to => expr c first (some to)) rest
    | (.or, _) :: _ => test fun to => connect c false to first.id (oneWay first false) (fun to => expr c first (some to)) rest
    | _ => match nullIn first rest with
      | some (op, .both) => value (Step.absence l.id (pure (.known (op matches .equal))) ≫ .typed l.id (pure (.builtin .bool)))
      | some (op, .left) => test fun to => compared c l.id (op matches .equal) op to rest
      | some (op, .right) => test fun to => c.testSome l.id op first (expr c first) (if op matches .equal then to.swap else to)
      | none => value (expr c first ≫ chain c l.id first.id 0 rest)
  | .unary l op e => match op with
    | .not => test fun to => expr c e (some to.swap)
    -- The one number that has no literal without its minus (§1.3).
    | .negate => match e with
      | .literal _ .twoTo63 => value (Literal.literal c l.id (.int (-9223372036854775808)))
      | _ => value (expr c e ≫ Operator.unary c l.id e.id op)
    | _ => value (expr c e ≫ Operator.unary c l.id e.id op)
  | .await l e => value (c.valueFor e.id (pure none) (expr c e) ≫ .maybe l.id do
      let some d ← decl? c.site.decl | .stop (.syntax l.id)
      let async := if c.inside.lambda then c.inside.async else d.async &&
        (c.site.piece matches .body { role := .func, .. } | .body { role := .default _, .. })
      unless async && !c.inAssert do
        .refuse .awaitPlace (c.at_ l.id)
      let t ← match ← look (.type e.id) with
        | .task r => pure r
        | .signal names ps => Judge.walk fun v => .ok (v.hier.awaited names ps)
        | .builtin .bareSignal => pure .variant
        | t => .refuse (.notAwaitable t.ty) (c.at_ e.id)
      return some (t, {}))
  | .cast l e t => value (c.valueFor e.id (pure none) (expr c e) ≫ c.cast l.id e.id (Front.Written.ofType t).at_ (c.written t))
  | .typeTest _ negated e t => test fun to => c.testType e t (expr c e) (if negated then to.swap else to)
  | .hole l _ => value (c.hole l.id)
where
  keyId : DictEntry → Option UInt32
    | .entry _ k _ => some k.id
    | .named l .. => some l.id
    | .missing _ => none
  valueId : DictEntry → Option UInt32
    | .entry _ _ v | .named _ _ v => some v.id
    | .missing _ => none

def items (c : Cx) (n : UInt32) : List Expr → Step
  | [] => .stay
  | e :: es => Literal.part n e.id Literal.item (expr c e) ≫ items c n es

def defaultSteps : Params → List (Option (Cx → Step))
  | .present _ ps => paramDefaults ps
  | .missing _ => []

def paramDefaults : List Param → List (Option (Cx → Step))
  | [] => []
  | .mk _ _ _ _ _ _ (some e) :: ps => some (fun c => expr c e) :: paramDefaults ps
  | .mk _ _ _ _ _ _ none :: ps => none :: paramDefaults ps

def entries (c : Cx) (n : UInt32) : List DictEntry → Step
  | [] => .stay
  | .entry _ k v :: es => Literal.part n k.id Literal.key (expr c k) ≫ Literal.part n v.id Literal.entry (expr c v) ≫ entries c n es
  | .named l _ v :: es =>
    let key := Step.typed l.id do
      return .builtin (if (← look (.goal l.id)) == some .variant then .stringName else .string)
    Literal.part n l.id Literal.key key ≫ Literal.part n v.id Literal.entry (expr c v) ≫ entries c n es
  | .missing _ :: es => entries c n es

/-- The arms of a conditional, each with its condition. -/
def branches (c : Cx) : List (Expr × Expr) → List ((UInt32 × Step) × (UInt32 × (Way → Way → Step)))
  | [] => []
  | (v, k) :: bs => ((v.id, expr c v), (k.id, fun yes no => expr c k (some (yes, no)))) :: branches c bs

/-- The operands of `and` or `or`. `first` is the one before `rest`, and `one` says that it leaves
only one way to the next. The outcome at an operand is that of all up to it. The last one has none. -/
def connect (c : Cx) (and_ : Bool) (to : Exits) (id : UInt32) (one : Bool) (first : Exits → Step) :
    List (SyntaxKinds.BinaryOp × Expr) → Step
  | [] => first to
  | (_, e) :: rest =>
    let on : Way := ⟨id, if and_ then .yes else .no⟩
    let (yes, no) := if and_ then (on, to.2) else (to.1, on)
    let m := first (yes, no) ≫ .outcome id yes no
    (if one then m ≫ .resume on else c.region on m)
      ≫ connect c and_ to e.id (oneWay e and_) (fun to => expr c e (some to)) rest

/-- `None == e`. -/
def compared (c : Cx) (n : UInt32) (equal : Bool) (op : SyntaxKinds.BinaryOp) (to : Exits) : List (SyntaxKinds.BinaryOp × Expr) → Step
  | [] => .stay
  | (_, e) :: _ => c.testSome n op e (expr c e) (if equal then to.swap else to)

/-- `v0 if c0 else v1 if c1 else` as a condition, up to the last `else`. -/
def either (c : Cx) (to : Exits) : List (Expr × Expr) → Step
  | [] => .stay
  | (v, k) :: bs =>
    let (yes, no) := exits k.id
    c.region no (c.region yes (expr c k (some (yes, no)) ≫ .outcome k.id yes no) ≫ expr c v (some to)) ≫ either c to bs

/-- The operators of one node, from the left: each runs before the next operand is worked out
(§4.2). `left` is the operand on the left, and then `n` itself with the result so far. -/
def chain (c : Cx) (n left : UInt32) (i : Nat) : List (SyntaxKinds.BinaryOp × Expr) → Step
  | [] => .stay
  | (op, e) :: es => expr c e ≫ Operator.binary c n left e.id op i ≫ chain c n n (i + 1) es

/-- The links behind `b`, each on the one before. `m` is the name of `b` behind its dot, and `on` the name or
member before that, where a method is called. -/
def links (c : Cx) (b : Base) (pre : Expr) : List Link → (m : Option Types.NameId := none) → (on : Option Place.Seg := none) → Step
  | [], _, _ => .stay
  | k@(.member l x) :: ls, _, on =>
    let g : Place.Seg := { node := l.id, on := some b.node }
    (match x with
      | some x => Read.member c l.id b.node b.thing x.name (alone := ls.isEmpty) (called := ls matches .call .. :: _)
          ≫ read c g ls ≫ c.see l.id (some b.node)
      | none => c.hole l.id) ≫ links c ⟨l.id, true, some b.node, false⟩ (extend pre k) ls (x.map (·.name)) (if (Place.calls ls).isSome then some g else on)
  | k@(.call l as) :: ls, m, on => callOf c l b as (arguments c l.id fun c => args c l.id 0 as) (itemsOf c l.id as) m on ≫ standsOn c l.id ls ≫ links c ⟨l.id, false, none, false⟩ (extend pre k) ls
  | k@(.subscript l e) :: ls, _, _ =>
    (if b.thing then
        Brackets.step c l.id b.node b.on [.ofArg Front.Word.preload e] ls fun c => expr c e ≫ Operator.subscript c l.id b.node e.id
      else .means l.id (pure .value) ≫ expr c e ≫ Operator.subscript c l.id b.node e.id)
      ≫ c.see l.id (some b.node) ≫ (if ls.isEmpty then Brackets.last c l.id false else .stay) ≫ links c ⟨l.id, true, b.on, b.super⟩ (extend pre k) ls
  | k@(.typeArgs l ts) :: ls, _, _ =>
    (if b.thing then .means l.id (Brackets.applied c l.id b.node (Front.Written.ofTypes ts)) else .means l.id (pure .value))
      ≫ Brackets.severalOf c l.id b.node ≫ Brackets.function c l.id b.on ls
      ≫ (if ls.isEmpty then Brackets.last c l.id false else .stay) ≫ links c ⟨l.id, true, b.on, b.super⟩ (extend pre k) ls
  | k@(.try_ l) :: ls, _, _ => tryLink c l b pre ls false fun b => links c b (extend pre k) ls

/-- What is assigned to, without what stands on the right. With `reads`, its value is wanted first, for
`op=`. What is no place has a `value`. -/
def left (c : Cx) (reads : Bool) : Expr → (value : Step) → Step
  | .paren l e, _ => left c reads e (expr c e) ≫ .same l.id e.id
  | .name l x, _ => Read.name c l.id x ≫ Place.step c { node := l.id } [] reads ≫ (if reads then c.see l.id else .stay)
  | .postfix l base ls, _ => (match base with
      | .name b x =>
        let behind (n : UInt32) (ls : List Link) (links : Base → Step) : Step :=
          (if ls.any Place.isCall then Read.step c n none ls else Place.step c { node := n } ls reads)
            ≫ c.see n ≫ links ⟨n, true, none, false⟩
        let named := Read.name c b.id x (ls matches .call .. :: _) ≫ behind b.id ls fun base' => leftLinks c reads base' (.name b x) ls
        match x, ls with
        | Front.Word.preload, k@(.call l [.value arg]) :: ls =>
          if ls.isEmpty then named else
          let load := Read.name c b.id x true ≫ call c l ⟨b.id, true, none, false⟩ [.value arg] .stay
            ≫ standsOn c l.id ls ≫ leftLinks c reads ⟨l.id, false, none, false⟩ (extend base k) ls
          atPath c arg (expr c arg) l.id (behind l.id ls fun b => leftLinks c reads b (extend base k) ls) load
        | _, _ => named
      | .self b => match ls with
        | .member l (some x) :: ls =>
          (if ls.any Place.isCall then ofSelf c b.id l.id x.name ls
            else Step.means l.id (if c.site.self then member c.site l.id c.view x.name else .refuse .noSelf (c.at_ b.id))
              ≫ Place.step c { node := l.id } ls reads)
            ≫ leftLinks c reads ⟨l.id, true, none, false⟩ (extend (.self b) (.member l (some x))) ls
        | ls => Read.self c b.id ≫ leftLinks c reads ⟨b.id, false, none, false⟩ (.self b) ls
      | base => expr c base ≫ c.value base.id ≫ leftLinks c reads ⟨base.id, false, none, false⟩ base ls)
    ≫ .same l.id ((ls.getLast?.map Link.id).getD base.id)
  | e, value => value ≫ c.value e.id

/-- The links before a call are read. Only the last link without a following call
can be the target of the assignment. -/
def leftLinks (c : Cx) (reads : Bool) (b : Base) (pre : Expr) : List Link → (m : Option Types.NameId := none) → Step
  | [], _ => .stay
  | k@(.member l x) :: ls, _ =>
    let g : Place.Seg := { node := l.id, on := some b.node }
    (match x with
      | some x => Read.member c l.id b.node b.thing x.name
        ≫ (if ls.any Place.isCall then Read.step c l.id (some b.node) ls else Place.step c g ls reads)
        ≫ (if ls.isEmpty && !reads then .stay else c.see l.id (some b.node))
      | none => c.hole l.id) ≫ leftLinks c reads ⟨l.id, true, some b.node, false⟩ (extend pre k) ls (x.map (·.name))
  | k@(.subscript l e) :: ls, _ =>
    let element (c : Cx) : Step :=
      if ls.any Place.isCall then expr c e ≫ Operator.subscript c l.id b.node e.id
      else Place.indexed c l.id b.node ≫ c.valueFor e.id (Place.key l.id) (expr c e) ≫ Place.item l.id e.id
    (if b.thing then Brackets.step c l.id b.node b.on [.ofArg Front.Word.preload e] ls element else .means l.id (pure .value) ≫ element c)
      ≫ (if ls.isEmpty then .stay else c.see l.id (some b.node))
      ≫ leftLinks c reads ⟨l.id, true, b.on, b.super⟩ (extend pre k) ls
  | k@(.call l as) :: ls, m => callOf c l b as (arguments c l.id fun c => args c l.id 0 as) (itemsOf c l.id as) m ≫ standsOn c l.id ls ≫ leftLinks c reads ⟨l.id, false, none, false⟩ (extend pre k) ls
  | k@(.typeArgs l ts) :: ls, _ =>
    (if b.thing then .means l.id (Brackets.applied c l.id b.node (Front.Written.ofTypes ts)) else .means l.id (pure .value))
      ≫ Brackets.severalOf c l.id b.node ≫ Brackets.function c l.id b.on ls ≫ leftLinks c reads ⟨l.id, true, b.on, b.super⟩ (extend pre k) ls
  | k@(.try_ l) :: ls, _ => tryLink c l b pre ls false fun b => leftLinks c reads b (extend pre k) ls

/-- The arguments of the call `n` from the `i`-th on. -/
def args (c : Cx) (n : UInt32) (i : Nat) : List Arg → List Call.Work
  | [] => []
  | .value e :: as =>
    let m := expr c e
    let rest := args c n (i + 1) as
    let usual := Call.argument c n i (given (.value e)) m
    let step := if i != 0 then usual else Step.on (fun s => (s.slot n).callee) fun
      | .ok { target := .connection op ps, .. } =>
        { run := fun v s =>
            let append := match as with
              | [.value flags] => appendSource c flags (.each (rest.map (·.step))) v s
              | _ => some false
            (callback c n op ps e.id append m).run v s }
      | _ => usual
    { node := e.id, step, written := written? c e } :: rest
  | .named l x e :: as =>
    { node := e.id, step := Call.argument c n i (given (.named l x e)) (expr c e), written := written? c e } :: args c n (i + 1) as

/-- The items of the only argument, if that is an array. -/
def itemsOf (c : Cx) (n : UInt32) : List Arg → Option (List Expr × Step)
  | [.value e] => itemsIn c n e
  | _ => none

def itemsIn (c : Cx) (n : UInt32) : Expr → Option (List Expr × Step)
  | .array _ es => some (es, arguments c n fun c => itemArgs c n 0 es)
  | .paren _ e => itemsIn c n e
  | _ => none

/-- The items of an array from the `i`-th on, as the arguments of the call `n`. -/
def itemArgs (c : Cx) (n : UInt32) (i : Nat) : List Expr → List Call.Work
  | [] => []
  | e :: es => { node := e.id, step := Call.argument c n i (given (.value e)) (expr c e), written := written? c e } :: itemArgs c n (i + 1) es

/-- A path that can name a type, with its value if it does not. Anything else has a `value`. -/
def path (c : Cx) : Expr → (value : Step) → Step
  | .name l x, _ => Read.name c l.id x ≫ c.readOrType l.id none ≫ c.see l.id
  | .postfix l (.name b Front.Word.preload) (.call k [.value (.literal kl (.string path))] :: ls), value =>
    ofScript c path k.id
      ((if ls.isEmpty then .stay else Read.step c k.id none ls) ≫ c.see k.id ≫ pathLinks c ⟨k.id, true, none, false⟩ (extend (.name b Front.Word.preload) (.call k [.value (.literal kl (.string path))])) ls
        ≫ .same l.id ((ls.getLast?.map Link.id).getD k.id))
      (value ≫ .means l.id (pure .value))
  | .postfix l (.name b x) ls, _ =>
    Read.name c b.id x ≫ Read.step c b.id none ls ≫ c.see b.id ≫ pathLinks c ⟨b.id, true, none, false⟩ (.name b x) ls
      ≫ .same l.id ((ls.getLast?.map Link.id).getD b.id)
  | _, value => value

def pathLinks (c : Cx) (b : Base) (pre : Expr) : List Link → Step
  | [] => .stay
  | k@(.member l (some x)) :: ls => Read.member c l.id b.node true x.name
      ≫ (if ls.isEmpty then c.readOrType l.id (some b.node) else Read.step c l.id (some b.node) ls)
      ≫ c.see l.id (some b.node) ≫ pathLinks c ⟨l.id, true, some b.node, false⟩ (extend pre k) ls
  | .member l none :: _ => c.hole l.id
  | k@(.subscript l e) :: ls =>
    (Brackets.step c l.id b.node b.on [.ofArg Front.Word.preload e] ls fun c => expr c e ≫ Operator.subscript c l.id b.node e.id)
      ≫ (if ls.isEmpty then Brackets.last c l.id true else .stay) ≫ pathLinks c ⟨l.id, true, b.on, false⟩ (extend pre k) ls
  | k@(.typeArgs l ts) :: ls => .means l.id (Brackets.applied c l.id b.node (Front.Written.ofTypes ts)) ≫ Brackets.severalOf c l.id b.node
      ≫ Brackets.function c l.id b.on ls ≫ (if ls.isEmpty then Brackets.last c l.id true else .stay) ≫ pathLinks c ⟨l.id, true, b.on, false⟩ (extend pre k) ls
  | k@(.try_ l) :: ls => tryLink c l b pre ls true fun b => pathLinks c b (extend pre k) ls
  | k@(.call l _) :: ls => c.unwritten "names" l.id ≫ pathLinks c ⟨l.id, false, none, false⟩ (extend pre k) ls

/-- Runs `s`. A statement has no value. -/
def stmt (c : Cx) : Stmt → Step
  | .expr _ e => c.runs e.id (expr c e)
  -- What has no name, the parser has reported.
  | .var _ none _ _ (some e) => c.runs e.id (expr c e)
  | .const _ none _ _ e =>
    let c := { c with inConst := true }
    c.runs e.id (expr c e)
  | .var _ none _ _ none => .stay
  | .var l (some x) t _ (some e) => c.declares l.id x.name .var (t.map (c.written ·)) e.id (expr c e)
  | .var l (some x) t _ none =>
    if l.damaged && t.isNone then .declareOpen (c.local_ l.id x.name .var) (.stop (.syntax l.id))
    else c.declaresOpen l.id x.name (t.map (c.written ·))
  | .const l (some x) t _ e =>
    let ci := { c with inConst := true }
    if t.isNone && canName e then c.declaresAlias l.id x.name e.id (path ci e (expr ci e)) (Test.worthOf ci e)
    else c.declaresConst l.id x.name (t.map (c.written ·)) e.id (expr ci e) (Test.worthOf ci e)
  | .return_ l (some e) => c.returns l.id e.id (expr c e)
  | .return_ l none => if l.damaged then c.hole l.id else c.returnsNone l.id
  | .assign l op target e => assigns c l.id op target e (left c (Place.operator op).isSome target (expr c target)) (expr c e)
      (expr { c with flowOnly := true, inside := { c.inside with gives := none } } e)
  | .assert l e message =>
    let c := { c with inAssert := true }
    c.asserts l.id e.id (fun to => expr c e (some to)) (match message with | some m => some (m.id, expr c m) | none => none)
  | .if_ l bs last => c.branches l.id (ifs c bs) (match last with | some (.mk _ b) => block c b | none => .stay)
  | .while_ l e b =>
    let yes : Way := ⟨e.id, .yes⟩
    let out : Way := ⟨l.id, .out⟩
    c.loops l.id ⟨l.id, .again⟩ (assignedBlock b)
      (c.region yes (expr c e (some (yes, out)) ≫ .outcome e.id yes out) ≫ block (c.inLoop l.id) b ≫ .leave ⟨l.id, .again⟩)
  | .for_ l x t e b =>
    let x := x.map fun x => (x.name, root b)
    let t := t.map fun t => ((Front.Written.ofType t).at_, c.written t)
    let xs := assignedBlock b
    let body := block (c.inLoop l.id) b
    let value := expr c e
    match e with
    -- In the head of a loop no array is made of a range (§4.5.2). A function of the language goes
    -- before what is declared (§2.3).
    | .postfix _ (.name _ Front.Word.range) [.call _ [.value last]] => c.eachIn l.id x t none (last.id, expr c last) none (Each.someIn c none last none) xs body
    | .postfix _ (.name _ Front.Word.range) [.call _ [.value first, .value last]] =>
      c.eachIn l.id x t (some (first.id, expr c first)) (last.id, expr c last) none (Each.someIn c (some first) last none) xs body
    | .postfix _ (.name _ Front.Word.range) [.call _ [.value first, .value last, .value step]] =>
      c.eachIn l.id x t (some (first.id, expr c first)) (last.id, expr c last) (some (step.id, expr c step)) (Each.someIn c (some first) last (some step)) xs body
    | _ => c.eachOf l.id x t e.id value (e matches .array ..) (Each.some? c e) xs body
  | .match_ l e (.present _ bs) => Matching.check c l.id e.id (expr c e) (arms c bs)
  | .match_ l e (.missing _) => c.runs e.id (expr c e) ≫ c.hole l.id
  | .break_ l => match c.inside.loop with
    | some n => .leave ⟨n, .out⟩
    | none => .report (.refuse .outsideLoop (c.at_ l.id))
  | .continue_ l => match c.inside.loop with
    | some n => .leave ⟨n, .again⟩
    | none => .report (.refuse .outsideLoop (c.at_ l.id))
  | .breakpoint _ | .pass _ | .skipped _ | .annotation _ => .stay
  | .hole l _ => c.hole l.id

def pattern (c : Cx) : Pattern → Matching.Part
  | .wildcard l => { node := l.id }
  | .bind l (some x) => { node := l.id, binds := [⟨x.name, l.id⟩] }
  | .value l e =>
    if isNull e then Matching.empty c l.id else
    let value := Matching.value c l.id e (expr c e)
    match e with
    | .name k x => Matching.bareName c l k x value
    | _ => value
  | .array l ps r => Matching.sequence c l.id (patterns c ps) r.isSome
  | .dict l es r => Matching.dictionary c l.id (patternEntries c es) r.isSome
  | .constructor l path (.present _ (ps, r)) call =>
    let other := match call with
      | some e => some (Matching.value c l.id e (expr c e))
      | none => none
    Matching.applied c l.id path (patternParts c ps) ps r.isSome true other
  | .constructor l _ (.missing _) _ | .bind l none | .hole l _ => { node := l.id, check := c.hole l.id }

def patterns (c : Cx) : List Pattern → List Matching.Part
  | [] => []
  | p :: ps => pattern c p :: patterns c ps

def patternParts (c : Cx) : List ConstructorPart → List Matching.Part
  | [] => []
  | .pattern p :: ps | .field _ _ p :: ps => pattern c p :: patternParts c ps

def patternEntries (c : Cx) : List DictPatternEntry → List Matching.Entry
  | [] => []
  | .missing _ :: es => patternEntries c es
  | .entry _ k none :: es => ⟨k, expr c k, none⟩ :: patternEntries c es
  | .entry _ k (some p) :: es => ⟨k, expr c k, some (pattern c p)⟩ :: patternEntries c es

def arms (c : Cx) : List MatchBranch → List Matching.Arm
  | [] => []
  | .mk l ps g b :: bs =>
    let pats := match ps with | .present _ ps => patterns c ps | .missing _ => []
    let guard := match g with | some e => some (e.id, fun to => expr c e (some to)) | none => none
    ⟨l.id, root b, pats, guard, block c b⟩ :: arms c bs

/-- Each condition, and what runs where it holds. -/
def ifs (c : Cx) : List IfBranch → List (UInt32 × (Exits → Step) × Step)
  | [] => []
  | .mk _ e b :: bs => (e.id, (fun to => expr c e (some to)), block c b) :: ifs c bs

/-- The names of a block end with it. What it holds ends with the code around it. -/
def block (c : Cx) : Syntax.Block → Step
  | .present l ss => .scope (stmts { c with inside := { c.inside with block := l.id } } ss)
  | .missing _ => .stay

def stmts (c : Cx) : List Stmt → Step
  | [] => .stay
  | s :: ss => stmt c s ≫ stmts c ss

end

/-- The body `b` of a function that gives what `gives` says, or whose `return`s decide that. The
parameters are there already, with `root b` as their block. `at_` is where an error stands that its
end can be reached. -/
def body (c : Cx) (gives : Option (Judge St Types.View)) (at_ : Place) (b : Syntax.Block) : Step :=
  let c := { c with inside := { fn := root b, gives } }
  block c b ≫ match b with
    | .present .. => c.ends at_
    -- What it does, the parser could not read.
    | .missing _ => .stay

end Check.Walk
