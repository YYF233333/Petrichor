import Problems.Table.Tests

/-
When objects go. `Check.Fit` sees that a value is not used after it has moved, but not that an
object lives too long. So here code is run as far as holdings are concerned (docs/spec 08
§8.2.1): who has which object, and in which order it is let go. Each parameter holds an object
that has its name, so it goes when the last holding of it does.

Not run is what no holding rests on. A `case` takes the arm that the example says, one after
the other.
-/

namespace Problems.Table.Lives
open CoreK CoreE

structure V where
  obj  : Option String := none
  hold : Option Nat := none
  deriving Inhabited

structure Held where
  level : Nat
  id    : Nat
  obj   : Option String
  deriving Inhabited

structure Run where
  holds  : List Held := []
  next   : Nat := 0
  /-- What stands in slots, which never goes here. -/
  slots  : List String := []
  /-- The arms to take. -/
  arms   : List String
  events : List String := []
  /-- How many results of calls there were. -/
  made   : Nat := 0

inductive Out where
  | vals (vs : List V)
  | jump (l : Label) (vs : List V)
  | ret (vs : List V)

abbrev M := StateT Run (Except String)

def hold (level : Nat) (obj : Option String) : M V := modifyGet fun r =>
  ({ obj, hold := some r.next }, { r with next := r.next + 1, holds := r.holds ++ [⟨level, r.next, obj⟩] })

def say (e : String) : M Unit := modify fun r => { r with events := r.events ++ [e] }

/-- What a call gives: an object of its own, `r1`, `r2`, ... -/
def result (level : Nat) : M V := do
  let n ← modifyGet fun r => (r.made + 1, { r with made := r.made + 1 })
  hold level (some s!"r{n}")

/-- The holding `id` goes. The object goes with the last one of it. -/
def release (id : Nat) : M Unit := do
  let r ← get
  let some h := r.holds.find? (·.id == id) | throw "a holding goes twice"
  set { r with holds := r.holds.filter (·.id != id) }
  let some o := h.obj | return
  if !((← get).holds.any (·.obj == some o)) && !r.slots.contains o then say s!"{o} goes"

/-- All above `level` go, the newest first, but those that `vs` take along. -/
def leave (level : Nat) (vs : List V) : M Unit := do
  for h in (← get).holds.reverse do
    if h.level > level && !vs.any (·.hold == some h.id) then release h.id
  modify fun r => { r with holds := r.holds.map fun h => if h.level > level then { h with level } else h }

structure Env where
  names : List (EVar × V)
  level : Nat := 0
  σ     : Program

def Env.bind (e : Env) (xs : List EVar) (vs : List V) : Env := { e with names := xs.zip vs ++ e.names }

def op (e : Env) (o : Op) (vs : List V) : M V := do
  let first := vs.headD {}
  match o with
  | .empty _ => hold e.level none
  | .full _ | .view _ | .make .. =>
    -- The holding of the last part is that of the whole.
    match vs.reverse.find? (·.hold.isSome) with
    | some v => return v
    | none => return { obj := first.obj }
  | .swapIn _ =>
    let new := vs.getLastD {}
    if let some i := new.hold then
      modify fun r => { r with holds := r.holds.filter (·.id != i), slots := new.obj.toList ++ r.slots }
    hold e.level none
  | .ask i =>
    let some q := e.σ.requests[i.toNat]? | throw "no such request"
    if ["value.copy", "object.as", "object.recast", "variant.as"].contains q.name then hold e.level first.obj
    -- It hands on what it takes.
    else if q.name == "object.deliver" then return first
    else
      say q.name
      for (v, i) in vs.zipIdx do
        if q.take.contains (.ofNat i) then if let some h := v.hold then release h
      result e.level
  | .direct _ | .via _ | .inst _ | .value =>
    say "a call"
    result e.level
  | .load _ => return { obj := some "a slot" }
  | _ => return { obj := first.obj }

mutual

def eval (e : Env) : (fuel : Nat) → Expr → M Out
  | 0, _ => throw "no end"
  | n + 1, x => match x with
    | .atom (.lit _) => return .vals [{}]
    | .atom (.var y) => match e.names.lookup y with
      | some v => return .vals [v]
      | none => throw s!"no {y}"
    | .values es => seq e n es .vals
    | .jump l es => seq e n es (.jump l)
    | .ret es => seq e n es .ret
    | .let_ xs a b => with_ e n a fun vs => eval (e.bind xs vs) n b
    | .seq a b => with_ e n a fun _ => eval e n b
    | .scope _ a => do
      let o ← eval { e with level := e.level + 1 } n a
      match o with
      | .vals vs | .jump _ vs | .ret vs => leave e.level vs
      return o
    | .op o es _ => do match ← seq e n es .vals with | .vals vs => return .vals [← op e o vs] | o => return o
    | .await a _ => eval e n a
    | .fail .. => throw "fails"
    | .replace x a => with_ e n a fun vs => do
      let new := vs.headD {}
      let some old := (e.names.lookup x).bind (·.hold) | throw "replace of nothing"
      let some i := new.hold | throw "replace by nothing"
      modify fun r => { r with holds := (r.holds.filter (·.id != i)).flatMap fun h =>
        if h.id = old then [h, ⟨h.level, i, new.obj⟩] else [h] }
      release old
      return .vals [new]
    | .case a arms => with_ e n a fun vs => do
      let v := vs.headD {}
      let r ← get
      let tag := r.arms.headD ""
      set { r with arms := r.arms.tail }
      let some (_, xs, body) := arms.find? (·.1 == tag) | throw s!"no arm {tag} among {arms.map (·.1)}"
      -- A part has the holding of the whole.
      if xs.isEmpty then if let some h := v.hold then release h
      eval (e.bind xs [v]) n body
    | .join defs a => do goOn e n defs (← eval e n a)

/-- Goes on in `defs` as long as the way leads there. -/
def goOn (e : Env) (fuel : Nat) (defs : List (Label × List JParam × Expr)) (o : Out) : M Out :=
  match fuel, o with
  | n + 1, .jump l vs => match defs.lookup l with
    | some (ps, body) => do goOn e n defs (← eval (e.bind (ps.map (·.1)) vs) n body)
    | none => return o
  | 0, _ => throw "no end"
  | _, _ => return o

def with_ (e : Env) (fuel : Nat) (a : Expr) (k : List V → M Out) : M Out := do
  match ← eval e fuel a with
  | .vals vs => k vs
  | o => return o

def seq (e : Env) (fuel : Nat) (es : List Expr) (k : List V → Out) : M Out := do
  let mut vs : List V := []
  for a in es do
    match ← eval e fuel a with
    | .vals ws => vs := vs ++ ws
    | o => return o
  return k vs

end

/-- What the program lets go, in this order, where its cases take these arms. The parameters are
`x`, `y`, `z`, `a`, `b`, and hold objects with these names. -/
def order (p : EProgram) (arms : List String) : Except String (List String) := do
  let some e := p.entries[0]? | throw "no entry"
  let owns (t : TyId) : Bool := match p.sigma.types[t.toNat]? with
    | some (.named n _) => n != "Ctx" && n != "Unowned" && n != "bool" && n != "int"
    | some (.option _) => true
    | _ => false
  let start : M Env := do
    let mut names := []
    for ((v, t), n) in e.params.zip ("ctx" :: "self" :: Tests.names') do
      names := (v, ← if owns t then hold 0 (some n) else pure {}) :: names
    return { names, σ := p.sigma }
  let act : M Unit := do
    let env ← start
    match ← eval env 10000 e.body with
    | .ret vs | .vals vs => leave 0 vs; say "it returns"
    | .jump .. => throw "leads nowhere"
    -- Who called has the value, and the parameters go with the call.
    for h in (← get).holds.reverse do release h.id
  let (_, r) ← act { arms }
  if !r.arms.isEmpty then throw s!"arms left: {r.arms}"
  return r.events

/-- The same of a program of Problems/Table/Tests.lean. -/
def lives (ts : List Types.View) (m : Check.Cx → Check.Step) (arms : List String) : Except String (List String) :=
  order (Tests.program ts m) arms

/-- The code without the releases that `Step.dropKept` writes. It keeps the rules that `Check.Fit`
looks at, and only the order tells that something is wrong. -/
partial def forgetful : Expr → Expr
  | .let_ xs (.replace y (.op (.empty _) [] _)) b => .let_ xs (.atom (.var y)) (forgetful b)
  | .let_ xs a b => .let_ xs (forgetful a) (forgetful b)
  | .seq a b => .seq (forgetful a) (forgetful b)
  | .scope n a => .scope n (forgetful a)
  | .case e arms => .case e (arms.map fun (t, xs, a) => (t, xs, forgetful a))
  | .join defs a => .join (defs.map fun (l, ps, b) => (l, ps, forgetful b)) (forgetful a)
  | .ret es => .ret (es.map forgetful)
  | e => e

/-! ## What a test has shown

`x is Main` on an `Object` gives a value with a holding of its own. It goes with the block in which
it is known, by whatever way that is left, and when `x` is assigned, before the call after that. -/

section
open Check Types Syntax Walk Calls Tests

local infixr:60 " ≫ " => Step.seq

/-- `greet("a")` -/
def greet (n : Nat) : Syntax.Expr := .postfix (l n) (nm (n + 1) "greet") [call (n + 2) [arg (str (n + 3))]]
def isMain (n : Nat) : Syntax.Expr := is_ n (x (n + 1)) (ty (n + 2) "Main")
/-- `x = y` -/
def move (n : Nat) : Cx → Step := set 0 object (y n)

def goes (r : Except String (List String)) (want : List String) : Bool :=
  match r with | .ok got => got == want | .error _ => false

-- if x is Main: x = y; greet("a")
#guard goes (lives [object, object] (when_ 1 (isMain 10) (then_ (move 20) (run (greet 30)))) ["Some"])
  ["x goes", "a call", "r1 goes", "it returns", "y goes"]
-- Without that release `x` lives on until the block ends.
#guard goes (order (let p := program [object, object] (when_ 1 (isMain 10) (then_ (move 20) (run (greet 30))))
    { p with entries := p.entries.map fun e => { e with body := forgetful e.body } }) ["Some"])
  ["a call", "r1 goes", "x goes", "it returns", "y goes"]
-- if x is Main: pass
-- x = y; greet("a")
#guard goes (lives [object, object] (then_ (when_ 1 (isMain 10)) (then_ (move 20) (run (greet 30)))) ["Some"])
  ["x goes", "a call", "r1 goes", "it returns", "y goes"]
-- The same, but the block is left by a way out of a block around it.
#guard goes (lives [object, object] (then_ (fun c => c.region ⟨99, .after⟩ (when_ 1 (isMain 10) (fun _ => .leave ⟨99, .after⟩) (fun _ => .stay) c ≫ .leave ⟨99, .after⟩))
    (then_ (move 20) (run (greet 30)))) ["Some"])
  ["x goes", "a call", "r1 goes", "it returns", "y goes"]
-- if x is Main:
--     if z: x = y
--     greet("a"); x = y
#guard goes (lives [object, object, boolT] (when_ 1 (isMain 10) (then_ (when_ 2 (z 13) (move 20)) (then_ (run (greet 30)) (move 40)))) ["Some", "true"])
  ["x goes", "a call", "r1 goes", "it returns", "y goes"]
#guard goes (lives [object, object, boolT] (when_ 1 (isMain 10) (then_ (when_ 2 (z 13) (move 20)) (then_ (run (greet 30)) (move 40)))) ["Some", "false"])
  ["a call", "r1 goes", "x goes", "it returns", "y goes"]
-- Two ways, each with a value of its own.
#guard goes (lives [object, object] (when_ 1 (bin 9 (isMain 10) .or (isMain 14)) (then_ (move 20) (run (greet 30)))) ["None", "Some"])
  ["x goes", "a call", "r1 goes", "it returns", "y goes"]

/-! ## Temporaries of a part that is not always run (§4.3.1)

`r1` is the new `Main` and `r2` what `greet` gives. The newer one goes first, both when the
statement ends. -/

/-- `Main.new(1) == x` -/
def made (n : Nat) : Syntax.Expr :=
  bin n (.postfix (l (n + 1)) (nm (n + 2) "Main") [dot (n + 3) "new", call (n + 4) [arg (int (n + 5))]]) .equal (x (n + 6))
/-- `greet("a") == "a"` -/
def said (n : Nat) : Syntax.Expr := bin n (greet (n + 1)) .equal (str (n + 6))
def both (n : Nat) (a b : Syntax.Expr) : Syntax.Expr := bin n (.paren (l (n + 1)) a) .equal (.paren (l (n + 2)) b)

-- y = Main.new(1) == x and greet("a") == "a"
#guard goes (lives [object, boolT] (set 1 boolT (bin 9 (made 10) .and (said 20))) ["true", "true"])
  ["a call", "a call", "r2 goes", "r1 goes", "it returns", "x goes"]
-- y = (Main.new(1) == x if z else true) == (greet("a") == "a")
#guard goes (lives [object, boolT, boolT] (set 1 boolT (both 5 (pick 9 (made 10) (z 18) (bool 19)) (said 20))) ["true"])
  ["a call", "a call", "r2 goes", "r1 goes", "it returns", "x goes"]
#guard goes (lives [object, boolT, boolT] (set 1 boolT (both 5 (pick 9 (made 10) (z 18) (bool 19)) (said 20))) ["false"])
  ["a call", "r1 goes", "it returns", "x goes"]
-- y = (z or Main.new(1) == x) == (greet("a") == "a")
#guard goes (lives [object, boolT, boolT] (set 1 boolT (both 5 (bin 9 (z 18) .or (made 10)) (said 20))) ["false", "true"])
  ["a call", "a call", "r2 goes", "r1 goes", "it returns", "x goes"]

end

end Problems.Table.Lives
