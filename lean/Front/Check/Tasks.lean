module

public import Front.Check.Host
public import Front.Check.Goal

public section

/-
What signals, tasks and functions with a signature do (§3.3, §3.4): the lines of
src/ops/methods.txt from `func(...).call` to `Task.any`.

Not here: `await`, which waits and is no operation; `bind`, and a method as a value, which make
new entries of the program; and what the view says of a bare `Signal` and `Callable`
(`Front.Check.Host`).
-/

namespace Check.Builtin
open Types CoreK Out

/-! ## Signals -/

/-- Several values go into one of a type that no program can name. -/
def together (ps : List Ty) : Row ps (payload ps) := ⟨`make⟩

def emitted : (ps : List Ty) → Form (.signal () ps :: ps) .void
  | [] => .row (ps := [.signal () []]) ⟨`signal.emit⟩
      (.cons (.arg 0) .nil)
  | [t] => of2 ⟨`signal.emit⟩ (.arg 0) (.arg 1)
  | ps => of2 ⟨`signal.emit⟩ (.arg 0)
      (.row (together ps) (Host.operands [.signal () ps] ps))

def ofSignal (ps : List Ty) (n : NameId) : List Entry :=
  if n == Front.Word.emit then [onSelf (.signal () ps) ps .void (emitted ps)] else []

def connection? : NameId → Option Connection
  | Front.Word.connect => some .connect
  | Front.Word.disconnect => some .disconnect
  | Front.Word.is_connected => some .connected
  | _ => none

def connectionResult : Connection → Ty
  | .connected => bool
  | _ => .void

/-- A lookup only needs the signal prefix. A connection uses the lengths the flags can select,
restricted to those the callback admits. -/
def delivery (ps : List Ty) (op : Connection) (append : Option Bool) (bound : Bool) : Ty → Ty
  | .func async req opt rest ret =>
    let r : Ty := if async then .void else ret
    let async := async && bound
    if op != .connect then .mkFunc async (ps ++ req.drop ps.length) [] none r else
    match append with
    | some true => .mkFunc async (ps ++ [object]) [] none r
    | some false => .mkFunc async ps [] none r
    | none =>
      if req.length > ps.length then .mkFunc async (ps ++ [object]) [] none r
      else .mkFunc async ps (if ((req ++ opt)[ps.length]? <|> rest) == some object then [object] else []) none r
  | _ => .mkFunc false ps [] none .void

/-- Each arm keeps its own delivery signature. When they differ, carry the chosen function
in a sum until after the flags have been evaluated. -/
def callback (w : Where) (ps : List Ty) (op : Connection) (append : Option Bool) :
    (s : Shape) → Judge St ((t : View) × Build s t.ty)
  | .cond _ a b => do
    let (⟨x, left⟩, ⟨y, right⟩) ← .both (callback w ps op append a) (callback w ps op append b)
    if h : x = y then return ⟨y, .cond (h ▸ left) right⟩
    return ⟨.result x y, .cond (.then_ left (.row makeOk)) (.then_ right (.row makeErr))⟩
  | s => do
    let f := match s with | .val _ t _ => t.ty | _ => .void
    let bound ← if f matches .func true .. then do pure (← look (.trace s.at_)).bound else pure false
    let t := (delivery ps op append bound f).unnamed
    return ⟨t, ← fit w s t.ty⟩

def connectionCall (op : Connection) (ps : List Ty) :
    (f : Ty) → Form [.signal () ps, f, int] (connectionResult op)
  | .result a b =>
    .case (.arg 1) .result
      (.cons (.on (.cons (.arg 0) (.cons (.arg 3) (.cons (.arg 2) .nil))) (connectionCall op ps a))
        (.cons (.on (.cons (.arg 0) (.cons (.arg 3) (.cons (.arg 2) .nil))) (connectionCall op ps b)) .nil))
  | f => match op with
    | .connected => of2 ⟨`signal.connected⟩ (.arg 0) (.arg 1)
    | .disconnect => of2 ⟨`signal.disconnect⟩ (.arg 0) (.arg 1)
    | .connect =>
      let name := if f matches .func true .. then `signal.connect_async else `signal.connect
      of3 ⟨name⟩ (.arg 0) (.arg 1) (.arg 2)

def connectionForm (op : Connection) (ps : List Ty) (f : Ty) :
    (flags : Bool) → Form ([.signal () ps, f] ++ if flags then [int] else []) (connectionResult op)
  | true => connectionCall op ps f
  | false => .on (.cons (.arg 0) (.cons (.arg 1) (.cons (.int 0) .nil))) (connectionCall op ps f)

/-! ## Tasks -/

/-- `t.cancel()`, `t.detach()` and `t.settled()` on a `Task[r]`. Without an object `detach` has
no code, and its entry says so by `extra`. -/
def ofTask (r : Ty) (n : NameId) (around : Around) : List Entry :=
  let T : Ty := .task r
  let C := around.self.getD object
  let task {Γ : List Ty} (x : Form Γ T) : Form Γ anyTask := asType anyTask x
  let none_ (self : Ty) (extra : Extra) (f : Form [T, self] .void) : List Entry :=
    [{ receiver := fun _ => [T, self], extra := some extra, params := fun _ => [], least := 0, result := fun _ => .void
       form := fun _ given => if h : given = 0 then some (by subst h; exact f) else none }]
  match n with
  | Front.Word.cancel => none_ (.option C) .selfOrNone (of2 (Library.task_cancel C) (task (.arg 0)) (.arg 1))
  | Front.Word.detach => none_ C .self (of2 (Library.task_detach C) (task (.arg 0)) (.arg 1))
  | Front.Word.settled => [onSelf T [] (.task (.settled r)) (of1 (Library.task_settled r) (.arg 0))]
  | _ => []

/-- The entries for `Task.all` and `Task.any` accept either a uniform
array or a literal containing tasks with different result types. -/
def ofTasks (n : NameId) (around : Around) : List Entry :=
  let both (r : Ty) (row : Row [.array anyTask] (.task r)) : List Entry :=
    let t := match around.argument with
      | some (.array (.task t)) => .task t
      | _ => anyTask
    [.plain [.array t] (.task r) (of1 ⟨row.name⟩ (.arg 0))]
  match n, around.argument with
  | Front.Word.delay, _ => [.plain [float] _ (of1 Library.task_delay (.arg 0))]
  | Front.Word.all, _ => both .void Library.task_all
  | Front.Word.any, _ => both int Library.task_any
  | Front.Word.of, some (.builtin .bareSignal) =>
    [.plain [.builtin .bareSignal] (.task .variant) (of1 ⟨`task.of⟩ (.arg 0))]
  | Front.Word.of, some (.signal _ ps) =>
    let given := if ps.length ≤ 1 then payload ps else .record around.names ps
    [.plain [.signal () ps] (.task given)
      (of1 ⟨`task.of⟩ (.arg 0))]
  | _, _ => []

/-! ## Functions with a signature -/

/-- A call through a function value cannot be folded. -/
def callValue (F : Ty) (args : List Ty) (result : Ty) : Row (F :: args) result := ⟨`func.call⟩

/-- `f.call(...)` on a function with a signature. -/
def ofFunction (f : Ty) (n : NameId) : List Entry :=
  match f with
  | .func async req opt rest r =>
    let result := callResult async r
    match n with
    | Front.Word.call =>
      [{ receiver := fun _ => [f], params := fun _ => req ++ opt ++ rest.toList, rest := rest.isSome
         least := req.length, result := fun _ => result
         form := fun _ given =>
           if given < req.length || (rest.isNone && given > (req ++ opt).length) then none
           else some (.row (callValue f _ result) (Host.operands [] _)) }]
    | _ => []
  | _ => []

/-- How an item of an array becomes a parameter. -/
structure Passing (s : Ty) where
  {param : Ty}
  form : Form [s] param

/-- `f.callv(xs)`, where `ps` say how the items of the array are passed, of which `least` have to be there, and `rest` how each one
behind them is. The array is copied before, since what a conversion runs can change it. -/
def callItems {F A s r : Ty} (copy : Form [F, A] (.array s)) (least : Nat) (ps : List (Passing s)) (rest : Option (Passing s) := none) :
    Form [F, A] r :=
  .keep copy (byNumber least (ps.length - least))
where
  items (last : (ts : List Ty) × Forms ([F, A] ++ [.array s]) ts) :
      Nat → List (Passing s) → (ts : List Ty) × Forms ([F, A] ++ [.array s]) ts
    | _, [] => last
    | i, p :: ps =>
      let ⟨ts, es⟩ := items last (i + 1) ps
      ⟨p.param :: ts, .cons (.on (.cons (of2 (Library.array_at s) (.arg 2) (.int (.ofNat i))) .nil) p.form) es⟩
  with_ (n : Nat) : Form ([F, A] ++ [.array s]) r :=
    let ⟨ts, es⟩ := items ⟨[], .nil⟩ 0 (ps.take n)
    .row (callValue F ts r) (.cons (.arg 0) es)
  size : Form ([F, A] ++ [.array s]) int := of1 (Library.array_size s) (.arg 2)
  /-- The items behind the parameters, in an array of their own. -/
  behind (p : Passing s) : Form ([F, A] ++ [.array s]) (.array p.param) :=
    .keep (.row (Library.array_new p.param) .nil) <|
    .loop (state := [int]) (.cons (.int (.ofNat ps.length)) .nil) (of2 (core .ltInt) (.arg 4) (of1 (Library.array_size s) (.arg 2)))
      (.cons (.seq (of2 (Library.array_push p.param) (.arg 3) (.on (.cons (of2 (Library.array_at s) (.arg 2) (.arg 4)) .nil) p.form))
        (of2 (core .addInt) (.arg 4) (.int 1))) .nil)
      (.arg 3)
  byNumber (n : Nat) : (more : Nat) → Form ([F, A] ++ [.array s]) r
    | 0 => match rest with
      | none => .case (has n) .bool (.raise "CallArgs" (.cons (with_ n) .nil))
      | some p =>
        let ⟨_, es⟩ := items ⟨[.array p.param], .cons (behind p) .nil⟩ 0 ps
        .case (of2 (core .ltInt) size (.int (.ofNat n))) .bool (.cons (.row ⟨`func.call_items⟩ (.cons (.arg 0) es)) (.raise "CallArgs" .nil))
    | more + 1 => .case (has n) .bool (.cons (byNumber (n + 1) more) (.cons (with_ n) .nil))
  has (n : Nat) : Form ([F, A] ++ [.array s]) bool := of2 (core .eqInt) size (.int (.ofNat n))

/-- Another method of the engine's `Callable`, of which `f` tells, on a function of the type `F`,
which is handed over first (§3.3 point 1). What `call_deferred` passes on goes by the signature,
and what the function gives is dropped. -/
def onFunction (F : Ty) (name : String) (f : Front.HostFunc) : Option Entry :=
  match name, F with
  | "call_deferred", .func false req opt rest _ =>
    some { receiver := fun _ => [F], params := fun _ => req ++ opt ++ rest.toList, rest := rest.isSome, least := req.length
           result := fun _ => .void
           form := fun _ given =>
             if given < req.length || (rest.isNone && given > (req ++ opt).length) then none
             else if h : (F :: spread rest.isSome (req ++ opt ++ rest.toList) given)[0]? = some F then
               some (of2 (Host.row (Host.named .bareCallable name)) (of1 (Library.func_to_delivery F) (.arg 0 h)) (gathered _ 1))
             else none }
  | _, _ => Host.onSeen F (.builtin .bareCallable) (Library.func_to_callable F) (Host.method .bareCallable name f)

end Check.Builtin
