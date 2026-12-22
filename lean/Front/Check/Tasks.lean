import Front.Check.Host

/-
What signals, tasks and functions with a signature do (§3.3, §3.4): the lines of
tests/core-e/pending/methods.txt from `func(...).call` to `Task.any`.

Not here: `await`, which waits and is no operation; `bind`, and a method as a value, which make
new entries of the program; and what the view says of a bare `Signal` and `Callable`
(`Front.Check.Host`).
-/

namespace Check.Builtin
open Types CoreK Out

/-! ## Signals -/

/-- What can be connected to a signal with the parameters `ps`: a function that takes what is
delivered. Calls make it of the argument, whose result nobody asks for (§3.4.1). -/
def handler (ps : List Ty) (async : Bool := false) : Ty := Ty.mkFunc async ps [] none .void

section
variable (ps : List Ty)

def connectRow (N : Names) : Row [.signal () ps, handler ps, int] .void :=
  request N `signal.connect [payload ps] [0] { yields := true, fails := true }

/-- An async method runs as a task of its object, which is an operand of its own. -/
def connectAsyncRow (C : Ty) (N : Names) : Row [.signal () ps, C, handler ps true, int] .void :=
  request N `signal.connect_async [payload ps, C] [0, 1] { yields := true, fails := true }

def disconnectRow (async : Bool) (N : Names) : Row [.signal () ps, handler ps async] .void :=
  request N (if async then `signal.disconnect_async else `signal.disconnect) [payload ps] [0, 1] { yields := true, fails := true }

def connectedRow (async : Bool) (N : Names) : Row [.signal () ps, handler ps async] bool :=
  request N (if async then `signal.connected_async else `signal.connected) [payload ps] [0, 1]

/-- Several values go into one of a type that no program can name. -/
def together (_ : Names) : Row ps (payload ps) := { name := `make, op := fun _ r => pure (.make r ""), moves := true }

end

def emitted : (ps : List Ty) → Form (.signal () ps :: ps) .void
  | [] => .row (ps := [.signal () []]) (request · `signal.emit [.void] [0] { yields := true, fails := true, unit := true })
      (.cons (.arg 0) .nil)
  | [t] => of2 (request · `signal.emit [t] [0, 1] { yields := true, fails := true }) (.arg 0) (.arg 1)
  | ps => of2 (request · `signal.emit [payload ps] [0, 1] { yields := true, fails := true }) (.arg 0)
      (.row (together ps) (Host.operands [.signal () ps] ps))

/-- `s.connect(f, flags = 0)` and its kin on a signal with the parameters `ps`.

With the flag `CONNECT_APPEND_SOURCE_OBJECT` the sender comes after the values, which the row
does not know. Calls look at the flags: where they are a constant with that bit, `f` has to
take one more argument of the sender's type. Where they are no constant, only what the signal
delivers is checked (§3.4.1). -/
def ofSignal (ps : List Ty) (n : NameId) (around : Around) : List Entry :=
  let S : Ty := .signal () ps
  match n with
  | Front.Word.connect => match around.target with
    | none =>
      [{ receiver := fun _ => [S], params := fun _ => [handler ps, int], least := 1, result := fun _ => .void
         form := fun _ given => match given with
          | 1 => some (of3 (connectRow ps) (.arg 0) (.arg 1) (.int 0))
          | 2 => some (of3 (connectRow ps) (.arg 0) (.arg 1) (.arg 2))
          | _ => none }]
    | some C =>
      let row {Γ : List Ty} (s : Form Γ S) (c : Form Γ C) (f : Form Γ (handler ps true)) (k : Form Γ int) : Form Γ .void :=
        .row (connectAsyncRow ps C) (.cons s (.cons c (.cons f (.cons k .nil))))
      [{ receiver := fun _ => [S, C], extra := some .target, params := fun _ => [handler ps true, int], least := 1
         result := fun _ => .void
         form := fun _ given => match given with
          | 1 => some (row (.arg 0) (.arg 1) (.arg 2) (.int 0))
          | 2 => some (row (.arg 0) (.arg 1) (.arg 2) (.arg 3))
          | _ => none }]
  | Front.Word.disconnect => [onSelf S [handler ps around.target.isSome] .void (of2 (disconnectRow ps _) (.arg 0) (.arg 1))]
  | Front.Word.is_connected => [onSelf S [handler ps around.target.isSome] bool (of2 (connectedRow ps _) (.arg 0) (.arg 1))]
  | Front.Word.emit => [onSelf S ps .void (emitted ps)]
  | _ => []

/-! ## Tasks -/

/-- `t.cancel()`, `t.detach()` and `t.settled()` on a `Task[r]`. Without an object `detach` has
no code, and its entry says so by `extra`. -/
def ofTask (r : Ty) (n : NameId) (around : Around) : List Entry :=
  let T : Ty := .task r
  let C := around.self.getD object
  let task {Γ : List Ty} (x : Form Γ T) : Form Γ anyTask := lentAs anyTask x
  let none_ (self : Ty) (extra : Extra) (f : Form [T, self] .void) : List Entry :=
    [{ receiver := fun _ => [T, self], extra := some extra, params := fun _ => [], least := 0, result := fun _ => .void
       form := fun _ given => if h : given = 0 then some (by subst h; exact f) else none }]
  match n with
  | Front.Word.cancel => none_ (.option C) .selfOrNone (of2 (Library.task_cancel · C) (task (.arg 0)) (.arg 1))
  | Front.Word.detach => none_ C .self (of2 (Library.task_detach · C) (task (.arg 0)) (.arg 1))
  | Front.Word.settled => [onSelf T [] (.task (.settled r)) (of1 (Library.task_settled · r) (.arg 0))]
  | _ => []

/-- An item of an array literal that is written into `Task.all` or `Task.any`: the results of
such tasks need no common type (§3.4.2). -/
def asItem (r : Ty) (_ : Names) : Row [.task r] anyTask := sameAs

/-- `Task.n(...)`. The first entry of `all` and `any` takes an array, the second what calls make
of a literal by `asItem`. -/
def ofTasks (n : NameId) (around : Around) : List Entry :=
  let both (r : Ty) (row : Names → Row [.array anyTask] (.task r)) : List Entry :=
    [{ vars := 1, params := fun | [t] => [.array (.task t)] | _ => [], least := 1, result := fun _ => .task r
       form := fun
        | [t], 1 => some (of1 row (of1 (Library.array_as_tasks · t) (.arg 0)))
        | _, _ => none },
     .plain [.array anyTask] _ (of1 row (.arg 0))]
  match n, around.argument with
  | Front.Word.delay, _ => [.plain [float] _ (of1 Library.task_delay (.arg 0))]
  | Front.Word.all, _ => both .void Library.task_all
  | Front.Word.any, _ => both int Library.task_any
  | Front.Word.of, some (.signal _ ps) =>
    let given := if ps.length ≤ 1 then payload ps else .record around.names ps
    [.plain [.signal () ps] (.task given)
      (of1 (request · `task.of [payload ps] [0] { yields := true, fails := true, ctx := true, tag := "started" }) (.arg 0))]
  | _, _ => []

/-! ## Functions with a signature -/

/-- A function of the type `F`, which is `func(req, opt = ..., ...rest)`, called with operands of
the types `args`. Where some can be left out, they go in as one value of a sum with an arm for each number of them, whose
last also has the tail (§8.2.1 point 3). -/
def callValue (F : Ty) (req opt : List Ty) (rest : Option Ty) (args : List Ty) (result : Ty) (N : Names) :
    Row (F :: args) result where
  lent := [0]
  ends := true
  before := front N true [] false
  pack := if opt.isEmpty && rest.isNone then none else some fun loc es => do
    let f :: args := es | return es
    let fixed := req ++ opt
    let is ← N.ids fixed
    let part (t : Ty) (i : TyId) := (i, N.weight t)
    let seg ← rest.mapM fun t => do
      let i ← N.id t
      modifyGet fun w => let (j, tables) := w.tables.type (.named "Seg" #[i]) (N.weight t); (part t j, { w with tables })
    let parts := fixed.zipWith part is
    let arms := (List.range (opt.length + 1)).map fun k =>
      let j := req.length + k
      let tail := if j = fixed.length then seg.toList else []
      (s!"A{j}", ((parts.take j ++ tail).map fun (i, _) => ("", i)).toArray)
    let held := (parts ++ seg.toList).foldl (fun w (_, v) => w.with v) {}
    let sum ← modifyGet fun w => let (i, tables) := w.tables.type (.sum arms.toArray) held; (i, { w with tables })
    let given := min args.length fixed.length
    let tail := match seg with
      | some (j, _) => if given = fixed.length then [Code.op (.make j "") (args.drop given) loc] else []
      | none => []
    return [f, .op (.make sum s!"A{given}") (args.take given ++ tail) loc]
  op _ _ := pure .value

/-- `f.call(...)` and `f.callv(xs)` on a function with a signature. An array literal goes to
`callv` as the arguments of a `call` do, one by one (§3.3 point 3), which is the work of calls.

`callv` of another array is here only where each item has the type of its parameter, and no
argument can be left out. Otherwise each item converts, or is tested, as it is taken. -/
def ofFunction (f : Ty) (n : NameId) (argument : Option Ty) : List Entry :=
  match f with
  | .func async req opt rest r =>
    let result := if async then .task r else r
    match n with
    | Front.Word.call =>
      [{ receiver := fun _ => [f], params := fun _ => req ++ opt ++ rest.toList, rest := rest.isSome
         least := req.length, result := fun _ => result
         form := fun _ given =>
           if given < req.length || (rest.isNone && given > (req ++ opt).length) then none
           else some (.row (callValue f req opt rest _ result) (Host.operands [] _)) }]
    | Front.Word.callv => match argument with
      | some (.array t) =>
        if req.all (· = t) && opt.isEmpty && rest.isNone then
          (fromArray f req result t).toList.map (onSelf f [.array t] result ·)
        else []
      | _ => []
    | _ => []
  | _ => []
where
  /-- The array is copied first, since what the arguments run can change it (§4.1.2). -/
  fromArray (F : Ty) (req : List Ty) (result t : Ty) : Option (Form [F, .array t] result) :=
    let Γ : List Ty := [F, .array t, .array t]
    let rec items : (i : Nat) → (ts : List Ty) → Option (Forms (Γ ++ []) ts)
      | _, [] => some .nil
      | i, s :: ts => if h : t = s then
          (items (i + 1) ts).map (.cons (h ▸ of2 (Library.array_at · t) (.arg 2) (.int (.ofNat i)))) else none
    (items 0 req).map fun es =>
      .keep (of1 (Library.array_duplicate · t) (.arg 1)) <|
        .case (of2 (core .eqInt) (of1 (Library.array_size · t) (.arg 2)) (.int (.ofNat req.length))) (fun _ => .bool)
          (.raise "CallArgs" (.cons (.row (callValue F req [] none req result) (.cons (.arg 0) es)) .nil))

end Check.Builtin
