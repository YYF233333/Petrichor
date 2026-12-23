import Front.Check.Project

/-
The Core-E of a file (docs/spec 08 §8.2.1): the code of its functions and of its initial values
as entries of one program, those that create an instance or initialize a class, and the lines of Σ
that no piece of code writes: what the classes are, what lets a value go, and which entry a class
puts into a slot.

It is asked for when the program is to run, once every declaration and body has been checked
without an error. So nothing is reported here: what cannot be written yet is a reason.

All entries share the tables of Σ. A row stands there when some code has asked for it, so a
program lists what it uses and its own entries, and no more.
-/

namespace Check.Unit
open Types CoreK Out
open CoreE (EVar JParam)
open Front (DeclView Decl DeclKind BodyId ParamDecl)

/-- What has been written so far. Of the writer only the tables count between two entries. -/
structure Making where
  code    : Emit.Writer := {}
  entries : Array DraftEntry := #[]
  /-- What keeps the file from having a program, and in which declaration. -/
  because : List (String × DeclId) := []

abbrev M := StateM Making

section
variable (v : DeclView) (N : Names)

/-! ## The declarations -/

/-- `d` keeps the file from having a program, as it has something that no part writes yet. -/
def without (what : String) (d : DeclId) : M Unit := modify fun m => { m with because := m.because ++ [(what, d)] }

def fact (f : Front.Fact) : f.Ans := v.fact f

def type? (d : DeclId) (p : Front.Part) : Option Ty := (v.item (.type d p)).map (·.ty)

/-- The class `c` and the scripts' classes above it, the nearest first. -/
def chain (c : DeclId) : List DeclId :=
  ((ascend (σ := Unit) (α := List DeclId) (fun ds d _ => pure (.on (ds ++ [d]))) (fun ds _ _ => pure ds) (fun ds _ => pure ds)
    v.walkBound [] (.script c) []).run v ()).1.toOption.getD [c]

def members (d : DeclId) : List (DeclId × Decl) := (v.fact (.members d)).filterMap fun m => (v.decl? m).map (m, ·)

/-- No type parameter is in scope there. -/
def isPlain (d : DeclId) : Bool := (v.scopeIds d).isEmpty

/-- What a function takes and gives. None if a part of it has an error. -/
def sig? (d : DeclId) (e : Decl) : Option Rows.Sig := do
  let ts ← e.params.zipIdx.mapM fun (p, i) => (type? v d (.param i)).map (p, ·)
  let fixed := ts.filter (!·.1.rest)
  let rest := (ts.find? (·.1.rest)).map fun (_, t) => match t with | .array t => t | _ => .variant
  return { req := (fixed.takeWhile (!·.1.optional)).map (·.2), opt := (fixed.dropWhile (!·.1.optional)).map (·.2), rest
           result := ← type? v d .result }

/-- The constant stands in the storage of its class: its value is no part of the code (§3.6.3 point 3). -/
def isStored (d : DeclId) (e : Decl) : Bool :=
  -- An item is only asked for where the file's check has asked for it: it would report anew.
  if e.kind != .const then false
  else if !e.typed && !(v.item (.alias d none) matches .value) then false
  else match v.item (.const d), v.item (.type d .value) with
    | .value x, some t => (((Inline.form x t).run v ({} : St)).1 matches .ok none)
    | _, _ => false

/-- The class has something that is initialized when it is first used (§5.2.2). -/
def hasStart (c : DeclId) : Bool :=
  (members v c).any fun (d, e) => (e.kind == .var && e.static) || isStored v d e || (e.kind == .func && e.name == some Front.Word._static_init)

def needsStart (c : DeclId) : Bool := (chain v c).any (hasStart v)

/-! ## Entries -/

/-- Runs `m` on the tables of all, and leaves them. -/
def write {α : Type} (m : W α) : M α := modifyGet fun s =>
  let { code := { tables, builtins, numbers, .. }, entries, because } := s
  let (a, code) := m { tables, builtins, numbers }
  (a, { code, entries, because })

/-- The entry whose code is in the writer. Its first `count` variables are the operands. -/
def finished (name : String) (count : Nat) (result : Ty) : W DraftEntry := do
  let outputs ← if result = .void then pure [] else (fun i => [i]) <$> N.id result
  modifyGet fun w =>
    let body := w.finish (.ret [])
    ({ name, params := (List.range count).map fun i => (.ofNat i, w.types.getD i 0), outputs, body
       vars := w.vars.mapIdx fun i n => s!"{n}_{i}", labels := w.labels }, w)

def push (e : DraftEntry) : M Unit := modify fun m => { m with entries := m.entries.push e }

/-- The context of an entry, its first operand. -/
def begins : W Unit := do
  let c ← modifyGet fun w => let (c, tables) := w.tables.named "Ctx"; (c, { w with tables })
  let ctx ← modifyGet (·.fresh "ctx" c)
  modify ({ · with ctx })

def operand (name : String) (t : Ty) : W Any := do
  let i ← N.id t
  let x ← modifyGet (·.fresh name i)
  return ⟨t, .ofVar t x i⟩

/-- An entry that no body of the source is: `m` writes it, on operands of these types. `args` makes one
more behind them, where some arguments can be left out. -/
def made (name : String) (ts : List (String × Ty)) (result : Ty) (m : List Any → W (Option Any)) (args : W Unit := pure ()) : M Unit := do
  push (← write do
    begins
    let xs ← ts.mapM fun (x, t) => operand N x t
    args
    let count := (← get).vars.size
    let outer ← modifyGet (·.start)
    match ← m xs with
    | some ⟨t, x⟩ =>
      let b : Block t ← x.out outer .none
      modify (·.stop (.code (.ret [b.code])))
    | none =>
      let c ← modifyGet (·.give outer none .none)
      modify (·.stop (.code (.seq c (.ret []))))
    finished N name count result)

/-- The entry that `m` makes of the code of the body `b`. What the check of it reports, an error or a
part that is not written yet, keeps the file from having a program. -/
def body (b : BodyId) (t : b.role.Tree) (m : W DraftEntry) (front : W Unit := pure ()) : M Unit :=
  modify fun { code := { tables, builtins, numbers, .. }, entries, because } =>
    match runBody v N b t { tables, builtins, numbers } front with
    | { code, reports, .. } =>
      let (e, code) := m code
      let why := (reports.filter (·.isError)).reverse.map fun d => (match d.issue with | .internal part => part | i => i.code, b.owner)
      { code, entries := entries.push e, because := because ++ why }

/-! ## Functions and initial values -/

/-- The type of `self` in the code of the class `c`, as its entries take it. -/
def selfOf (c : DeclId) : Ty := Rows.receiver N (.cls (.script c) [])

/-- The default of the parameter `i` of the function `d`, as an entry that borrows the parameters
before it. -/
def given (c d : DeclId) (e : Decl) (s : Rows.Sig) (i : Nat) (t : Syntax.Expr) : M Unit := do
  let recv := if e.static then none else some (selfOf N c)
  let some r := (s.req ++ s.opt)[i]? | without "a type with an error" d
  let before := (s.req ++ s.opt).take i
  let _ ← write (Rows.contract d (.part (.num `given i)) recv { req := before, result := r } N)
  body v N ⟨d, .default i⟩ t (finished N (N.row (Rows.key (.num `given i) d)) (1 + recv.toList.length + i) r)

/-- The entry of a function of which some arguments can be left out: it takes all as one value, whose
tag says how many there are (§8.2.1 point 3). Each arm goes to the first default that is missing, each
default to the next one, and the last to the body, so every default stands there once. `e` is the entry
as if none could be left out, whose operand `args` is that value; its parameters are the variables
behind that.

What a way in takes stands in the place of `args`: its first parameter that has a holding. Before one
is there, that is an `Empty`, which the default that makes the first one replaces. -/
def unpacked (d : DeclId) (recv : Option Ty) (s : Rows.Sig) (args : EVar) (e : DraftEntry) : W DraftEntry := do
  let ts := s.req ++ s.opt
  let is ← N.ids ts
  modify fun w => { w with
    frames := [], holes := #[], last := none, leads := {}, spent := {}, loans := #[], around := []
    labels := e.labels ++ (List.range s.opt.length).toArray.map (s!"given_{·}") |>.push "body" }
  let T := (← get).tables
  let at_ (i : Nat) : TyId := is.getD i 0
  let label (n : Nat) : CoreE.Label := .ofNat (e.labels.size + (n - s.req.length))
  let first := (List.range ts.length).find? fun i => T.owns (at_ i)
  let holds (i : Nat) : CoreE.Hold := if first = some i then .at args else if T.owns (at_ i) then .append else .none
  -- With `n` arguments given: the `Empty` where one of them would have the place of `args`.
  let waits (n : Nat) : W (Option TyId) := match first with
    | some f => if n ≤ f then some <$> modifyGet (·.emptyPlus (at_ f)) else pure none
    | none => pure none
  let chosen (n : Nat) (xs : List Code) : W Code := do
    let more ← (← waits n).toList.mapM fun t => pure (Code.op (.empty t) [] .none)
    return .jump (label n) (xs ++ more)
  let mut defs := []
  for k in List.range s.opt.length do
    let n := s.req.length + k
    let outer ← modifyGet (·.start)
    let xs ← (ts.take n).mapM (operand N "x")
    let vs : List EVar := xs.filterMap fun x => match x.2.x.atom with | .var y => some y | _ => none
    let mut params : List JParam := vs.zipIdx.map fun (x, i) => (x, at_ i, holds i)
    let empty ← (← waits n).mapM fun t => do return (← modifyGet (·.fresh "none" t), t)
    if let some (x, t) := empty then params := params ++ [(x, t, .at args)]
    let sig : Rows.Sig := { req := ts.take n, result := ts.getD n .void }
    let some ys := Vals.of (xs.map some) sig.req | continue
    let way : Rows.Way := .part (.num `given n)
    let y : Val sig.result ← match recv with
      | none => (Rows.call d way none sig sig.req N).run N ys .none
      | some R => (Rows.call d way (some R) sig sig.req N).run N (.cons (.ofVar R 1 (← N.id R)) ys) .none
    let y ← match empty with
      | some (x, _) => if first = some n then (·.atom) <$> modifyGet (·.var_ "x" (at_ n) (.replace x (.atom y.x.atom))) else pure y.x.atom
      | none => pure y.x.atom
    let still := match empty with | some (x, _) => if first = some n then [] else [Code.atom (.var x)] | none => []
    let c ← modifyGet (·.close outer (.jump (label (n + 1)) (vs.map (.atom ∘ .var) ++ [.atom y] ++ still)))
    defs := defs ++ [(label n, params, c)]
  let arms ← (List.range (s.opt.length + 1)).mapM fun k => do
    let n := s.req.length + k
    let xs ← (List.range n).mapM fun i => modifyGet (·.fresh "x" (at_ i))
    return (s!"A{n}", xs, ← chosen n (xs.map (.atom ∘ .var)))
  let body := (label ts.length, (List.range ts.length).map fun i => (args + 1 + .ofNat i, at_ i, holds i), e.body)
  modifyGet fun w =>
    ({ e with params := e.params.take (2 + recv.toList.length), body := .join (body :: defs.reverse) (.case (.atom (.var args)) arms)
              vars := w.vars.mapIdx fun i n => s!"{n}_{i}", labels := w.labels }, w)

/-- The function `d` of the class `c`. -/
def function (c d : DeclId) (e : Decl) (t : Syntax.Block) : M Unit := do
  let some s := sig? v d e | without "a type with an error" d
  if e.async then return ← without "async" d
  if s.rest.isSome then return ← without "any number of arguments" d
  if !isPlain v d then return ← without "type parameters" d
  let recv := if e.static then none else some (selfOf N c)
  let _ ← write (Rows.contract d .entry recv s N)
  let name := N.row (Rows.key `func d)
  let count := 1 + recv.toList.length + s.req.length
  if !s.packs then return ← body v N ⟨d, .func⟩ t (finished N name count s.result)
  body v N ⟨d, .func⟩ t (do unpacked N d recv s (.ofNat (1 + recv.toList.length)) (← finished N name (count + 1) s.result)) do
    let _ ← modifyGet (·.fresh "args" (← Packed.of N s.req s.opt s.rest).sum)

/-- The initial value of a variable or a constant of `c`, as an entry that gives it. -/
def initial (c d : DeclId) (t : Syntax.Expr) : M Unit := do
  let some r := type? v d .value | without "a type with an error" d
  let recv := if hasSelf v d then some (selfOf N c) else none
  let _ ← write (Rows.contract d .default recv { req := [], result := r } N)
  body v N ⟨d, .init⟩ t (finished N (N.row (Rows.key `default d)) (1 + recv.toList.length) r)

/-- The value that the variable `d` begins with: what its declaration says, or the default of its
type. None if it stays empty. -/
def begun (d : DeclId) (e : Decl) (self : Option Any) : W (Option Any) := do
  let some t := v.item (.type d .value) | return none
  if e.init then
    let s : Rows.Sig := { req := [], result := t.ty }
    match if hasSelf v d then self else none with
    | some on => return some (Place.whole (← (Rows.call d .default (some on.1) s [] N).run N (.cons on.2 .nil) .none))
    | none => return some (Place.whole (← (Rows.call d .default none s [] N).run N .nil .none))
  else if (((hasDefault [] t).run v ({} : St)).1.toOption).getD false then return some (Place.whole (← (Library.value_default N t.ty).run N .nil .none))
  else return none

/-! ## What a class has beside its functions (§5.1.1, §5.1.2, §5.2.2) -/

/-- `m` in a scope of its own: what is left of it goes before anything behind it runs (§4.3.1). -/
def alone (m : W Unit) : W Unit := do
  let outer ← modifyGet (·.start)
  m
  modify (·.done outer .none)

def isMarked (e : Decl) (name : String) : Bool := e.annotations.contains (v.fact (.name name))

/-- Its variables get their first values, in the order of the source: all but those with `@late`, which
stay empty, and those with `@onready`, which wait for the node (§5.1.1). -/
def fields (c : DeclId) : M Unit := do
  let _ ← write (Rows.contract c (.part `fields) (some (selfOf N c)) { req := [], result := .void } N)
  let C : Ty := .cls (.script c) []
  made N (N.row (Rows.key `fields c)) [("self", selfOf N c)] .void fun xs => do
    let some self := xs.head? | return none
    for (x, e) in members v c do
      if e.kind == .var && !e.static && !isMarked v e "late" && !isMarked v e "onready" then alone do
        if let some ⟨t, val⟩ ← begun v N x e (some self) then Rows.write N x c C self (t := t) val .none
    return none

/-- The storage of its variables. The host lays an object out by these rows and keeps the values of a
scene in them, so a variable has its row also where no code uses it. -/
def storages (c : DeclId) : M Unit := do
  for (x, e) in members v c do
    if e.kind == .var then
      if let some t := type? v x .value then
        let _ ← write (Family.id N (if e.static then Rows.static x t else Rows.member x c (.cls (.script c) []) t))

/-- What its variables with `@onready` and those of the classes above get, from the topmost class on, for
the host to run once before the node is ready (§5.1.1 point 2). -/
def ready (c : DeclId) : M Unit := do
  let up := (chain v c).reverse.map fun k => (k, (members v k).filter fun (_, e) => e.kind == .var && !e.static && isMarked v e "onready")
  if up.all (·.2.isEmpty) then return
  let C : Ty := .cls (.script c) []
  let _ ← write (Rows.contract c .ready (some C) { req := [], result := .void } N)
  made N (N.row (Rows.key `ready c)) [("self", C)] .void fun xs => do
    let some self := xs.head? | return none
    for (k, vars) in up do
      let K : Ty := .cls (.script k) []
      let on ← Rows.asReceiver N K true .none self
      for (x, e) in vars do alone do
        if let some ⟨t, val⟩ ← begun v N x e (some ⟨_, on⟩) then Rows.write N x k K ⟨_, on⟩ (t := t) val .none
    return none

/-- Its constants and static variables get their values, and then `_static_init` runs. -/
def start (c : DeclId) : M Unit := do
  let _ ← write (Rows.contract c (.part `start) none { req := [], result := .void } N)
  made N (N.row (Rows.key `start c)) [] .void fun _ => do
    for (x, e) in members v c do
      if isStored v x e || (e.kind == .var && e.static && !isMarked v e "late") then alone do
        if let some val ← begun v N x e none then
          let ⟨t, val⟩ ← if e.kind == .const then Rows.frozen N .none val else pure val
          Rows.writeStatic N x (t := t) val .none
    for (d, e) in members v c do
      if e.kind == .func && e.name == some Front.Word._static_init then
        let _ ← (Rows.call d .entry none { req := [], result := .void } [] N).run N .nil .none
    return none

/-- The nearest `_init` of the class `c`. -/
def init? (c : DeclId) : Option (DeclId × DeclId × Decl) :=
  (chain v c).findSome? fun k => (members v k).findSome? fun (d, e) =>
    if e.kind == .func && e.name == some Front.Word._init then some (k, d, e) else none

/-- What makes `self`, an object of the class `c`, an instance: the first values from the topmost class
on, and then the nearest `_init`, on `args`. `ran` says whether other code has run since the script was put
on the object: that can take it off again. If some of them can be left out, they stand in the variable
`packed`; without one, all that can are. -/
def begin_ (c : DeclId) (self : Any) (init : Option (DeclId × DeclId × Rows.Sig)) (args : List Any) (ran : Bool) (packed : Option EVar := none) : W Unit := do
  let mut ran := ran
  for k in (chain v c).reverse do
    let on ← Rows.asReceiver N (.cls (.script k) []) true .none self
    if ran then Call.lives N k (.cls (.script k) []) ⟨_, on⟩ .none
    ran := ran || (members v k).any fun (_, x) => x.kind == .var && !x.static
    let _ ← (Rows.call k (.part `fields) (some (selfOf N k)) { req := [], result := .void } [] N).run N (.cons on .nil) .none
  if let some (k, d, s) := init then
    let on ← Rows.asReceiver N (.cls (.script k) []) true .none self
    if ran then Call.lives N k (.cls (.script k) []) ⟨_, on⟩ .none
    let ts := (s.req ++ s.opt).take args.length
    if let some vs := Vals.of (args.map some) ts then
      let row := Rows.call d .entry (some (selfOf N k)) { s with result := .void } ts N
      let row := match packed with | some x => { row with pack := some fun _ es => pure (es ++ [Code.atom (.var x)]) } | none => row
      let _ ← row.run N (.cons on vs) .none

/-- `C.new(...)` up to the names in its arguments, and the way in for the host, which has an object
already: a scene or `set_script`. It has no arguments to give, so a class whose `_init` needs some has
none (§5.1.2 point 2). -/
def create (c : DeclId) : M Unit := do
  let C : Ty := .cls (.script c) []
  let init := init? v c
  let sig := init.bind fun (_, d, e) => sig? v d e
  if init.isSome && sig.isNone then return ← without "a type with an error" c
  let init := do let (k, d, _) ← init; return (k, d, ← sig)
  let s : Rows.Sig := sig.getD { req := [], result := .void }
  let starts : W Unit := do if needsStart v c then let _ ← (Rows.ensure C N).run N .nil .none
  if s.req.isEmpty then
    let _ ← write (Rows.contract c .attach (some C) { req := [], result := .void } N)
    made N (N.row (Rows.key `attach c)) [("self", C)] .void fun xs => do
      let some self := xs.head? | return none
      starts
      begin_ v N c self init [] (needsStart v c)
      return none
  let _ ← write (Rows.contract c .create none { s with result := C } N)
  let sum : W Unit := do if s.packs then let _ ← modifyGet (·.fresh "args" (← Packed.of N s.req s.opt s.rest).sum)
  made N (N.row (Rows.key `new c)) (if s.packs then [] else s.req.map ("x", ·)) C (args := sum) fun xs => do
    starts
    let self : Any := ⟨C, ← (Rows.instance_ C N).run N .nil .none⟩
    begin_ v N c self init xs false (if s.packs then some 1 else none)
    return some self

/-! ## What the host enters by name (§6.3) -/

/-- The function is one of the engine's that the class overrides, or is published by an annotation,
where it stands or above (§6.3.1). `_init` has `attach`. -/
def isEntered (c : DeclId) (e : Decl) : Bool :=
  let published (x : Decl) : Bool := ["reflect", "rpc"].any fun a => x.annotations.contains (v.fact (.name a))
  e.kind == .func && !e.static && e.name != some Front.Word._init && ((chain v c).any (fun k => (members v k).any fun (_, x) => x.kind == .func && x.name == e.name && published x) || match Project.native v (.script c), e.name with
    | some n, some x => match v.fact (.hostMember (.cls n) x) with
      | some (_, .method f) => f.virtual && !f.static
      | _ => false
    | _, _ => false)

def entered (c d : DeclId) (e : Decl) : M Unit := do
  let some all := sig? v d e | without "a type with an error" d
  -- The engine gives as many as it has itself, and what a class adds has a default (§6.3.1).
  let given := match (Project.native v (.script c)).bind fun n => e.name.bind fun x => v.fact (.hostMember (.cls n) x) with
    | some (_, .method f) => f.params.length
    | _ => all.req.length
  -- What an async function is entered by is said where it is written.
  if e.async then return
  if all.packs && given != all.req.length then return ← without "defaults for the host" d
  let s : Rows.Sig := { req := all.req, result := all.result }
  let C : Ty := .cls (.script c) []
  let _ ← write (Rows.contract d .host (some C) s N)
  made N (N.row (Rows.key `host d)) (("self", C) :: s.req.map ("x", ·)) s.result fun xs => do
    let self :: args := xs | return none
    let on ← Rows.asReceiver N C true .none self
    let some vs := Vals.of (args.map some) s.req | return none
    let r ← (Rows.call d .entry (some (selfOf N c)) all s.req N).run N (.cons on vs) .none
    return if s.result = .void then none else some ⟨all.result, r⟩

/-! ## What stands in a slot -/

/-- The entries that the class `c` puts into the slots of the classes and interfaces above it, as far
as the program calls through them. -/
def impls (c : DeclId) (T : Emit.Tables) : List Impl :=
  let up := chain v c
  let ifaces := (up.flatMap fun k => (v.item (.cls k)).says.implements.map (·.iface)).eraseDups
  let mine := up.flatMap fun k => (members v k).filter fun (_, e) => e.kind == .func && !e.static && e.body
  (up ++ ifaces).flatMap fun k => (members v k).filterMap fun (m, e) =>
    if e.kind != .func || e.static then none else
      let slot := Rows.key `call m
      if !T.contracts.ids.contains ⟨slot, #[]⟩ then none else
        (mine.find? fun (_, x) => x.name == e.name).map fun (d, _) =>
          { owner := N.decl c, key := N.row slot, entry := N.row (Rows.key `func d) }

/-! ## The lines of Σ -/

def parts (N : Names) (ts : List View) (names : List String) : W TyId := do
  let is ← N.ids (ts.map TyN.ty)
  modifyGet fun w => let (i, tables) := w.tables.type (.record (names.zip is).toArray) {}; (i, { w with tables })

/-- The names of the fields of a struct or a case. -/
def fieldNames (d : DeclId) : List String := (members v d).filterMap fun (_, e) => if e.kind == .field then e.name.map N.field else none

def hostBase (c : ClassRef) : Option ClassRef := (v.fact (.hostClass c)).bind (·.base)

/-- The line of a type that the program names, and what else that names. -/
def line (t : Ty) : W (Option TypeDecl × List Ty) := do
  match t with
  | .cls c@(.engine _) _ =>
    let base := hostBase v c
    return (some (.cls (N.host c) (base.map N.host) #[] false #[] #[]), (base.map fun b => (.cls b [] : Ty)).toList)
  | .cls c@(.script d) _ =>
    let up := (v.item (.cls d)).says
    let ifaces ← N.ids (up.implements.map IfaceApp.ty)
    return (some (.cls (N.host c) (some (N.host up.base.cls)) #[] true #[] ifaces.toArray), up.base.ty :: up.implements.map IfaceApp.ty)
  | .iface d _ =>
    let up := (v.item (.iface d)).says.parents
    let parents ← N.ids (up.map IfaceApp.ty)
    return (some (.iface (N.decl d) #[] parents.toArray), up.map IfaceApp.ty)
  | .struct_ d _ =>
    let ts := ((N.parts t.unnamed).map (·.2)).headD []
    return (some (.data (N.decl d) #[] (← parts N ts (fieldNames v N d))), ts.map TyN.ty)
  | .enum_ (.script d) _ =>
    if (v.decl? d).any (·.payload) then
      let arms := N.parts t.unnamed
      let cases := (members v d).filter fun (_, e) => e.kind == .case
      let arms ← (arms.zip cases).mapM fun ((tag, ts), (k, _)) => do
        let is ← N.ids (ts.map TyN.ty)
        return (tag, ((fieldNames v N k).zip is).toArray)
      let i ← modifyGet fun w => let (i, tables) := w.tables.type (.sum arms.toArray) {}; (i, { w with tables })
      return (some (.data (N.enum d) #[] i), (N.parts t.unnamed).flatMap fun (_, ts) => ts.map TyN.ty)
    else
      let cases := (members v d).filterMap fun (k, e) => match e.kind, e.name, v.item (.const k) with
        | .case, some x, .value (.int n) => some (N.field x, n)
        | _, _, _ => none
      let first := cases.foldl (init := []) fun got (x, n) => if got.any (·.2 == n) then got else got ++ [(x, n)]
      return (some (.enum (N.enum d) false first.toArray), [])
  -- The one class of the engine that the language gives a type parameter (§6.6.3).
  | .packedScene t => return (some (.cls "PackedScene" (hostBase v (.engine Front.Word.PackedScene) |>.map N.host) #["N"] false #[] #[]),
      t :: ((hostBase v (.engine Front.Word.PackedScene)).map fun b => (.cls b [] : Ty)).toList)
  | _ => return (none, [])

/-- The lines of all types that `todo` names, down to the last. `fuel` is more than there are types. -/
def lines : (fuel : Nat) → (todo seen : List Ty) → List TypeDecl → W (List TypeDecl)
  | 0, _, _, ds => return ds
  | _, [], _, ds => return ds
  | fuel + 1, t :: todo, seen, ds => do
    if seen.contains t then lines fuel todo seen ds else
      let (d, more) ← line v N t
      lines fuel (more ++ todo) (t :: seen) (d.toList ++ ds)

end

/-- The types of the library that a program can name. -/
def library : W (List TypeDecl) := do
  let name (x : String) : W TyId := modifyGet fun w => let (i, tables) := w.tables.named x; (i, { w with tables })
  let result (n : String) : W TypeDecl := do
    let (t, e) := (← name "T", ← name "E")
    let i ← modifyGet fun w => let (i, tables) := w.tables.type (.sum #[("Ok", #[("", t)]), ("Err", #[("", e)])]) {}; (i, { w with tables })
    return .data n #["T", "E"] i
  let has := fun (n : String) (w : Emit.Writer) => w.tables.types.any fun | .named m _ => m == n | _ => false
  if has "Result" (← get) then return [← result "Result"] else return []

/-- The request that lets go of a value, for each type that has something to release. What has, the
writer has said of each type. -/
def drops (T : Emit.Tables) (p : CoreK.Program) : Array CoreK.Request :=
  let class_ (t : TyId) : Option String := if (p.kindOf t).isCls then p.nameOf t else none
  (Array.range p.types.size).filterMap fun i =>
    let t : TyId := .ofNat i
    -- One speaks for a class with all its type arguments.
    let again := (class_ t).isSome && (List.range i).any fun j => T.owns (.ofNat j) && class_ (.ofNat j) == class_ t
    if !p.plainTy t || !T.owns t || again || p.requests.any (fun r => r.name == "value.drop" && r.targs == #[t]) then none else
      some { name := "value.drop", targs := #[t], params := #[t], take := #[0], borrows := #[], yields := true, releases := true
             replies := #[{ tag := "done", payload := #[] }] }

/-! ## The program -/

variable (v : DeclView) (N : Names)

def ofClass (bodies : List ((b : BodyId) × b.role.Tree)) (c : DeclId) (e : Decl) : M Unit := do
  if !isPlain v c then return ← without "type parameters" c
  for ⟨b, t⟩ in bodies do
    if let some x := v.decl? b.owner then
      if x.parent == some c then match b, t with
        | ⟨d, .func⟩, t =>
          function v N c d x t
          if isEntered v c x then entered v N c d x
        | ⟨d, .init⟩, t => if x.kind == .var || isStored v d x then initial v N c d t
        | ⟨d, .default i⟩, t => match sig? v d x with
          | some s => given v N c d x s i t
          | none => without "a type with an error" d
        -- What it says is no code: the editor and the host take it from the declaration.
        | ⟨_, .annotation _⟩, _ => pure ()
        | ⟨d, .getter⟩, _ | ⟨d, .setter⟩, _ => without "accessors" d
  storages v N c
  fields v N c
  if hasStart v c then start v N c
  if !isMarked v e "abstract" then ready v N c
  if !isMarked v e "abstract" then create v N c

/-- The program of a file. Or what keeps it from having one, for whoever works on the compiler: an error,
or something that no part writes yet, each with the declaration that it is in. -/
def program (f : Front.FileInput) : Except (List (String × DeclId)) CoreE.EProgram :=
  let classes := (f.heads.map (·.1)).filterMap fun d => (v.decl? d).bind fun e => if e.kind == .cls then some (d, e) else none
  let ((), m) := (show M Unit from do
    for (d, e) in classes do ofClass v N f.bodies d e
    -- What an annotation says is no code, and neither are the numbers of an enum's cases.
    for ⟨b, _⟩ in f.bodies do
      match b.role, (v.decl? b.owner).bind fun x => x.parent.bind v.decl? with
      | .annotation _, _ | _, some { kind := .cls, .. } | _, some { kind := .enum_, payload := false, .. } => pure ()
      | _, _ => without "code of a struct or an enum" b.owner).run {}
  -- Behind those of declarations, those that code makes function values of.
  let all := m.entries ++ m.code.tables.entries
  let act : W CoreE.EProgram := do
    let named := ((← get).numbers.toList.mergeSort fun a b => a.2 ≤ b.2).map (·.1)
    let decls ← lines v N 100000 named [] []
    let decls := ((← library) ++ decls).foldl (init := []) fun ds d => if ds.any (·.name == d.name) then ds else ds ++ [d]
    let _ ← Family.id N (.mk `rt.depth [] [] (.builtin .int) .read false [] [] none)
    let T := (← get).tables
    let entries := (all.toList.filterMap DraftEntry.entry?).toArray
    let sigma : Program :=
      { types := T.types, typeDecls := decls.toArray, prims := T.prims.rows, storages := T.storages.rows
        requests := T.requests.rows, contracts := T.contracts.rows, insts := T.insts.rows
        impls := (classes.flatMap fun (d, _) => impls v N d T).toArray
        callPres := [{ check := "depthOk", args := [.read "rt.depth" #[] []], fault := "CallDepth" }], entries := #[] }
    return { sigma := { sigma with requests := sigma.requests ++ drops T sigma }, entries }
  -- A class with type parameters needs a line that has them, and a description of each in its code.
  let generic := (m.code.numbers.toList.map (·.1)).flatMap fun t => match t with
    | .cls (.script d) _ | .struct_ d _ | .iface d _ | .enum_ (.script d) _ => if isPlain v d then [] else [("type parameters", d)]
    | _ => []
  -- Where a body has no report of its own, another call has said why.
  let gaps := (all.toList.flatMap (·.body.gaps)).map fun
    | .item i => ("an item that failed", i.owner)
    | .here p | .internal p => ("a gap", match p.piece with | .decl d => d | .body b => b.owner)
    | .syntax file => ("a gap of the syntax", ⟨file, 0⟩)
  let why := m.because ++ generic
  if !why.isEmpty then .error why else if !gaps.isEmpty then .error gaps else .ok (act m.code).1

end Check.Unit
