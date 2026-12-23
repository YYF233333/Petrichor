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
open Front (DeclView Decl DeclKind BodyId ParamDecl)

/-- What has been written so far. Of the writer only the tables count between two entries. -/
structure Making where
  code    : Emit.Writer := {}
  entries : Array DraftEntry := #[]
  because : List Reason := []

abbrev M := StateM Making

section
variable (v : DeclView) (N : Names)

/-! ## The declarations -/

/-- `d` cannot be written yet. -/
def without (d : DeclId) : M Unit := modify fun m => { m with because := m.because ++ [.internal (declPlace v d)] }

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
    let body := Emit.finish w.leads (Emit.wrap w.holes w.holes.size w.frames ((w.last.map Emit.Last.whole).getD (.ret [])))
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

/-- An entry that no body of the source is: `m` writes it, on operands of these types. -/
def made (name : String) (ts : List (String × Ty)) (result : Ty) (m : List Any → W (Option Any)) : M Unit := do
  push (← write do
    begins
    let xs ← ts.mapM fun (x, t) => operand N x t
    let outer ← modifyGet (·.start)
    match ← m xs with
    | some ⟨t, x⟩ =>
      let b : Block t ← x.out outer .none
      modify (·.stop (.code (.ret [b.code])))
    | none =>
      let c ← modifyGet (·.give outer none .none)
      modify (·.stop (.code (.seq c (.ret []))))
    finished N name (ts.length + 1) result)

/-- The body `b` of the declaration `d` as the entry `name`. `count` is the number of its operands. -/
def ofBody (b : BodyId) (t : b.role.Tree) (name : String) (count : Nat) (result : Ty) : M Unit := do
  push (← modifyGet fun s =>
    let { code := { tables, builtins, numbers, .. }, entries, because } := s
    let code := (runBody v N b t { tables, builtins, numbers }).code
    let (e, code) := finished N name count result code
    (e, { code, entries, because }))

/-! ## Functions and initial values -/

/-- The type of `self` in the code of the class `c`, as its entries take it. -/
def selfOf (c : DeclId) : Ty := Rows.receiver N (.cls (.script c) [])

/-- The function `d` of the class `c`. -/
def function (c d : DeclId) (e : Decl) (t : Syntax.Block) : M Unit := do
  let some s := sig? v d e | without v d
  if e.async || s.packs || !isPlain v d then return ← without v d
  let recv := if e.static then none else some (selfOf N c)
  let _ ← write (Rows.contract d .entry recv s N)
  ofBody v N ⟨d, .func⟩ t (N.row (Rows.key `func d)) (1 + recv.toList.length + s.req.length) s.result

/-- The initial value of a variable or a constant of `c`, as an entry that gives it. -/
def initial (c d : DeclId) (t : Syntax.Expr) : M Unit := do
  let some r := type? v d .value | without v d
  let recv := if hasSelf v d then some (selfOf N c) else none
  let _ ← write (Rows.contract d .default recv { req := [], result := r } N)
  ofBody v N ⟨d, .init⟩ t (N.row (Rows.key `default d)) (1 + recv.toList.length) r

/-- The value that the variable `d` begins with: what its declaration says, or the default of its
type. None if it stays empty. -/
def begun (d : DeclId) (e : Decl) (self : Option Any) : W (Option Any) := do
  let some t := v.item (.type d .value) | return none
  if e.init then
    let s : Rows.Sig := { req := [], result := t.ty }
    match if hasSelf v d then self else none with
    | some on => return some ⟨t.ty, ← (Rows.call d .default (some on.1) s [] N).run N (.cons on.2 .nil) .none⟩
    | none => return some ⟨t.ty, ← (Rows.call d .default none s [] N).run N .nil .none⟩
  else if (((hasDefault [] t).run v ({} : St)).1.toOption).getD false then return some ⟨t.ty, ← (Library.value_default N t.ty).run N .nil .none⟩
  else return none

/-! ## What a class has beside its functions (§5.1.1, §5.1.2, §5.2.2) -/

/-- Its variables get their first values, in the order of the source. -/
def fields (c : DeclId) (e : Decl) : M Unit := do
  let _ ← write (Rows.contract c (.part `fields) (some (selfOf N c)) { req := [], result := .void } N)
  let C : Ty := .cls (.script c) []
  made N (N.row (Rows.key `fields c)) [("self", selfOf N c)] .void fun xs => do
    let some self := xs.head? | return none
    for (x, e) in members v c do
      if e.kind == .var && !e.static then
        if let some ⟨t, val⟩ ← begun v N x e (some self) then Rows.write N x c C self (t := t) val .none
    return none
where
  _unused := e

/-- Its constants and static variables get their values, and then `_static_init` runs. -/
def start (c : DeclId) : M Unit := do
  let _ ← write (Rows.contract c (.part `start) none { req := [], result := .void } N)
  made N (N.row (Rows.key `start c)) [] .void fun _ => do
    for (x, e) in members v c do
      if isStored v x e || (e.kind == .var && e.static) then
        if let some ⟨t, val⟩ ← begun v N x e none then Rows.writeStatic N x (t := t) val .none
    for (d, e) in members v c do
      if e.kind == .func && e.name == some Front.Word._static_init then
        let _ ← (Rows.call d .entry none { req := [], result := .void } [] N).run N .nil .none
    return none

/-- The nearest `_init` of the class `c`. -/
def init? (c : DeclId) : Option (DeclId × DeclId × Decl) :=
  (chain v c).findSome? fun k => (members v k).findSome? fun (d, e) =>
    if e.kind == .func && e.name == some Front.Word._init then some (k, d, e) else none

/-- `C.new(...)` up to the names in its arguments. -/
def create (c : DeclId) : M Unit := do
  let C : Ty := .cls (.script c) []
  let init := init? v c
  let some s := (match init with | some (_, d, e) => sig? v d e | none => some { req := [], result := .void }) | without v c
  if s.packs then return ← without v c
  let _ ← write (Rows.contract c .create none { s with result := C } N)
  made N (N.row (Rows.key `new c)) (s.req.map ("x", ·)) C fun xs => do
    if needsStart v c then let _ ← (Rows.ensure C N).run N .nil .none
    let made ← (Rows.instance_ C N).run N .nil .none
    let self : Any := ⟨C, made⟩
    for k in (chain v c).reverse do
      let on ← Rows.asReceiver N (.cls (.script k) []) true .none self
      let _ ← (Rows.call k (.part `fields) (some (selfOf N k)) { req := [], result := .void } [] N).run N (.cons on .nil) .none
    if let some (k, d, _) := init then
      let on ← Rows.asReceiver N (.cls (.script k) []) true .none self
      if let some vs := Vals.of (xs.map some) s.req then
        let _ ← (Rows.call d .entry (some (selfOf N k)) { s with result := .void } s.req N).run N (.cons on vs) .none
    return some self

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
  | .packedScene t => return (none, [.cls (.engine Front.Word.PackedScene) [], t])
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

/-- The request that lets go of a value, for each type that has something to release. -/
def drops (p : CoreK.Program) : Array CoreK.Request :=
  (Array.range p.types.size).filterMap fun i =>
    let t : TyId := .ofNat i
    if !p.plainTy t || !p.owns t || p.requests.any (fun r => r.name == "value.drop" && r.targs == #[t]) then none else
      some { name := "value.drop", targs := #[t], params := #[t], take := #[0], borrows := #[], yields := true, releases := true
             replies := #[{ tag := "done", payload := #[] }] }

/-! ## The program -/

variable (v : DeclView) (N : Names)

def ofClass (bodies : List ((b : BodyId) × b.role.Tree)) (c : DeclId) (e : Decl) : M Unit := do
  if !isPlain v c then return ← without v c
  for ⟨b, t⟩ in bodies do
    if let some x := v.decl? b.owner then
      if x.parent == some c then match b, t with
        | ⟨d, .func⟩, t => function v N c d x t
        | ⟨d, .init⟩, t => if x.kind == .var || isStored v d x then initial v N c d t
        | ⟨d, .annotation _⟩, _ => if x.kind matches .var | .func then pure () else without v d
        | ⟨d, _⟩, _ => without v d
  fields v N c e
  if hasStart v c then start v N c
  if !e.annotations.contains (v.fact (.name "abstract")) then create v N c

/-- The program of a file, or why there is none. -/
def program (f : Front.FileInput) : Except (List Reason) CoreE.EProgram :=
  let classes := (f.heads.map (·.1)).filterMap fun d => (v.decl? d).bind fun e => if e.kind == .cls then some (d, e) else none
  let ((), m) := (classes.forM fun (d, e) => ofClass v N f.bodies d e : M Unit).run {}
  let act : W CoreE.EProgram := do
    let named := ((← get).numbers.toList.mergeSort fun a b => a.2 ≤ b.2).map (·.1)
    let decls ← lines v N 100000 named [] []
    let decls := (← library) ++ decls
    let _ ← Family.id N (.mk `rt.depth [] [] (.builtin .int) .read false [] [] none)
    let T := (← get).tables
    let entries := (m.entries.toList.filterMap DraftEntry.entry?).toArray
    let sigma : Program :=
      { types := T.types, typeDecls := decls.toArray, prims := T.prims.rows, storages := T.storages.rows
        requests := T.requests.rows, contracts := T.contracts.rows, insts := T.insts.rows
        impls := (classes.flatMap fun (d, _) => impls v N d T).toArray
        callPres := [{ check := "depthOk", args := [.read "rt.depth" #[] []], fault := "CallDepth" }], entries := #[] }
    return { sigma := { sigma with requests := sigma.requests ++ drops sigma }, entries }
  -- A class with type parameters needs a line that has them, and a description of each in its code.
  let generic := (m.code.numbers.toList.map (·.1)).flatMap fun t => match t with
    | .cls (.script d) _ | .struct_ d _ | .iface d _ | .enum_ (.script d) _ => if isPlain v d then [] else [Reason.internal (declPlace v d)]
    | _ => []
  let gaps := m.entries.toList.flatMap (·.body.gaps) ++ generic
  if !(m.because ++ gaps).isEmpty then .error (m.because ++ gaps) else .ok (act m.code).1

end Check.Unit
