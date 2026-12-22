import Front.TreeDecode
import Front.Check.Names
import Front.Check.Fit
import CoreE.Text

/-!
A slice of the checker, to measure it: what `python tests/front/speed/gen.py` writes goes
through the C++ parser, `Syntax.readRoot`, and then the real state, lookup of names,
writer and rows of Σ, for `int`, `float` and `String`, members, calls, conversions, locals
and `if`. The parts of the checker replace it as they come.

    python tests/front/speed/gen.py build/speed
    (trees of build/speed/*.pet by the C++ encoder, each its length and its bytes)
    cd lean && lake exe front-speed ../build/speed.trees [show]

For each tree: its nodes, the nanoseconds a node (the least of forty rounds) of decoding,
of checking with the code written, and of closing the code; the allocations a node; the
errors reported; and whether the code keeps `Check.Fit`. `show` prints it. Compare only
what ran on the same machine at the same time.
-/

namespace Check
open Types CoreK Out Syntax SyntaxKinds
open Front (DeclView Item)

/-! ## Rows and conversions -/

def reqRow {ps : List Ty} {r : Ty} (key : Emit.RowKey) (name : Unit → String) (lent : List Nat) (fails : Bool) : Row ps r where
  lent
  op ps r := fun w => match w.tables.requests.ids[key]? with
  | some i => (.ask i, w)
  | none =>
    let (ps, w) := ps w
    let (fault, t) := w.tables.named "Fault"
    let (i, requests) := t.requests.get key fun _ =>
      { name := name (), params := ps.toArray, take := ((List.range ps.length).filter fun i => !lent.contains i && t.owns (ps.getD i 0)).toArray.map .ofNat
        borrows := lent.toArray.map .ofNat, yields := fails
        replies := #[{ tag := "done", payload := #[r] }] ++ if fails then #[{ tag := "failed", payload := #[fault], kind := .fault }] else #[] }
    (.ask i, { w with tables := { t with requests } })

def primRow {ps : List Ty} {r : Ty} (name : Lean.Name) : Row ps r where
  lent := List.range ps.length
  op ps r := fun w => match w.tables.prims.ids[(⟨name, #[]⟩ : Emit.RowKey)]? with
  | some i => (.row i, w)
  | none =>
    let (ps, w) := ps w
    let (i, prims) := w.tables.prims.get ⟨name, #[]⟩ fun _ => { name := name.toString, params := ps.toArray, result := r }
    (.row i, { w with tables := { w.tables with prims } })

def coreRow {ps : List Ty} {r : Ty} (p : Prim) : Row ps r := { op := fun _ _ => pure (.prim p), lent := [0, 1] }

inductive How : Ty → Ty → Type where
  | same {t : Ty} : How t t
  | row {s t : Ty} (r : Row [s] t) : How s t

def How.run (N : Names) (loc : CoreK.Loc) : {s t : Ty} → How s t → Val s → W (Val t)
  | _, _, .same, v => pure v
  | _, _, .row r, v => r.run N (.cons v .nil) loc

def how (s t : Ty) : Option (How s t) :=
  if e : s = t then some (e ▸ .same)
  else match s, t with
    | .builtin .int, .builtin .float => some (.row (primRow `floatOfInt))
    | .cls .., .cls .. => some (.row { op := fun _ r => pure (.view r) })
    | _, _ => none

inductive Hows : List Ty → List Ty → Type where
  | nil : Hows [] []
  | cons {s t : Ty} {ss ts : List Ty} (h : How s t) (hs : Hows ss ts) : Hows (s :: ss) (t :: ts)

def Hows.run (N : Names) (loc : CoreK.Loc) : {ss ts : List Ty} → Hows ss ts → Vals ss → W (Vals ts)
  | _, _, .nil, .nil => pure .nil
  | _, _, .cons h hs, .cons v vs => do return .cons (← h.run N loc v) (← hs.run N loc vs)

/-! ## The context, and locals -/

structure Cx where
  N    : Names
  site : Site
  decl : String
  self : Emit.Val
  ctx  : Emit.Val

@[inline] def Cx.at_ (c : Cx) (n : UInt32) : Place := ⟨c.site.piece, .node n⟩
@[inline] def Cx.loc (c : Cx) (n : UInt32) : CoreK.Loc := .code c.decl (some .func) (.node n)

/-- A local that has its value: the flow keeps what it is called now. -/
def readLocal (vals : Array (Option Any)) (x : LocalId) (t : View) : Option (Val t.ty) :=
  (vals.getD x none).bind fun ⟨_, v⟩ => v.checked t.ty

def St.declare (s : St) (name : NameId) (node : UInt32) (kind : LocalKind) (t : Known View) (v : Option Any) : St :=
  let x := s.locals.size
  { s with
    locals := s.locals.push ⟨{ name, kind, node }, t, .error (.syntax 0), .ok none⟩
    names := s.names.insert name (x :: s.names.getD name [])
    flow := { s.flow with now := s.flow.now.put x { empty := .ok v.isNone, held := .ok {}, var := 0 } default, vals := s.flow.vals.put x v none } }

def St.assignLocal (s : St) (x : LocalId) (v : Option Any) : St :=
  { s with flow := { s.flow with vals := s.flow.vals.put x v none } }

/-- What a name is: a local, or what `bare` finds. -/
def named (c : Cx) (n : UInt32) (x : NameId) : Judge St (LocalId ⊕ Thing) := do
  match ← look (.named x) with
  | some y => return .inl y
  | none => return .inr (← bare c.site n x)

/-- `Row.run` for two operands. -/
@[inline] def Row.run2 {a b r : Ty} (N : Names) (row : Row [a, b] r) (x : Val a) (y : Val b) (loc : CoreK.Loc) : W (Val r) := do
  let i ← N.id r
  let op ← row.op (N.ids [a, b]) i
  let x ← if row.lent.contains 0 then pure x.x else modifyGet (·.keep x.x loc row.moves)
  let y ← if row.lent.contains 1 then pure y.x else modifyGet (·.keep y.x loc row.moves)
  return .ofVar' r (← modifyGet (·.bind "t" i (.op op [.atom x.atom, .atom y.atom] loc)))

/-! ## Expressions -/

/-- What an operator does with two types (§3.5.1), as far as this slice goes. -/
structure Op2 (s t : Ty) where
  a : Ty
  b : Ty
  r : View
  left  : How s a
  right : How t b
  row   : Row [a, b] r.ty

def intTy : View := .builtin .int
def floatTy : View := .builtin .float
def boolTy : View := .builtin .bool
def strTy : View := .builtin .string

def arith (op : BinaryOp) (s t : Ty) : Option (Op2 s t) :=
  let int (p : Prim) (r : View) : Option (Op2 s t) := do
    return { a := .builtin .int, b := .builtin .int, r, left := ← how s _, right := ← how t _, row := coreRow p }
  let flt (p : Lean.Name) (r : View) : Option (Op2 s t) := do
    return { a := .builtin .float, b := .builtin .float, r, left := ← how s _, right := ← how t _, row := primRow p }
  let ints := s == .builtin .int && t == .builtin .int
  match op with
  | .add =>
    if ints then int .addInt intTy
    else if s == .builtin .string then do
      return { a := .builtin .string, b := .builtin .string, r := strTy, left := ← how s _, right := ← how t _, row := reqRow ⟨`text.concat, #[]⟩ (fun _ => "text.concat") [0, 1] false }
    else flt `addFloat floatTy
  | .subtract => if ints then int .subInt intTy else flt `subFloat floatTy
  | .multiply => if ints then int .mulInt intTy else flt `mulFloat floatTy
  | .less => if ints then int .ltInt boolTy else flt `ltFloat boolTy
  | .lessEqual => if ints then int .leInt boolTy else flt `leFloat boolTy
  | .equal => if ints then int .eqInt boolTy else flt `eqFloat boolTy
  | _ => none

/-- `a op b`, where the result so far is the value of the node `n` itself. -/
def binop (c : Cx) (n left right : UInt32) (op : BinaryOp) : Step :=
  Step.two n left right (α := fun s t r => { o : Op2 s.ty t.ty // o.r = r })
    (fun s t => match arith op s.ty t.ty with
      | some o => return ⟨o.r, o, rfl⟩
      | none => .refuse (.noOperator op s.ty t.ty) (c.at_ n))
    (fun _ _ _ ⟨o, h⟩ v w => do
      let l ← o.left.run c.N (c.loc n) v
      let r ← o.right.run c.N (c.loc n) w
      return h ▸ (← o.row.run2 c.N l r (c.loc n)))

def litType : Syntax.Literal → View
  | .int _ => intTy | .float _ => floatTy | .bool _ => boolTy | _ => strTy

def lit : CoreK.Lit → Emit.Val := fun l => { atom := .lit l, type := 0 }

def literal (c : Cx) (n : UInt32) (l : Syntax.Literal) : Step :=
  Step.leaf n (α := fun _ => Unit) (.pure ⟨litType l, ()⟩) fun t _ _ => do
    let k : CoreK.Lit := match l with
      | .int v => .int v | .float b => .float b | .bool b => .bool b | .string x => .str x | _ => .none
    return some (Val.lit t.ty k (← c.N.id t.ty))

/-- What the slice reads a name as. -/
inductive Read (t : View) where
  | local_ (x : LocalId)
  | member (d : DeclId)

/-- A member of `self`. A value with a holding is lent until the next step that can run
other code, so it is copied, as if such a step always followed. -/
def readMember (c : Cx) (n : UInt32) (d : DeclId) (t : Ty) : W (Val t) := do
  let i ← c.N.id t
  let ci := c.self.type
  let s ← modifyGet fun w =>
    let (s, storages) := w.tables.storages.get (.of `member d) fun _ =>
      { name := s!"member.{c.N.decl d}", locators := #[ci], content := i, access := .readWrite, shared := true, empty := some "SlotEmpty" }
    (s, { w with tables := { w.tables with storages } })
  let v ← modifyGet (·.bind "m" i (.op (.load s) [.atom c.self.atom] (c.loc n)))
  let v ← if c.N.held t then modifyGet (·.keep { v with own := false } (c.loc n) false) else pure v
  return Val.ofVar' t v

def name (c : Cx) (n : UInt32) (x : NameId) : Step :=
  Step.leaf n (α := Read)
    (do match ← named c n x with
      | .inl y => return ⟨← look (.declared y), .local_ y⟩
      | .inr (.decl d _) =>
        match ← .item (.type d .value) with
        | some t => return ⟨t, .member d⟩
        | none => .stop (.item (.type d .value))
      | .inr _ => .refuse .noValue (c.at_ n))
    fun t r vals => match r with
      | .local_ y => pure (readLocal vals y t)
      | .member d => some <$> readMember c n d t.ty

/-- Puts the first operand where `binop` looks for what there is so far. -/
def alias_ (n from_ : UInt32) : Step :=
  Step.node n [from_] (α := fun ts r => match ts with | [t] => PLift (t = r) | _ => Empty)
    (fun ts => match ts with | [t] => return ⟨t, ⟨rfl⟩⟩ | _ => .stop (.syntax 0))
    (fun ts _ a vs => match ts, a, vs with | [_], ⟨h⟩, .cons v .nil => return h ▸ v)

structure Fn where
  entry : DeclId
  ps    : List View
  ret   : View

def Fn.row (N : Names) (f : Fn) : Row (f.ps.map TyN.ty) f.ret.ty := reqRow (.of `call f.entry) (fun _ => N.decl f.entry) [] true

def converts (c : Cx) (n : UInt32) : (ts ps : List View) → Judge St (Hows (ts.map TyN.ty) (ps.map TyN.ty))
  | [], [] => pure .nil
  | t :: ts, p :: ps => do
    match how t.ty p.ty with
    | some h => return .cons h (← converts c n ts ps)
    | none => .refuse (.mismatch t.ty p.ty) (c.at_ n)
  | ts, ps => .refuse (.argCount ps.length (some ps.length) ts.length) (c.at_ n)

/-- `f(args)` for a method of the class. -/
def callNamed (c : Cx) (n fn : UInt32) (x : NameId) (args : List UInt32) : Step :=
  Step.node n args (α := fun ts r => (f : Fn) × { _h : Hows (ts.map TyN.ty) (f.ps.map TyN.ty) // f.ret = r })
    (fun ts => do
      match ← calledByName x with
      | some _ => .refuse .noValue (c.at_ n)
      | none =>
        match ← named c fn x with
        | .inr (.decl d _) =>
          let some sig ← sigOf d | .stop (.item (.type d .result))
          let f : Fn := { entry := d, ps := sig.1, ret := sig.2 }
          return ⟨f.ret, f, ← converts c n ts f.ps, rfl⟩
        | _ => .refuse .noValue (c.at_ n))
    (fun _ _ ⟨f, hs, h⟩ vs => do return h ▸ (← (f.row c.N).run c.N (← hs.run c.N (c.loc n) vs) (c.loc n)))
where
  sigOf (d : DeclId) : Judge St (Option (List View × View)) := do
    let some e ← decl? d | return none
    let mut ps := []
    for i in List.range e.params.length do
      match ← .item (.type d (.param i)) with
      | some t => ps := ps ++ [t]
      | none => return none
    match ← .item (.type d .result) with
    | some r => return some (ps, r)
    | none => return none

def _root_.Syntax.Expr.id : Expr → UInt32
  | .name l _ | .super l | .self l | .literal l _ | .getNode l _ | .array l _ | .dict l _ | .paren l _ | .lambda l .. | .postfix l ..
  | .binary l .. | .unary l .. | .await l _ | .cast l .. | .typeTest l .. | .ternary l .. | .type l _ | .hole l _ => l.id

mutual

def expr (c : Cx) : Expr → Step
  | .literal l v => literal c l.id v
  | .name l x => name c l.id x
  | .paren l e => (expr c e).seq (alias_ l.id e.id)
  | .binary l a rest => (expr c a).seq (chain c l.id a.id rest)
  | .postfix l (.name f x) [.call _ as] => (args c as).seq (callNamed c l.id f.id x (as.filterMap fun | .value e => some e.id | _ => none))
  | e => Step.leaf e.id (α := fun _ => Unit) (.refuse .noValue (c.at_ e.id)) fun _ _ _ => pure none

/-- An operator runs before the next operand is evaluated (§4.2). -/
def chain (c : Cx) (n left : UInt32) : List (BinaryOp × Expr) → Step
  | [] => .stay
  | (op, e) :: rest => ((expr c e).seq (binop c n left e.id op)).seq (chain c n n rest)

def args (c : Cx) : List Arg → Step
  | [] => .stay
  | .value e :: as => (expr c e).seq (args c as)
  | .named .. :: as => args c as

end

/-! ## Statements -/

@[inline] def openBlock (s : St) : Emit.Writer.Outer × St := s.emit (·.start)

/-- Ends a statement whose value is that of the node `n`. -/
def closeValue (c : Cx) (s : St) (o : Emit.Writer.Outer) (n : UInt32) : Option ((t : View) × Block t.ty) × St :=
  match h : s.types [n] with
  | .ok [t] => match s.vals [n] [t] h with
    | some (.cons v .nil) => let (b, s) := s.emit (v.give o (c.loc n)); (some ⟨t, b⟩, s)
    | none => (none, (s.emit (·.close o (.gap (.syntax 0) []))).2)
  | _ => (none, (s.emit (·.close o (.gap (.syntax 0) []))).2)

def text (v : DeclView) (x : NameId) : String := v.fact (.text x)

def atomOf (vals : Array (Option Any)) (x : Nat) : Option Atom := (vals.getD x none).map fun a => a.2.x.atom

mutual

def stmt (c : Cx) (v : DeclView) (st : Syntax.Stmt) (s : St) : St :=
  match st with
  | .var _ (some x) _ _ (some e) =>
    let (o, s) := openBlock s
    let s := (expr c e).run v s
    let (b, s) := closeValue c s o e.id
    match b with
    | some ⟨t, b⟩ =>
      let (y, s) := s.emit (b.var c.N (text v x.name))
      s.declare x.name e.id .var (.ok t) (some ⟨t.ty, y⟩)
    | none => s.declare x.name e.id .var (s.slot e.id).type none
  | .assign _ .equal (.name _ x) e =>
    let (o, s) := openBlock s
    let s := (expr c e).run v s
    match (s.names.getD x []).head? with
    | none => (closeValue c s o e.id).2
    | some y =>
      -- The value goes to the type of the variable.
      match (s.local y).type with
      | .error _ => (closeValue c s o e.id).2
      | .ok t =>
        let s := (Step.node e.id [e.id] (α := fun ts r => PLift (r = t) × Hows (ts.map TyN.ty) [t.ty])
          (fun ts => return ⟨t, ⟨rfl⟩, ← converts c e.id ts [t]⟩)
          (fun _ _ ⟨h, hs⟩ vs => do let .cons w .nil ← hs.run c.N (c.loc e.id) vs; return h.down ▸ w)).run v s
        let (b, s) := closeValue c s o e.id
        match b, readLocal s.flow.vals y t with
        | some ⟨t', b⟩, some old =>
          if h : t'.ty = t.ty then
            let (z, s) := s.emit (old.assign (text v x) (h ▸ b))
            s.assignLocal y (some ⟨t.ty, z⟩)
          else s
        | _, _ => s
  | .expr _ e =>
    let (o, s) := openBlock s
    let s := (expr c e).run v s
    (s.emit fun w => let (code, w) := w.close o (.values []); ((), w.push (.run code))).2
  | .return_ _ (some e) =>
    let (o, s) := openBlock s
    let s := (expr c e).run v s
    let (b, s) := closeValue c s o e.id
    match b with
    | some ⟨_, b⟩ => (s.emit fun w => ((), w.push (.run (.ret [b.code])))).2
    | none => { s with code := s.code.push (.run (.gap (.syntax 0) [])) }
  | .if_ _ (.mk _ cond body :: _) else_ =>
    let (o, s) := openBlock s
    let s := (expr c cond).run v s
    let (b, s) := closeValue c s o cond.id
    match b with
    | none => s
    | some ⟨_, b⟩ =>
      let flow := s.flow
      let names := s.names
      let (o, s) := openBlock s
      let s := suite c v body s
      let there := s.flow.vals
      let (yes, s) := s.emit fun w => (w.frames, { w with frames := [] })
      let s := { s with flow, names }
      let s := match else_ with | some (.mk _ body) => suite c v body s | none => s
      let here := s.flow.vals
      let (no, s) := s.emit fun w => (w.frames, { w with frames := [] })
      -- What either way has assigned gets one name again.
      let changed := (List.range flow.vals.size).filter fun x => atomOf there x != atomOf here x
      let (vals, s) := s.emit fun w =>
      let w := { w with frames := o.frames, floor := o.floor }
      let label := UInt32.ofNat w.labels.size
      let w := { w with labels := w.labels.push s!"after_{label}" }
      let (ps, xs, vals, w) := changed.foldr (init := ([], [], flow.vals, w)) fun x (ps, xs, vals, w) =>
        match flow.vals.getD x none with
        | some ⟨t, old⟩ =>
          let i := old.x.type
          let (p, w) := w.fresh "p" i
          let (z, w) := w.fresh "x" i
          let hold := match w.tables.owns i, old.x.atom with | true, .var y => CoreE.Hold.at y | _, _ => .none
          ((p, i, hold) :: ps, z :: xs, vals.put x (some ⟨t, Val.ofVar t z i⟩) none, w)
        | none => (ps, xs, vals, w)
      let jump (vals : Array (Option Any)) : Code := .jump label (changed.filterMap fun x => (atomOf vals x).map .atom)
      let e : Code := .join [(label, ps, .values (ps.map fun p => .atom (.var p.1)))]
        (.case b.code [("true", [], .scope s!"a_{label}" (Emit.fold yes (jump there))), ("false", [], .scope s!"b_{label}" (Emit.fold no (jump here)))])
      (vals, w.push (if xs.isEmpty then .run e else .bind xs e))
      { s with names, flow := { flow with vals } }
  | _ => { s with code := s.code.push (.run (.gap (.syntax 1) [])) }

def suite (c : Cx) (v : DeclView) (b : Part (List Syntax.Stmt)) (s : St) : St :=
  match b with
  | .present _ b => stmts c v b s
  | .missing _ => s

def stmts (c : Cx) (v : DeclView) (b : List Syntax.Stmt) (s : St) : St :=
  match b with
  | [] => s
  | a :: as => stmts c v as (stmt c v a s)

end

/-! ## The run -/

def nm (texts : Array String) : Names where
  host _ := "Object"
  decl d := if d.path == 0 then "script.Gen" else s!"script.Gen.{texts.getD d.path.toNat ""}"
  enum _ := "E"
  param _ := "T"
  builtin | .int => "int" | .bool => "bool" | .float => "float" | .string => "String" | _ => "Other"
  field _ := "x"
  held t := t matches .builtin .string
  parts _ := []

/-- What the outline of the generated file says, in its order: three members, two methods,
and the function that is measured. -/
structure Outline where
  ids    : List NameId
  params : List NameId
  body   : List Syntax.Stmt
  /-- The node of the body: everything behind it belongs to it. -/
  start  : UInt32

def outline (items : List Syntax.Item) : Option Outline := do
  let names := items.filterMap fun
    | .var _ _ _ _ (some x) _ _ _ _ => some x.name
    | .func _ _ _ _ _ (some x) _ _ _ _ => some x.name
    | _ => none
  let (l, b, ps) ← items.findSome? fun
    | .func _ _ _ _ _ (some x) _ (.present _ ps) _ (some (.present l b)) =>
      if some x.name == names.getLast? then some (l, b, ps) else none
    | _ => none
  return { ids := names, body := b, start := l.id, params := ps.filterMap fun | .mk _ _ x _ _ _ _ => x.map (·.name) }

def viewOf (o : Outline) (texts : Std.HashMap NameId String) : DeclView :=
  let cls : DeclId := ⟨1, 0⟩
  let member (i : Nat) : DeclId := ⟨1, .ofNat (i + 1)⟩
  let node : ClassRef := .engine 0x7FFFFFF0
  let param : Front.ParamDecl := { (inferInstance : Inhabited Front.ParamDecl).default with typed := true }
  let decl (x : NameId) (i : Nat) : Front.Decl :=
    if i < 3 then { kind := .var, parent := some cls, name := some x, typed := true }
    else { kind := .func, parent := some cls, name := some x, typed := true, body := true
           params := if i < 5 then [param, param] else [param, param, param] }
  let decls : Std.HashMap DeclId Front.Decl := o.ids.zipIdx.foldl (fun m (x, i) => m.insert (member i) (decl x i))
    (({} : Std.HashMap DeclId Front.Decl).insert cls { kind := .cls, parent := none, name := some 1 })
  let byName : Std.HashMap NameId DeclId := o.ids.zipIdx.foldl (fun m (x, i) => m.insert x (member i)) {}
  { fact := fun
      | .decl d => decls[d]?
      | .named d x => if d == cls then byName[x]?.toList else []
      | .text x => texts.getD x "v"
      | .counts => ⟨1, 0⟩
      | f => (inferInstance : Inhabited f.Ans).default
    item := fun
      | .base _ => some ⟨node, []⟩
      | .type d .value => if d.path == 1 then some intTy else if d.path == 2 then some floatTy else some strTy
      | .type d .result => if d.path == 5 then some strTy else some intTy
      | .type d (.param i) =>
        if d.path == 4 then (if i == 0 then some intTy else some floatTy) else if i == 0 then some strTy else some intTy
      | i => (inferInstance : Inhabited i.Ans).default }

def framesIn : Code → Nat
  | .let_ _ a b | .seq a b => framesIn a + framesIn b + 1
  | .scope _ a | .replace _ a => framesIn a + 1
  | .join _ a => framesIn a + 1
  | _ => 1

/-- The state at the start of the body. -/
def begin_ (c : Cx) (o : Outline) (w : Emit.Writer) : St :=
  (o.params.zip [intTy, intTy, floatTy]).foldl (init := ({ code := w } : St)) fun s (x, t) =>
    let (i, w) := (c.N.id t.ty) s.code
    let (y, w) := w.fresh "p" i
    { s with code := w }.declare x 0 .param (.ok t) (some ⟨t.ty, Val.ofVar t.ty y i⟩)

def gapWhy : Reason → Nat
  | .syntax n => n.toNat
  | _ => 99

def program_ (c : Cx) (s : St) (ps : List (CoreE.EVar × TyId)) : Except String CoreE.EProgram := do
  let w := s.code
  let int := (c.N.id intTy.ty w).1
  let d : DraftEntry := { name := "script.Gen.body", params := ps, outputs := [int]
                          body := Emit.fold w.frames (.values []), vars := w.vars.mapIdx fun i n => s!"{n}_{i}", labels := w.labels }
  let some e := d.entry? | throw s!"{d.body.gaps.length} gaps: {d.body.gaps.map gapWhy}"
  let (_, t) := w.tables.raiser "SlotEmpty"
  let k : Contract := { name := d.name, typeParams := #[], inputs := (ps.map (·.2)).toArray, outputs := #[int]
                        delta := some false, thread := none, version := none, exits := #[⟨.ok⟩, ⟨.fault⟩], effects := #[] }
  let sigma : Program :=
    { types := t.types, typeDecls := #[.cls "Object" none #[] false #[] #[], .cls "script.Gen" (some "Object") #[] true #[] #[]]
      prims := t.prims.rows, storages := t.storages.rows, requests := t.requests.rows, contracts := #[k], entries := #[] }
  return { sigma, entries := #[e] }

partial def trees (h : IO.FS.Handle) : IO (List ByteArray) := do
  let head ← h.read 4
  if head.size < 4 then return []
  let size := head[0]!.toNat + 256 * head[1]!.toNat + 65536 * head[2]!.toNat + 16777216 * head[3]!.toNat
  let mut bytes := ByteArray.emptyWithCapacity size
  while bytes.size < size do bytes := bytes ++ (← h.read (size - bytes.size).toUSize)
  return bytes :: (← trees h)

/-- Nanoseconds a node, the least of forty rounds of some milliseconds. -/
def least (reps nodes : Nat) (f : Nat → IO Nat) : IO Nat := do
  let mut best := 0
  for round in [0:40] do
    let mut total := 0
    let t0 ← IO.monoNanosNow
    for i in [0:reps] do total := total + (← f i)
    let t1 ← IO.monoNanosNow
    if total == 1 then IO.println "?"
    let t := (t1 - t0) / (reps * nodes)
    if round == 0 || t < best then best := t
  return best

def pad (n : Nat) (k : Nat) : String := let t := toString n; String.ofList (List.replicate (k - t.length) ' ') ++ t

def _root_.main (as : List String) : IO Unit := do
  let show_ := as.contains "show"
  IO.println "   nodes  frames | ns a node: decode  check  fold | reports, invariant"
  for bytes in ← IO.FS.withFile (as.headD "") .read fun h => trees h do
    let .ok (errors, .file _ items) := readRoot bytes | IO.println "no tree"
    let some o := outline items | IO.println "no outline"
    let .ok (_, _, raw) := readRaw bytes | return
    let all := raw.nodes.length
    let nodes := all - o.start.toNat
    let texts := ((o.ids.zip ["hp", "speed", "label", "hurt", "tag", "body"]) ++ (o.params.zip ["x", "y", "z"])).foldl
      (fun m (k, t) => m.insert k t) ({} : Std.HashMap NameId String)
    let v := viewOf o texts
    let N := nm (#[""] ++ (o.ids.map fun x => texts.getD x "").toArray)
    let selfOf : W (CoreE.EVar × TyId) := do
      let i ← N.id (.cls (.script ⟨1, 0⟩) [])
      return (← modifyGet (·.fresh "self" i), i)
    let (self, w) := selfOf {}
    let site : Site := { piece := .body ⟨⟨1, 6⟩, .func⟩, decl := ⟨1, 6⟩, self := true }
    let c : Cx := { N := { N with host := fun _ => "script.Gen" }, site, decl := "body", self := { atom := .var self.1, type := self.2 }, ctx := default }
    let s0 := begin_ c o w
    let s := stmts c v o.body s0
    let reps := max 1 (12000 / nodes)
    let decode ← least reps all fun i => do
      let r ← IO.lazyPure fun _ => readRoot (bytes.set! 3 (bytes.get! 3 + (i / 1000000000).toUInt8))
      return if r.isOk then 2 else 0
    let check ← least reps nodes fun i => do
      let s ← IO.lazyPure fun _ => stmts c v o.body { s0 with reports := if i == 1000000000 then s.reports else [] }
      return s.slots.size
    let h0 ← IO.getNumHeartbeats
    let once ← IO.lazyPure fun _ => stmts c v o.body { s0 with reports := if o.start == 0 then s.reports else [] }
    let h1 ← IO.getNumHeartbeats
    let allocs := (h1 - h0) / nodes + (if once.slots.size == 1 then 1 else 0)
    let fold ← least reps nodes fun i => do
      let f ← IO.lazyPure fun _ => (Emit.fold s.code.frames (.atom (.lit (.int (.ofNat i))))).expr?
      return if f.isSome then 2 else 0
    let ps := (List.range 4).map fun i => (UInt32.ofNat i, s.code.types.getD i 0)
    let says := match program_ c s ps with
      | .error e => e
      | .ok p =>
        let printed := if show_ then "\n" ++ p.print else ""
        match Fit.program p (fun _ => Fit.owns p.sigma [] 8) with
        | .ok _ => "fits" ++ printed
        | .error e => e ++ printed
    IO.println s!"{pad nodes 8}{pad (framesIn (Emit.fold s.code.frames (.values []))) 8} |            {pad decode 6}{pad check 7}{pad fold 6}, {allocs} allocations | {s.reports.length}{if errors then " and syntax errors" else ""}, {says}"

end Check
