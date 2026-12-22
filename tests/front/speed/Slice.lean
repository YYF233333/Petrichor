import Front.Input
import Front.Check.Here
import Front.Check.Conv
import Front.Check.Form
import Library

/-!
A slice of the checker, to measure it before the parts that replace it are there. It rests
on what is real already: the state and its steps, the lookup of names, conversions, the
writer, the rows of the library. It goes through every form of the language that it meets,
and does of each what stands here; the rest it leaves out and counts (`Reason.syntax later`):

- done: names, members, calls of functions and methods of scripts and the engine with their
  arguments, `new`, the constructors of the engine's value types, literals, arithmetic and
  comparison of numbers and texts, operators of the engine's types, subscripts, conversions,
  local variables, assignments, `if`, `return`;
- done without what they cost in the end: `and`, `or`, `a if c else b`, `while` and `for`,
  whose code has no branches and no loop here;
- left out: lambdas, `match` patterns, `await`, `as`, the language's own methods and
  functions, constants, what tests show of a type, type arguments that are left out.
-/

namespace Check
open Types CoreK Out Syntax SyntaxKinds
open Front (DeclView Item HostFunc HostMember)

/-- Not written yet. Nothing is reported for it. -/
def later : UInt32 := 0xFFFFFFFE
def skip {α : Type} : Judge St α := .stop (.syntax later)

/-! ## The context -/

structure Cx where
  N    : Names
  here : Here
  /-- The name of the entry, for places in the code. -/
  decl : String
  /-- The type and the value of `self`. -/
  self : Option Any := none
  view : View := .void
  Δ    : Env := []

@[inline] def Cx.site (c : Cx) : Site := c.here.site

@[inline] def Cx.at_ (c : Cx) (n : UInt32) : Place := ⟨c.site.piece, .node n⟩
@[inline] def Cx.loc (c : Cx) (n : UInt32) : CoreK.Loc := .code c.decl (some .func) (.node n)

def _root_.Syntax.Expr.id : Expr → UInt32
  | .name l _ | .super l | .self l | .literal l _ | .getNode l _ | .array l _ | .dict l _ | .paren l _ | .lambda l .. | .postfix l ..
  | .binary l .. | .unary l .. | .await l _ | .cast l .. | .typeTest l .. | .ternary l .. | .type l _ | .hole l _ => l.id

def _root_.Syntax.Link.id : Link → UInt32
  | .member l _ | .call l _ | .subscript l _ | .typeArgs l _ | .try_ l => l.id

abbrev intTy : View := .builtin .int
abbrev floatTy : View := .builtin .float
abbrev boolTy : View := .builtin .bool
abbrev strTy : View := .builtin .string

/-! ## Locals -/

/-- A local that has its value: the flow keeps what it is called now. -/
def readLocal (vals : Array (Option Any)) (x : LocalId) (t : View) : Option (Val t.ty) :=
  (vals.getD x none).bind fun ⟨_, v⟩ => v.checked t.ty

def St.declare (s : St) (name : NameId) (node : UInt32) (kind : LocalKind) (t : Known View) (v : Option Any) : St :=
  match s with
  | { slots, locals, names, flow := { live, now, vals, shown }, reports, code } =>
    let x := locals.size
    { slots, reports, code
      locals := locals.push ⟨{ name, kind, node }, t, .error (.syntax later), .ok none⟩
      names := names.insert name (x :: names.getD name [])
      flow := { live, shown, now := now.put x { empty := .ok v.isNone, held := .ok {}, var := 0 } default, vals := vals.put x v none } }

def St.assignLocal (s : St) (x : LocalId) (v : Option Any) : St :=
  match s with
  | { slots, locals, names, flow := { live, now, vals, shown }, reports, code } =>
    { slots, locals, names, reports, code, flow := { live, now, shown, vals := vals.put x v none } }

/-! ## What a name or link stands for -/

/-- A step with values as they are, for what is not in its final form here. -/
@[inline] def loose (n : UInt32) (ns : List UInt32) {α : View → Type} (k : Judge St ((t : View) × α t))
    (code : (t : View) → α t → List (Option Any) → Array (Option Any) → W (Option (Val t.ty))) : Step where
  run v s :=
    let xs := s.anys ns
    let vals := s.flow.vals
    Step.wrote n s (k.run v s) fun t a => code t a xs vals
  keeps m l := Step.wrote_le l n _ _ (fun _ e => k.known m l e) (k.quiet m l)

/-- How a value that has a name is read. -/
inductive Read where
  | local_ (x : LocalId)
  | member (d : DeclId)
  | getter (c : ClassRef) (name : NameId)
  | object (kind : Lean.Name) (name : NameId)
  | number (n : Int64)

/-- The value that a name stands for; `none` for a type, a function, a word of the language. -/
def valueOf (t : Thing) : Judge St (Option (View × Read)) :=
  match t with
  | .local x => do return some (← look (.declared x), .local_ x)
  | .decl d _ => do
    let some e ← decl? d | skip
    match e.kind with
    | .var | .const | .field =>
      match ← .item (.type d .value) with
      | some t => return some (t, .member d)
      | none => .stop (.item (.type d .value))
    | .case =>
      let some p := e.parent | skip
      let some (e' : Front.Decl) ← decl? p | skip
      if e'.payload then return none else return some (.enum_ (.script p) [], .number 0)
    | _ => return none
  | .host (.cls c) n (.prop read ..) => return some (read, .getter c n)
  | .host _ _ (.const t v) => return some (t, .number (v.getD 0))
  | .host _ _ (.signal t) => return some (t, .number 0)
  | .autoload n (some c) => return some (.cls c [], .object `autoload n)
  | .singleton c => return some (.cls c [], .object `engine.singleton 0)
  | .global _ (.const t v) => return some (t, .number (v.getD 0))
  | .part _ t => return some (t, .number 0)
  | _ => return none

/-- A row of Σ named by the engine's class and member, whose text is made when it is new. -/
def engineRow (N : Names) (what : Lean.Name) (c : ClassRef) (m : NameId) {ps : List Ty} {r : Ty} : Row ps r :=
  let owner := match c with | .engine x => x.toNat | .script d => 2 ^ 40 + d.path.toNat
  let row : Row ps r := request N (.num (.num what owner) m.toNat) [] (List.range ps.length) { yields := true, fails := true }
  row

/-- A member of an object. Its value is lent until the next step that can run other code. -/
def readMember (c : Cx) (n : UInt32) (d : DeclId) (on : Any) (t : Ty) : W (Val t) := do
  let family (_ : Unit) : Family :=
    .mk (.num (.num `member d.file.toNat) d.path.toNat) [] [on.1] t .readWrite true [] [] (some "SlotEmpty")
  (reading (ps := [on.1]) c.N `member family).run c.N (.cons on.2 .nil) (c.loc n) "m"

def writeMember (c : Cx) (n : UInt32) (d : DeclId) (on v : Any) : W (Val .void) := do
  let family (_ : Unit) : Family :=
    .mk (.num (.num `member d.file.toNat) d.path.toNat) [] [on.1] v.1 .readWrite true [] [] (some "SlotEmpty")
  (writing (ps := [on.1]) c.N v.1 family).run c.N (.cons on.2 (.cons v.2 .nil)) (c.loc n)

/-- The value, read from `on`, or from `self` where the source has no receiver. -/
def Read.code (c : Cx) (n : UInt32) (t : View) (on : Option Any) (vals : Array (Option Any)) : Read → W (Option (Val t.ty))
  | .local_ x => pure (readLocal vals x t)
  | .member d => match on with
    | some on => some <$> readMember c n d on t.ty
    | none => pure none
  | .getter k m => match on with
    | some on => some <$> (engineRow (ps := [on.1]) c.N `engine.get k m).run c.N (.cons on.2 .nil) (c.loc n)
    | none => pure none
  | .object kind x => some <$> (request (ps := []) c.N (.num kind x.toNat) [] [] { fails := true }).run c.N .nil (c.loc n)
  | .number i => do return some (.lit t.ty (.int i) (← c.N.id t.ty))

/-- What a name alone stands for (§2.3). -/
def meaning (c : Cx) (n : UInt32) (x : NameId) : Judge St Thing := do
  match ← look (.named x) with
  | some y => return .local y
  | none => bareIn c.here n x

/-- A name that nothing follows: its value. -/
def name (c : Cx) (n : UInt32) (x : NameId) : Step :=
  loose n [] (α := fun _ => Read)
    (do match ← valueOf (← meaning c n x) with
      | some (t, r) => return ⟨t, r⟩
      | none => skip)
    fun t r _ vals => r.code c n t c.self vals

/-- The value that the name or link `n` stands for, which `Step.means` has found. -/
def value (c : Cx) (n : UInt32) (on : Option UInt32) : Step :=
  loose n on.toList (α := fun _ => Read)
    (do match ← valueOf (← look (.thing n)) with
      | some (t, r) => return ⟨t, r⟩
      | none => skip)
    fun t r xs vals => r.code c n t (match on with | some _ => xs.head?.join | none => c.self) vals

/-! ## Values of an operand's type -/

/-- To the type that the place wants. -/
def fit (c : Cx) (n : UInt32) : Step :=
  Step.deliver n (α := fun s t => How s.ty t.ty)
    (fun s t => do
      match ← convert { at_ := c.at_ n, Δ := c.Δ, is := s.ty, wants := t.ty } s.ty t.ty with
      | some h => return h
      | none => .refuse (.mismatch s.ty t.ty) (c.at_ n))
    (fun _ _ h v => h.run c.N (c.loc n) v)

/-! ## Calls -/

def paramTypes (d : DeclId) : Nat → Judge St (List View)
  | 0 => pure []
  | k + 1 => do
    let ts ← paramTypes d k
    match ← .item (.type d (.param k)) with
    | some t => return ts ++ [t]
    | none => .stop (.item (.type d (.param k)))

def ofHost (o : Front.HostRef) (n : NameId) (f : HostFunc) : Callee :=
  { target := .host o n f, params := f.params.map (·.type), least := (f.params.filter (!·.optional)).length, rest := f.rest, result := f.result }

/-- What the function or class that `t` stands for takes. -/
def calleeOf (t : Thing) : Judge St Callee := do
  match t with
  | .decl d _ =>
    let some e ← decl? d | skip
    if e.kind != .func || !e.typeParams.isEmpty then skip
    let ps ← paramTypes d e.params.length
    let some r ← .item (.type d .result) | .stop (.item (.type d .result))
    let r : View := if e.async then .task r else r
    let rest := e.params.any (·.rest)
    return { target := if e.static then .entry d else .method d, params := if rest then ps.dropLast else ps
             least := (e.params.filter fun p => !p.optional && !p.rest).length
             rest := if rest then some (match ps.getLast? with | some (.array t) => t | _ => .variant) else none, result := r }
  | .host o n (.method f) => return ofHost o n f
  | .global n (.utility f) => return ofHost default n f
  -- Which constructor it is, the arguments decide.
  | .type (.type (.builtin b)) => return { target := .host (.builtin b) 0 default, params := [], least := 0, result := .builtin b }
  | .new k =>
    match k.init with
    | some (d, _) =>
      let some e ← decl? d | skip
      return { target := .create k, params := ← paramTypes d e.params.length
               least := (e.params.filter fun p => !p.optional).length, result := .cls k.cls k.args }
    | none => return { target := .create k, params := [], least := 0, result := .cls k.cls k.args }
  | _ => skip

/-- The row of the call. The receiver is lent and stands first. -/
def Target.row (N : Names) (t : Target) (on : Bool) {ps : List Ty} {r : Ty} : Row ps r :=
  let does : Does := { yields := true, fails := true, ctx := true }
  let lent := if on then [0] else []
  match t with
  | .entry d => request N (.num (.num `direct d.file.toNat) d.path.toNat) [] lent does
  | .method d => request N (.num (.num `dispatch d.file.toNat) d.path.toNat) [] lent does
  | .host (.cls k) m _ => engineRow N `engine.call k m
  | .host (.builtin b) m _ => request N (.num (.num `value b.ctorIdx) m.toNat) [] (List.range ps.length)
  | .create k => engineRow N `new k.cls 0

/-- Not more and not fewer arguments than it takes. -/
def counted (c : Cx) (n : UInt32) (k : Callee) (got : Nat) : Judge St Callee :=
  if k.target matches .host (.builtin _) 0 _ then pure k
  else if got < k.least || (k.rest.isNone && got > k.params.length) then
    .refuse (.argCount k.least (if k.rest.isNone then some k.params.length else none) got) (c.at_ n)
  else pure k

/-- How good the argument type `s` is for the parameter type `t` (§3.3 point 2); `none` if
it does not fit. Only what the engine's constructors need. -/
def suits (s t : Ty) : Option Nat :=
  if s == t then some 0
  else match s, t with
    | .builtin .int, .builtin .float | .builtin .vector2i, .builtin .vector2 | .builtin .vector3i, .builtin .vector3 => some 1
    | .builtin .string, .builtin .stringName | .builtin .stringName, .builtin .string => some 1
    | _, _ => none

/-- The call `n`, whose arguments have become what the parameters want. `on` is the node of
the receiver, if there is one. -/
def finish (c : Cx) (n : UInt32) (on : Option UInt32) (args : List UInt32) : Step :=
  loose n (on.toList ++ args) (α := fun t => { k : Callee // k.result = t })
    (do
      let k ← look (.callee n)
      if let .host (.builtin b) 0 _ := k.target then
        let ts ← types args
        let h ← Judge.fact (.builtin b)
        let fits := h.create.filterMap fun f =>
          if f.params.length != ts.length then none
          else (ts.zip f.params).foldl (fun k (s, p) => do return (← k) + (← suits s.ty p.type.ty)) (some 0)
        if fits.isEmpty then .refuse (.overload (ts.map TyN.ty) false) (c.at_ n)
      return ⟨k.result, k, rfl⟩)
    fun t ⟨k, _⟩ xs _ => do
      let (method, free) := match k.target with
        | .method _ => (true, false)
        | .host (.cls _) _ f => (!f.static, f.static)
        | .host (.builtin _) x _ => (false, x == 0)
        | _ => (false, true)
      let xs := if method && on.isNone then c.self :: xs else if free && on.isSome then xs.drop 1 else xs
      let rec go : List (Option Any) → Option (List Any)
        | [] => some []
        | none :: _ => none
        | some x :: xs => (go xs).map (x :: ·)
      match go xs with
      | none => return none
      | some xs => some <$> run t (k.target.row c.N (!free)) xs
where
  types : List UInt32 → Judge St (List View)
    | [] => pure []
    | m :: ms => do return (← look (.type m)) :: (← types ms)
  vals : (xs : List Any) → Vals (xs.map (·.1))
    | [] => .nil
    | x :: xs => .cons x.2 (vals xs)
  run (t : View) (row : {ps : List Ty} → {r : Ty} → Row ps r) (xs : List Any) : W (Val t.ty) :=
    row.run c.N (vals xs) (c.loc n)

/-! ## Operators -/

/-- What an operator does with two types (§3.5.1), as far as this slice goes. -/
structure Op2 (s t : Ty) where
  a : Ty
  b : Ty
  r : View
  left  : How s a
  right : How t b
  row   : Names → Row [a, b] r.ty

def number (s : Ty) : Option (How s (.builtin .float)) :=
  if h : s = .builtin .float then some (h ▸ .same)
  else if h : s = .builtin .int then some (h ▸ .row Library.floatOfInt) else none

def arith (op : BinaryOp) (s t : Ty) : Option (Op2 s t) :=
  let int (p : Prim) (h : p.sig.args.map kindTy = [.builtin .int, .builtin .int]) (r : View) (k : kindTy p.sig.res = r.ty) : Option (Op2 s t) :=
    if e : s = .builtin .int ∧ t = .builtin .int then
      some { a := .builtin .int, b := .builtin .int, r, left := e.1 ▸ .same, right := e.2 ▸ .same, row := fun N => h ▸ k ▸ core p N }
    else none
  let flt (r : View) (row : Names → Row [.builtin .float, .builtin .float] r.ty) : Option (Op2 s t) := do
    return { a := _, b := _, r, left := ← number s, right := ← number t, row }
  let text : Option (Op2 s t) :=
    if e : s = .builtin .string ∧ t = .builtin .string then
      some { a := _, b := _, r := strTy, left := e.1 ▸ .same, right := e.2 ▸ .same, row := Library.text_concat }
    else none
  match op with
  | .add => int .addInt rfl intTy rfl <|> flt floatTy Library.addFloat <|> text
  | .subtract => int .subInt rfl intTy rfl <|> flt floatTy Library.subFloat
  | .multiply => int .mulInt rfl intTy rfl <|> flt floatTy Library.mulFloat
  | .divide => int .divInt rfl intTy rfl <|> flt floatTy Library.divFloat
  | .modulo => int .modInt rfl intTy rfl
  | .less | .greater => int .ltInt rfl boolTy rfl <|> flt boolTy Library.ltFloat
  | .lessEqual | .greaterEqual => int .leInt rfl boolTy rfl <|> flt boolTy Library.leFloat
  | .equal | .notEqual =>
    int .eqInt rfl boolTy rfl <|> flt boolTy Library.eqFloat <|>
      (if e : t = s then some { a := s, b := s, r := boolTy, left := .same, right := e ▸ .same, row := (Library.value_eq · s) } else none)
  | _ => none

/-- `a op b` on the engine's own types. -/
def hostOp (op : BinaryOp) (s t : Ty) : Judge St (Option (Op2 s t)) := do
  let .builtin b := s | return none
  let rows ← Judge.fact (.operators false (.ofNat op.ctorIdx) b)
  let same := rows.find? fun (r, _) => r.any (·.ty == t)
  match same with
  | some (_, r) => return some { a := s, b := t, r, left := .same, right := .same, row := fun N => primitive N (.num (.num `op b.ctorIdx) op.ctorIdx) [t] }
  | none =>
    match rows.find? (fun (r, _) => r.any (·.ty == .builtin .float)), number t with
    | some (_, r), some h =>
      return some { a := s, b := .builtin .float, r, left := .same, right := h, row := fun N => primitive N (.num (.num `op b.ctorIdx) op.ctorIdx) [.builtin .float] }
    | _, _ => return none

/-- `a op b`, where the result so far is the value of the node `n` itself. -/
def binop (c : Cx) (n left right : UInt32) (op : BinaryOp) : Step :=
  Step.two n left right (α := fun s t r => { o : Op2 s.ty t.ty // o.r = r })
    (fun s t => do
      if let some o := arith op s.ty t.ty then return ⟨o.r, o, rfl⟩
      match op with
      | .and | .or =>
        if h : s = boolTy ∧ t = boolTy then
          return ⟨boolTy, { a := .builtin .bool, b := .builtin .bool, r := boolTy, left := h.1 ▸ .same, right := h.2 ▸ .same, row := core .eqBool }, rfl⟩
        else skip
      | .equal | .notEqual | .in_ | .notIn => skip
      | _ => match ← hostOp op s.ty t.ty with
        | some o => return ⟨o.r, o, rfl⟩
        | none => skip)
    (fun _ _ _ ⟨o, h⟩ v w => do
      let l ← o.left.run c.N (c.loc n) v
      let r ← o.right.run c.N (c.loc n) w
      return h ▸ (← (o.row c.N).run2 c.N l r (c.loc n)))

/-! ## Literals -/

def litType : Syntax.Literal → Option View
  | .int _ => intTy | .float _ => floatTy | .bool _ => boolTy | .string _ => strTy
  | .stringName _ => some (.builtin .stringName) | .nodePath _ => some (.builtin .nodePath) | _ => none

def literal (c : Cx) (n : UInt32) (l : Syntax.Literal) : Step :=
  match litType l with
  | some t =>
    loose n [] (α := fun _ => Unit) (.pure ⟨t, ()⟩) fun t _ _ _ => do
      let k : CoreK.Lit := match l with
        | .int v => .int v | .float b => .float b | .bool b => .bool b | .string x => .str x | .stringName x => .name x | .nodePath x => .path x
        | _ => .none
      return some (.lit t.ty k (← c.N.id t.ty))
  | none =>
    -- `None` is what its place wants, a `T?` or a `Variant`.
    loose n [] (α := fun _ => Unit)
      (do match ← look (.goal n) with
        | some (.option t) => return ⟨.option t, ()⟩
        | some .variant => return ⟨.variant, ()⟩
        | _ => skip)
      fun t _ _ _ => match t with
        | .option u => some <$> (makeNone c.N (t := u.ty)).run c.N .nil (c.loc n)
        | t => do return some (.lit t.ty .none (← c.N.id t.ty))

/-- What each item of the array or dictionary literal `n` is for. -/
def itemGoal (n : UInt32) (value : Bool) : Judge St (Option View) := do
  match ← look (.goal n) with
  | some (.array t) => return some t
  | some (.dict k t) => return some (if value then t else k)
  | some (.builtin b) => match b.elem? with
    | some e => return some (.builtin e)
    | none => return some .variant
  | some .variant => return some .variant
  | _ => return none

/-- The literal `n` of the items `ns`. Without a wish of its place they have to have one type. -/
def container (c : Cx) (n : UInt32) (ns : List UInt32) (dict : Bool) : Step :=
  loose n ns (α := fun _ => Unit)
    (do match ← look (.goal n) with
      | some t => return ⟨match t with | .option u => u | .variant => .builtin (if dict then .bareDict else .bareArray) | t => t, ()⟩
      | none =>
        match ns with
        | [] => skip
        | m :: ms =>
          let t ← look (.type m)
          if dict then skip
          for m in ms do if (← look (.type m)) ≠ t then skip
          return ⟨.array t, ()⟩)
    fun t _ xs _ => do
      let a ← (request (ps := []) (r := t.ty) c.N `array.new [t.ty] []).run c.N .nil (c.loc n)
      for x in xs do
        if let some x := x then
          let _ ← (request (ps := [t.ty, x.1]) (r := .void) c.N `array.push [t.ty] [0]).run c.N (.cons a (.cons x.2 .nil)) (c.loc n)
      return some a

/-! ## Expressions -/

/-- The value of `from_` is that of `n` too. -/
def alias_ (n from_ : UInt32) : Step :=
  loose n [from_] (α := fun _ => Unit) (do return ⟨← look (.type from_), ()⟩) fun t _ xs _ => match xs with
    | [some x] => pure (x.2.checked t.ty)
    | _ => pure none

/-- What nobody has written yet. -/
def left (n : UInt32) : Step := loose n [] (α := fun _ => Unit) skip fun _ _ _ _ => pure none

def ofType (c : Cx) (n : UInt32) (t : Judge St View) : Step :=
  loose n [] (α := fun _ => Unit) (do return ⟨← t, ()⟩) fun t _ _ _ => do return some (.lit t.ty (.int 0) (← c.N.id t.ty))

/-- The member `x` of what `base` is: of its value, or, if it can stand for a type, of that. -/
def memberOf (c : Cx) (n base : UInt32) (named : Bool) (x : NameId) : Judge St Thing := do
  if named then
    match ← look (.thing base) with
    | .type t => static c.site n t x
    | .language _ | .global _ (.enum_ _) => skip
    | _ => member c.site n (← look (.type base)) x
  else member c.site n (← look (.type base)) x

/-- `base[index]`. -/
def subscript (c : Cx) (n base index : UInt32) : Step :=
  Step.node n [base, index] (α := fun _ _ => Unit)
    (fun ts => do
      match ts with
      | [.array t, _] => return ⟨t, ()⟩
      | [.dict _ t, _] => return ⟨t, ()⟩
      | [.builtin b, _] =>
        match b with
        | .bareArray | .bareDict => return ⟨.variant, ()⟩
        | .string => return ⟨strTy, ()⟩
        | b => match (← Judge.fact (.builtin b)).index with
          | some t => return ⟨t, ()⟩
          | none => skip
      | _ => skip)
    fun ts t _ vs => (reading c.N `array.at fun _ => .mk `array.at (ts.map TyN.ty) (ts.map TyN.ty) t.ty .readWrite true [] [] none).run c.N vs (c.loc n)

def nameOf : Expr → Option (UInt32 × NameId)
  | .name l x => some (l.id, x)
  | _ => none

def named (e : Expr) : Bool := (nameOf e).isSome

/-- The start of a chain of links can be the name of a type or a function. -/
def headName (c : Cx) (n : UInt32) (x : NameId) : Step := (Step.means n (meaning c n x)).seq (value c n none)

mutual

def expr (c : Cx) : Expr → Step
  | .literal l v => literal c l.id v
  | .name l x => name c l.id x
  | .self l => loose l.id [] (α := fun _ => Unit) (pure ⟨c.view, ()⟩) fun t _ _ _ => return c.self.bind fun x => x.2.checked t.ty
  | .paren l e => (Step.want e.id (look (.goal l.id))).seq ((expr c e).seq (alias_ l.id e.id))
  | .binary l a rest => (expr c a).seq (chain c l.id a.id rest)
  | .unary l op e => (expr c e).seq <| Step.node l.id [e.id] (α := fun ts t => PLift (ts = [t]))
      (fun ts => match ts with
        | [t] => match op with
          | .not => if t = boolTy then return ⟨t, ⟨rfl⟩⟩ else skip
          | _ => return ⟨t, ⟨rfl⟩⟩
        | _ => skip)
      fun _ t ⟨h⟩ vs => (primitive (ps := [t.ty]) c.N (.num `unary op.ctorIdx) [t.ty]).run c.N (by subst h; exact vs) (c.loc l.id)
  | .array l es => (items c l.id es).seq (container c l.id (es.map (·.id)) false)
  | .dict l es => (entries c l.id es).seq (container c l.id (es.filterMap fun | .entry _ _ v | .named _ _ v => some v.id | _ => none) true)
  | .postfix l base links => (match nameOf base with | some (n, x) => headName c n x | none => expr c base).seq ((follow c base.id none (named base) links).seq (alias_ l.id (links.getLast?.elim base.id Link.id)))
  | .ternary l bs last => ((branches c l.id bs).seq ((Step.want last.id (look (.goal l.id))).seq ((expr c last).seq (fit c last.id)))).seq (alias_ l.id last.id)
  -- The transcripts have no scenes, so nobody knows its class.
  | .getNode l _ => left l.id
  | .typeTest l _ e _ => (expr c e).seq (ofType c l.id (pure boolTy))
  | .cast l e _ | .await l e => (expr c e).seq (left l.id)
  | .super l | .lambda l .. | .type l _ | .hole l _ => left l.id

/-- `base` is the node before the links, and `on` the one before its member link. -/
def follow (c : Cx) (base : UInt32) (on : Option UInt32) (isName : Bool) : List Link → Step
  | [] => .stay
  | .member l (some x) :: rest =>
    ((Step.means l.id (memberOf c l.id base isName x.name)).seq (value c l.id (some base))).seq (follow c l.id (some base) true rest)
  | .member l none :: rest => (left l.id).seq (follow c l.id none false rest)
  | .call l as :: rest =>
    let ids := as.filterMap fun | .value e => some e.id | _ => none
    ((Step.calls l.id (do counted c l.id (← calleeOf (← look (.thing base))) ids.length)).seq (args c l.id 0 as)).seq
      ((finish c l.id on ids).seq (follow c l.id none false rest))
  | .subscript l e :: rest => ((expr c e).seq (subscript c l.id base e.id)).seq (follow c l.id none false rest)
  | .typeArgs l _ :: rest | .try_ l :: rest => (left l.id).seq (follow c l.id none false rest)

/-- An operator runs before the next operand is evaluated (§4.2). -/
def chain (c : Cx) (n left : UInt32) : List (BinaryOp × Expr) → Step
  | [] => .stay
  | (op, e) :: rest => ((expr c e).seq (binop c n left e.id op)).seq (chain c n n rest)

def args (c : Cx) (n : UInt32) (i : Nat) : List Arg → Step
  | [] => .stay
  | .value e :: as =>
    ((Step.want e.id (do return (← look (.callee n)).param i)).seq ((expr c e).seq (fit c e.id))).seq (args c n (i + 1) as)
  | .named _ _ e :: as => (expr c e).seq (args c n i as)

def items (c : Cx) (n : UInt32) : List Expr → Step
  | [] => .stay
  | e :: es => ((Step.want e.id (itemGoal n true)).seq ((expr c e).seq (fit c e.id))).seq (items c n es)

def entries (c : Cx) (n : UInt32) : List DictEntry → Step
  | [] => .stay
  | .entry _ k e :: es =>
    ((Step.want k.id (itemGoal n false)).seq ((expr c k).seq (fit c k.id))).seq
      (((Step.want e.id (itemGoal n true)).seq ((expr c e).seq (fit c e.id))).seq (entries c n es))
  | .named _ _ e :: es => ((Step.want e.id (itemGoal n true)).seq ((expr c e).seq (fit c e.id))).seq (entries c n es)
  | .missing _ :: es => entries c n es

/-- The arms and conditions of `v0 if c0 else last`, one after the other. -/
def branches (c : Cx) (n : UInt32) : List (Expr × Expr) → Step
  | [] => .stay
  | (v, k) :: bs => ((expr c k).seq ((Step.want v.id (look (.goal n))).seq ((expr c v).seq (fit c v.id)))).seq (branches c n bs)

end

def head (c : Cx) (e : Expr) : Step :=
  match nameOf e with
  | some (n, x) => headName c n x
  | none => expr c e

/-! ## Statements -/

@[inline] def openBlock (s : St) : Emit.Writer.Outer × St := s.emit (·.start)

/-- Ends a statement whose value is that of the node `n`. -/
def closeValue (c : Cx) (s : St) (o : Emit.Writer.Outer) (n : UInt32) : Option ((t : View) × Block t.ty) × St :=
  match s.slot n with
  | { type := .ok t, made := some v, .. } => let (b, s) := s.emit (Val.give v o (c.loc n)); (some ⟨t, b⟩, s)
  | _ => (none, (s.emit (·.close o (.gap (.syntax later) []))).2)

/-- Ends a statement that gives nothing. -/
def closeRun (s : St) (o : Emit.Writer.Outer) : St :=
  (s.emit fun w => let (code, w) := w.close o (.values []); ((), w.push (.run code))).2

def text (v : DeclView) (x : NameId) : String := v.fact (.text x)

def atomOf (vals : Array (Option Any)) (x : Nat) : Option Atom := (vals.getD x none).map fun a => a.2.x.atom

def operator : AssignOp → Option BinaryOp
  | .plusEqual => some .add | .minusEqual => some .subtract | .starEqual => some .multiply | .slashEqual => some .divide
  | .percentEqual => some .modulo | _ => none

/-- The member or item that `target` names gets the value of the node `e`. -/
def store (c : Cx) (n on e : UInt32) (own : Bool) : Step :=
  loose n (if own then [e] else [on, e]) (α := fun _ => Read)
    (do match ← valueOf (← look (.thing on)) with
      | some (_, r) => return ⟨.void, r⟩
      | none => skip)
    fun t r xs _ => do
      let xs := if own then c.self :: xs else xs
      match r, xs with
      | .member d, [some a, some b] => let _ ← writeMember c n d a b; return some (nothing t.ty)
      | .getter k m, [some a, some b] =>
        some <$> (engineRow (ps := [a.1, b.1]) c.N `engine.set k m).run c.N (.cons a.2 (.cons b.2 .nil)) (c.loc n)
      | _, _ => return none

/-- `target = e` or `target op= e`, where the target is no local. -/
def assign (c : Cx) (n : UInt32) (op : Option BinaryOp) (target e : Expr) : Step :=
  let value (goal : Judge St (Option View)) (into : UInt32) (on : UInt32) (own : Bool) : Step :=
    match op with
    | none => ((Step.want e.id goal).seq ((expr c e).seq (fit c e.id))).seq (store' into on e.id own)
    | some op => ((expr c e).seq (binop c n into e.id op)).seq (store' into on n own)
  match target with
  | .name l x =>
    (Step.means l.id (meaning c l.id x)).seq ((if op.isSome then value_ c l.id none else .stay).seq (value (wanted l.id) l.id l.id true))
  | .postfix _ base links =>
    match links.getLast?, links.dropLast with
    | some (.member l (some x)), init =>
      let on := init.getLast?.elim base.id Link.id
      ((head c base).seq (follow c base.id none (named base) init)).seq <|
        (Step.means l.id (memberOf c l.id on (init.isEmpty && named base || (init.getLast?.any (· matches .member ..))) x.name)).seq
          ((if op.isSome then value_ c l.id (some on) else .stay).seq (value (wanted l.id) l.id on false))
    | some (.subscript l i), init =>
      let on := init.getLast?.elim base.id Link.id
      (((head c base).seq (follow c base.id none (named base) init)).seq ((expr c i).seq (subscript c l.id on i.id))).seq
        (((Step.want e.id (do return some (← look (.type l.id)))).seq ((expr c e).seq (fit c e.id))).seq
          (loose n [on, i.id, e.id] (α := fun _ => Unit) (pure ⟨.void, ()⟩) fun t _ xs _ => match xs with
            | [some a, some b, some d] => do
              let _ ← (request (ps := [a.1, b.1, d.1]) (r := .void) c.N `array.set [a.1] [0, 1] { yields := true, fails := true }).run c.N
                (.cons a.2 (.cons b.2 (.cons d.2 .nil))) (c.loc n)
              return some (nothing t.ty)
            | _ => return none))
    | _, _ => (expr c target).seq (expr c e)
  | _ => (expr c target).seq (expr c e)
where
  value_ (c : Cx) (n : UInt32) (on : Option UInt32) : Step := value c n on
  store' (_into on e : UInt32) (own : Bool) : Step := store c n on e own
  wanted (n : UInt32) : Judge St (Option View) := do return (← valueOf (← look (.thing n))).map (·.1)

/-- One round, whose assignments are forgotten. -/
def loop (round : St → St) (s : St) : St :=
  let flow := s.flow
  let names := s.names
  let (o, s) := openBlock s
  let s := closeRun (round s) o
  { s with flow, names }

mutual

def stmt (c : Cx) (v : DeclView) (st : Syntax.Stmt) (s : St) : St :=
  match st with
  | .var l (some x) t _ e =>
    let written : Option (Known View) := t.map fun t =>
      match v.typeAt { decl := c.site.decl } false (.ofType t) with
      | .ok t => .ok (plain t)
      | .error _ => .error (.syntax later)
    let (o, s) := openBlock s
    match e with
    | none =>
      let s := closeRun s o
      s.declare x.name l.id .var (written.getD (.error (.syntax later))) none
    | some e =>
      let s := match written with
        | some (.ok t) => ((Step.want e.id (pure (some t))).seq ((expr c e).seq (fit c e.id))).run v s
        | _ => (expr c e).run v s
      let (b, s) := closeValue c s o e.id
      match b with
      | some ⟨t, b⟩ =>
        let (y, s) := s.emit (b.var c.N (text v x.name))
        s.declare x.name e.id .var (.ok t) (some ⟨t.ty, y⟩)
      | none => s.declare x.name e.id .var (written.getD (s.slot e.id).type) none
  | .assign l op target e =>
    let (o, s) := openBlock s
    let own : Option (LocalId × UInt32) := match target with | .name l x => (s.names.getD x []).head?.map (·, l.id) | _ => none
    match own with
    | none => closeRun ((assign c l.id (operator op) target e).run v s) o
    | some (y, tn) =>
      let into := (s.local y).type
      let (at_, s) := match operator op, target with
        | some op, .name _ x => (l.id, (((name c tn x).seq (expr c e)).seq (binop c l.id tn e.id op)).run v s)
        | _, _ => (e.id, match into with
          | .ok t => ((Step.want e.id (pure (some t))).seq ((expr c e).seq (fit c e.id))).run v s
          | _ => (expr c e).run v s)
      let (b, s) := closeValue c s o at_
      match b, into with
      | some ⟨t', b⟩, .ok t =>
        if h : t'.ty = t.ty then
          let name := match target with | .name _ x => text v x | _ => "x"
          match readLocal s.flow.vals y t with
          | some old => let (z, s) := s.emit (old.assign name (h ▸ b)); s.assignLocal y (some ⟨t.ty, z⟩)
          | none => let (z, s) := s.emit (b.var c.N name); s.assignLocal y (some ⟨t'.ty, z⟩)
        else s
      | _, _ => s
  | .expr _ e =>
    let (o, s) := openBlock s
    closeRun ((expr c e).run v s) o
  | .return_ _ (some e) =>
    let (o, s) := openBlock s
    let s := match v.item (.type c.site.decl .result) with
      | some t => ((Step.want e.id (pure (some t))).seq ((expr c e).seq (fit c e.id))).run v s
      | none => (expr c e).run v s
    let (b, s) := closeValue c s o e.id
    match b with
    | some ⟨_, b⟩ => (s.emit fun w => ((), w.push (.run (.ret [b.code])))).2
    | none => s
  | .return_ _ none => (s.emit fun w => ((), w.push (.run (.ret [])))).2
  | .if_ _ bs none => ifs c v bs id s
  | .if_ _ bs (some (.mk _ body)) => ifs c v bs (suite c v body) s
  | .while_ _ e b =>
    let (o, s) := openBlock s
    let s := closeRun ((expr c e).run v s) o
    loop (suite c v b) s
  | .for_ l x _ e b =>
    let (o, s) := openBlock s
    let s := closeRun ((expr c e).run v s) o
    let item : Known View := match (s.slot e.id).type with
      | .ok (.array t) | .ok (.dict t _) => .ok t
      | .ok (.builtin .int) => .ok intTy
      | .ok (.builtin .string) => .ok strTy
      | .ok (.builtin b) => match b.elem? with | some e => .ok (.builtin e) | none => .error (.syntax later)
      | _ => .error (.syntax later)
    let names := s.names
    let s := match x, item with
      | some x, .ok t =>
        let (y, s) := s.emit fun w => let (i, w) := c.N.id t.ty w; let (y, w) := w.fresh "item" i; (Val.ofVar t.ty y i, w)
        s.declare x.name l.id .loop item (some ⟨t.ty, y⟩)
      | some x, _ => s.declare x.name l.id .loop item none
      | none, _ => s
    let s := loop (suite c v b) s
    { s with names }
  | .match_ _ e bs =>
    let (o, s) := openBlock s
    let s := closeRun ((expr c e).run v s) o
    match bs with | .present _ bs => arms c v bs s | .missing _ => s
  | .assert _ e _ =>
    let (o, s) := openBlock s
    closeRun ((expr c e).run v s) o
  | _ => s

def arms (c : Cx) (v : DeclView) (bs : List MatchBranch) (s : St) : St :=
  match bs with
  | [] => s
  | .mk _ _ _ b :: bs => arms c v bs (loop (suite c v b) s)

def ifs (c : Cx) (v : DeclView) (bs : List IfBranch) (other : St → St) (s : St) : St :=
  match bs with
  | [] => other s
  | .mk _ cond body :: rest =>
    let (o, s) := openBlock s
    let s := (expr c cond).run v s
    let (b, s) := closeValue c s o cond.id
    let cond : Code := match b with | some ⟨_, b⟩ => b.code | none => .gap (.syntax later) []
    let flow := s.flow
    let names := s.names
    let (o, s) := openBlock s
    let s := suite c v body s
    let there := s.flow.vals
    let (yes, s) := s.emit fun w => (w.frames, { w with frames := [] })
    let s := { s with flow, names }
    let s := ifs c v rest other s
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
        (.case cond [("true", [], .scope s!"a_{label}" (Emit.wrap w.holes w.holes.size yes (jump there))),
          ("false", [], .scope s!"b_{label}" (Emit.wrap w.holes w.holes.size no (jump here)))])
      (vals, w.push (if xs.isEmpty then .run e else .bind xs e))
    { s with names, flow := { flow with vals } }

def suite (c : Cx) (v : DeclView) (b : Part (List Syntax.Stmt)) (s : St) : St :=
  match b with
  | .present _ b => stmts c v b s
  | .missing _ => s

def stmts (c : Cx) (v : DeclView) (b : List Syntax.Stmt) (s : St) : St :=
  match b with
  | [] => s
  | a :: as => stmts c v as (stmt c v a s)

end

end Check
