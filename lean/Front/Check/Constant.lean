import Front.Check.Call
import Front.Check.Fold

/-
What an expression is worth as a constant (docs/spec 03 §3.6.3).

`Constant.worth` goes through an expression that has been checked, and only where somebody
asks: for a `const`, the number of a case, an argument of an annotation, a pattern, a
condition. It chooses each operation as the step of the expression did, by the same judge,
which is silent the second time as the first one has found no error. What the chosen `Form` and
the conversions of the operands give is worked out by `Front.Check.Fold`. So no other
expression costs anything for being no constant.
-/

namespace Check.Constant
open Types CoreK Out Syntax
open Front (ConstVal DeclView)

/-! ## Values for a shape -/

mutual

/-- What is known of the parts of an expression with this shape (as `Parts` has their code). -/
inductive Leaves : Shape → Type where
  | val {n : UInt32} {t : View} {o : Types.Origin} (v : ConstVal) : Leaves (.val n t o)
  | none {n : UInt32} : Leaves (.none n)
  | some {n : UInt32} {s : Shape} (l : Leaves s) : Leaves (.some n s)
  | ok {n : UInt32} {s : Shape} (l : Leaves s) : Leaves (.ok n s)
  | err {n : UInt32} {s : Shape} (l : Leaves s) : Leaves (.err n s)
  | array {n : UInt32} {es : List Shape} (ls : LeavesAll es) : Leaves (.array n es)
  | dict {n : UInt32} {ks vs : List Shape} (ls : LeavesAll ks) (ms : LeavesAll vs) : Leaves (.dict n ks vs)
  | cond {n : UInt32} {x y : Shape} (c : ConstVal) (a : Leaves x) (b : Leaves y) : Leaves (.cond n x y)

inductive LeavesAll : List Shape → Type where
  | nil : LeavesAll []
  | cons {s : Shape} {ss : List Shape} (l : Leaves s) (ls : LeavesAll ss) : LeavesAll (s :: ss)

end

def LeavesAll.append : {ss ts : List Shape} → LeavesAll ss → LeavesAll ts → LeavesAll (ss ++ ts)
  | _, _, .nil, ms => ms
  | _, _, .cons l ls, ms => .cons l (ls.append ms)

/-- What only loading gives, nobody knows whether making it fails. -/
def sure (v : ConstVal) : Except Stop ConstVal := if v matches .later then .error .later else .ok v

/-- A row on these operands, and what its first operand is then. -/
def row {ps : List Ty} {r : Ty} (f : Row ps r) (vs : List ConstVal) : Except Stop (ConstVal × ConstVal) :=
  Row.fold f.name ps r vs

def _root_.Check.How.fold : {s t : Ty} → How s t → ConstVal → Except Stop ConstVal
  | _, _, .same, v | _, _, .up _, v => sure v
  | _, _, .row r, v => (·.1) <$> row r [v]
  | _, _, .seq h k, v => do k.fold (← h.fold v)
  | _, _, .wrap h, v => .some <$> h.fold v
  | _, _, .under h, v => match v with
    | .none => .ok .none
    | .some v => .some <$> h.fold v
    | _ => .error .later
  | _, _, .result h k, v => match v with
    | .ok v => .ok <$> h.fold v
    | .err v => .err <$> k.fold v
    | _ => .error .later

/-- A new container, and what is put into it, one after the other. -/
def filled (new : Except Stop (ConstVal × ConstVal)) (push : ConstVal → List ConstVal → Except Stop (ConstVal × ConstVal))
    (items : List (List ConstVal)) : Except Stop ConstVal := do
  items.foldlM (fun a xs => (·.2) <$> push a xs) (← new).1

def arrayOf : {t e : Ty} → ArrayFor t e → List ConstVal → Except Stop ConstVal
  | _, t, .array, xs => filled (row (Library.array_new t) []) (fun a x => row (Library.array_push t) (a :: x)) (xs.map ([·]))
  | _, _, .packed (b := b) (c := c) _, xs =>
    filled (row (Library.packed_new (.builtin b)) []) (fun a x => row (Library.packed_push (.builtin b) (.builtin c)) (a :: x)) (xs.map ([·]))
  | _, _, .bare, xs => filled (row (Library.array_new .variant) []) (fun a x => row (Library.array_push .variant) (a :: x)) (xs.map ([·]))

def dictOf : {t k v : Ty} → DictFor t k v → List (ConstVal × ConstVal) → Except Stop ConstVal
  | _, k, v, .dict, xs => filled (row (Library.dict_new k v) []) (fun d x => row (Library.dict_set k v) (d :: x)) (xs.map fun (a, b) => [a, b])
  | _, _, _, .bare, xs =>
    filled (row (Library.dict_new .variant .variant) []) (fun d x => row (Library.dict_set .variant .variant) (d :: x)) (xs.map fun (a, b) => [a, b])

mutual

/-- Apply each conversion to the corresponding constant operand. -/
def build : {s : Shape} → {t : Ty} → Build s t → Leaves s → Except Stop ConstVal
  | _, _, .val h, .val v => h.fold v
  | _, _, .none, _ | _, _, .nil, _ => .ok .none
  | _, _, .some b, .some l => .some <$> build b l
  | _, _, .ok b, .ok l => .ok <$> build b l
  | _, _, .err b, .err l => .err <$> build b l
  | _, _, .array f bs, .array ls => do arrayOf f (← buildAll bs ls)
  | _, _, .dict f bs cs, .dict ls ms => do dictOf f ((← buildAll bs ls).zip (← buildAll cs ms))
  | _, _, .lifted b, .some l => build b l
  | _, _, .wrap b, l => .some <$> build b l
  | _, _, .then_ b h, l => do h.fold (← build b l)
  -- Only the arm that is chosen is computed (§3.6.3 point 1).
  | _, _, .cond a b, .cond c x y => match c with
    | .bool true => build a x
    | .bool false => build b y
    | _ => .error .later

def buildAll : {ss : List Shape} → {t : Ty} → BuildAll ss t → LeavesAll ss → Except Stop (List ConstVal)
  | _, _, .nil, .nil => .ok []
  | _, _, .cons b bs, .cons l ls => do
    let x ← build b l
    return x :: (← buildAll bs ls)

end

def builds : {ss : List Shape} → {ts : List Ty} → Choice.Builds ss ts → LeavesAll ss → Except Stop (List ConstVal)
  | _, _, .nil, .nil => .ok []
  | _, _, .cons b bs, .cons l ls => do
    let x ← build b l
    return x :: (← builds bs ls)

/-! ## The worth of an expression -/

/-- What an expression is, or why it is no value now. -/
abbrev Ans := Except Worth ((s : Shape) × Leaves s)

def ans (n : UInt32) (t : View) (v : ConstVal) : Ans := .ok ⟨.val n t {}, .val v⟩

/-- The operation at the node `n`, for whose failure `spot` stands. -/
def stopped {α : Type} (n : UInt32) (spot : CoreK.Spot) : Stop → Except Worth α
  | .fails kind => .error (.fails spot kind)
  | .later => .error (.is .later)
  | .missing r => .error (.uncomputed n r)

def ofFolded (n : UInt32) (spot : CoreK.Spot) (t : View) : Folded → Ans
  | .known v => ans n t v
  | .never => .error (.not n)
  | .not why => stopped n spot why

/-- All of them. One that is no constant goes before one that fails: the whole is none then. -/
def all : List Ans → Except Worth ((ss : List Shape) × LeavesAll ss)
  | [] => .ok ⟨[], .nil⟩
  | a :: as => match a, all as with
    | .ok ⟨s, l⟩, .ok ⟨ss, ls⟩ => .ok ⟨s :: ss, .cons l ls⟩
    | .error (.not n), _ | _, .error (.not n) => .error (.not n)
    | .error w, _ | _, .error w => .error w

/-- What stands before a link: its node, and the node before its own dot. -/
structure Before where
  node : UInt32
  on   : Option UInt32

/-- The arguments of a call, by their nodes and names. -/
def givens (as : List Arg) : List Call.Given :=
  as.map fun
    | .value e => { node := e.id }
    | .named l x e => { node := e.id, name := some (x.name, l.id) }

section
variable (c : Cx)

/-- An operation that has been chosen, on operands of these shapes. -/
def applied (n : UInt32) (spot : CoreK.Spot) {ss : List Shape} {t : View} (r : Operator.Ready ss t) (ls : LeavesAll ss) : Ans :=
  if !r.op.form.isPure then .error (.not n)
  else match builds r.how ls with
    | .error e => stopped n spot e
    | .ok vs => ofFolded n spot t (r.op.form.fold vs)

def used (n : UInt32) (spot : CoreK.Spot) : {ss : List Shape} → {t : View} → Operator.Use ss t → LeavesAll ss → Ans
  | _, _, .whole r, ls => applied n spot r ls
  | _, _, .items r, .cons l (.cons (.array ls) ms) => applied n spot r ((LeavesAll.cons l ls).append ms)

/-- The place of the field `x` of the struct `s`. -/
def fieldAt (s : DeclId) (x : NameId) : List DeclId → Nat → Judge St (Option Nat)
  | [], _ => pure none
  | d :: ds, i => do
    let some e ← decl? d | fieldAt s x ds i
    if e.kind != .field then fieldAt s x ds i
    else if e.name == some x then return some i
    else fieldAt s x ds (i + 1)

/-- What the name `n` is worth where tests have shown it to be a `t` (§3.7.1): the layers of `Option` are off that `t`
does not have. Where the value has none to take off, nothing reaches the code. -/
def narrowed (n : UInt32) (t : View) (a : Ans) : Ans :=
  match a with
  | .ok ⟨.val _ u _, .val v⟩ =>
    let k := u.ty.peel.1 - t.ty.peel.1
    match if layers k t.ty = u.ty then off k v else none with
    | some v => ans n t v
    | none => .error (.is .later)
  | a => a
where
  off : Nat → ConstVal → Option ConstVal
    | 0, v => some v
    | k + 1, .some v => off k v
    | _ + 1, _ => none

/-- The value that stands under the name or link `n`. `on` is the node before the dot, and
`base` what that is worth, if it has a value. -/
def named (n : UInt32) (on : Option UInt32) (base : Option Ans) : Judge St Ans := do
  -- Behind a value that is no constant nothing is one, not even a constant (§3.6.3 point 1).
  if let some (.error (.not m)) := base then return .error (.not m)
  let t ← look (.thing n)
  if let .local x := t then
    if !((← look .locals)[x]?.any (·.kind == .const)) then return .error (.not n)
  -- The script of a class, and the table of an enum.
  if let .type _ := t then return .error (.is .later)
  let some f ← Read.valueOf c n t on | return .error (.not n)
  let found : Ans ← match f.source with
    | .local_ x => do
      match ← look (.constant x) with
      | .is v => pure (ans n f.type v)
      | w => pure (.error w)
    | .constant v => pure (ans n f.type v)
    | .case => do pure (ans n f.type (← caseOf t))
    | .free form => pure (ofFolded n (.name n) f.type (form.fold []))
    | .field s x => match base with
      | some (.ok ⟨.val .., .val v⟩) => match v with
        | .fields _ vs => do
          match ← fieldAt s x (← .fact (.members s)) 0 with
          | some i => pure (ans n f.type (vs.getD i .later))
          | none => pure (.error (.not n))
        | _ => pure (.error (.is .later))
      | some (.error w) => pure (.error w)
      | _ => pure (.error (.not n))
    | .of form => match base with
      | some (.ok ⟨.val .., .val v⟩) => pure (ofFolded n (.name n) f.type (form.fold [v]))
      | some (.error w) => pure (.error w)
      | _ => pure (.error (.not n))
    | _ => pure (.error (.not n))
  return narrowed n (← look (.read n)) found
where
  /-- A case without fields: the number that a plain enum has, or the case itself. -/
  caseOf (t : Thing) : Judge St ConstVal := do
    let .decl d _ := t | return .later
    let some p := (← decl? d).bind (·.parent) | return .later
    if (← decl? p).any (·.payload) then return .fields d []
    match ← .item (.const d) with
    | .value (.int k) => return .enum_ (.script p) k
    | .value _ | .loose => return .later
    | .failed => .stop (.item (.const d))

/-- What the name or link `n` is worth in front of the links `next`. None if it stands for a type there or for an enum of the
engine: what is behind the dot is read from no value then. The name of an enum can be a value too, its table (`Read.step`). -/
def inFront (n : UInt32) (on : Option UInt32) (base : Option Ans) (next : List Link) : Judge St (Option Ans) := do
  let t ← look (.thing n)
  let named_ := t matches .type _ | .host _ _ (.enum_ _) | .host _ _ (.cls _) | .global _ (.enum_ _)
  if named_ && !next.isEmpty then if (← Read.table t next).isNone then return none
  some <$> named c n on base

/-- What has its own type before anything is done with it: a literal as an argument of `len`, the
value `a if c else b` before a link. -/
def settled (a : Ans) : Judge St Ans := do
  match a with
  | .error w => return .error w
  | .ok ⟨.val n t o, l⟩ => return .ok ⟨.val n t o, l⟩
  | .ok ⟨s, l⟩ =>
    let t ← together c.where_ s.at_ [s]
    let b ← fit c.where_ s t
    match build b l with
    | .ok v => return ans s.at_ t.unnamed v
    | .error e => return stopped s.at_ (.node s.at_) e

/-- What the inner node is worth, as the node `n` around it, which the checked expression stands for (`Step.same`). So an error about it
has the place where the check has said it. -/
def handedOn (n : UInt32) : Ans → Ans
  | .ok ⟨.val _ t o, .val v⟩ => .ok ⟨.val n t o, .val v⟩
  | a => a

mutual

def expr : Expr → Judge St Ans
  | .literal l v => match v with
    | .int x => return ans l.id (.builtin .int) (.int x)
    | .float x => return ans l.id (.builtin .float) (.float x)
    | .bool b => return ans l.id (.builtin .bool) (.bool b)
    | .string x => return ans l.id (.builtin .string) (.string x)
    | .stringName x => return ans l.id (.builtin .stringName) (.stringName x)
    | .nodePath x => return ans l.id (.builtin .nodePath) (.nodePath x)
    | .none | .null => return .ok ⟨.none l.id, .none⟩
    | .twoTo63 => .stop (.syntax l.id)
  | .paren l e => handedOn l.id <$> expr e
  | .name l _ => named c l.id none none
  | .array l es => do return (all (← exprs es)).map fun ⟨ss, ls⟩ => ⟨.array l.id ss, .array ls⟩
  | .dict l es => do
    let (ks, vs) ← entries es
    match all ks, all vs with
    | .ok ⟨ks, ls⟩, .ok ⟨vs, ms⟩ => return .ok ⟨.dict l.id ks vs, .dict ls ms⟩
    | .error (.not n), _ | _, .error (.not n) => return .error (.not n)
    | .error w, _ | _, .error w => return .error w
  | .ternary l bs last => do arms l.id (← expr last) bs
  | .unary l .negate (.literal _ .twoTo63) => return ans l.id (.builtin .int) (.int (-9223372036854775808))
  | .unary l op e => do
    let a ← expr e
    match op, e with
    | .not, _ => return truth a fun b => ans l.id (.builtin .bool) (.bool !b)
    | _, _ => match all [a] with
      | .error w => return .error w
      | .ok ⟨ss, ls⟩ =>
        let ⟨_, r⟩ ← Operator.unaryOf c l.id e.id op ss
        return applied l.id (.node l.id) r ls
  | .binary l first rest => do
    let a ← expr first
    match rest with
    | (.and, _) :: _ => return both l.id true (a :: (← operands rest))
    | (.or, _) :: _ => return both l.id false (a :: (← operands rest))
    | _ => chain l.id first.id 0 a rest
  | .postfix l base ls => handedOn l.id <$> do
    -- With something behind it, `preload` of a script is the name of its class (§2.3 point 5), as `Check.Walk` has it.
    match base, ls with
    | .name _ Front.Word.preload, .call k [.value (.literal _ (.string path))] :: next =>
      if !next.isEmpty && (← .fact (.resource (some c.site.decl.file) path)) matches .script _ then
        return ← links ⟨k.id, none⟩ none next
    | _, _ => pure ()
    let start : Option Ans ← match base with
      | .name b _ => match ls with
        | .member .. :: _ | .subscript .. :: _ => inFront c b.id none none ls
        | _ => pure none
      | .super _ | .self _ => return .error (.not l.id)
      | base => some <$> expr base
    -- An array that is written there is looked through item by item, and gets no type (§3.2.4).
    let looked (s : Operator.Search) (k : UInt32) (as : List Ans) : Judge St Ans := do
      match all (as.take 1 ++ start.toList ++ as.drop 1) with
      | .error w => return .error w
      | .ok ⟨ss, ls⟩ =>
        let ⟨_, r⟩ ← Operator.searchOf c k s ss
        return used k (.node k) r ls
    let other := do links ⟨base.id, none⟩ (← start.mapM (settled c)) ls
    match ls with
    | .member _ (some x) :: .call k [.value e] :: ls => match Operator.search? x.name false base with
      | some s => do links ⟨k.id, none⟩ (some (← looked s k.id [← expr e])) ls
      | none => other
    | .member _ (some x) :: .call k [.value e, .value i] :: ls => match Operator.search? x.name true base with
      | some s => do links ⟨k.id, none⟩ (some (← looked s k.id [← expr e, ← expr i])) ls
      | none => other
    | _ => other
  | e => return .error (.not e.id)
where
  /-- `a` as a condition. -/
  truth (a : Ans) (f : Bool → Ans) : Ans :=
    match a with
    | .ok ⟨.val .., .val (.bool b)⟩ => f b
    | .ok _ => .error (.is .later)
    | .error w => .error w
  /-- `and`, or `or`. Every operand has to be a constant, and those behind the one that decides
  are not computed. -/
  both (n : UInt32) (and_ : Bool) (as : List Ans) : Ans :=
    match as.findSome? fun | .error (.not m) => some m | _ => none with
    | some m => .error (.not m)
    | none =>
      let rec go : List Ans → Ans
        | [] => ans n (.builtin .bool) (.bool and_)
        | a :: as => truth a fun b => if b = and_ then go as else ans n (.builtin .bool) (.bool b)
      go as

def exprs : List Expr → Judge St (List Ans)
  | [] => pure []
  | e :: es => do return (← expr e) :: (← exprs es)

def entries : List DictEntry → Judge St (List Ans × List Ans)
  | [] => pure ([], [])
  | .entry _ k v :: es => do
    let (ks, vs) ← entries es
    return ((← expr k) :: ks, (← expr v) :: vs)
  | .named l k v :: es => do
    let (ks, vs) ← entries es
    return (ans l.id (.builtin .string) (.string k) :: ks, (← expr v) :: vs)
  | .missing l :: _ => .stop (.syntax l.id)

def operands : List (SyntaxKinds.BinaryOp × Expr) → Judge St (List Ans)
  | [] => pure []
  | (_, e) :: es => do return (← expr e) :: (← operands es)

/-- The operators of one node, from the left. `left` is the operand on the left. -/
def chain (n left : UInt32) (i : Nat) (a : Ans) : List (SyntaxKinds.BinaryOp × Expr) → Judge St Ans
  | [] => return a
  | (op, e) :: es => do
    let b ← expr e
    match all [a, b] with
    | .error w => match ← chain n n (i + 1) (.error w) es with
      | .error w => return .error w
      | .ok _ => return .error w
    | .ok ⟨ss, ls⟩ =>
      let x ← match ss, ls with
        | [.none _, .none _], _ => pure (ans n (.builtin .bool) (.bool (op matches .equal)))
        | [.none _, .val ..], .cons _ (.cons (.val v) .nil) | [.val .., .none _], .cons (.val v) _ =>
          pure (match v with
            | .later => .error (.is .later)
            | v => ans n (.builtin .bool) (.bool ((v matches .none) == (op matches .equal))))
        | ss, ls => do
          let ⟨_, u⟩ ← Operator.binaryOf c n left e.id op i ss
          pure (used n (.operator n (.ofNat i)) u ls)
      chain n n (i + 1) x es

/-- `v0 if c0 else ... else last`. -/
def arms (n : UInt32) (last : Ans) : List (Expr × Expr) → Judge St Ans
  | [] => return last
  | (v, k) :: bs => do
    let k ← expr k
    let v ← expr v
    let rest ← arms n last bs
    match k, v, rest with
    | .error (.not m), _, _ | _, .error (.not m), _ | _, _, .error (.not m) => return .error (.not m)
    | .error w, _, _ => return .error w
    | .ok ⟨.val .., .val k⟩, .ok ⟨s, a⟩, .ok ⟨t, b⟩ => return .ok ⟨.cond n s t, .cond k a b⟩
    -- One arm has no value. If it is the other one that is chosen, that decides.
    | .ok ⟨.val .., .val (.bool true)⟩, v, _ => return v
    | .ok ⟨.val .., .val (.bool false)⟩, _, rest => return rest
    | _, _, _ => return .error (.is .later)

/-- The links behind `b`, which is worth `a`, or is no value. -/
def links (b : Before) (a : Option Ans) : List Link → Judge St Ans
  | [] => return a.getD (.error (.not b.node))
  | .member l _ :: ls => do
    let on := if a.isSome then some b.node else none
    let mine ← match ls with
      | .call .. :: _ => pure none
      | _ => inFront c l.id on a ls
    links ⟨l.id, on⟩ (match ls with | .call .. :: _ => a | _ => mine) ls
  | .call l as :: ls => do
    let k ← look (.callee l.id)
    let args ← arguments as
    let given := givens as
    let x : Ans ← match k.target with
      | .build _ tag => built l.id k tag given args
      | .wrap w => pure <| match args with
        | [.ok ⟨s, a⟩] => match w with
          | .some => .ok ⟨.some l.id s, .some a⟩
          | .ok => .ok ⟨.ok l.id s, .ok a⟩
          | .err => .ok ⟨.err l.id s, .err a⟩
        | [.error w] => .error w
        | _ => .error (.not l.id)
      | .oneOf es => do
        if (← isPreload b.node) then pure (.error (.is .later)) else
        -- `get_child_count()` is one of `self`.
        if b.on.isNone && es.any (fun e => !(e.receiver []).isEmpty) then pure (.error (.not l.id)) else
        let args ← if k.alone then args.mapM (settled c) else pure args
        match all ((if b.on.isSome then a.toList else []) ++ args) with
        | .error w => pure (.error w)
        | .ok ⟨ss, ls⟩ =>
          let ⟨_, r⟩ ← Call.choice c l.id b.on (Call.entries l.id) ss
          pure (applied l.id (.node l.id) r ls)
      | _ => pure (.error (.not l.id))
    links ⟨l.id, none⟩ (some x) ls
  | .subscript l e :: ls => do
    -- Type arguments, and no subscript.
    if !((← look (.thing l.id)) matches .value) then return ← links ⟨l.id, b.on⟩ none ls
    let i ← expr e
    let x : Ans ← match all [a.getD (.error (.not b.node)), i] with
      | .error w => pure (.error w)
      | .ok ⟨ss, ls⟩ =>
        let ⟨_, r⟩ ← Operator.subscriptOf c l.id b.node ss
        pure (applied l.id (.node l.id) r ls)
    links ⟨l.id, none⟩ (some x) ls
  | .typeArgs l _ :: ls => links ⟨l.id, b.on⟩ none ls
  | .try_ l :: _ => return .error (.not l.id)
where
  /-- `preload`: a constant, whose value only loading gives. -/
  isPreload (n : UInt32) : Judge St Bool := do
    match ← look (.thing n) with
    | .language x => return x = Front.Word.preload
    | _ => return false
  /-- A struct, or a case with fields. A field that is left out has its default, which has to be
  a constant as well (§3.6.3 point 1). -/
  built (n : UInt32) (k : Callee) (tag : Option NameId) (given : List Call.Given) (args : List Ans) : Judge St Ans := do
    let .build fields _ := k.target | return .error (.not n)
    let some owner := (match k.result with | .struct_ s _ => some s | _ => none) <|> none | caseBuilt n k tag given args
    let vs ← values n k given args fields 0
    return vs.bind fun vs => ans n k.result (.fields owner vs)
  caseBuilt (n : UInt32) (k : Callee) (_ : Option NameId) (given : List Call.Given) (args : List Ans) : Judge St Ans := do
    let .build fields _ := k.target | return .error (.not n)
    let some f := fields.head? | return .error (.not n)
    let some e ← decl? f | return .error (.not n)
    let some d := e.parent | return .error (.not n)
    let vs ← values n k given args fields 0
    return vs.bind fun vs => ans n k.result (.fields d vs)
  values (n : UInt32) (k : Callee) (given : List Call.Given) (args : List Ans) : List DeclId → Nat → Judge St (Except Worth (List ConstVal))
    | [], _ => pure (.ok [])
    | f :: fs, i => do
      let name := (k.fields[i]?).map (·.1)
      let t := (k.params[i]?).getD .void
      let v : Except Worth ConstVal ← match (given.zip args).find? (·.1.name.map (·.1) == name) with
        | some (g, a) => match a with
          | .error w => pure (.error w)
          | .ok ⟨s, l⟩ => do
            let b ← fit c.where_ s t.ty
            pure (match build b l with | .ok v => .ok v | .error e => stopped g.node (.node g.node) e)
        | none => do
          match ← .item (.const f) with
          | .value v => pure (.ok v)
          | .loose => pure (.error (.not n))
          | .failed => .stop (.item (.const f))
      let vs ← values n k given args fs (i + 1)
      return match v, vs with
        | .ok v, .ok vs => .ok (v :: vs)
        | .error (.not m), _ | _, .error (.not m) => .error (.not m)
        | .error w, _ | _, .error w => .error w

def arguments : List Arg → Judge St (List Ans)
  | [] => pure []
  | .value e :: as => do return (← expr e) :: (← arguments as)
  | .named _ _ e :: as => do return (← expr e) :: (← arguments as)

end

mutual

/-- What is left of `n` items once those of all layers of `v` are taken away; `none` if they are
more: the items of arrays, the entries of dictionaries, the characters of texts, and the fields of
structs, without which a value could double with each constant and have no items. It stops there. -/
def within (n : Nat) (v : ConstVal) : Option Nat :=
  match v with
  | .some v | .ok v | .err v => within n v
  | .fields _ vs | .array _ vs => withinAll n vs
  -- The items of a packed array are plain values, and so are the parts of a vector, which are none.
  | .parts t vs => if t.elem?.isNone then some n else if vs.length ≤ n then some (n - vs.length) else none
  | .dict _ kvs => withinPairs n kvs
  | .string s | .stringName s | .nodePath s =>
    let k := s.length
    if k ≤ n then some (n - k) else none
  | _ => some n
termination_by structural v

def withinAll (n : Nat) (vs : List ConstVal) : Option Nat :=
  match vs, n with
  | [], n => some n
  | _ :: _, 0 => none
  | v :: vs, n + 1 => do withinAll (← within n v) vs
termination_by structural vs

def withinPairs (n : Nat) (vs : List (ConstVal × ConstVal)) : Option Nat :=
  match vs, n with
  | [], n => some n
  | _ :: _, 0 => none
  | (k, v) :: vs, n + 1 => do withinPairs (← within (← within n k) v) vs
termination_by structural vs

end

/-- A value that is kept: one with more than 65,536 items is made when the script is loaded
(§3.6.3 point 2). -/
def kept (v : ConstVal) : ConstVal := if (within 65536 v).isSome then v else .later

/-- What `e` is worth, which has been checked. With `goal`, as a value of that type. -/
def worth (e : Expr) (goal : Option View := none) : Judge St Worth := do
  match ← expr c e with
  | .error w => return w
  | .ok ⟨s, l⟩ =>
    let t ← match goal with
      | some t => pure t.ty
      | none => together c.where_ s.at_ [s]
    let b ← fit c.where_ s t
    match build b l with
    | .ok v => return .is (kept v)
    | .error e => match (stopped (α := Unit) s.at_ (.node s.at_) e) with
      | .error w => return w
      | .ok _ => return .is .later

end

end Check.Constant
